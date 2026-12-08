<script setup>
import {ref,watch,onMounted,onBeforeUnmount} from 'vue'
const props=defineProps({genome:String, record:Object, noisy:Boolean})
const emit=defineEmits(['status','busy','landed','choices','handoff','scanned'])
const host=ref(null), ready=ref(false)
let controller, observer, destroyed=false, initializing=false, pending=null, processing=false
async function drain(){
  if(processing||!controller||destroyed)return
  processing=true
  emit('busy',true)
  try{
    while(pending!==null&&!destroyed){
      const item=pending;pending=null
      const finished=await controller.show(item.record)
      if(finished&&item.record&&!destroyed)emit('landed',item.record.id)
    }
  }catch(error){
    console.warn('Manim sequencing playback unavailable; using SVG fallback',error)
    controller?.dispose();controller=null;ready.value=false;emit('status',false)
  }finally{processing=false;emit('busy',false)}
}
async function initialize(){
  if(destroyed||initializing||controller)return
  initializing=true
  try{
    const {makeSequencingScene}=await import('../lib/manim-sequencing.mjs')
    if(destroyed)return
    controller=makeSequencingScene(host.value,props.genome,{reducedMotion:matchMedia('(prefers-reduced-motion: reduce)').matches,onChoices:(id,starts)=>emit('choices',id,starts),onScanned:(id,count)=>emit('scanned',id,count),onHandoff:record=>new Promise(resolve=>emit('handoff',record,resolve))})
    ready.value=true;emit('status',true)
    if(props.record){pending={record:{...props.record,noisy:props.noisy}};await drain()}
  }catch(error){console.warn('Manim sequencing unavailable; using SVG fallback',error);emit('status',false)}
}
watch(()=>props.record,record=>{pending={record:record?{...record,noisy:props.noisy}:null};void drain()})
onMounted(()=>{
  observer=new IntersectionObserver(entries=>{if(entries.some(e=>e.isIntersecting)){observer.disconnect();void initialize()}})
  observer.observe(host.value)
})
onBeforeUnmount(()=>{destroyed=true;observer?.disconnect();controller?.dispose()})
</script>
<template>
  <div class="manim-seq" :data-manim-ready="ready" :class="{ready}" role="img" :aria-label="'Circular genome '+genome+(record?', sampled '+record.clean+(noisy?', reported '+record.observed:''):'')">
    <div ref="host" class="manim-canvas"/>
  </div>
</template>
<style scoped>
.manim-seq{position:absolute;inset:0;display:grid;place-items:center;visibility:hidden;pointer-events:none}
.manim-seq.ready{visibility:visible}
.manim-canvas{position:relative;width:100%;max-width:560px;aspect-ratio:560/310}
.manim-canvas :deep(canvas){width:100%!important;height:100%!important;display:block}
</style>
