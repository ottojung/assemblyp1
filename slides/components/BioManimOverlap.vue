<script setup>
import {ref,watch,onMounted,onBeforeUnmount} from 'vue'
const props=defineProps({reveal:Boolean})
const emit=defineEmits(['status','busy'])
const host=ref(null),ready=ref(false)
let scene,observer,destroyed=false
function fail(error){
  console.warn('Manim overlap unavailable; using SVG fallback',error)
  scene?.dispose();scene=null;ready.value=false;emit('status',false)
}
async function update(value){
  if(!scene||destroyed)return
  emit('busy',true)
  try{await scene.show(value)}catch(error){fail(error)}
  finally{emit('busy',false)}
}
onMounted(()=>{
  observer=new IntersectionObserver(async entries=>{
    if(!entries.some(e=>e.isIntersecting))return
    observer.disconnect()
    try{
      const {makeOverlapScene}=await import('../lib/manim-sequencing.mjs')
      if(destroyed)return
      scene=makeOverlapScene(host.value,{reducedMotion:matchMedia('(prefers-reduced-motion: reduce)').matches})
      ready.value=true;emit('status',true)
      await update(props.reveal)
    }catch(error){fail(error)}
  })
  observer.observe(host.value)
})
watch(()=>props.reveal,update)
onBeforeUnmount(()=>{destroyed=true;observer?.disconnect();scene?.dispose()})
</script>
<template>
  <div class="manim-overlap" :data-manim-ready="ready" :class="{ready}" role="img" :aria-label="reveal?'ACG, CGT, GTA aligned to spell ACGTA':'Three unaligned reads: ACG, CGT, GTA'">
    <div ref="host" class="host"/>
  </div>
</template>
<style scoped>
.manim-overlap{position:absolute;inset:0;display:grid;place-items:center;visibility:hidden;pointer-events:none}
.manim-overlap.ready{visibility:visible}
.host{width:100%;max-width:780px;aspect-ratio:780/270}
.host :deep(canvas){width:100%!important;height:100%!important;display:block}
</style>
