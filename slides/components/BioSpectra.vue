<script setup>
import { computed, ref } from 'vue'
import { law, noisyLaw, tv } from '../lib/assembly-model.mjs'
const props=defineProps({mode:{type:String,default:'ambiguous'}})
const rate=ref(0)
const pair=computed(()=>props.mode==='noise'?['AACC','ACAC']:props.mode==='powers'?['AAAC','AAACAAAC']:['AACAG','AAGAC'])
const p=computed(()=>props.mode==='noise'?noisyLaw(pair.value[0],2,rate.value):law(pair.value[0],2))
const q=computed(()=>props.mode==='noise'?noisyLaw(pair.value[1],2,rate.value):law(pair.value[1],2))
const words=computed(()=>Object.keys({...p.value,...q.value}).sort())
const displayWords=computed(()=>props.mode==='noise'?['AA','AC','CA','CC']:words.value)
const rows=computed(()=>{const result=displayWords.value.map(w=>({w,a:p.value[w]||0,b:q.value[w]||0}));if(props.mode==='noise')result.push({w:'Other 12',a:1-result.reduce((s,x)=>s+x.a,0),b:1-result.reduce((s,x)=>s+x.b,0)});return result})
const distance=computed(()=>tv(p.value,q.value))
</script>
<template>
<section class="spectra-panel">
  <div class="circle"><BioCircle :genome="pair[0]" label="Genome A"/></div>
  <div class="comparisons">
    <div class="leg"><span>Genome A</span><span>Genome B</span></div>
    <div v-for="r in rows" :key="r.w" class="pair-row">
      <span class="word">{{r.w}}</span>
      <div class="bars"><div class="track"><div class="a" :style="{width:100*r.a+'%'}"/></div><div class="track"><div class="b" :style="{width:100*r.b+'%'}"/></div></div>
      <div class="values">{{(100*r.a).toFixed(1)}}%<br/>{{(100*r.b).toFixed(1)}}%</div>
    </div>
    <div class="distance">{{distance<1e-12?'Identical distributions':'Read distributions differ'}}</div>
    <div v-if="mode==='noise'" class="noise-control"><label>Known substitution rate: <strong>{{Math.round(rate*100)}}%</strong><input type="range" min="0" max="1" step=".01" v-model.number="rate"/></label><div class="actions"><button @click="rate=0">0%</button><button @click="rate=.2">20%</button><button @click="rate=.75">75%</button><button @click="rate=1">100%</button></div></div>
  </div>
  <div class="circle"><BioCircle :genome="pair[1]" label="Genome B"/></div>
</section>
</template>
<style scoped>
.spectra-panel{display:grid;grid-template-columns:1fr 1.5fr 1fr;gap:10px;align-items:center;padding:9px 0}.circle :deep(svg){max-height:238px}
.leg{display:flex;gap:16px;justify-content:center;font-size:16px;margin-bottom:10px}.leg span:first-child{color:#48d3ae}.leg span:last-child{color:#f4bf66}
.pair-row{display:grid;grid-template-columns:76px 1fr 62px;gap:8px;align-items:center;margin:7px 0}.word{font:700 16px ui-monospace,monospace}.bars{display:grid;gap:3px}.track{height:13px;background:#294255;border-radius:4px}.track>div{height:100%;border-radius:4px;transition:width .35s ease}.a{background:#48d3ae}.b{background:#f4bf66}.values{font-size:14px;line-height:17px;text-align:right;font-variant-numeric:tabular-nums}.distance{text-align:center;font-size:17px;font-weight:700;margin-top:13px}
.noise-control{margin-top:8px;font-size:13px;text-align:center}.noise-control input{display:block;width:100%;accent-color:#6eafff}.actions{display:flex;gap:6px;justify-content:center}button{background:#20394e;color:#f0f6fc;border:1px solid #526d82;border-radius:6px;padding:4px 9px;font-size:12px}
@media(prefers-reduced-motion:reduce){.track>div{transition:none}}
</style>
