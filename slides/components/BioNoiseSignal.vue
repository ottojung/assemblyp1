<script setup>
import {computed,ref} from 'vue'
import {illustrativeCleanExponent,illustrativeExponent,illustrativeSuccess,illustrativeReadsForNinety} from '../lib/bio-noise-decay-model.mjs'

// A schematic of the exponential *failure-probability* guarantee, NOT a
// simulation or an estimated ML error rate for this particular genome.
// The precise decay constant depends on the genome/read model and noise.
// This illustrative rate stays positive for q<1 and vanishes at q=1.
const rate=ref(0)
const view=ref('fixed')
const cleanExponent=illustrativeCleanExponent
const exponent=computed(()=>illustrativeExponent(rate.value))
const success=(n,k)=>-Math.expm1(-k*n)
// Two ways to view the SAME exponential curves: a fixed read budget, or
// an automatically expanding scale that exposes the slow tail at high noise.
const niceMax=value=>{
 const unit=10**Math.floor(Math.log10(value))
 const ratio=value/unit
 return unit*(ratio<=1?1:ratio<=2?2:ratio<=5?5:10)
}
const maxReads=computed(()=>view.value==='fixed'?200:niceMax(rate.value===1?2_000_000:200/(1-rate.value)**2))
const left=70,top=15,plotWidth=735,plotHeight=118
const x=n=>left+plotWidth*n/maxReads.value
const y=p=>top+plotHeight*(1-p)
const path=k=>Array.from({length:121},(_,i)=>{
 const n=maxReads.value*i/120
 return (i===0?'M':'L')+x(n).toFixed(2)+' '+y(success(n,k)).toFixed(2)
}).join(' ')
const cleanPath=computed(()=>path(cleanExponent))
const noisyPath=computed(()=>path(exponent.value))
const xTicks=computed(()=>Array.from({length:5},(_,i)=>({n:maxReads.value*i/4,x:x(maxReads.value*i/4)})))
const yTicks=Array.from({length:5},(_,i)=>({p:i/4,y:top+plotHeight*(1-i/4)}))
const cleanNinety=illustrativeReadsForNinety(0)
const nNinety=computed(()=>illustrativeReadsForNinety(rate.value))
const integer=n=>n.toLocaleString('en-US')
</script>
<template>
<section class="noise-exponential" :data-randomization-rate="rate" :data-exponent="exponent" :data-reads-90="nNinety??'never'" :data-view="view" :data-max-reads="maxReads">
 <div class="graph-head">
   <strong>Probability of correct reconstruction</strong>
   <div class="legend"><span class="clean-key"/>Error-free <span class="noisy-key"/>With randomization</div>
 </div>
 <svg viewBox="0 0 850 194" class="probability-plot" role="img" :aria-label="'Illustrative probability of unique correct maximum-likelihood reconstruction as read count increases, at '+Math.round(rate*100)+' percent randomization'">
   <g v-for="tick in yTicks" :key="'y'+tick.p">
     <line :x1="left" :x2="left+plotWidth" :y1="tick.y" :y2="tick.y" stroke="#405568" stroke-width="1"/>
     <text :x="left-12" :y="tick.y+5" class="axis-tick" text-anchor="end">{{Math.round(tick.p*100)}}%</text>
   </g>
   <g v-for="tick in xTicks" :key="'x'+tick.n">
     <line :x1="tick.x" :x2="tick.x" :y1="top" :y2="top+plotHeight" stroke="#304658" stroke-width="1"/>
     <text :x="tick.x" :y="top+plotHeight+24" class="axis-tick" text-anchor="middle">{{integer(tick.n)}}</text>
   </g>
   <path :d="cleanPath" fill="none" stroke="#9baebb" stroke-width="3" stroke-dasharray="7 7" stroke-linecap="round"/>
   <path :d="noisyPath" fill="none" stroke="#6eafff" stroke-width="5" stroke-linecap="round"/>
   <text :x="left+plotWidth/2" y="185" class="axis-title" text-anchor="middle">Number of reads sequenced</text>
 </svg>
 <div class="under-graph">
   <div v-if="rate<1" class="ninety">Illustrative reads to reach <strong>90% correct:</strong> <strong class="target">{{integer(nNinety)}}</strong><span v-if="rate>0" class="subtle">(versus {{integer(cleanNinety)}} without noise)</span></div>
   <div v-else class="ninety">At <strong>100% randomization</strong>, no number of reads makes the correct genome uniquely identifiable.</div>
   <div class="small-note">Schematic exponential curves — not fitted simulation data.</div>
 </div>
 <div class="noise-control">
   <div class="view-switch" role="group" aria-label="Read-count axis range">
     <button type="button" :class="{selected:view==='fixed'}" :aria-pressed="view==='fixed'" @click="view='fixed'">0–200 reads</button>
     <button type="button" :class="{selected:view==='expanded'}" :aria-pressed="view==='expanded'" @click="view='expanded'">Expanded view</button>
   </div>
   <div class="control-label"><label for="exponential-noise-rate">Randomization rate</label><strong>{{Math.round(rate*100)}}%</strong></div>
   <input id="exponential-noise-rate" type="range" min="0" max="1" step=".01" v-model.number="rate"/>
   <div class="presets"><button v-for="q in [0,.2,.5,.9,.99,1]" :key="q" :class="{selected:rate===q}" @click="rate=q">{{Math.round(q*100)}}%</button></div>
 </div>
</section>
</template>
<style scoped>
.noise-exponential{max-width:905px;margin:0 auto;display:flex;flex-direction:column;gap:6px;text-align:center}
.graph-head{display:flex;align-items:center;justify-content:space-between;gap:12px;padding:0 20px}
.graph-head strong{font-size:20px;color:#eaf1f8}
.legend{display:flex;align-items:center;gap:9px;font-size:14px;color:#bacbd8}
.clean-key,.noisy-key{display:inline-block;width:25px;height:0;border-top:3px dashed #9baebb}
.noisy-key{border-top:4px solid #6eafff;margin-left:9px}
.probability-plot{width:100%;height:auto;max-height:300px;overflow:visible}
.axis-tick{font:14px ui-sans-serif,system-ui,sans-serif;fill:#a9bed0}
.axis-title{font:17px ui-sans-serif,system-ui,sans-serif;fill:#dbe9f5}
.under-graph{min-height:57px;display:grid;gap:3px;align-items:start}
.ninety{font-size:18px;color:#eaf1f8}
.ninety .target{color:#6eafff;font-variant-numeric:tabular-nums}
.subtle{font-size:14px;color:#b3c5d4;margin-left:8px}
.small-note{font-size:13px;color:#a9bed0}
.noise-control{display:grid;gap:6px;max-width:570px;width:100%;margin:0 auto}
.view-switch{display:flex;justify-content:center;gap:6px;margin-bottom:3px}
.view-switch button{border:1px solid #526d82;border-radius:7px;background:#20394e;color:#eaf1f8;padding:5px 19px;font-size:14px;cursor:pointer}
.view-switch button.selected,.view-switch button:hover{border-color:#6eafff;background:#31546b}
.control-label{display:flex;justify-content:space-between;font-size:18px;color:#eaf1f8}
.control-label strong{color:#6eafff;font-variant-numeric:tabular-nums}
.noise-control input{width:100%;accent-color:#6eafff}
.presets{display:flex;justify-content:space-between;gap:6px}
.presets button{font-size:15px;color:#eaf1f8;background:#20394e;border:1px solid #526d82;border-radius:7px;padding:6px 12px;cursor:pointer}
.presets button.selected,.presets button:hover{border-color:#6eafff;background:#31546b}
@media(max-width:700px){.graph-head strong{font-size:15px}.legend{font-size:11px;gap:5px}.ninety{font-size:14px}.subtle{font-size:11px}.small-note{font-size:11px}.presets button{font-size:12px;padding:6px 8px}}
@media(prefers-reduced-motion:reduce){.probability-plot path{transition:none}}
</style>
