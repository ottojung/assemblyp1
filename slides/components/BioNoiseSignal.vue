<script setup>
import {computed,ref} from 'vue'
import {guarantee,plateau,readsForPlateau} from '../lib/bio-noise-bound-model.mjs'

// The curves are the proven Hellinger-affinity guarantee, averaged over ALL
// circular genomes of length 8 with reads of length 3 (not simulations).
// Some genomes have a twin with identical read statistics, so the average
// tops out below 100%.
const rate=ref(0)
const view=ref('expanded')
// Fixed view: 0-200 reads. Expanded view: the axis stretches to where the
// guaranteed average for the current randomization is within 1% of its top.
const maxReads=computed(()=>{
 if(view.value==='fixed')return 200
 const n=readsForPlateau(rate.value,.99)
 return n===null?2_000_000:Math.ceil(n*1.15)
})
const topPercent=Math.round(plateau(0)*100)
const left=70,top=12,plotWidth=735,plotHeight=98
const x=n=>left+plotWidth*n/maxReads.value
const y=p=>top+plotHeight*(1-p)
const path=q=>Array.from({length:121},(_,i)=>{
 const n=maxReads.value*i/120
 return (i===0?'M':'L')+x(n).toFixed(2)+' '+y(guarantee(n,q).mean).toFixed(2)
}).join(' ')
const cleanPath=computed(()=>path(0))
const noisyPath=computed(()=>path(rate.value))
const xTicks=computed(()=>Array.from({length:5},(_,i)=>({n:maxReads.value*i/4,x:x(maxReads.value*i/4)})))
const yTicks=Array.from({length:5},(_,i)=>({p:i/4,y:top+plotHeight*(1-i/4)}))
const integer=n=>Math.round(n).toLocaleString('en-US')
</script>
<template>
<section class="noise-exponential" :data-randomization-rate="rate" :data-view="view" :data-max-reads="maxReads">
 <div class="graph-head">
   <strong>Guaranteed probability of correct reconstruction</strong>
   <div class="legend"><span class="clean-key"/>No randomization <span class="noisy-key"/>With randomization</div>
 </div>
 <svg viewBox="0 0 850 160" class="probability-plot" role="img" :aria-label="'Guaranteed probability of unique correct maximum-likelihood reconstruction, averaged over all genomes of length 8 as read count increases, at '+Math.round(rate*100)+' percent randomization'">
   <g v-for="tick in yTicks" :key="'y'+tick.p">
     <line :x1="left" :x2="left+plotWidth" :y1="tick.y" :y2="tick.y" stroke="#405568" stroke-width="1"/>
     <text :x="left-12" :y="tick.y+5" class="axis-tick" text-anchor="end">{{Math.round(tick.p*100)}}%</text>
   </g>
   <g v-for="tick in xTicks" :key="'x'+tick.n">
     <line :x1="tick.x" :x2="tick.x" :y1="top" :y2="top+plotHeight" stroke="#304658" stroke-width="1"/>
     <text :x="tick.x" :y="top+plotHeight+24" class="axis-tick" text-anchor="middle">{{integer(tick.n)}}</text>
   </g>
   <g v-if="rate===1" class="no-id">
     <text :x="left+plotWidth/2" :y="top+plotHeight/2-4" text-anchor="middle">At 100% randomization, no number of reads</text>
     <text :x="left+plotWidth/2" :y="top+plotHeight/2+20" text-anchor="middle">makes the correct genome uniquely identifiable.</text>
   </g>
   <text v-if="rate<1" :x="left+plotWidth-8" :y="top+plotHeight-8" class="plot-note" text-anchor="end">Average of all length-8 genomes; {{100-topPercent}}% have an indistinguishable twin (top: {{topPercent}}%)</text>
   <path :d="cleanPath" fill="none" stroke="#9baebb" stroke-width="3" stroke-dasharray="7 7" stroke-linecap="round"/>
   <path :d="noisyPath" fill="none" stroke="#6eafff" stroke-width="5" stroke-linecap="round"/>
   <text :x="left+plotWidth/2" y="152" class="axis-title" text-anchor="middle">Number of reads sequenced</text>
 </svg>
 <div class="noise-control">
   <div class="view-switch" role="group" aria-label="Read-count axis range">
     <button type="button" :class="{selected:view==='fixed'}" :aria-pressed="view==='fixed'" @click="view='fixed'">0–200 reads</button>
     <button type="button" :class="{selected:view==='expanded'}" :aria-pressed="view==='expanded'" @click="view='expanded'">Expanded view</button>
   </div>
   <div class="control-label"><label for="exponential-noise-rate">Randomization rate</label><strong>{{Math.round(rate*100)}}%</strong></div>
   <input id="exponential-noise-rate" type="range" min="0" max="1" step=".05" v-model.number="rate"/>
   <div class="presets"><button v-for="q in [0,.2,.5,.9,.95,1]" :key="q" :class="{selected:rate===q}" @click="rate=q">{{Math.round(q*100)}}%</button></div>
 </div>
</section>
</template>
<style scoped>
.noise-exponential{max-width:905px;margin:0 auto;display:flex;flex-direction:column;gap:2px;text-align:center}
.graph-head{display:flex;align-items:center;justify-content:space-between;gap:12px;padding:0 20px}
.graph-head strong{font-size:20px;color:#eaf1f8}
.legend{display:flex;align-items:center;gap:9px;font-size:14px;color:#bacbd8}
.clean-key,.noisy-key{display:inline-block;width:25px;height:0;border-top:3px dashed #9baebb}
.noisy-key{border-top:4px solid #6eafff;margin-left:9px}
.probability-plot{width:100%;height:auto;max-height:300px;overflow:visible}
.axis-tick{font:14px ui-sans-serif,system-ui,sans-serif;fill:#a9bed0}
.axis-title{font:17px ui-sans-serif,system-ui,sans-serif;fill:#dbe9f5}
.plot-note{font:13px ui-sans-serif,system-ui,sans-serif;fill:#a9bed0}
.no-id text{font:600 17px ui-sans-serif,system-ui,sans-serif;fill:#eaf1f8}
.ninety{font-size:18px;color:#eaf1f8}
.ninety .target{color:#6eafff;font-variant-numeric:tabular-nums}
.subtle{font-size:14px;color:#b3c5d4;margin-left:8px}
.small-note{font-size:13px;color:#a9bed0}
.noise-control{display:grid;gap:4px;max-width:570px;width:100%;margin:0 auto}
.view-switch{display:flex;justify-content:center;gap:6px;margin-bottom:3px}
.view-switch button{border:1px solid #526d82;border-radius:7px;background:#20394e;color:#eaf1f8;padding:5px 19px;font-size:14px;cursor:pointer}
.view-switch button.selected,.view-switch button:hover{border-color:#6eafff;background:#31546b}
.control-label{display:flex;justify-content:space-between;font-size:18px;color:#eaf1f8}
.control-label strong{color:#6eafff;font-variant-numeric:tabular-nums}
.noise-control input{width:100%;accent-color:#6eafff}
.presets{display:flex;justify-content:space-between;gap:6px}
.presets button{font-size:15px;color:#eaf1f8;background:#20394e;border:1px solid #526d82;border-radius:7px;padding:4px 12px;cursor:pointer}
.presets button.selected,.presets button:hover{border-color:#6eafff;background:#31546b}
@media(max-width:700px){.graph-head strong{font-size:15px}.legend{font-size:11px;gap:5px}.ninety{font-size:14px}.subtle{font-size:11px}.small-note{font-size:11px}.presets button{font-size:12px;padding:6px 8px}}
@media(prefers-reduced-motion:reduce){.probability-plot path{transition:none}}
</style>
