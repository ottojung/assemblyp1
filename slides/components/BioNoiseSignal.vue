<script setup>
import {computed,ref} from 'vue'
import {guarantee,readsForPlateau,noiseGrid} from '../lib/bio-noise-bound-model.mjs'

// The curves are the proven Hellinger-affinity guarantee, averaged over ALL
// circular genomes of length 8 with reads of length 3 (not simulations).
// Indistinguishable clean read laws count as the same correct answer.
// Start with a meaningful clean/noisy comparison at the same coverage.
const rate=ref(.2)
const view=ref('fixed')
const errorFloor=1e-4
// Fixed view compares equal coverage; expanded view reveals four decades
// of error reduction at the chosen noise level, ending at the first
// tabulated read count with an error bound at or below the visible floor.
const maxReads=computed(()=>{
 if(view.value==='fixed')return 238
 const n=readsForPlateau(rate.value,1-errorFloor)
 return n===null?2_000_000:n
})
const left=79,top=12,plotWidth=721,plotHeight=164
const x=n=>left+plotWidth*n/maxReads.value
const y=p=>top+plotHeight*Math.log10(1/Math.max(errorFloor,p))/4
// These are the evaluated upper bounds at actual grid counts. Connecting
// samples is a visual guide, not a new numerical guarantee between counts.
const path=q=>{
 const nodes=[0,...noiseGrid.filter(n=>n<=maxReads.value)]
 if(nodes.at(-1)!==maxReads.value)nodes.push(maxReads.value)
 const points=[]
 for(const n of nodes){
  const p=1-guarantee(n,q).mean
  points.push([x(n),y(p)])
  if(p<=errorFloor)break
 }
 return points.map(([px,py],i)=>(i?'L':'M')+px.toFixed(3)+' '+py.toFixed(3)).join(' ')
}
const cleanPath=computed(()=>path(0))
const noisyPath=computed(()=>path(rate.value))
const xTicks=computed(()=>Array.from({length:5},(_,i)=>({n:maxReads.value*i/4,x:x(maxReads.value*i/4)})))
const yTicks=[1,.1,.01,.001,.0001].map((p,i)=>({p,y:top+plotHeight*i/4,label:['100%','10%','1%','0.1%','0.01%'][i]}))
const integer=n=>Math.round(n).toLocaleString('en-US')
</script>
<template>
<section class="noise-exponential" :data-randomization-rate="rate" :data-view="view" :data-max-reads="maxReads">
 <div class="graph-head">
   <strong>Upper bound on reconstruction error</strong>
   <div class="legend"><span class="clean-key"/>No randomization <span class="noisy-key"/>With randomization</div>
 </div>
 <svg viewBox="0 0 850 224" class="probability-plot" role="img" :aria-label="'Logarithmic upper bound on the probability that a distinguishable genome ties or beats the true genome, averaged over all genomes of length 8, at '+Math.round(rate*100)+' percent randomization'">
   <g v-for="tick in yTicks" :key="'y'+tick.p">
     <line :x1="left" :x2="left+plotWidth" :y1="tick.y" :y2="tick.y" stroke="#405568" stroke-width="1"/>
     <text :x="left-12" :y="tick.y+5" class="axis-tick" text-anchor="end">{{tick.label}}</text>
   </g>
   <g v-for="tick in xTicks" :key="'x'+tick.n">
     <line :x1="tick.x" :x2="tick.x" :y1="top" :y2="top+plotHeight" stroke="#304658" stroke-width="1"/>
     <text :x="tick.x" :y="top+plotHeight+24" class="axis-tick" text-anchor="middle">{{integer(tick.n)}}</text>
   </g>
   <g v-if="rate===1" class="no-id">
     <text :x="left+plotWidth/2" :y="top+plotHeight/2-4" text-anchor="middle">At 100% randomization, no number of reads</text>
     <text :x="left+plotWidth/2" :y="top+plotHeight/2+20" text-anchor="middle">can distinguish the original read distributions.</text>
   </g>
   <path :d="cleanPath" fill="none" stroke="#9baebb" stroke-width="2.5" stroke-dasharray="7 7" stroke-linecap="round"/>
   <path :d="noisyPath" fill="none" stroke="#6eafff" stroke-width="3.5" stroke-linecap="round"/>
   <text :x="left+plotWidth/2" y="218" class="axis-title" text-anchor="middle">Number of reads sequenced</text>
 </svg>
 <div class="decay-summary">
   <span>Each step down = 10× smaller error bound</span>
   <span v-if="rate===1">No informative reads at 100% randomization</span>
 </div>
 <div class="noise-control">
   <div class="view-switch" role="group" aria-label="Read-count axis range">
     <button type="button" :class="{selected:view==='expanded'}" :aria-pressed="view==='expanded'" @click="view='expanded'">Expanded view</button>
     <button type="button" :class="{selected:view==='fixed'}" :aria-pressed="view==='fixed'" @click="view='fixed'">Fixed view</button>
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
.probability-plot{width:100%;height:auto;max-height:210px;overflow:visible}
.decay-summary{display:flex;justify-content:space-between;gap:12px;margin:0 20px 4px 42px;font:14px/1.3 Arial,sans-serif;color:#a9bed0}
.decay-summary strong{color:#6eafff}
.axis-tick{font:14px ui-sans-serif,system-ui,sans-serif;fill:#a9bed0}
.axis-title{font:17px ui-sans-serif,system-ui,sans-serif;fill:#dbe9f5}
.plot-note{font:13px ui-sans-serif,system-ui,sans-serif;fill:#a9bed0}
.no-id text{font:600 17px ui-sans-serif,system-ui,sans-serif;fill:#eaf1f8}
.ninety{font-size:18px;color:#eaf1f8}
.ninety .target{color:#6eafff;font-variant-numeric:tabular-nums}
.subtle{font-size:14px;color:#b3c5d4;margin-left:8px}
.small-note{font-size:13px;color:#a9bed0}
.noise-control{display:grid;gap:2px;max-width:570px;width:100%;margin:0 auto}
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
