<script setup>
import {computed,ref,onBeforeUnmount} from 'vue'
import {useBioAutoplay} from '../lib/bio-autoplay.mjs'
import {witness,matchingStarts,ratio,colors} from '../lib/assembly-model.mjs'
const {truth,other,length,reads}=witness
const step=ref(0), phase=ref('idle'), playing=ref(false)
let timer,flightTimer,serial=0
const current=computed(()=>phase.value==='idle'?(step.value?reads[step.value-1]:''):reads[step.value])
const matchingA=computed(()=>current.value?matchingStarts(truth,current.value):[])
const matchingB=computed(()=>current.value?matchingStarts(other,current.value):[])
const origin=computed(()=>matchingA.value[step.value%matchingA.value.length]??-1)
const relative=computed(()=>ratio(reads.slice(0,step.value),truth,other,length))
const maxBar=computed(()=>Math.max(1,relative.value))
function stop(){clearTimeout(timer);playing.value=false}
function schedule(ms){clearTimeout(timer);if(playing.value)timer=setTimeout(advance,ms)}
function complete(token){
 if(token!==serial||phase.value!=='compare')return
 step.value++;phase.value='idle';schedule(step.value===reads.length?9000:1700)
}
function land(){
 if(phase.value!=='flight')return
 phase.value='compare'
 const token=serial
 flightTimer=setTimeout(()=>complete(token),matchMedia('(prefers-reduced-motion: reduce)').matches?5:2000)
}
function advance(){
 if(phase.value!=='idle')return
 if(step.value===reads.length)step.value=0
 serial++;phase.value='flight'
 // A timer is also a fallback when animationend is unavailable.
 flightTimer=setTimeout(land,matchMedia('(prefers-reduced-motion: reduce)').matches?5:1750)
}
const cancel=useBioAutoplay(()=>{playing.value=true;advance()},stop,{entry:650})
function toggle(){if(playing.value){cancel();return}cancel();playing.value=true;if(phase.value==='idle')advance()}
function manual(){cancel();advance()}
function reset(){cancel();clearTimeout(flightTimer);serial++;step.value=0;phase.value='idle'}
function finish(){reset();step.value=reads.length}
onBeforeUnmount(()=>{stop();clearTimeout(flightTimer);serial++})
const slot=(i)=>({x:335+i%2*87,y:92+Math.floor(i/2)*43})
const point=(i)=>({x:133+89*Math.sin(i*Math.PI/4),y:137-89*Math.cos(i*Math.PI/4)})
const flightStyle=(j)=>{
 const p=point((origin.value+j)%truth.length), dest=slot(step.value)
 return {'--sx':p.x+'px','--sy':p.y+'px','--tx':(dest.x+j*24+11)+'px','--ty':(dest.y+11)+'px'}
}
</script>
<template>
<section class="likelihood-panel" :data-count="step" :data-phase="phase" :data-ratio="relative">
 <svg viewBox="0 0 830 310" role="img" aria-label="Reads drawn from true genome A accumulate in the middle and are compared against both genomes">
  <g v-for="(g,side) in [truth,other]" :key="g" :transform="'translate('+(side*564)+' 0)'">
   <text x="133" y="22" text-anchor="middle" class="heading">Genome {{side===0?'A':'B'}}</text>
   <circle cx="133" cy="137" r="89" fill="none" stroke="#486177" stroke-dasharray="4 5" stroke-width="2"/>
   <g v-if="phase==='compare'" v-for="start in (side===0?matchingA:matchingB)" :key="'match'+start" class="matched-span">
     <path v-for="j in [0,1]" :key="j" :d="'M'+point((start+j)%8).x+' '+point((start+j)%8).y+' L'+point((start+j+1)%8).x+' '+point((start+j+1)%8).y" stroke="#f4bf66" stroke-width="10" stroke-linecap="round" fill="none" opacity=".8"/>
   </g>
   <g v-for="(b,i) in g" :key="i" :transform="'translate('+point(i).x+' '+point(i).y+')'">
    <circle r="24" fill="#102334" :stroke="phase==='flight'&&side===0&&((i-origin+8)%8)<length?'#f4bf66':phase==='compare'&&(side===0?matchingA:matchingB).some(s=>(i-s+8)%8<length)?'#f4bf66':'transparent'" stroke-width="3"/>
    <circle r="18" :fill="colors[b]"/><text y="6" class="base">{{b}}</text>
   </g>
   <text x="133" y="133" text-anchor="middle" class="small">{{side===0?'True genome':'Competitor'}}</text>
   <text x="133" y="150" text-anchor="middle" class="small">8 possible starts</text>
   <g v-if="phase==='compare'">
    <text x="133" y="266" text-anchor="middle" class="factor">{{(side===0?matchingA:matchingB).length}} / 8</text>
    <text x="133" y="286" text-anchor="middle" class="small">{{(side===0?matchingA:matchingB).length}} matching reads</text>
   </g>
  </g>
  <text x="415" y="22" text-anchor="middle" class="heading">Observed reads</text>
  <text x="415" y="48" text-anchor="middle" class="small">{{step+(phase==='compare'?1:0)}} reads collected</text>
  <g v-for="(r,i) in reads.slice(0,step+(phase==='compare'?1:0))" :key="i" class="observed-read" :transform="'translate('+slot(i).x+' '+slot(i).y+')'">
   <rect v-if="phase==='compare'&&i===step" x="-5" y="-5" width="81" height="32" rx="6" fill="none" stroke="#f4bf66" stroke-width="2"/>
   <g v-for="(b,j) in r" :key="j"><rect :x="j*24" width="22" height="22" rx="4" :fill="colors[b]"/><text :x="j*24+11" y="16" class="tile-base">{{b}}</text></g>
  </g>
  <g v-if="phase==='flight'" v-for="(b,j) in current" :key="step+'-'+j" class="flight" :style="flightStyle(j)">
   <rect x="-11" y="-11" width="22" height="22" rx="4" :fill="colors[b]"/><text y="5" class="tile-base">{{b}}</text>
  </g>
  <text x="415" y="280" text-anchor="middle" class="small">{{phase==='flight'?'Drawing from genome A…':phase==='compare'?'Compare this read in both genomes.':step===reads.length?'The wrong genome wins.':'Collect reads one at a time.'}}</text>
 </svg>
 <div class="relative"><span>A</span><div class="track"><div class="bar true" :style="{width:(100/maxBar)+'%'}"/></div><strong>1×</strong><span>B</span><div class="track"><div class="bar decoy" :style="{width:(100*relative/maxBar)+'%'}"/></div><strong>{{Number(relative.toFixed(4))}}×</strong></div>
 <div class="actions"><button @click="toggle">{{playing?'Pause animation':'Play animation'}}</button><button @click="reset">Reset</button><button @click="manual" :disabled="phase!=='idle'||step===reads.length">Draw next read</button><button @click="finish">Reveal all</button><span class="caption">{{step}} / {{reads.length}} scored</span></div>
</section>
</template>
<style scoped>
.likelihood-panel svg{width:100%;height:310px;display:block}.heading{font:700 19px Arial,sans-serif;fill:#eaf1f8}.small{font:500 14px Arial,sans-serif;fill:#a9bed0}.base{font:700 20px ui-monospace,monospace;text-anchor:middle;fill:#102334}.tile-base{font:700 15px ui-monospace,monospace;text-anchor:middle;fill:#102334}.factor{font:700 24px Arial,sans-serif;fill:#f4bf66}.flight{animation:fly 1.65s ease-in-out both;transform-origin:0 0}.observed-read{animation:appear .3s ease-out}.matched-span{animation:appear .4s ease-out}
@keyframes fly{0%,15%{transform:translate(var(--sx),var(--sy))}100%{transform:translate(var(--tx),var(--ty))}}@keyframes appear{from{opacity:0}to{opacity:1}}
.caption{font-size:15px;color:#a9bed0}.relative{display:grid;grid-template-columns:22px 1fr 56px 22px 1fr 56px;gap:8px;align-items:center;margin:10px 0}.track{height:13px;background:#294255;border-radius:8px;overflow:hidden}.bar{height:100%;transition:width 1.1s ease;border-radius:8px}.true{background:#48d3ae}.decoy{background:#f4bf66}.actions{display:flex;gap:9px;justify-content:center;align-items:center}button{background:#20394e;color:#f0f6fc;border:1px solid #526d82;border-radius:7px;padding:6px 12px;font-size:14px}button:disabled{opacity:.45}
@media(prefers-reduced-motion:reduce){.bar{transition:none}.flight,.observed-read,.matched-span{animation:none}}
</style>
