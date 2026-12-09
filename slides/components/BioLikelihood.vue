<script setup>
import {computed,ref,onBeforeUnmount} from 'vue'
import {createGenomeLens} from '../lib/bio-genome-lens.mjs'
import {pacing} from '../lib/bio-pacing.mjs'
import {weightedCloudPose} from '../lib/bio-read-cloud.mjs'
import {matchArc,matchColor,matchOpacity} from '../lib/bio-match-highlight.mjs'
import {useBioAutoplay} from '../lib/bio-autoplay.mjs'
import {witness,matchingStarts,ratio,colors} from '../lib/assembly-model.mjs'
const {truth,other,length,reads}=witness
const step=ref(0), phase=ref('idle'), playing=ref(false), scanned=ref(0)
const stage=ref(null)
let timer,serial=0,lensView=null
const reducedMotion=()=>matchMedia('(prefers-reduced-motion: reduce)').matches
const pause=ms=>new Promise(resolve=>setTimeout(resolve,ms))
function disposeLens(){lensView?.dispose();lensView=null}
const current=computed(()=>phase.value==='idle'?(step.value?reads[step.value-1]:''):reads[step.value])
const matchingA=computed(()=>current.value?matchingStarts(truth,current.value):[])
const matchingB=computed(()=>current.value?matchingStarts(other,current.value):[])
const origin=computed(()=>matchingA.value[step.value%matchingA.value.length]??-1)
const relative=computed(()=>ratio(reads.slice(0,step.value),truth,other,length))
const maxBar=computed(()=>Math.max(1,relative.value))
function complete(token){
 if(token!==serial||phase.value!=='compare')return
 step.value++;phase.value='idle';scanned.value=0
 // After the last read the animation stops and waits for Play or Reset.
 if(step.value===reads.length){stop();return}
 schedule(1700)
}
function land(token){
 if(token!==serial||phase.value!=='flight')return
 disposeLens()
 phase.value='compare'
 timer=setTimeout(()=>complete(token),reducedMotion()?5:2000)
}
async function scanRead(token){
 const valid=()=>token===serial&&phase.value==='flight'
 const originStart=origin.value
 if(!stage.value||originStart<0){land(token);return}
 // Match the base SVG's coordinate system exactly (830 × 340).
 // The lens remains a live magnified view of the *whole* circular genome.
 const lens=createGenomeLens(stage.value,truth,{
  width:830,height:340,center:[133,137],radius:89,
  positions:[...truth].map((_,i)=>[point(i).x,point(i).y]),
  baseRadius:18,lensRadius:40,zoom:1.85
 })
 lensView=lens
 lens.setPosition(895,-45)
 try{
  for(let i=0;i<length;i++){
   const target=point((originStart+i)%truth.length)
   await lens.moveTo(target.x,target.y,reducedMotion()?.001:i===0?pacing.magnifierArrival+pacing.magnifierStep:pacing.magnifierStep)
   if(!valid())return
   // The observed read builds immediately, one scanned base at a time.
   scanned.value=i+1
   if(!reducedMotion())await pause((pacing.extraction/3+pacing.magnifierHold)*1000)
   if(!valid())return
  }
  await lens.moveTo(-300,700,reducedMotion()?.001:pacing.magnifierExit*1.6)
  if(!valid())return
  land(token)
 }catch(error){
  console.warn('Genome magnifier unavailable; completing sampled read',error)
  if(valid()){scanned.value=length;land(token)}
 }finally{
  lens.dispose()
  if(lensView===lens)lensView=null
 }
}
function advance(){
 if(phase.value!=='idle')return
 if(step.value===reads.length)step.value=0
 const token=++serial
 scanned.value=0
 phase.value='flight'
 void scanRead(token)
}
const cancel=useBioAutoplay(()=>{playing.value=true;advance()},stop,{entry:650})
function stop(){clearTimeout(timer);playing.value=false}
function schedule(ms){clearTimeout(timer);if(playing.value)timer=setTimeout(advance,ms)}
function toggle(){if(playing.value){cancel();return}cancel();playing.value=true;if(phase.value==='idle')advance()}
function manual(){cancel();advance()}
function reset(){cancel();clearTimeout(timer);serial++;disposeLens();step.value=0;scanned.value=0;phase.value='idle'}
function finish(){reset();step.value=reads.length}
onBeforeUnmount(()=>{stop();serial++;disposeLens()})
// Use the same seeded, gently repelling cloud layout as the sequencing slide.
const capsuleScale=.73
const cloudPoses=[]
for(let i=0;i<reads.length;i++)cloudPoses.push(weightedCloudPose(cloudPoses,i))
const slot=i=>{
 const {x,y,angle}=cloudPoses[i]
 return {x:415+(x-210)*.84,y:151+(y-145)*.93,angle}
}
const cloudTransform=i=>{
 const {x,y,angle}=slot(i)
 return 'translate('+x+' '+y+') rotate('+angle+') scale('+capsuleScale+') translate(-36 -11)'
}
const point=(i)=>({x:133+89*Math.sin(i*Math.PI/4),y:137-89*Math.cos(i*Math.PI/4)})
const flightStyle=(j)=>{
 const p=point((origin.value+j)%truth.length), dest=slot(step.value)
 const a=dest.angle*Math.PI/180, offset=(j*24+11-36)*capsuleScale
 return {'--sx':p.x+'px','--sy':p.y+'px','--tx':(dest.x+offset*Math.cos(a))+'px','--ty':(dest.y+offset*Math.sin(a))+'px','--angle':dest.angle+'deg','--capsule-scale':capsuleScale}
}
</script>
<template>
<section class="likelihood-panel" :data-count="step" :data-phase="phase" :data-scanned-bases="scanned" :data-ratio="relative">
 <div ref="stage" class="likelihood-stage">
 <svg viewBox="0 0 830 340" role="img" aria-label="Reads from the true genome are scanned one nucleotide at a time, then compared against both genomes">
  <g v-for="(g,side) in [truth,other]" :key="g" :transform="'translate('+(side*564)+' 0)'">
   <circle cx="133" cy="137" r="89" fill="none" stroke="#486177" stroke-dasharray="4 5" stroke-width="2"/>
   <g v-if="phase==='compare'" class="matched-span" :opacity="matchOpacity" :stroke="matchColor" stroke-width="56" stroke-linecap="round" fill="none">
     <path v-for="start in (side===0?matchingA:matchingB)" :key="start" :d="matchArc(133,137,89,g.length,start,length)"/>
   </g>
   <g v-for="(b,i) in g" :key="i" :transform="'translate('+point(i).x+' '+point(i).y+')'">
    <circle r="24" fill="#102334"/>
    <circle r="18" :fill="colors[b]"/><text y="6" class="base">{{b}}</text>
   </g>
   <text x="133" y="137" dominant-baseline="middle" text-anchor="middle" class="small">{{side===0?'True genome':'Competitor'}}</text>
   <g v-if="phase==='compare'">
    <text x="133" y="290" text-anchor="middle" class="factor">{{(side===0?matchingA:matchingB).length}} / 8</text>
    <text x="133" y="312" text-anchor="middle" class="small">{{(side===0?matchingA:matchingB).length}} matching reads</text>
   </g>
  </g>
  <path class="cloud-shape" transform="translate(247 46) scale(.8 .72)" d="M64 76 C68 36 117 22 158 37 C193 13 242 14 273 33 C324 23 372 50 375 92 C410 113 410 165 381 188 C388 230 346 257 297 246 C262 269 226 273 190 254 C148 271 107 264 77 230 C35 228 20 196 43 163 C16 133 27 92 64 76 Z"/>
  <g v-for="(r,i) in reads.slice(0,step+(phase!=='idle'?1:0))" :key="i" class="observed-read" :transform="cloudTransform(i)">
   <rect x="-6" y="-6" width="84" height="34" rx="8" fill="#f7fbff" stroke="#d2dfe7" stroke-width="1.5"/>
   <rect v-if="phase==='compare'&&i===step" x="-8" y="-8" width="88" height="38" rx="10" fill="none" stroke="#f4bf66" stroke-width="2"/>
   <g v-if="phase!=='flight'||i!==step">
    <g v-for="(b,j) in r" :key="j"><circle :cx="j*24+11" cy="11" r="11" :fill="colors[b]"/><text :x="j*24+11" y="16" class="tile-base">{{b}}</text></g>
   </g>
  </g>
  <g v-if="phase==='flight'" v-for="(b,j) in current.slice(0,scanned)" :key="step+'-'+j" class="flight" :style="flightStyle(j)">
   <circle r="11" :fill="colors[b]"/><text y="5" class="tile-base">{{b}}</text>
  </g>
  <text x="415" y="301" text-anchor="middle" class="small">{{phase==='flight'?'Drawing from the true genome…':phase==='compare'?'Compare this read in both genomes.':step===reads.length?'The wrong genome wins.':'Collect reads one at a time.'}}</text>
 </svg>
 </div>
 <div class="relative"><span>True genome</span><div class="track"><div class="bar true" :style="{width:(100/maxBar)+'%'}"/></div><strong>1×</strong><span>Competitor</span><div class="track"><div class="bar decoy" :style="{width:(100*relative/maxBar)+'%'}"/></div><strong>{{Number(relative.toFixed(4))}}×</strong></div>
 <div class="anim-dock">
 <div class="actions"><button @click="toggle">{{playing?'Pause animation':'Play animation'}}</button><button @click="reset">Reset</button><button @click="manual" :disabled="phase!=='idle'||step===reads.length">Draw next read</button><button @click="finish">Reveal all</button><span class="caption">{{step}} / {{reads.length}} scored</span></div>
 </div>
</section>
</template>
<style scoped>
.likelihood-stage{height:340px;position:relative}.likelihood-stage>svg{width:100%;height:340px;display:block}.heading{font:700 19px Arial,sans-serif;fill:#eaf1f8}.small{font:500 14px Arial,sans-serif;fill:#a9bed0}.base{font:700 20px ui-monospace,monospace;text-anchor:middle;fill:#102334}.tile-base{font:700 15px ui-monospace,monospace;text-anchor:middle;fill:#102334}.factor{font:700 24px Arial,sans-serif;fill:#f4bf66}.cloud-shape{fill:#204258;stroke:#6d98ad;stroke-width:2;stroke-dasharray:6 7;opacity:.72}.flight{animation:fly .32s ease-out both;transform-origin:0 0}.observed-read{animation:appear .3s ease-out}.matched-span{animation:match-appear .4s ease-out}@keyframes match-appear{from{opacity:0}}
@keyframes fly{0%{transform:translate(var(--sx),var(--sy))}100%{transform:translate(var(--tx),var(--ty)) rotate(var(--angle)) scale(var(--capsule-scale))}}@keyframes appear{from{opacity:0}to{opacity:1}}
.caption{font-size:15px;color:#a9bed0}.relative{display:grid;grid-template-columns:auto 1fr 56px auto 1fr 56px;gap:8px;align-items:center;margin:10px 0}.track{height:13px;background:#294255;border-radius:8px;overflow:hidden}.bar{height:100%;transition:width 1.1s ease;border-radius:8px}.true{background:#48d3ae}.decoy{background:#f4bf66}.actions{display:flex;gap:9px;justify-content:center;align-items:center}button{background:#20394e;color:#f0f6fc;border:1px solid #526d82;border-radius:7px;padding:6px 12px;font-size:14px}button:disabled{opacity:.45}
@media(prefers-reduced-motion:reduce){.bar{transition:none}.flight,.observed-read,.matched-span{animation:none}.flight{transform:translate(var(--tx),var(--ty)) rotate(var(--angle)) scale(var(--capsule-scale))}}
</style>
