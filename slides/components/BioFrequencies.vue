<script setup>
import {computed,ref,watch} from 'vue'
import {useBioSteps} from '../lib/bio-autoplay.mjs'
import {frequencyFlightMs,frequencyStepDelays,frequencyLimitingHoldMs} from '../lib/bio-frequency-timing.mjs'
import {colors,witness} from '../lib/assembly-model.mjs'
import {truthCounts,words,oneReadExperiments,oneReadTotal,populationMLE} from '../lib/bio-infinite-model.mjs'

const phase=ref(0)
const sample=ref(0)
const experiment=computed(()=>oneReadExperiments[sample.value])
const last=2*oneReadTotal+1
const limit=computed(()=>phase.value===last)
const n=computed(()=>Math.min(Math.floor(phase.value/2),oneReadTotal))
const collecting=computed(()=>phase.value%2===1&&!limit.value)
const current=computed(()=>experiment.value.snapshots[n.value])
const nextRead=computed(()=>collecting.value?experiment.value.stream[n.value]:null)
const latestRead=computed(()=>n.value?experiment.value.stream[n.value-1]:null)
const reconstruction=computed(()=>limit.value?populationMLE:current.value.mle)
// A read is copied from the genome, lands, and increments its row before
// the next extraction starts. The first two arrivals each get a 2 s hold;
// the next flights and pauses gradually accelerate. Once all 192 reads have
// arrived, hold their observed distribution for 2 s before the exact limit.
const flightMs=computed(()=>frequencyFlightMs(n.value))
const delays=frequencyStepDelays(oneReadTotal)
const {playing,toggle,next,reset}=useBioSteps(phase,last,{entry:200,interval:240,endHold:frequencyLimitingHoldMs,delays})
const fraction=w=>limit.value?(truthCounts[w]||0)/8:n.value?(current.value.count[w]||0)/n.value:0
const pct=w=>Math.round(1000*fraction(w))/10
const bar=w=>fraction(w)*205
const rowY=i=>44+i*34
const points=Array.from(witness.truth,(base,i)=>({base,x:110+54*Math.sin(i*Math.PI/4),y:97-54*Math.cos(i*Math.PI/4)}))
const highlighted=computed(()=>nextRead.value?Array.from({length:witness.length},(_,j)=>(nextRead.value.start+j)%witness.truth.length):[])
const reconstructedPoints=computed(()=>Array.from(reconstruction.value?.genome||'',(base,i)=>({base,x:710+54*Math.sin(i*Math.PI/4),y:97-54*Math.cos(i*Math.PI/4)})))
const winner=computed(()=>{
 if(limit.value)return 'True genome recovered'
 if(!n.value)return 'No reconstruction yet'
 if(reconstruction.value.ties>1)return 'Several genomes fit equally well'
 return reconstruction.value.isTruth?'True genome leads':'Wrong genome leads'
})
watch(phase,(nextPhase,previousPhase)=>{
 if(previousPhase===last&&nextPhase===0&&playing.value)sample.value=(sample.value+1)%oneReadExperiments.length
})
function newSample(){reset();sample.value=(sample.value+1)%oneReadExperiments.length}
// Match BioLikelihood's sequencing metaphor: copy each of the three
// highlighted genomic bases and fly it to its matching read-type row.
function flight(baseIndex,read){
 const origin=points[(read.start+baseIndex)%witness.truth.length]
 return {
  '--sx':origin.x+'px','--sy':origin.y+'px',
  '--tx':(269+baseIndex*22)+'px',
  '--ty':rowY(words.indexOf(read.word))+'px',
  '--duration':flightMs.value+'ms'
 }
}
</script>
<template>
<section class="infinite-frequency" :data-phase="phase" :data-depth="limit?'limit':n" :data-winner="winner">
 <svg viewBox="0 0 830 300" role="img" aria-label="One read at a time is sequenced from the true genome, added to the frequencies, and used to recalculate the maximum-likelihood reconstruction">
   <text x="110" y="17" class="heading" text-anchor="middle">The true genome</text>
   <circle cx="110" cy="97" r="54" stroke="#486177" stroke-width="2" stroke-dasharray="4 4" fill="none"/>
   <g v-for="(p,i) in points" :key="i">
     <circle :cx="p.x" :cy="p.y" r="15" :fill="colors[p.base]" :stroke="highlighted.includes(i)?'#fff':'none'" :stroke-width="highlighted.includes(i)?3:0"/>
     <text :x="p.x" :y="p.y+5" class="base">{{p.base}}</text>
   </g>
   <text x="110" y="101" text-anchor="middle" class="muted">8 bases</text>
   <text x="110" y="186" text-anchor="middle" class="heading">{{limit?'Exact read distribution':collecting?'Sequencing read '+(n+1):n+' read'+(n===1?'':'s')+' collected'}}</text>
   <g v-if="!collecting&&!limit&&latestRead" transform="translate(72 208)">
     <rect x="-5" y="-5" width="58" height="27" rx="7" fill="#f7fbff" stroke="#d2dfe7" stroke-width="1.2"/>
     <circle v-for="(base,j) in latestRead.word" :key="'r'+j" :cx="j*17+7.5" cy="8.5" r="7.5" :fill="colors[base]"/>
     <text v-for="(base,j) in latestRead.word" :key="'t'+j" :x="j*17+7.5" y="12" class="tiny-base">{{base}}</text>
   </g>
   <text x="110" y="289" class="muted" text-anchor="middle">{{limit?'Population frequencies':'One read added at a time'}}</text>
   <text x="290" y="18" class="heading" text-anchor="middle">Read</text>
   <text x="437" y="18" class="heading" text-anchor="middle">{{limit?'Limiting share':'Observed share'}}</text>
   <text x="568" y="18" class="heading" text-anchor="middle">{{limit?'Exact share':'Count'}}</text>
   <g v-for="(w,i) in words" :key="w" :transform="'translate(0 '+rowY(i)+')'">
    <g transform="translate(259 -11)">
     <rect x="-5" y="-4" width="72" height="30" rx="7" fill="#f7fbff" stroke="#d2dfe7" stroke-width="1.3"/>
     <circle v-for="(base,j) in w" :key="'r'+j" :cx="j*22+10" cy="11" r="10" :fill="colors[base]"/>
     <text v-for="(base,j) in w" :key="'t'+j" :x="j*22+10" y="16" class="base">{{base}}</text>
    </g>
    <rect x="335" y="-8" width="205" height="16" rx="4" fill="#294255"/>
    <rect x="335" y="-8" :width="bar(w)" height="16" rx="4" class="bar" :fill="limit?'#48d3ae':'#6eafff'"/>
    <line :x1="335+205*(truthCounts[w]||0)/8" :x2="335+205*(truthCounts[w]||0)/8" y1="-12" y2="12" stroke="#f4bf66" stroke-width="2"/>
    <text x="568" y="5" class="number" text-anchor="middle">{{limit?pct(w)+'%':(current.count[w]||0).toLocaleString()}}</text>
   </g>
   <text x="710" y="17" class="heading" text-anchor="middle">Most likely genome</text>
   <g v-if="reconstruction?.genome" :key="reconstruction.genome" class="mle-change" :style="{'--reveal':reconstruction.isTruth?'900ms':'550ms'}">
    <circle cx="710" cy="97" r="54" :stroke="reconstruction.isTruth?'#48d3ae':'#f4bf66'" stroke-width="3" stroke-dasharray="4 4" fill="none"/>
    <g v-for="(p,i) in reconstructedPoints" :key="i">
     <circle :cx="p.x" :cy="p.y" r="15" :fill="colors[p.base]"/>
     <text :x="p.x" :y="p.y+5" class="base">{{p.base}}</text>
    </g>
    <text x="710" y="101" text-anchor="middle" class="muted">8 bases</text>
    <text x="710" y="186" text-anchor="middle" class="heading">{{reconstruction.genome}}</text>
    <text x="710" y="207" text-anchor="middle" class="muted">{{reconstruction.ties>1?'One of '+reconstruction.ties+' tied winners':reconstruction.isTruth?'Unique likelihood winner':'Wrong reconstruction'}}</text>
   </g>
   <text v-else x="710" y="101" text-anchor="middle" class="muted">Waiting for first read</text>
   <g v-if="nextRead" :key="phase">
    <g v-for="(base,j) in nextRead.word" :key="phase+'-'+j" class="flying" :style="flight(j,nextRead)">
     <circle r="10" :fill="colors[base]"/>
     <text y="5" class="base">{{base}}</text>
    </g>
   </g>
   <text x="335" y="289" class="muted">{{limit?'Green = exact frequency':'Blue = sample frequency'}}</text><text x="558" y="289" class="muted">Gold mark = true frequency</text>
 </svg>
 <div class="anim-dock">
 <div class="actions"><button @click="toggle">{{playing?'Pause animation':'Play animation'}}</button><button @click="next" :disabled="phase===last">Next step</button><button @click="reset">Reset</button><button @click="newSample">New sample</button><span class="sample-label">Sample {{sample+1}} / {{oneReadExperiments.length}}</span></div>
 </div>
</section>
</template>
<style scoped>
.infinite-frequency{text-align:center}.infinite-frequency svg{width:100%;height:300px;display:block}.heading{font:700 15px Arial,sans-serif;fill:#eaf1f8}.muted{font:500 12px Arial,sans-serif;fill:#a9bed0}.base{font:700 15px ui-monospace,monospace;fill:#102334;text-anchor:middle}.tiny-base{font:700 10px ui-monospace,monospace;fill:#102334;text-anchor:middle}.number{font:600 14px Arial,sans-serif;fill:#eaf1f8}.exact{font:700 15px Arial,sans-serif;fill:#48d3ae}.bar{transition:width .10s ease-out,fill .2s}.mle-change{animation:reconstruct var(--reveal) ease-out}.flying{animation:fly var(--duration) ease-in-out both;transform-origin:0 0}.conclusion{display:flex;justify-content:center;align-items:center;gap:14px;min-height:38px;font-size:17px}.conclusion strong{font-size:20px;color:#48d3ae}.conclusion strong.wrong{color:#f4bf66}.sample-label{font-size:14px;color:#a9bed0;align-self:center}.actions{display:flex;justify-content:center;gap:10px;margin-top:8px}button{background:#20394e;color:#f0f6fc;border:1px solid #526d82;border-radius:7px;padding:7px 13px;font-size:15px}button:disabled{opacity:.45}
@keyframes reconstruct{from{opacity:.25}to{opacity:1}}
@keyframes fly{0%,15%{transform:translate(var(--sx),var(--sy));opacity:1}90%{transform:translate(var(--tx),var(--ty));opacity:1}100%{transform:translate(var(--tx),var(--ty));opacity:0}}
@media(prefers-reduced-motion:reduce){.bar{transition:none}.flying{animation:none;opacity:0}}
</style>
