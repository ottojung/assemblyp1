<script setup>
import {computed,ref} from 'vue'
import {useBioSteps} from '../lib/bio-autoplay.mjs'
import {frequencyFlightMs,frequencyStepDelays} from '../lib/bio-frequency-timing.mjs'
import {colors,witness} from '../lib/assembly-model.mjs'
import {truthCounts,words,oneReadExperiments,oneReadTotal,populationMLE,evidencePosition,ambiguousFrequencyCase,ambiguousFrequencyCounts,ambiguousReadExperiment,ambiguousPopulationMLE} from '../lib/bio-infinite-model.mjs'

const props=defineProps({ambiguousCase:Boolean})
const genomeCase=props.ambiguousCase?ambiguousFrequencyCase:witness
const sourceCounts=props.ambiguousCase?ambiguousFrequencyCounts:truthCounts
const readWords=props.ambiguousCase?Object.keys(sourceCounts).sort():words
const phase=ref(0)
// One fixed, reproducible sample: the slide plays the same sequencing every time.
const experiment=computed(()=>props.ambiguousCase?ambiguousReadExperiment:oneReadExperiments[0])
const last=2*oneReadTotal+1
const limit=computed(()=>phase.value===last)
const n=computed(()=>Math.min(Math.floor(phase.value/2),oneReadTotal))
const collecting=computed(()=>phase.value%2===1&&!limit.value)
const current=computed(()=>experiment.value.snapshots[n.value])
const nextRead=computed(()=>collecting.value?experiment.value.stream[n.value]:null)
const latestRead=computed(()=>n.value?experiment.value.stream[n.value-1]:null)
const reconstruction=computed(()=>limit.value
 ?(props.ambiguousCase?ambiguousPopulationMLE:populationMLE)
 :current.value.mle)
// Signed evidence for the truth against the best *other* rotation class.
// The exact model compares integer likelihoods; the log ratio is only
// for display. The fixed hyperbolic scale approaches infinity at either edge.
const advantage=computed(()=>limit.value?(props.ambiguousCase?0:Infinity):current.value.mle?.log2TruthAdvantage??0)
const advantageOffset=computed(()=>92*evidencePosition(advantage.value))
const advantageColor=computed(()=>advantage.value>0?'#48d3ae':advantage.value<0?'#f4bf66':'#a9bed0')
const ratioFormat=new Intl.NumberFormat('en-US',{notation:'compact',compactDisplay:'long',maximumSignificantDigits:3})
const ratioText=a=>ratioFormat.format(2**Math.abs(a))+'×'
const advantageTitle=computed(()=>advantage.value<0?'Best competitor vs. truth':'Truth vs. best competitor')
const advantageText=computed(()=>{
 const a=advantage.value
 if(limit.value&&!props.ambiguousCase)return 'Unbounded advantage'
 if(!n.value&&!limit.value)return 'No evidence yet'
 if(a===0)return 'Equally likely'
 return ratioText(a)+' as likely'
})

// A read is copied from the genome, lands, and increments its row before
// the next extraction starts. Only the preceding, identifiable example
// gives the first two arrivals a 2 s hold; the ambiguity case speeds up immediately.
// the next flights and pauses gradually accelerate. Once all 192 reads have
// arrived, hold their observed distribution for 2 s before the exact limit.
const flightMs=computed(()=>frequencyFlightMs(n.value,props.ambiguousCase))
const delays=frequencyStepDelays(oneReadTotal,props.ambiguousCase)
const {playing,toggle,next,reset}=useBioSteps(phase,last,{entry:200,interval:240,delays,loop:false,restartOnPlay:false})
const fraction=w=>limit.value?(sourceCounts[w]||0)/genomeCase.truth.length:n.value?(current.value.count[w]||0)/n.value:0
const pct=w=>Math.round(1000*fraction(w))/10
const bar=w=>fraction(w)*205
const rowY=i=>44+i*34
const points=Array.from(genomeCase.truth,(base,i)=>({base,x:110+54*Math.sin(i*Math.PI/4),y:97-54*Math.cos(i*Math.PI/4)}))
const highlighted=computed(()=>nextRead.value?Array.from({length:genomeCase.length},(_,j)=>(nextRead.value.start+j)%genomeCase.truth.length):[])
const reconstructedPoints=computed(()=>Array.from(reconstruction.value?.genome||'',(base,i)=>({base,x:710+54*Math.sin(i*Math.PI/4),y:97-54*Math.cos(i*Math.PI/4)})))
const winner=computed(()=>{
 if(limit.value)return props.ambiguousCase?'Several genomes fit equally well':'True genome recovered'
 if(!n.value)return 'No reconstruction yet'
 if(reconstruction.value.ties>1)return 'Several genomes fit equally well'
 return reconstruction.value.isTruth?'True genome leads':'Wrong genome leads'
})
// Match BioLikelihood's sequencing metaphor: copy each of the three
// highlighted genomic bases and fly it to its matching read-type row.
function flight(baseIndex,read){
 const origin=points[(read.start+baseIndex)%genomeCase.truth.length]
 return {
  '--sx':origin.x+'px','--sy':origin.y+'px',
  '--tx':(269+baseIndex*22)+'px',
  '--ty':rowY(readWords.indexOf(read.word))+'px',
  '--duration':flightMs.value+'ms'
 }
}
</script>
<template>
<section class="infinite-frequency" :data-phase="phase" :data-depth="limit?'limit':n" :data-winner="winner" :data-log2-advantage="advantage" :data-ambiguous-case="ambiguousCase">
 <svg viewBox="0 0 830 300" role="img"  :aria-label="ambiguousCase?'Two different genomes give exactly the same limiting read distribution and likelihood':'One read at a time is sequenced from the true genome, added to the frequencies, and used to recalculate the maximum-likelihood reconstruction'">
   <text x="110" y="17" class="heading" text-anchor="middle">The true genome</text>
   <circle cx="110" cy="97" r="54" stroke="#486177" stroke-width="2" stroke-dasharray="4 4" fill="none"/>
   <g v-for="(p,i) in points" :key="i">
     <circle :cx="p.x" :cy="p.y" r="15" :fill="colors[p.base]" :stroke="highlighted.includes(i)?'#fff':'none'" :stroke-width="highlighted.includes(i)?3:0"/>
     <text :x="p.x" :y="p.y+5" class="base">{{p.base}}</text>
   </g>
   <text x="110" y="186" text-anchor="middle" class="heading">{{limit?'Exact read distribution':collecting?'Sequencing read '+(n+1):n+' read'+(n===1?'':'s')+' collected'}}</text>
   <g v-if="!collecting&&!limit&&latestRead" transform="translate(72 208)">
     <rect x="-5" y="-5" width="58" height="27" rx="7" fill="#f7fbff" stroke="#d2dfe7" stroke-width="1.2"/>
     <circle v-for="(base,j) in latestRead.word" :key="'r'+j" :cx="j*17+7.5" cy="8.5" r="7.5" :fill="colors[base]"/>
     <text v-for="(base,j) in latestRead.word" :key="'t'+j" :x="j*17+7.5" y="12" class="tiny-base">{{base}}</text>
   </g>
   <text v-if="limit" x="110" y="289" class="muted" text-anchor="middle">Population frequencies</text>
   <text x="290" y="18" class="heading" text-anchor="middle">Read</text>
   <text x="437" y="18" class="heading" text-anchor="middle">{{limit?'Limiting share':'Observed share'}}</text>
   <text v-if="!limit" x="568" y="18" class="heading" text-anchor="middle">Count</text>
   <g v-for="(w,i) in readWords" :key="w" :transform="'translate(0 '+rowY(i)+')'">
    <g transform="translate(259 -11)">
     <rect x="-5" y="-4" width="72" height="30" rx="7" fill="#f7fbff" stroke="#d2dfe7" stroke-width="1.3"/>
     <circle v-for="(base,j) in w" :key="'r'+j" :cx="j*22+10" cy="11" r="10" :fill="colors[base]"/>
     <text v-for="(base,j) in w" :key="'t'+j" :x="j*22+10" y="16" class="base">{{base}}</text>
    </g>
    <rect x="335" y="-8" width="205" height="16" rx="4" fill="#294255"/>
    <rect x="335" y="-8" :width="bar(w)" height="16" rx="4" class="bar" :fill="limit?'#48d3ae':'#6eafff'"/>
    <line :x1="335+205*(sourceCounts[w]||0)/genomeCase.truth.length" :x2="335+205*(sourceCounts[w]||0)/genomeCase.truth.length" y1="-12" y2="12" stroke="#f4bf66" stroke-width="2"/>
    <text x="568" y="5" class="number" text-anchor="middle">{{limit?pct(w)+'%':(current.count[w]||0).toLocaleString()}}</text>
   </g>
   <text x="710" y="17" class="heading" text-anchor="middle">{{ambiguousCase&&reconstruction?.truthAmongTies?'Another most likely genome':'Most likely genome'}}</text>
   <g v-if="reconstruction?.genome" :key="reconstruction.genome" class="mle-change" :style="{'--reveal':reconstruction.isTruth?'900ms':'550ms'}">
    <circle cx="710" cy="97" r="54" :stroke="reconstruction.isTruth?'#48d3ae':'#f4bf66'" stroke-width="3" stroke-dasharray="4 4" fill="none"/>
    <g v-for="(p,i) in reconstructedPoints" :key="i">
     <circle :cx="p.x" :cy="p.y" r="15" :fill="colors[p.base]"/>
     <text :x="p.x" :y="p.y+5" class="base">{{p.base}}</text>
    </g>
   </g>
   <text v-else x="710" y="101" text-anchor="middle" class="muted">Waiting for first read</text>
   <g class="advantage-meter" :aria-label="advantageTitle+': '+advantageText">
     <text x="710" y="229" class="advantage-label" text-anchor="middle">{{advantageTitle}}</text>
     <text x="710" y="248" class="advantage-number" :fill="advantageColor" text-anchor="middle">{{advantageText}}</text>
     <rect x="618" y="257" width="184" height="12" rx="6" fill="#294255"/>
     <rect :x="710+Math.min(0,advantageOffset)" y="257" :width="Math.abs(advantageOffset)" height="12" rx="3" :fill="advantageColor"/>
     <line x1="710" x2="710" y1="254" y2="272" stroke="#eaf1f8" stroke-width="1.5"/>
     <circle v-if="Number.isFinite(advantage)" :cx="710+advantageOffset" cy="263" r="3.5" :fill="advantageColor"/>
     <path v-else d="M793 254 L802 263 L793 272 Z" :fill="advantageColor"/>
     <text x="618" y="283" class="muted" text-anchor="start">−∞</text>
     <text x="618" y="294" class="muted" text-anchor="start">Competitor</text>
     <text x="710" y="283" class="muted" text-anchor="middle">0</text>
     <text x="710" y="294" class="muted" text-anchor="middle">Tie</text>
     <text x="802" y="283" class="muted" text-anchor="end">+∞</text>
     <text x="802" y="294" class="muted" text-anchor="end">Truth</text>
   </g>

   <g v-if="nextRead" :key="phase">
    <g v-for="(base,j) in nextRead.word" :key="phase+'-'+j" class="flying" :style="flight(j,nextRead)">
     <circle r="10" :fill="colors[base]"/>
     <text y="5" class="base">{{base}}</text>
    </g>
   </g>
   <text x="320" y="289" class="muted" text-anchor="middle">{{limit?'Green = exact frequency':'Blue = sample frequency'}}</text><text x="500" y="289" class="muted" text-anchor="middle">Gold mark = true frequency</text>
 </svg>
 <div class="anim-dock">
 <div class="actions"><button @click="toggle" :disabled="phase===last">{{playing?'Pause animation':'Play animation'}}</button><button @click="next" :disabled="phase===last">Next step</button><button @click="reset">Reset</button></div>
 </div>
</section>
</template>
<style scoped>
.infinite-frequency{text-align:center}.infinite-frequency svg{width:100%;height:300px;display:block}.heading{font:700 15px Arial,sans-serif;fill:#eaf1f8}.muted{font:500 12px Arial,sans-serif;fill:#a9bed0}.base{font:700 15px ui-monospace,monospace;fill:#102334;text-anchor:middle}.tiny-base{font:700 10px ui-monospace,monospace;fill:#102334;text-anchor:middle}.number{font:600 14px Arial,sans-serif;fill:#eaf1f8}.advantage-label{font:600 12.5px Arial,sans-serif;fill:#eaf1f8}.advantage-number{font:700 14px Arial,sans-serif;font-variant-numeric:tabular-nums}.exact{font:700 15px Arial,sans-serif;fill:#48d3ae}.bar{transition:width .10s ease-out,fill .2s}.mle-change{animation:reconstruct var(--reveal) ease-out}.flying{animation:fly var(--duration) ease-in-out both;transform-origin:0 0}.conclusion{display:flex;justify-content:center;align-items:center;gap:14px;min-height:38px;font-size:17px}.conclusion strong{font-size:20px;color:#48d3ae}.conclusion strong.wrong{color:#f4bf66}.sample-label{font-size:14px;color:#a9bed0;align-self:center}.actions{display:flex;justify-content:center;gap:10px;margin-top:8px}button{background:#20394e;color:#f0f6fc;border:1px solid #526d82;border-radius:7px;padding:7px 13px;font-size:15px}button:disabled{opacity:.45}
@keyframes reconstruct{from{opacity:.25}to{opacity:1}}
@keyframes fly{0%,15%{transform:translate(var(--sx),var(--sy));opacity:1}90%{transform:translate(var(--tx),var(--ty));opacity:1}100%{transform:translate(var(--tx),var(--ty));opacity:0}}
@media(prefers-reduced-motion:reduce){.bar{transition:none}.flying{animation:none;opacity:0}}
</style>
