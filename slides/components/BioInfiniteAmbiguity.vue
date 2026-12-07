<script setup>
import {computed,ref} from 'vue'
import {useBioSteps} from '../lib/bio-autoplay.mjs'
import {colors} from '../lib/assembly-model.mjs'
import {ambiguous,inventory,windows} from '../lib/bio-infinite-model.mjs'
const phase=ref(0), last=11
const completed=computed(()=>Math.min(5,Math.floor(phase.value/2)))
const extracting=computed(()=>phase.value%2===1&&phase.value<last)
const done=computed(()=>phase.value===last)
const {playing,toggle,next,reset}=useBioSteps(phase,last,{entry:200,interval:2300,endHold:12000,loop:false,delays:[800,2100,1300,2100,1300,2100,1300,2100,1300,2100,1800]})
const sorted=inventory(ambiguous[0])
const order=ambiguous.map(windows)
const point=(side,i)=>({x:207+415*side+57*Math.sin(i*2*Math.PI/5),y:105-57*Math.cos(i*2*Math.PI/5)})
const destination=(side,word)=>({x:61+415*side+63*sorted.indexOf(word),y:218})
const landed=(side,word)=>order[side].slice(0,completed.value).includes(word)
const selected=i=>extracting.value&&(i===completed.value||i===(completed.value+1)%5)
function flight(side,j){
 const start=point(side,(completed.value+j)%5)
 const target=destination(side,order[side][completed.value])
 return {'--sx':start.x+'px','--sy':start.y+'px','--tx':(target.x+12+j*26)+'px','--ty':(target.y+13)+'px'}
}
</script>
<template>
<section class="infinite-ambiguity" :data-phase="phase" :data-completed="completed">
 <svg viewBox="0 0 830 300" role="img" aria-label="Two different circular genomes produce exactly the same inventory of two-base reads.">
  <g v-for="(g,side) in ambiguous" :key="g">
   <text :x="207+side*415" y="19" class="heading" text-anchor="middle">Genome {{side===0?'A':'B'}} · {{g}}</text>
   <circle :cx="207+side*415" cy="105" r="57" fill="none" stroke="#486177" stroke-width="2" stroke-dasharray="4 4"/>
   <g v-for="(base,i) in g" :key="i" :transform="'translate('+point(side,i).x+' '+point(side,i).y+')'">
    <circle r="22" fill="none" :stroke="selected(i)?'#f4bf66':'transparent'" stroke-width="3" class="halo"/>
    <circle r="17" :fill="colors[base]"/><text y="5" class="base">{{base}}</text>
   </g>
   <text :x="207+side*415" y="100" class="small" text-anchor="middle">5 starts</text>
   <text :x="207+side*415" y="117" class="small" text-anchor="middle">equally likely</text>
   <text :x="207+side*415" y="193" class="heading" :opacity="extracting?.25:1" text-anchor="middle">Read types and probabilities</text>
   <g v-for="w in sorted" :key="w" :transform="'translate('+destination(side,w).x+' 218)'">
    <rect x="-4" y="-4" width="58" height="34" rx="8" fill="#f7fbff" stroke="#d2dfe7" stroke-width="1.3" :opacity="landed(side,w)?1:.25"/>
    <g class="landed" :opacity="landed(side,w)?1:0">
      <circle v-for="(b,j) in w" :key="'r'+j" :cx="12+j*26" cy="13" r="12" :fill="colors[b]"/>
      <text v-for="(b,j) in w" :key="'t'+j" :x="12+j*26" y="18" class="base">{{b}}</text>
      <text x="25" y="44" text-anchor="middle" class="prob">20%</text>
    </g>
   </g>
   <g v-if="extracting">
    <g v-for="(base,j) in order[side][completed]" :key="phase+'-'+j" class="flight" :style="flight(side,j)">
     <circle r="12" :fill="colors[base]"/><text y="5" class="base">{{base}}</text>
    </g>
   </g>
  </g>
  <line x1="415" x2="415" y1="12" y2="282" stroke="#39536a" stroke-dasharray="3 5"/>
  <g class="landed" :opacity="done?1:0">
   <circle cx="415" cy="231" r="17" fill="#102334" stroke="#48d3ae" stroke-width="2"/>
   <text x="415" y="237" class="equal" text-anchor="middle">=</text>
  </g>
 </svg>
 <div class="anim-dock">
 <p class="message">{{done?'Different genomes. Exactly the same read probabilities. Even unlimited sequencing cannot tell them apart.':extracting?'Take a two-base read from the next possible start in each circle.':'Every start contributes one possible read. Sort the results by read type.'}}</p>
 <div class="actions"><button @click="toggle">{{playing?'Pause animation':'Play animation'}}</button><button @click="next" :disabled="phase===last">Next step</button><button @click="reset">Reset</button></div>
 </div>
</section>
</template>
<style scoped>
.infinite-ambiguity{text-align:center}.infinite-ambiguity svg{width:100%;height:300px;display:block}.heading{font:700 17px Arial,sans-serif;fill:#eaf1f8}.base{font:700 17px ui-monospace,monospace;fill:#102334;text-anchor:middle}.small{font:500 13px Arial,sans-serif;fill:#a9bed0}.prob{font:600 15px Arial,sans-serif;fill:#eaf1f8}.equal{font:700 22px Arial,sans-serif;fill:#48d3ae}.halo{transition:stroke .4s}.landed{transition:opacity .6s}.flight{animation:fly 1.8s ease-in-out both;transform-origin:0 0}.message{font-size:18px;min-height:48px;margin:0!important;display:grid;place-items:center}.actions{display:flex;justify-content:center;gap:10px;margin-top:8px}button{background:#20394e;color:#f0f6fc;border:1px solid #526d82;border-radius:7px;padding:7px 13px;font-size:15px}button:disabled{opacity:.45}
@keyframes fly{0%,20%{transform:translate(var(--sx),var(--sy));opacity:0}30%{opacity:1}90%,100%{transform:translate(var(--tx),var(--ty));opacity:1}}
@media(prefers-reduced-motion:reduce){.landed,.halo{transition:none}.flight{animation:none;opacity:0}}
</style>
