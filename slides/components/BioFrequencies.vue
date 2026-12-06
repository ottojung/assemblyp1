<script setup>
import {computed,ref} from 'vue'
import {useBioSteps} from '../lib/bio-autoplay.mjs'
import {colors,witness} from '../lib/assembly-model.mjs'
import {batches,depths,truthCounts,otherCounts,words,log2TruthAdvantage} from '../lib/bio-infinite-model.mjs'
const phase=ref(0)
const last=2*(batches.length-1)+1
const limit=computed(()=>phase.value===last)
const index=computed(()=>Math.min(Math.floor(phase.value/2),batches.length-1))
const collecting=computed(()=>phase.value%2===1&&!limit.value)
const current=computed(()=>batches[index.value])
const incoming=computed(()=>collecting.value?batches[index.value+1]:null)
const exponent=computed(()=>log2TruthAdvantage(current.value.count))
const {playing,toggle,next,reset}=useBioSteps(phase,last,{entry:200,interval:3000,endHold:12000,delays:[4000,2000,3600,2000,3600,2000,3600,2000,3600,2000,5000]})
const fraction=w=>limit.value?(truthCounts[w]||0)/8:(current.value.count[w]||0)/current.value.n
const pct=w=>Math.round(1000*fraction(w))/10
const bar=w=>fraction(w)*410
const rowY=i=>44+i*34
const points=Array.from(witness.truth,(base,i)=>({base,x:110+54*Math.sin(i*Math.PI/4),y:97-54*Math.cos(i*Math.PI/4)}))
const status=computed(()=>limit.value?'Genome A matches the exact frequencies; genome B does not.':exponent.value<0?'The initial sample favors the wrong genome.':exponent.value===0?'The two genomes tie.':'Genome A is favored by this larger sample.')
const winner=computed(()=>limit.value?'A fits, B does not':exponent.value===0?'Tie':Math.abs(exponent.value)<=10?(exponent.value>0?'A':'B')+' has '+2**Math.abs(exponent.value)+'× the likelihood':(exponent.value>0?'A':'B')+' has much higher likelihood')
function flight(i,w){return {'--sx':(20+i%3*59)+'px','--sy':(201+Math.floor(i/3)*27)+'px','--tx':(262+(i%2)*6)+'px','--ty':(rowY(words.indexOf(w))-11)+'px','--lag':i*.045+'s'}}
</script>
<template>
<section class="infinite-frequency" :data-phase="phase" :data-depth="limit?'limit':current.n" :data-winner="winner">
 <svg viewBox="0 0 830 300" role="img" aria-label="More reads from genome A accumulate into read types; sample frequencies converge to exact genomic proportions">
   <text x="110" y="17" class="heading" text-anchor="middle">Same true genome A</text>
   <circle cx="110" cy="97" r="54" stroke="#486177" stroke-width="2" stroke-dasharray="4 4" fill="none"/>
   <g v-for="(p,i) in points" :key="i">
     <circle :cx="p.x" :cy="p.y" r="15" :fill="colors[p.base]"/>
     <text :x="p.x" :y="p.y+5" class="base">{{p.base}}</text>
   </g>
   <text x="110" y="101" text-anchor="middle" class="muted">8 bases</text>
   <text x="110" y="186" text-anchor="middle" class="heading">{{limit?'Unlimited reads':incoming?'+'+incoming.added.toLocaleString()+' new reads':current.n.toLocaleString()+' reads collected'}}</text>
   <g v-if="!collecting&&!limit">
    <g v-for="(w,i) in current.preview" :key="i" :transform="'translate('+(20+i%3*59)+' '+(201+Math.floor(i/3)*27)+') rotate('+[7,-9,4,-6,10,-4,5,-8][i]+')'">
      <rect v-for="(base,j) in w" :key="'r'+j" :x="j*17" width="15" height="17" rx="3" :fill="colors[base]"/>
      <text v-for="(base,j) in w" :key="'t'+j" :x="j*17+7.5" y="12" class="tiny-base">{{base}}</text>
    </g>
   </g>
   <text x="110" y="289" class="muted" text-anchor="middle">{{limit?'Take the limiting frequencies':incoming?'8 of the new reads shown':'8 reads shown'}}</text>
   <text x="290" y="18" class="heading" text-anchor="middle">Read</text>
   <text x="437" y="18" class="heading" text-anchor="middle">{{limit?'Limiting share':'Observed share'}}</text>
   <text x="568" y="18" class="heading" text-anchor="middle">{{limit?'Exact share':'Count'}}</text>
   <text x="700" y="18" class="heading" text-anchor="middle">{{limit?'Copies in genome':'Sample → true'}}</text>
   <g v-for="(w,i) in words" :key="w" :transform="'translate(0 '+rowY(i)+')'">
    <g transform="translate(259 -11)">
     <rect v-for="(base,j) in w" :key="'r'+j" :x="j*22" width="20" height="22" rx="4" :fill="colors[base]"/>
     <text v-for="(base,j) in w" :key="'t'+j" :x="j*22+10" y="16" class="base">{{base}}</text>
    </g>
    <rect x="335" y="-8" width="205" height="16" rx="4" fill="#294255"/>
    <rect x="335" y="-8" :width="bar(w)" height="16" rx="4" class="bar" :fill="limit?'#48d3ae':'#6eafff'"/>
    <line :x1="335+410*(truthCounts[w]||0)/8" :x2="335+410*(truthCounts[w]||0)/8" y1="-12" y2="12" stroke="#f4bf66" stroke-width="2"/>
    <text x="568" y="5" class="number" text-anchor="middle">{{limit?pct(w)+'%':(current.count[w]||0).toLocaleString()}}</text>
    <text x="700" y="5" :class="limit?'exact':'number'" text-anchor="middle">{{limit?('8 × '+pct(w)+'% = '+(truthCounts[w]||0)):pct(w)+'% → '+((truthCounts[w]||0)*12.5)+'%'}}</text>
   </g>
   <g v-if="incoming">
    <g v-for="(w,i) in incoming.preview" :key="phase+'-'+i" class="flying" :style="flight(i,w)">
      <rect v-for="(base,j) in w" :key="'r'+j" :x="j*17" width="15" height="17" rx="3" :fill="colors[base]"/>
      <text v-for="(base,j) in w" :key="'t'+j" :x="j*17+7.5" y="12" class="tiny-base">{{base}}</text>
    </g>
   </g>
   <text x="335" y="289" class="muted">{{limit?'Green = exact frequency':'Blue = sample frequency'}}</text><text x="558" y="289" class="muted">Gold mark = true frequency</text>
 </svg>
 <div class="conclusion"><strong :class="{wrong:!limit&&exponent<0}">{{winner}}</strong><span>{{status}}</span></div>
 <div class="actions"><button @click="toggle">{{playing?'Pause animation':'Play animation'}}</button><button @click="next" :disabled="phase===last">Next step</button><button @click="reset">Reset</button></div>
</section>
</template>
<style scoped>
.infinite-frequency{text-align:center}.infinite-frequency svg{width:100%;height:300px;display:block}.heading{font:700 15px Arial,sans-serif;fill:#eaf1f8}.muted{font:500 12px Arial,sans-serif;fill:#a9bed0}.base{font:700 15px ui-monospace,monospace;fill:#102334;text-anchor:middle}.tiny-base{font:700 10px ui-monospace,monospace;fill:#102334;text-anchor:middle}.number{font:600 14px Arial,sans-serif;fill:#eaf1f8}.exact{font:700 15px Arial,sans-serif;fill:#48d3ae}.bar{transition:width 1.1s ease,fill .4s}.flying{animation:fly 1.65s var(--lag) both;transform-origin:0 0}.conclusion{display:flex;justify-content:center;align-items:center;gap:14px;min-height:38px;font-size:17px}.conclusion strong{font-size:20px;color:#48d3ae}.conclusion strong.wrong{color:#f4bf66}.actions{display:flex;justify-content:center;gap:10px;margin-top:8px}button{background:#20394e;color:#f0f6fc;border:1px solid #526d82;border-radius:7px;padding:7px 13px;font-size:15px}button:disabled{opacity:.45}
@keyframes fly{0%{transform:translate(var(--sx),var(--sy));opacity:1}75%{transform:translate(var(--tx),var(--ty));opacity:1}100%{transform:translate(var(--tx),var(--ty));opacity:0}}
@media(prefers-reduced-motion:reduce){.bar{transition:none}.flying{animation:none;opacity:0}}
</style>
