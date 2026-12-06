<script setup>
import { ref } from 'vue'
import { useBioSteps } from '../lib/bio-autoplay.mjs'
import { pacing } from '../lib/bio-pacing.mjs'
import { colors } from '../lib/assembly-model.mjs'
import { cloud, selected, fragment } from '../lib/bio-overlap-model.mjs'
const phase=ref(0)
const {playing,toggle,next,reset}=useBioSteps(phase,4,pacing.overlap)
const captions=[
 'Sequencing gives us a collection of short reads, in no particular order.',
 'Pick three reads from the collection.',
 'Bring those three reads together.',
 'Slide them until their matching ends line up.',
 'The overlaps tell us that these bases can form one continuous fragment.'
]
function transform(id){
  const j=selected.indexOf(id)
  if(j>=0&&phase.value>=2){
    const x=phase.value>=3?451+j*40:[451,550,479][j]
    return 'translate('+x+'px,'+(48+j*57)+'px) scale(1.43)'
  }
  return 'translate('+(21+(id%4)*98)+'px,'+(48+Math.floor(id/4)*53)+'px)'
}
</script>
<template>
<section class="overlap" :data-phase="phase">
  <svg viewBox="0 0 830 290" role="img" :aria-label="captions[phase]">
    <rect x="5" y="5" width="407" height="268" rx="12" fill="#142b3e" stroke="#3a5369"/>
    <rect x="426" y="5" width="399" height="268" rx="12" fill="#142b3e" stroke="#3a5369"/>
    <text x="21" y="29" class="panel-label">READ CLOUD</text>
    <text x="444" y="29" class="panel-label">SELECTED READS</text>
    <g :opacity="phase===0?1:0" class="fade">
      <text x="625" y="122" text-anchor="middle" class="hint">Which reads fit together?</text>
    </g>
    <g class="fade" :opacity="phase>=3?1:0">
      <rect x="489" y="44" width="80" height="100" rx="5" fill="#48d3ae" fill-opacity=".09" stroke="#48d3ae" stroke-width="2" stroke-dasharray="5 4"/>
      <rect x="529" y="101" width="80" height="100" rx="5" fill="#f4bf66" fill-opacity=".07" stroke="#f4bf66" stroke-width="2" stroke-dasharray="5 4"/>
      <text x="686" y="84" class="match" fill="#48d3ae">CG matches</text>
      <text x="686" y="141" class="match" fill="#f4bf66">GT matches</text>
      <path d="M575 78 H671 M615 135 H671" stroke="#a9bed0" stroke-dasharray="3 4" fill="none"/>
    </g>
    <g v-for="r in cloud" :key="r.id" :class="['read',{'selected':selected.includes(r.id)&&phase>=1,'dim':!selected.includes(r.id)&&phase>=1}]" :style="{transform:transform(r.id)}">
      <rect x="-4" y="-4" width="89" height="36" rx="7" class="selection" fill="none" stroke="#f4bf66" stroke-width="1.8"/>
      <g v-for="(base,i) in r.word" :key="i">
        <rect :x="i*28" y="0" width="25" height="28" rx="4" :fill="colors[base]"/>
        <text :x="i*28+12.5" y="20" class="base">{{base}}</text>
      </g>
    </g>
    <g class="fade" :opacity="phase>=4?1:0">
      <path d="M451 216H647" stroke="#7891a7" stroke-width="1.5"/>
      <g v-for="(base,i) in fragment" :key="i">
        <rect :x="451+i*40" y="228" width="36" height="34" rx="5" :fill="colors[base]"/>
        <text :x="469+i*40" y="252" class="assembled-base">{{base}}</text>
      </g>
      <text x="664" y="241" class="match" fill="#eaf1f8">One possible</text>
      <text x="664" y="259" class="match" fill="#eaf1f8">fragment</text>
    </g>
  </svg>
  <p class="explanation">{{captions[phase]}}</p>
  <div class="actions"><button @click="toggle">{{playing?'Pause animation':'Play animation'}}</button><button @click="next" :disabled="phase===4">Next step</button><button @click="reset">Reset</button></div>
</section>
</template>
<style scoped>
.overlap{text-align:center}.overlap svg{width:100%;height:290px;display:block}
.panel-label{font:700 14px Arial,sans-serif;letter-spacing:1.2px;fill:#a9bed0}.hint{font:500 19px Arial,sans-serif;fill:#a9bed0}.match{font:600 15px Arial,sans-serif}
.base{font:700 17px ui-monospace,monospace;fill:#102334;text-anchor:middle}.assembled-base{font:700 23px ui-monospace,monospace;fill:#102334;text-anchor:middle}
.read{transition:transform 1.5s ease-in-out,opacity .6s;transform-origin:0 0}.read.dim{opacity:.35}.selection{opacity:0;transition:opacity .35s}.selected .selection{opacity:1}.fade{transition:opacity .6s}
.explanation{font-size:20px;color:#eaf1f8;min-height:29px;margin:1px 0 9px!important}.actions{display:flex;justify-content:center;gap:10px}
button{background:#20394e;color:#f0f6fc;border:1px solid #526d82;border-radius:7px;padding:7px 13px;font-size:15px}button:disabled{opacity:.45}
@media(prefers-reduced-motion:reduce){.read,.selection,.fade{transition:none}}
</style>
