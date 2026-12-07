<script setup>
import { ref } from 'vue'
import { useBioSteps } from '../lib/bio-autoplay.mjs'
import { pacing } from '../lib/bio-pacing.mjs'
import { colors } from '../lib/assembly-model.mjs'
import { cloud, cloudTransform, repeatSelected, repeatAlignments, arrangements } from '../lib/bio-overlap-model.mjs'
const phase=ref(0)
const {playing,toggle,next,reset}=useBioSteps(phase,3,pacing.bridge)
const captions=[
  'Now consider some other reads from the very same collection.',
  'These six reads contain two copies of ACG with different surrounding bases.',
  'We can line up the very same six reads in two different ways.',
  'Both local alignments fit all six reads. Which left flank belongs with which right flank?'
]
function transform(id,side=0){
  if(phase.value<2||!repeatSelected.includes(id))return cloudTransform(id)
  const rows=repeatAlignments[side]
  const group=rows.findIndex(r=>r.includes(id)), row=rows[group].indexOf(id)
  return 'translate('+(24+side*415+row*28)+'px,'+(47+group*119+row*33)+'px)'
}
</script>
<template>
<section class="repeat-demo" :data-phase="phase">
  <svg viewBox="0 0 830 290" role="img" :aria-label="captions[phase]">
    <g class="fade" :opacity="phase<2?1:0">
      <text x="625" y="122" text-anchor="middle" class="hint">Which reads belong together?</text>
    </g>
    <g v-for="side in [0,1]" :key="'frame'+side" class="fade" :opacity="phase>=2?1:0">
      <rect :x="5+side*415" y="5" width="405" height="277" rx="10" fill="#142b3e" stroke="#3a5369"/>
      <text :x="22+side*415" y="28" class="heading">Possibility {{side+1}}</text>
      <g v-for="group in [0,1]" :key="group">
        <rect :x="52+side*415" :y="43+group*119" width="54" height="62" rx="4" class="overlap-mark"/>
        <rect :x="80+side*415" :y="76+group*119" width="54" height="62" rx="4" class="overlap-mark"/>
        <path :d="'M'+(179+side*415)+' '+(93+group*119)+'h18m-6 -5 6 5 -6 5'" stroke="#7891a7" stroke-width="1.8" fill="none"/>
      </g>
    </g>
    <g v-for="r in cloud" :key="'source'+r.id" :class="['read',{picked:repeatSelected.includes(r.id)&&phase===1,dim:!repeatSelected.includes(r.id)&&phase===1,vanished:!repeatSelected.includes(r.id)&&phase>=2}]" :style="{transform:transform(r.id)}">
      <rect x="-6" y="-6" width="93" height="40" rx="9" class="read-back"/>
      <rect x="-6" y="-6" width="93" height="40" rx="9" class="selection" fill="none" stroke="#f4bf66" stroke-width="1.8"/>
      <g v-for="(base,i) in r.word" :key="i">
        <circle :cx="i*28+12.5" cy="14" r="12.5" :fill="colors[base]"/>
        <text :x="i*28+12.5" y="20" class="base">{{base}}</text>
      </g>
    </g>
    <g v-for="id in repeatSelected" :key="'copy'+id" :class="['read',{vanished:phase<2}]" :style="{transform:transform(id,1)}">
      <rect x="-6" y="-6" width="93" height="40" rx="9" class="read-back"/>
      <g v-for="(base,i) in cloud[id].word" :key="i">
        <circle :cx="i*28+12.5" cy="14" r="12.5" :fill="colors[base]"/>
        <text :x="i*28+12.5" y="20" class="base">{{base}}</text>
      </g>
    </g>
    <g v-for="(contexts,side) in arrangements" :key="'result'+side" class="fade" :opacity="phase>=3?1:0">
      <g v-for="(word,group) in contexts" :key="group" :transform="'translate('+(207+side*415)+' '+(77+group*119)+')'">
        <rect x="-5" y="-5" :width="word.length*30+5" height="41" rx="9" class="read-back"/>
        <rect x="27" y="-4" width="87" height="39" rx="5" fill="none" stroke="#f4bf66" stroke-width="1.5" stroke-dasharray="4 3"/>
        <g v-for="(base,i) in word" :key="i">
          <circle :cx="i*30+13.5" cy="15.5" r="13.5" :fill="colors[base]"/>
          <text :x="i*30+13.5" y="22" class="base">{{base}}</text>
        </g>
      </g>
      <text :x="207+side*415" y="145" class="valid">✓ All six reads fit</text>
    </g>
  </svg>
  <p class="caption">{{captions[phase]}}</p>
  <div class="actions"><button @click="toggle">{{playing?'Pause animation':'Play animation'}}</button><button @click="next" :disabled="phase===3">Next step</button><button @click="reset">Reset</button></div>
</section>
</template>
<style scoped>
.repeat-demo{text-align:center}.repeat-demo svg{width:100%;height:290px;display:block}
.hint{font:500 19px Arial,sans-serif;fill:#a9bed0}.heading{font:700 17px Arial,sans-serif;fill:#eaf1f8}.base{font:700 17px ui-monospace,monospace;fill:#102334;text-anchor:middle}.valid{font:700 15px Arial,sans-serif;fill:#48d3ae}
.overlap-mark{fill:#f4bf66;fill-opacity:.05;stroke:#f4bf66;stroke-width:1.4;stroke-dasharray:4 3}
.read-back{fill:#f7fbff;stroke:#d2dfe7;stroke-width:1.5}
.read{transition:transform 1.5s ease-in-out,opacity .55s;transform-origin:0 0}.dim{opacity:.35}.vanished{opacity:0}.selection{opacity:0;transition:opacity .3s}.picked .selection{opacity:1}.fade{transition:opacity .6s}
.caption{font-size:19px;color:#eaf1f8;min-height:29px;margin:1px 0 9px!important}.actions{display:flex;justify-content:center;gap:10px}button{background:#20394e;color:#f0f6fc;border:1px solid #526d82;border-radius:7px;padding:7px 13px;font-size:15px}button:disabled{opacity:.45}
@media(prefers-reduced-motion:reduce){.read,.selection,.fade{transition:none}}
</style>
