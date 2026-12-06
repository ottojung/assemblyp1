<script setup>
import {ref} from 'vue'
import {useBioSteps} from '../lib/bio-autoplay.mjs'
import {pacing} from '../lib/bio-pacing.mjs'
import {colors} from '../lib/assembly-model.mjs'
import {shortReads,arrangements,bridgeRead} from '../lib/bio-overlap-model.mjs'
const phase=ref(0)
const {playing,toggle,next,reset}=useBioSteps(phase,1,pacing.bridge)
const found=contexts=>contexts.includes(bridgeRead)
</script>
<template>
<section class="bridge" :data-phase="phase">
  <div class="evidence">
    <span class="label">OBSERVED SHORT READS</span>
    <div class="read-group"><BioBases v-for="word in shortReads.slice(0,2)" :key="word" :sequence="word" :size="34"/></div>
    <span class="plus">+</span>
    <div class="read-group"><BioBases v-for="word in shortReads.slice(2)" :key="word" :sequence="word" :size="34"/></div>
  </div>
  <div class="candidates">
    <article v-for="(contexts,j) in arrangements" :key="j" class="candidate" :class="{supported:phase&&found(contexts),excluded:phase&&!found(contexts)}">
      <div class="card-header"><strong>Possibility {{j+1}}</strong><span>{{phase?(found(contexts)?'✓ Fits longer read':'✗ Does not fit'):'✓ Fits all four short reads'}}</span></div>
      <svg viewBox="0 0 350 124" role="img" :aria-label="contexts.join(' and ')">
        <g v-for="(word,k) in contexts" :key="word" :transform="'translate(70 '+(10+k*56)+')'">
          <rect x="44" y="-4" width="96" height="49" rx="6" fill="#f4bf66" fill-opacity=".10" stroke="#f4bf66" stroke-width="1.6" stroke-dasharray="4 3"/>
          <g v-for="(base,i) in word" :key="i">
            <rect :x="i*47" width="42" height="41" rx="5" :fill="colors[base]"/>
            <text :x="i*47+21" y="28" class="base">{{base}}</text>
          </g>
          <rect v-if="phase&&word===bridgeRead" x="-5" y="-5" width="194" height="51" rx="7" fill="none" stroke="#48d3ae" stroke-width="3"/>
          <text x="199" y="25" class="repeat-label">AA repeat</text>
        </g>
      </svg>
    </article>
  </div>
  <div class="reveal-row">
    <template v-if="phase===0"><strong>Which left flank belongs with which right flank?</strong><span>The four reads fit both arrangements.</span></template>
    <template v-else><span>A longer read:</span><BioBases :sequence="bridgeRead" :size="30"/><strong>It spans the repeat and connects C to G.</strong></template>
  </div>
  <div class="actions"><button @click="toggle">{{playing?'Pause animation':'Play animation'}}</button><button @click="phase?reset():next()">{{phase?'Return to short reads':'Show a bridging read'}}</button></div>
</section>
</template>
<style scoped>
.bridge{text-align:center}.evidence{display:flex;justify-content:center;align-items:center;gap:15px;margin:5px 0 14px}.label{font:700 13px Arial,sans-serif;letter-spacing:.7px;color:#a9bed0}.read-group{display:flex;gap:12px}.plus{font-size:22px;color:#a9bed0}
.candidates{display:grid;grid-template-columns:1fr 1fr;gap:15px}.candidate{border:1px solid #486177;border-radius:10px;background:#142b3e;padding:10px 12px;transition:border-color .6s,opacity .6s}.card-header{display:flex;align-items:center;justify-content:space-between;gap:8px}.card-header strong{color:#eaf1f8;font-size:20px}.card-header span{font-size:13px;color:#a9bed0}.candidate.supported{border-color:#48d3ae}.candidate.supported .card-header span{color:#48d3ae}.candidate.excluded{border-color:#f190b4;opacity:.65}.candidate.excluded .card-header span{color:#f190b4}
.candidate svg{width:100%;height:143px;display:block;margin-top:7px}.base{font:700 26px ui-monospace,monospace;fill:#102334;text-anchor:middle}.repeat-label{font:600 12px Arial,sans-serif;fill:#f4bf66}
.reveal-row{min-height:64px;display:flex;flex-wrap:wrap;align-items:center;justify-content:center;column-gap:10px;row-gap:0;padding:7px 0;font-size:18px}.reveal-row strong{color:#eaf1f8}.reveal-row span{color:#a9bed0}.actions{display:flex;justify-content:center;gap:10px}
button{background:#20394e;color:#f0f6fc;border:1px solid #526d82;border-radius:7px;padding:7px 13px;font-size:15px}
@media(prefers-reduced-motion:reduce){.candidate{transition:none}}
</style>
