<script setup>
import {useBioSteps} from '../lib/bio-autoplay.mjs'
import {pacing} from '../lib/bio-pacing.mjs'
import {ref} from 'vue'
const step=ref(0)
const edges=['AA','AA','AC','CA']
const {playing,toggle,next,reset,finish}=useBioSteps(step,4,pacing.spelling)
</script>
<template>
<section class="spell">
 <svg viewBox="0 0 780 225" role="img" aria-label="Overlap graph for AAAC: two AA self loops, AC from A to C, CA from C to A">
  <defs><marker id="bio-arrow" markerWidth="8" markerHeight="8" refX="7" refY="4" orient="auto"><path d="M0 0L8 4L0 8Z" fill="context-stroke"/></marker></defs>
  <g fill="none" stroke-width="3" marker-end="url(#bio-arrow)">
   <path d="M270 84 C160 5 115 137 242 118" :stroke="step>=1?'#f4bf66':'#597186'"/>
   <path d="M273 133 C155 212 115 78 241 99" :stroke="step>=2?'#f4bf66':'#597186'"/>
   <path d="M300 92 Q390 23 490 92" :stroke="step>=3?'#f4bf66':'#597186'"/>
   <path d="M490 127 Q390 195 300 127" :stroke="step>=4?'#f4bf66':'#597186'"/>
  </g>
  <circle cx="270" cy="108" r="31" fill="#48d3ae"/><circle cx="520" cy="108" r="31" fill="#6eafff"/>
  <g fill="#102334" style="font-size:28px" text-anchor="middle" font-weight="700"><text style="font-size:28px" x="270" y="118">A</text><text style="font-size:28px" x="520" y="118">C</text></g>
  <g fill="#eaf1f8" style="font-size:17px" text-anchor="middle" font-weight="600"><text style="font-size:17px" x="190" y="35">AA</text><text style="font-size:17px" x="190" y="191">AA</text><text style="font-size:17px" x="392" y="52">AC</text><text style="font-size:17px" x="392" y="180">CA</text></g>
  <text x="630" y="108" fill="#a9bed0" style="font-size:15px">One edge per</text><text x="630" y="127" fill="#a9bed0" style="font-size:15px">genomic start</text>
 </svg>
 <div class="path"><span>Edges used:</span><span v-for="(word,i) in edges" :key="i" :style="{opacity:i<step?1:.15}"><BioBases :sequence="word" :size="32"/></span></div>
 <div class="path"><span>Circular spelling:</span><BioBases v-if="step" :sequence="'AAAC'.slice(0,step)" :size="32"/><span v-else>—</span></div>
 <div class="anim-dock">
 <div class="actions"><button @click="toggle">{{playing?'Pause animation':'Play animation'}}</button><button @click="reset">Reset</button><button @click="next" :disabled="step===4">Traverse next edge</button></div>
 </div>
</section>
</template>
<style scoped>
.spell{text-align:center}.spell svg{width:100%;max-height:225px}.path{display:flex;justify-content:center;gap:10px;align-items:center;margin:8px 0}.path>span:first-child{width:150px;text-align:right;font-size:15px;color:#a9bed0}.actions{display:flex;justify-content:center;gap:10px;margin-top:13px}button{background:#20394e;color:#f0f6fc;border:1px solid #526d82;border-radius:7px;padding:8px 14px;font-size:15px}button:disabled{opacity:.45}path{transition:stroke 1.1s}
</style>
