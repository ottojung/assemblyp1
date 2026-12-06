<script setup>
import {ref,computed} from 'vue'
import {useBioSteps} from '../lib/bio-autoplay.mjs'
import {pacing} from '../lib/bio-pacing.mjs'
import {colors} from '../lib/assembly-model.mjs'
const reveal=ref(false), manimReady=ref(false), animating=ref(false)
const phase=computed({get:()=>Number(reveal.value),set:value=>{reveal.value=Boolean(value)}})
const {playing,toggle,reset,finish}=useBioSteps(phase,1,{...pacing.overlap,blocked:()=>animating.value})
function manual(){if(reveal.value)reset();else finish()}
</script>
<template>
<section class="overlap">
<div class="overlap-visual">
<svg :class="{hiddenVisual:manimReady}" viewBox="0 0 780 245" role="img" aria-label="ACG, CGT, GTA overlap to spell ACGTA">
<g font-family="monospace" font-weight="700" font-size="34" text-anchor="middle">
<g v-for="(r,j) in ['ACG','CGT','GTA']" :key="j" class="read-row" :style="{transform: 'translateX('+(reveal?j*66:[0,160,45][j])+'px)'}"><g v-for="(b,i) in r" :key="i">
<rect :x="120+i*66" :y="12+j*49" width="60" height="43" rx="7" :fill="colors[b]"/>
<text style="font-size:34px" :x="150+i*66" :y="44+j*49" fill="#102334">{{b}}</text>
</g></g>
<g class="reveal" :opacity="reveal?1:0"><path d="M120 166 H444" stroke="#a9bed0" stroke-width="2"/><text style="font-size:34px" x="282" y="211" fill="#eaf1f8">A C G T A</text></g>
</g>
<text x="490" y="85" fill="#a9bed0" style="font-size:19px">Matching ends</text><text x="490" y="110" fill="#a9bed0" style="font-size:19px">suggest adjacency.</text>
</svg>
<BioManimOverlap :reveal="reveal" @status="manimReady=$event" @busy="animating=$event"/>
</div>
<div class="actions"><button @click="toggle">{{playing?'Pause animation':'Play animation'}}</button><button @click="manual" :disabled="animating">{{reveal?'Reset alignment':'Play alignment'}}</button></div>
</section>
</template>
<style scoped>
.overlap{text-align:center}.actions{display:flex;justify-content:center;gap:12px}.overlap-visual{position:relative;height:270px}.hiddenVisual{visibility:hidden}button:disabled{opacity:.5}.overlap svg{width:100%;height:270px}.reveal{transition:opacity .8s}.read-row{transition:transform 1.8s ease}button{background:#20394e;color:#f0f6fc;border:1px solid #526d82;border-radius:7px;padding:8px 14px;font-size:15px}
@media(prefers-reduced-motion:reduce){.reveal,.read-row{transition:none}}
</style>
