<script setup>
import {useBioSteps} from '../lib/bio-autoplay.mjs'
import {pacing} from '../lib/bio-pacing.mjs'
import { computed, ref } from 'vue'
import { witness, spectrum, counts, ratio } from '../lib/assembly-model.mjs'
const step=ref(0)
const {truth,other,length,reads}=witness
const s=spectrum(truth,length), d=spectrum(other,length)
const words=Object.keys({...s,...d}).sort()
const observed=computed(()=>counts(reads.slice(0,step.value)))
const relative=computed(()=>ratio(reads.slice(0,step.value),truth,other,length))
const maxBar=computed(()=>Math.max(1,relative.value))
const {playing,toggle,next,reset,finish}=useBioSteps(step,reads.length,pacing.likelihood)
</script>
<template>
<section class="likelihood-panel">
  <div class="candidate"><BioCircle :genome="truth" label="Genome A"/><div class="caption">The true genome</div></div>
  <div class="table-area">
    <table class="prob-table">
      <thead><tr><th>Read</th><th>A</th><th>B</th><th>Seen</th></tr></thead>
      <tbody><tr v-for="word in words" :key="word" :class="{active:step>0&&reads[step-1]===word}"><td><BioBases :sequence="word" :size="20"/></td><td>{{s[word]||0}}/8</td><td>{{d[word]||0}}/8</td><td>{{observed[word]||0}}</td></tr></tbody>
    </table>
    <div class="caption">Each candidate has eight possible starts.</div>
  </div>
  <div class="candidate"><BioCircle :genome="other" label="Genome B"/><div class="caption">The competing genome</div></div>
  <div class="results">
    <div class="sample"><span>Observed:</span><span v-for="(r,i) in reads" :key="i" :style="{opacity:i<step?1:.13}"><BioBases :sequence="r" :size="19"/></span></div>
    <div class="relative"><span>A</span><div class="track"><div class="bar true" :style="{width:(100/maxBar)+'%'}"/></div><strong>1×</strong><span>B</span><div class="track"><div class="bar decoy" :style="{width:(100*relative/maxBar)+'%'}"/></div><strong>{{Number(relative.toFixed(4))}}×</strong></div>
    <div class="actions"><button @click="toggle">{{playing?'Pause animation':'Play animation'}}</button><button @click="reset">Reset</button><button @click="next" :disabled="step===reads.length">Reveal next read</button><button @click="finish">Reveal all</button><span class="caption">{{step}} / {{reads.length}} reads</span></div>
  </div>
</section>
</template>
<style scoped>
.likelihood-panel{display:grid;grid-template-columns:1fr 1.15fr 1fr;gap:12px;align-items:center}
.candidate{text-align:center}.candidate :deep(svg){max-height:212px}.caption{font-size:15px;color:#a9bed0}
.prob-table{width:100%;font-size:18px;border-collapse:collapse;font-variant-numeric:tabular-nums}
.prob-table :is(th,td){padding:2px 7px!important;text-align:center!important;border-bottom:1px solid #304659}
.prob-table .active{background:#29455c}.results{grid-column:1/-1}
.sample{display:flex;justify-content:center;gap:8px;align-items:center;font-size:16px;margin:7px 0}
.relative{display:grid;grid-template-columns:22px 1fr 56px 22px 1fr 56px;gap:8px;align-items:center;margin:12px 0}
.track{height:13px;background:#294255;border-radius:8px;overflow:hidden}.bar{height:100%;transition:width 1.1s ease;border-radius:8px}.true{background:#48d3ae}.decoy{background:#f4bf66}
.actions{display:flex;gap:9px;justify-content:center;align-items:center}button{background:#20394e;color:#f0f6fc;border:1px solid #526d82;border-radius:7px;padding:6px 12px;font-size:14px}button:disabled{opacity:.45}
@media(prefers-reduced-motion:reduce){.bar{transition:none}}
</style>
