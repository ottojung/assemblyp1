<script setup>
import {useBioSteps} from '../lib/bio-autoplay.mjs'
import {pacing} from '../lib/bio-pacing.mjs'
import {computed,ref} from 'vue'
import {law, ratio} from '../lib/assembly-model.mjs'
const genomes=['AAAC','AAACAAAC','AAAAAAAC']
const step=ref(0)
const sample=['AA','AA','AA','AA','AA','AA','AC','CA']
const rows=computed(()=>genomes.slice(0,step.value+1).map((g,i)=>({g,i,p:law(g,2),r:ratio(sample,genomes[0],g,2)})))
const {playing,toggle,next,reset,finish}=useBioSteps(step,2,pacing.overfit)
</script>
<template>
<section class="overfit">
  <div class="sample">Observed sample: <strong>AA × 6, AC × 1, CA × 1</strong></div>
  <div class="head"><span>Candidate circle</span><span>AA</span><span>AC</span><span>CA</span><span>Relative likelihood</span></div>
  <div class="candidate" v-for="r in rows" :key="r.i">
    <div><BioBases :sequence="r.g" :size="26"/><small>{{['True genome','Doubled genome','Longer genome with altered proportions'][r.i]}}</small></div>
    <span v-for="w in ['AA','AC','CA']" :key="w">{{(100*r.p[w]).toFixed(1)}}%</span>
    <strong>{{r.r.toFixed(2)}}×</strong>
  </div>
  <div class="anim-dock">
  <div class="actions"><button @click="toggle">{{playing?'Pause animation':'Play animation'}}</button><button @click="reset">Reset</button><button @click="next" :disabled="step===2">Introduce a longer candidate</button></div>
  </div>
</section>
</template>
<style scoped>
.overfit{margin-top:15px}.sample{font-size:20px;margin-bottom:25px}.head,.candidate{display:grid;grid-template-columns:1.8fr .55fr .55fr .55fr 1fr;align-items:center;gap:10px;padding:12px 7px}.head{font-size:13px;color:#a9bed0;border-bottom:1px solid #526d82}.candidate{border-bottom:1px solid #304659;font-size:20px;animation:appear 1.1s ease}.candidate small{display:block;font-size:12px;color:#a9bed0;margin-top:6px}.candidate strong{color:#f4bf66}.actions{margin-top:16px;display:flex;gap:10px}button{background:#20394e;color:#f0f6fc;border:1px solid #526d82;border-radius:7px;padding:8px 14px;font-size:15px}button:disabled{opacity:.45}
@keyframes appear{from{opacity:0;transform:translateY(8px)}to{opacity:1;transform:translateY(0)}}@media(prefers-reduced-motion:reduce){.candidate{animation:none}}
</style>
