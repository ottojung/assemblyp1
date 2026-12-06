<script setup>
import {useBioSteps} from '../lib/bio-autoplay.mjs'
import {pacing} from '../lib/bio-pacing.mjs'
import { computed, ref } from 'vue'
import { spectrum, law, counts, draws } from '../lib/assembly-model.mjs'
const props=defineProps({mode:{type:String,default:'convergence'}})
const truth='AAAC', length=2
const steps=[8,32,128,512,2048,8192], index=ref(0)
const observed=computed(()=>counts(draws(truth,length,steps[index.value],42)))
const p=law(truth,length), exact=spectrum(truth,length)
const words=Object.keys(p).sort()
const {playing,toggle,next,reset,finish}=useBioSteps(index,steps.length-1,pacing.frequencies)
</script>
<template>
<section class="freq-panel">
  <div class="freq-source"><BioCircle :genome="truth" label="Hidden truth"/><div class="small">2 bases per read · known length: 4</div></div>
  <div class="freq-data">
    <div class="freq-title">{{steps[index].toLocaleString()}} observed reads</div>
    <div v-for="word in words" :key="word" class="freq-row">
      <BioBases :sequence="word" :size="30"/>
      <div class="track"><div class="empirical" :style="{width:((observed[word]||0)/steps[index]*100)+'%'}"/><i :style="{left:p[word]*100+'%'}"/></div>
      <span>{{((observed[word]||0)/steps[index]*100).toFixed(1)}}%</span>
      <span v-if="mode==='round'" class="rounded">{{Math.round(4*(observed[word]||0)/steps[index])}} / {{exact[word]}}</span>
    </div>
    <div class="legend"><span><i class="observed-key"/> Sample frequency</span><span><i class="truth-key"/> True probability</span><span v-if="mode==='round'">Rounded / true start count</span></div>
    <div class="actions"><button @click="toggle">{{playing?'Pause animation':'Play animation'}}</button><button @click="reset">Reset</button><button @click="next" :disabled="index===steps.length-1">Collect more reads</button></div>
    <p class="small">One reproducible simulated experiment; each larger sample contains all earlier reads.</p>
  </div>
</section>
</template>
<style scoped>
.freq-panel{display:grid;grid-template-columns:1fr 1.65fr;gap:28px;align-items:center;padding:12px 0}.freq-source{text-align:center}.freq-source :deep(svg){max-height:260px}
.freq-title{font-size:30px;font-weight:700;margin-bottom:18px}.freq-row{display:flex;gap:10px;align-items:center;margin:15px 0;font-variant-numeric:tabular-nums}.freq-row>span:not(:first-child){width:66px;text-align:right}.rounded{color:#f4bf66}
.track{position:relative;height:22px;background:#294255;border-radius:5px;flex:1}.empirical{height:100%;background:#6eafff;border-radius:5px;transition:width 1.3s ease}.track>i{position:absolute;top:-5px;bottom:-5px;width:3px;background:#f4bf66}
.legend{display:flex;gap:15px;flex-wrap:wrap;font-size:12px;color:#a9bed0;margin:14px 0}.legend i{display:inline-block;width:11px;height:11px;border-radius:2px;margin-right:4px}.observed-key{background:#6eafff}.truth-key{background:#f4bf66}
.small{font-size:13px;color:#a9bed0}.actions{display:flex;gap:8px}button{background:#20394e;color:#f0f6fc;border:1px solid #526d82;border-radius:7px;padding:7px 13px;font-size:14px}button:disabled{opacity:.45}
@media(prefers-reduced-motion:reduce){.empirical{transition:none}}
</style>
