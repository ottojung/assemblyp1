<script setup>
import { computed, ref, onBeforeUnmount } from 'vue'
import {useBioAutoplay} from '../lib/bio-autoplay.mjs'
import {pacing} from '../lib/bio-pacing.mjs'
import { alphabet, readAt, rng, sequencingGenome } from '../lib/assembly-model.mjs'
const props=defineProps({noisy:Boolean})
const genome=sequencingGenome
const length=3
const seed=17
let next=rng(seed), timer=null, serial=0
const records=ref([]), count=ref(0), active=ref(-1), running=ref(false), errorRate=ref(.20)
const manimReady=ref(false), useManim=ref(false)
const latest=ref(null), pending=ref(null)
const animating=computed(()=>pending.value!==null)
function arrived(id){
  const record=pending.value
  if(!record||record.id!==id)return
  count.value++
  records.value=[...records.value,record].slice(-12)
  pending.value=null
}
function rendererStatus(ready){
  manimReady.value=ready
  // Keep a transfer on one renderer. On failure, finish it visibly in SVG.
  if(!ready||!pending.value&&!latest.value)useManim.value=ready
}
function fallbackArrived(id){
  if(!useManim.value)arrived(id)
}
function sample(){
  if(animating.value)return
  const start=Math.floor(next()*genome.length), clean=readAt(genome,length,start)
  const observed=[...clean].map(base=>{
    if(!props.noisy||next()>=errorRate.value)return base
    const alternatives=alphabet.filter(x=>x!==base)
    return alternatives[Math.floor(next()*3)]
  }).join('')
  active.value=start
  useManim.value=manimReady.value
  const record={id:++serial,start,clean,observed}
  pending.value=record
  latest.value=record
}
function stop(){if(timer!==null)clearInterval(timer);timer=null;running.value=false}
function start(){stop();running.value=true;timer=setInterval(sample,pacing.sampling);sample()}
const cancelIntro=useBioAutoplay(start,stop)
function play(){const wasRunning=running.value;cancelIntro();if(!wasRunning)start()}
function manualSample(){cancelIntro();sample()}
function reset(){cancelIntro();stop();records.value=[];count.value=0;active.value=-1;pending.value=null;latest.value=null;useManim.value=manimReady.value;next=rng(seed)}
onBeforeUnmount(stop)
</script>
<template>
<section class="seq-panel" :data-pending-read="pending?.id ?? ''" :data-read-count="count">
  <div class="sequencing-visual">
    <div class="fallback" :class="{hiddenVisual:useManim}">
  <div class="source">
    <div class="eyebrow">HIDDEN SOURCE</div>
    <BioCircle :genome="genome" :start="active" :length="length"/>
    <div class="minor">One orientation · {{length}} bases per read</div>
  </div>
  <div class="flow">
    <div class="eyebrow">SAMPLING</div>
    <svg viewBox="0 0 120 55" width="120" aria-hidden="true"><path d="M8 27H109M95 15l14 12-14 12" stroke="#a9bed0" stroke-width="2" fill="none"/></svg>
    <div v-if="latest && !useManim" :key="latest.id" class="flight" @animationend.self="!noisy && fallbackArrived(latest.id)">
      <BioBases :sequence="latest.clean" :size="27"/>
      <div v-if="noisy" class="reported" @animationend.self="fallbackArrived(latest.id)"><span class="minor">reported as ↓</span><BioBases :sequence="latest.observed" :size="27" :changed="[...latest.clean].findIndex((x,i)=>x!==latest.observed[i])"/></div>
    </div>
    <div v-else class="minor">Waiting for the first sample</div>
  </div>
    </div>
    <BioManimSequencing :genome="genome" :record="useManim ? latest : null" :noisy="noisy" :class="{hiddenVisual:!useManim}" @status="rendererStatus" @landed="arrived"/>
  </div>
  <div class="pile">
    <div class="eyebrow">OBSERVED DATA <span>{{count}} reads</span></div>
    <div class="read-grid">
      <div v-for="(r,i) in records" :key="count-records.length+i" class="read"><BioBases :sequence="r.observed" :size="25"/></div>
      <p v-if="!records.length" class="minor">Sampling will appear here</p>
    </div>
    <div class="minor">Only the read strings are given to the assembler. <span v-if="count>12">Showing the last 12.</span></div>
  </div>
  <div class="controls">
    <button @click="manualSample" :disabled="animating">Sample one read</button><button @click="play">{{running?'Pause animation':'Play animation'}}</button><button @click="reset" :disabled="animating">Reset</button>
    <label v-if="noisy">Substitution rate <select v-model.number="errorRate" :disabled="animating" @change="reset"><option :value="0.05">5%</option><option :value="0.20">20%</option><option :value="0.75">75%</option></select></label>
  </div>
</section>
</template>
<style scoped>
.seq-panel{display:grid;grid-template-columns: minmax(0,1.8fr) minmax(0,1fr);gap:12px;align-items:center}
.sequencing-visual{position:relative;min-height:310px}.fallback{display:grid;grid-template-columns:minmax(0,1fr) 145px;align-items:center;gap:12px}.hiddenVisual{visibility:hidden!important}.source,.pile{min-width:0;min-height:310px;text-align:center}.flow{text-align:center;align-self:center;min-height:170px}
.eyebrow{font-size:13px;letter-spacing:.1em;color:#a9bed0;font-weight:700}.eyebrow span{display:block;font-size:24px;color:#eaf1f8;letter-spacing:0;margin:5px}
.minor{font-size:16px;color:#a9bed0;line-height:1.4}.read-grid{display:grid;grid-template-columns:1fr 1fr;gap:7px;min-height:207px;align-content:start;margin:14px 0}
.read{animation:appear .75s ease-out}.flight{display:flex;flex-direction:column;align-items:center;gap:6px;animation:fly 2.4s ease-out}.reported{display:flex;flex-direction:column;gap:5px;align-items:center;animation:appear .85s 3.05s both}
.controls{grid-column:1/-1;display:flex;justify-content:center;gap:10px;align-items:center}
button,select{background:#20394e;color:#f0f6fc;border:1px solid #526d82;border-radius:7px;padding:8px 14px;font-size:17px}
button:disabled{opacity:.5}button:hover{background:#31546b}label{font-size:14px;color:#d8e4ed}
@keyframes fly{from{transform:translateX(-42px);opacity:.15}to{transform:translateX(0);opacity:1}}@keyframes appear{from{transform:translateY(-8px);opacity:0}to{transform:translateY(0);opacity:1}}
@media(prefers-reduced-motion:reduce){.read{animation:none}.flight,.reported{animation-duration:1ms;animation-delay:0ms}}
</style>
