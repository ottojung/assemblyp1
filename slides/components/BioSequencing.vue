<script setup>
import { computed, ref, onBeforeUnmount } from 'vue'
import {useBioAutoplay} from '../lib/bio-autoplay.mjs'
import {pacing} from '../lib/bio-pacing.mjs'
import { alphabet, colors, readAt, rng, sequencingGenome, spectrum, likelihoodStarts, likelihoodOfReads, matchingStarts } from '../lib/assembly-model.mjs'
const props=defineProps({noisy:Boolean,likelihood:Boolean})
const genome=sequencingGenome
const length=3
const seed=17
let next=rng(seed), timer=null, serial=0, nextCycleAt=0
const records=ref([]), count=ref(0), active=ref(-1), running=ref(false), errorRate=ref(.20)
const manimReady=ref(false), useManim=ref(false)
const latest=ref(null), pending=ref(null), choices=ref([])
const animating=computed(()=>pending.value!==null)
const substitutions=record=>record?[...record.clean].filter((base,i)=>base!==record.observed[i]).length:0
const multiplicities=spectrum(genome,length)
const joint=computed(()=>likelihoodOfReads(genome,length,records.value.map(r=>r.observed)))
const likelihoodText=computed(()=>joint.value[1]===1?String(joint.value[0]):joint.value.join(' / '))
function clearObservations(){
  records.value=[];count.value=0;active.value=-1;choices.value=[];pending.value=null;latest.value=null
  useManim.value=manimReady.value;nextCycleAt=0;next=rng(seed)
}
function arrived(id){
  const record=pending.value
  if(!record||record.id!==id)return
  count.value++
  records.value=[...records.value,record].slice(-12)
  pending.value=null
  if(props.likelihood&&count.value===likelihoodStarts.length)nextCycleAt=performance.now()+8500
}
function rendererStatus(ready){
  manimReady.value=ready
  // Keep a transfer on one renderer. On failure, finish it visibly in SVG.
  if(!ready||!pending.value&&!latest.value)useManim.value=ready
  if(!ready&&pending.value)choices.value=[]
}
function showChoices(id, starts){
  if(pending.value?.id!==id)return
  choices.value=starts
}
function fallbackArrived(id){
  if(useManim.value||pending.value?.id!==id)return
  if(props.likelihood)showChoices(id,matchingStarts(genome,pending.value.observed))
  else arrived(id)
}
function fallbackChoicesDone(id){
  if(!useManim.value)arrived(id)
}
function sample(manual=false){
  if(animating.value)return
  if(props.likelihood&&count.value>=likelihoodStarts.length){
    if(!manual&&performance.now()<nextCycleAt)return
    clearObservations()
  }
  const start=props.likelihood?likelihoodStarts[count.value]:Math.floor(next()*genome.length)
  const clean=readAt(genome,length,start)
  const observed=[...clean].map(base=>{
    if(!props.noisy||next()>=errorRate.value)return base
    // Uniform replacement may reproduce the same original base.
    return alphabet[Math.floor(next()*alphabet.length)]
  }).join('')
  active.value=start
  choices.value=[]
  useManim.value=manimReady.value
  const record={id:++serial,start,clean,observed,likelihood:props.likelihood}
  pending.value=record
  latest.value=record
}
function stop(){if(timer!==null)clearInterval(timer);timer=null;running.value=false}
function start(){stop();running.value=true;timer=setInterval(sample,props.likelihood?pacing.likelihoodSampling:pacing.sampling);sample()}
const cancelIntro=useBioAutoplay(start,stop)
function play(){const wasRunning=running.value;cancelIntro();if(!wasRunning)start()}
function manualSample(){cancelIntro();sample(true)}
function reset(){cancelIntro();stop();clearObservations()}
onBeforeUnmount(stop)
</script>
<template>
<section class="seq-panel" :class="{likelihood}" :data-likelihood="likelihood?likelihoodText:undefined" :data-matching-starts="likelihood?choices.join(','):undefined" :data-pending-read="pending?.id ?? ''" :data-read-count="count">
  <div class="sequencing-visual">
    <div class="fallback" :class="{hiddenVisual:useManim}">
  <div class="source">
    <div class="eyebrow">{{likelihood?'CANDIDATE GENOME':'HIDDEN SOURCE'}}</div>
    <BioCircle :genome="genome" :start="choices.length?-1:active" :length="length" :matching="choices"/>
    <div class="minor">One orientation · {{length}} bases per read</div>
  </div>
  <div class="flow">
    <div class="eyebrow">SAMPLING</div>
    <svg viewBox="0 0 120 55" width="120" aria-hidden="true"><path d="M8 27H109M95 15l14 12-14 12" stroke="#a9bed0" stroke-width="2" fill="none"/></svg>
    <div v-if="latest && !useManim" :key="latest.id" class="flight" @animationend.self="!noisy && fallbackArrived(latest.id)">
      <div v-if="noisy" class="substitution-read" :aria-label="'Sequenced read '+latest.clean+', '+(substitutions(latest)?'substituted to '+latest.observed:'no error')">
        <span v-for="(base,i) in latest.clean" :key="i" class="substitution-base">
          <span class="original-base" :class="{replaced:base!==latest.observed[i]}" :style="{background:colors[base]}">{{base}}</span>
          <template v-if="base!==latest.observed[i]">
            <span class="replacement-base" :style="{background:colors[latest.observed[i]]}">{{latest.observed[i]}}</span>
            <span class="substitution-highlight" aria-hidden="true"/>
          </template>
        </span>
      </div>
      <BioBases v-else :sequence="latest.clean" :size="27"/>
      <div v-if="likelihood && choices.length" class="matching-hold" :style="{'--hold':pacing.matchingStartsHold+'s'}" @animationend.self="fallbackChoicesDone(latest.id)"><strong>{{choices.length}} matching read{{choices.length===1?'':'s'}}</strong><small>All matching bases highlighted</small></div>
      <div v-if="noisy" class="substitution-status" :class="{errored:substitutions(latest)}" @animationend.self="fallbackArrived(latest.id)">{{substitutions(latest)?substitutions(latest)+' substitution'+(substitutions(latest)===1?'':'s'):'No error'}}</div>
    </div>
    <div v-else class="minor">Waiting for the first sample</div>
  </div>
    </div>
    <BioManimSequencing :genome="genome" :record="useManim ? latest : null" :noisy="noisy" :class="{hiddenVisual:!useManim}" @status="rendererStatus" @landed="arrived" @choices="showChoices"/>
  </div>
  <div class="pile">
    <template v-if="likelihood">
      <div class="eyebrow">PROBABILITY OF EACH READ</div>
      <div class="likelihood-rows">
        <div v-for="(r,i) in records" :key="r.id" class="factor">
          <BioBases :sequence="r.observed" :size="26"/>
          <span class="factor-sign">{{i===0?'':'×'}}</span>
          <strong>{{multiplicities[r.observed]}} / {{genome.length}}</strong>
          <small>{{multiplicities[r.observed]}} of {{genome.length}} starts</small>
        </div>
        <p v-if="!records.length" class="minor">Each arriving read contributes a factor.</p>
      </div>
      <div class="joint"><span>LIKELIHOOD OF ALL {{count}} READS</span><strong>{{likelihoodText}}</strong></div>
      <div class="minor">Multiply the probabilities of independent reads.</div>
    </template>
    <template v-else>
    <div class="eyebrow">OBSERVED DATA <span>{{count}} reads</span></div>
    <div class="read-grid">
      <div v-for="(r,i) in records" :key="count-records.length+i" class="read"><BioBases :sequence="r.observed" :size="25"/></div>
      <p v-if="!records.length" class="minor">Sampling will appear here</p>
    </div>
    <div class="minor">Only the read strings are given to the assembler. <span v-if="count>12">Showing the last 12.</span></div>
    </template>
  </div>
  <div class="controls">
    <button @click="manualSample" :disabled="animating">Sample one read</button><button @click="play">{{running?'Pause animation':'Play animation'}}</button><button @click="reset" :disabled="animating">Reset</button>
    <label v-if="noisy">Randomization rate <select v-model.number="errorRate" :disabled="animating" @change="reset"><option :value="0.05">5%</option><option :value="0.20">20%</option><option :value="0.50">50%</option><option :value="0.75">75%</option><option :value="1">100%</option></select></label>
  </div>
</section>
</template>
<style scoped>
.seq-panel{display:grid;grid-template-columns: minmax(0,1.8fr) minmax(0,1fr);gap:12px;align-items:center}
.sequencing-visual{position:relative;min-height:310px}.fallback{display:grid;grid-template-columns:minmax(0,1fr) 145px;align-items:center;gap:12px}.hiddenVisual{visibility:hidden!important}.source,.pile{min-width:0;min-height:310px;text-align:center}.flow{text-align:center;align-self:center;min-height:170px}
.eyebrow{font-size:13px;letter-spacing:.1em;color:#a9bed0;font-weight:700}.eyebrow span{display:block;font-size:24px;color:#eaf1f8;letter-spacing:0;margin:5px}
.minor{font-size:16px;color:#a9bed0;line-height:1.4}.read-grid{display:grid;grid-template-columns:1fr 1fr;gap:7px;min-height:207px;align-content:start;margin:14px 0}
.likelihood-rows{height:166px;margin:12px 0 8px;display:grid;align-content:start;gap:7px}
.factor{display:grid;grid-template-columns:88px 15px 49px 1fr;gap:5px;align-items:center;text-align:left;animation:appear .6s ease-out}
.matching-hold{display:grid;gap:4px;color:#f4bf66;animation:hold var(--hold) linear}.matching-hold small{font-size:12px;color:#a9bed0}@keyframes hold{from{opacity:.99}to{opacity:1}}
.factor-sign{color:#a9bed0}.factor strong{font-size:17px;color:#f4bf66;white-space:nowrap}.factor small{font-size:12px;color:#a9bed0;white-space:nowrap}
.joint{border-top:1px solid #526d82;padding:10px 0 5px;display:grid;gap:5px}
.joint span{font-size:12px;font-weight:700;letter-spacing:.05em;color:#a9bed0}
.joint strong{font-size:30px;color:#48d3ae;font-variant-numeric:tabular-nums}
.read{animation:appear .75s ease-out}.flight{display:flex;flex-direction:column;align-items:center;gap:6px;animation:fly 2.4s ease-out}
.substitution-read{display:flex;gap:3px;align-items:center;justify-content:center}
.substitution-base{position:relative;display:inline-block;width:27px;height:27px}
.original-base,.replacement-base{display:grid;place-items:center;position:absolute;inset:0;border-radius:6px;color:#102334;font:700 16px/1 ui-monospace,monospace}
.original-base.replaced{animation:base-out .85s 3.05s both}
.replacement-base{animation:base-in .85s 3.05s both}
.substitution-highlight{position:absolute;inset:-4px;border:3px solid #f4bf66;border-radius:9px;pointer-events:none;animation:substitution-pulse .85s 3.05s both}
.substitution-status{font-size:16px;color:#a9bed0;min-height:25px;animation:appear .85s 3.05s both}
.substitution-status.errored{color:#f4bf66;font-weight:700}
.controls{grid-column:1/-1;display:flex;justify-content:center;gap:10px;align-items:center}
button,select{background:#20394e;color:#f0f6fc;border:1px solid #526d82;border-radius:7px;padding:8px 14px;font-size:17px}
button:disabled{opacity:.5}button:hover{background:#31546b}label{font-size:14px;color:#d8e4ed}
@keyframes base-out{0%,20%{opacity:1;transform:scale(1)}65%,100%{opacity:0;transform:scale(.78)}}
@keyframes base-in{0%,35%{opacity:0;transform:scale(.78)}85%,100%{opacity:1;transform:scale(1)}}
@keyframes substitution-pulse{0%,10%{opacity:0;transform:scale(.8)}35%,75%{opacity:1;transform:scale(1.05)}100%{opacity:0;transform:scale(1)}}
@keyframes fly{from{transform:translateX(-42px);opacity:.15}to{transform:translateX(0);opacity:1}}@keyframes appear{from{transform:translateY(-8px);opacity:0}to{transform:translateY(0);opacity:1}}
@media(prefers-reduced-motion:reduce){.read,.factor{animation:none}.flight,.substitution-status,.matching-hold,.original-base.replaced,.replacement-base,.substitution-highlight{animation-duration:1ms;animation-delay:0ms}}
</style>
