<script setup>
import { computed, ref, onBeforeUnmount, watch, nextTick } from 'vue'
import {useBioAutoplay} from '../lib/bio-autoplay.mjs'
import {pacing} from '../lib/bio-pacing.mjs'
import {createGenomeLens} from '../lib/bio-genome-lens.mjs'
import {weightedCloudPose} from '../lib/bio-read-cloud.mjs'
import { alphabet, colors, readAt, rng, sequencingGenome, spectrum, likelihoodStarts, likelihoodOfReads, matchingStarts } from '../lib/assembly-model.mjs'
const props=defineProps({noisy:Boolean,likelihood:Boolean})
const genome=sequencingGenome
const length=3
// This fallback uses the same clipped, continuously magnified genome as
// the WebGL renderer, instead of switching a gray lens to a single letter.
const fallbackLensHost=ref(null), panel=ref(null), samplePill=ref(null)
const handoffId=ref(null), transferSettled=ref(null), flights=new Set()
const factorRows=computed(()=>handoffId.value&&pending.value&&props.likelihood
  ? [...records.value,pending.value]:records.value)
const observedRows=computed(()=>handoffId.value&&pending.value
  ? [...records.value,pending.value]:records.value)
// The unordered cloud has stable, gently repelling read positions.
const cloudPositions=new Map()
function readPose(id){
  if(!cloudPositions.has(id))
    cloudPositions.set(id,weightedCloudPose([...cloudPositions.values()],id))
  return cloudPositions.get(id)
}
const observedTransform=id=>{
  const {x,y,angle}=readPose(id)
  return 'translate('+x+'px,'+y+'px) rotate('+angle+'deg) scale(.73) translate(-40px,-14px)'
}
function removeFlights(){
  for(const node of flights){for(const a of node.getAnimations())a.cancel();node.remove()}
  flights.clear()
}
// Carry the entire white read capsule, now filled, into the appropriate
// destination: a cloud position or a new likelihood-factor row.
async function transferObserved(record){
  if(!pending.value||pending.value.id!==record.id)return
  handoffId.value=record.id
  transferSettled.value=null
  await nextTick()
  if(!pending.value||pending.value.id!==record.id)return
  const host=panel.value
  const target=props.likelihood
    ? host?.querySelector('.factor[data-read-id="'+record.id+'"]')
    : host?.querySelector('.cloud-read[data-read-id="'+record.id+'"]')
  // Anchor to the painted capsule, not its SVG foreignObject box:
  // HTML content inside foreignObject has a distinct visual origin.
  const background=props.likelihood
    ? target?.querySelector('.bio-bases')
    : target?.querySelector('.cloud-pill')
  const svgBackground=!props.likelihood&&target?.querySelector('.cloud-capsule')
  const source=samplePill.value
  if(!background||!source)return
  const from=source.getBoundingClientRect()
  const destination=background.getBoundingClientRect()
  if(!from.width||!destination.width)return
  // Slidev scales the entire slide. When the pill is cloned into <body>,
  // it loses that parent scale: using its screen-space rectangle as its CSS
  // width makes the nucleotide circles disproportionately large.
  // Keep the pill in its original CSS coordinate system and apply the
  // exact slide scale at takeoff, followed by the target's screen scale.
  const intrinsicWidth=source.offsetWidth
  const intrinsicHeight=source.offsetHeight
  if(!intrinsicWidth||!intrinsicHeight)return
  const startScale=from.width/intrinsicWidth
  // An SVG bounding rect includes rotation, so derive its actual size and
  // orientation from the SVG matrix instead of stretching to the AABB.
  const matrix=svgBackground?.getScreenCTM?.()
  const bounds=matrix&&svgBackground.getBBox()
  // Position at the actual painted HTML capsule center, including any
  // browser-specific foreignObject content offset.
  const center={x:destination.left+destination.width/2,
    y:destination.top+destination.height/2}
  const endScale=matrix
    ? Math.hypot(matrix.a,matrix.b)*bounds.width/intrinsicWidth
    : destination.width/intrinsicWidth
  const angle=matrix?Math.atan2(matrix.b,matrix.a)*180/Math.PI:0
  // Clone the filled read; suppress the scanned-base reveal animation so
  // the clone does not fade or change letter size as it enters <body>.
  const capsule=source.cloneNode(true)
  capsule.classList.remove('transferring')
  capsule.querySelectorAll('.sample-slot').forEach(base=>{
    base.style.animation='none'
    base.style.opacity='1'
    base.style.transform='none'
  })
  Object.assign(capsule.style,{
    position:'fixed',
    left:from.left+from.width/2-intrinsicWidth/2+'px',
    top:from.top+from.height/2-intrinsicHeight/2+'px',
    width:intrinsicWidth+'px',height:intrinsicHeight+'px',margin:'0',
    transformOrigin:'center center',visibility:'visible',
    zIndex:'99999',pointerEvents:'none'
  })
  document.body.append(capsule)
  flights.add(capsule)
  const dx=center.x-(from.left+from.width/2)
  const dy=center.y-(from.top+from.height/2)
  const animation=capsule.animate([
    {transform:'translate(0px,0px) rotate(0deg) scale('+startScale+')'},
    {transform:'translate('+dx+'px,'+dy+'px) rotate('+angle+'deg) scale('+endScale+')'}
  ],{duration:matchMedia('(prefers-reduced-motion: reduce)').matches?1:770,
     easing:'cubic-bezier(.23,.78,.17,1)',fill:'forwards'})
  await animation.finished.catch(()=>{})
  // Keep the finished flight over its destination until Vue has actually
  // painted the landed read. Removing it now creates a one-frame flash.
  if(pending.value?.id===record.id)transferSettled.value=record.id
}
async function acceptHandoff(record,resolve){
  try{await transferObserved(record)}
  catch(error){console.warn('Observed-read transfer unavailable',error);removeFlights()}
  finally{resolve()}
}
let fallbackLens=null,lensGeneration=0
// Preserve the clean example; noisy seed 25 yields a visible mismatch on read 2.
const seed=props.noisy?25:17
let next=rng(seed), timer=null, serial=0, nextSampleAt=0
const records=ref([]), count=ref(0), running=ref(false), errorRate=ref(.20)
const manimReady=ref(false), useManim=ref(false)
// The larger SVG fallback must not flash before the animated scene has loaded.
const rendererChecked=ref(false)
const latest=ref(null), pending=ref(null), choices=ref([]), fallbackScanned=ref(0)
watch([()=>pending.value,()=>useManim.value],async ([record,manim])=>{
  const generation=++lensGeneration
  fallbackLens?.dispose();fallbackLens=null
  fallbackScanned.value=0
  if(!record||manim||!fallbackLensHost.value)return
  const points=Array.from({length:genome.length},(_,index)=>{
    const theta=2*Math.PI*index/genome.length-Math.PI/2
    return [145+104*Math.cos(theta),145+104*Math.sin(theta)]
  })
  const lens=createGenomeLens(fallbackLensHost.value,genome,{
    width:290,height:290,center:[145,145],radius:104,
    positions:points,baseRadius:19,lensRadius:40,zoom:1.85
  })
  fallbackLens=lens
  lens.setPosition(330,-40)
  const current=()=>lensGeneration===generation
  const pause=ms=>new Promise(resolve=>setTimeout(resolve,ms))
  // The lens perceives the whole read, mistakes included, from the start.
  if(props.noisy)for(let i=0;i<length;i++)
    if(record.observed[i]!==record.clean[i])lens.previewMisread((record.start+i)%genome.length,record.observed[i])
  for(let i=0;i<length;i++){
    const index=(record.start+i)%genome.length
    await lens.moveTo(...points[index],i===0?.50:.52)
    if(!current())return
    // Present the sequencer's mistaken perception while the lens hovers
    // over the true base. The source genome is never modified.
    if(props.noisy&&record.observed[i]!==record.clean[i]){
      lens.showMisread(index,record.observed[i])
      await pause(pacing.misreadHold*1000)
      if(!current())return
    }
    fallbackScanned.value=i+1
    await pause(250)
    if(!current())return
    lens.clearMisread()
  }
  // The read travels right while the lens is simultaneously exiting left.
  const lensExit=lens.moveTo(-300,700,.9)
  const handoff=transferObserved(record)
  await Promise.all([lensExit,handoff])
  if(!current())return
  lens.dispose()
  if(fallbackLens===lens)fallbackLens=null
  fallbackArrived(record.id)
})
const animating=computed(()=>pending.value!==null)
const multiplicities=spectrum(genome,length)
const joint=computed(()=>likelihoodOfReads(genome,length,records.value.map(r=>r.observed)))
const likelihoodText=computed(()=>joint.value[1]===1?String(joint.value[0]):joint.value.join(' / '))
function clearObservations(){
  removeFlights();handoffId.value=null;transferSettled.value=null;cloudPositions.clear()
  records.value=[];count.value=0;choices.value=[];pending.value=null;latest.value=null
  useManim.value=manimReady.value;next=rng(seed)
}
function arrived(id){
  const record=pending.value
  if(!record||record.id!==id)return
  count.value++
  nextSampleAt=performance.now()+pacing.sampleGap
  records.value=[...records.value,record]
  pending.value=null;handoffId.value=null;transferSettled.value=null
  // Swap the flying capsule for the identical settled one after the DOM
  // updates, with no empty frame at the handoff.
  void nextTick(()=>removeFlights())
}
function rendererStatus(ready){
  rendererChecked.value=true
  manimReady.value=ready
  // Keep a transfer on one renderer. On failure, finish it visibly in SVG.
  if(!ready||!pending.value&&!latest.value)useManim.value=ready
  if(!ready&&pending.value)choices.value=[]
}
function markScanned(id,amount){
  if(pending.value?.id===id)fallbackScanned.value=amount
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
    // The demonstration ends once every read is scored; it restarts only by hand.
    if(!manual){stop();return}
    clearObservations()
  }
  const start=props.likelihood?likelihoodStarts[count.value]:Math.floor(next()*genome.length)
  const clean=readAt(genome,length,start)
  const observed=[...clean].map(base=>{
    if(!props.noisy||next()>=errorRate.value)return base
    // Uniform replacement may reproduce the same original base.
    return alphabet[Math.floor(next()*alphabet.length)]
  }).join('')
  choices.value=[]
  useManim.value=manimReady.value
  const record={id:++serial,start,clean,observed,likelihood:props.likelihood,noisy:props.noisy}
  fallbackScanned.value=0
  pending.value=record
  latest.value=record
}
let stopWaiting=null
function stop(){stopWaiting?.();stopWaiting=null;if(timer!==null)clearInterval(timer);timer=null;running.value=false}
function start(){stop();running.value=true;nextSampleAt=0;timer=setInterval(()=>{if(performance.now()>=nextSampleAt)sample()},100);sample()}
// Begin only once the animated renderer is ready (or has failed), so the first
// read is not drawn by the larger SVG fallback and then replaced by a smaller genome.
function startWhenRendererChecked(){
  if(rendererChecked.value){start();return}
  let unwatch=null
  const giveUp=setTimeout(()=>{stopWaiting?.();start()},6000)
  stopWaiting=()=>{clearTimeout(giveUp);unwatch?.();stopWaiting=null}
  unwatch=watch(rendererChecked,checked=>{if(checked){stopWaiting?.();start()}})
}
const cancelIntro=useBioAutoplay(startWhenRendererChecked,stop)
function play(){
  const wasRunning=running.value;cancelIntro()
  if(!wasRunning){
    if(props.likelihood&&count.value>=likelihoodStarts.length)clearObservations()
    start()
  }
}
function manualSample(){cancelIntro();sample(true)}
function reset(){cancelIntro();stop();clearObservations()}
onBeforeUnmount(()=>{stop();lensGeneration++;fallbackLens?.dispose();fallbackLens=null;removeFlights()})
</script>
<template>
<section ref="panel" class="seq-panel" :class="{likelihood}" :data-likelihood="likelihood?likelihoodText:undefined" :data-matching-starts="likelihood?choices.join(','):undefined" :data-pending-read="pending?.id ?? ''" :data-read-count="count" :data-scanned-bases="fallbackScanned" :data-handoff="handoffId??''" :data-handoff-settled="transferSettled??''">
  <div class="seq-headings">
    <div class="visual-headings">
      <div class="column-heading">{{likelihood?'CANDIDATE GENOME':'HIDDEN SOURCE'}}</div>
    </div>
    <div class="column-heading">{{likelihood?'PROBABILITY OF EACH READ':'OBSERVED DATA'}}</div>
  </div>
  <div class="sequencing-visual">
    <div v-if="pending" ref="samplePill" class="sampled-pill"
      :class="{transferring:handoffId===pending.id}"
      :aria-label="'Sampling '+pending.observed">
      <span v-for="(base,i) in pending.observed" :key="i" class="sample-slot"
        :class="{filled:i<fallbackScanned}"
        :style="i<fallbackScanned?{background:colors[base]}:{}">{{i<fallbackScanned?base:''}}</span>
    </div>
    <div class="fallback" :class="{hiddenVisual:useManim||(!rendererChecked&&!pending)}">
  <div class="source">
    <div class="source-circle">
      <BioCircle :genome="genome" :start="-1" :length="length" :matching="choices" :show-label="false"/>
      <div ref="fallbackLensHost" class="fallback-lens-host" aria-hidden="true"/>
    </div>
  </div>
  <div class="flow">
    <div v-if="latest && !useManim && likelihood" :key="latest.id" class="flight">
      <div v-if="choices.length" class="matching-hold" :style="{'--hold':pacing.matchingStartsHold+'s'}" @animationend.self="fallbackChoicesDone(latest.id)"><strong>{{choices.length}} matching read{{choices.length===1?'':'s'}}</strong></div>
    </div>
    <div v-else-if="!latest" class="minor">Waiting for the first sample</div>
  </div>
    </div>
    <BioManimSequencing :genome="genome" :record="useManim ? latest : null" :noisy="noisy" :class="{hiddenVisual:!useManim}" @status="rendererStatus" @landed="arrived" @choices="showChoices" @scanned="markScanned" @handoff="acceptHandoff"/>
  </div>
  <div class="pile">
    <template v-if="likelihood">
      <div class="likelihood-rows">
        <div v-for="(r,i) in factorRows" :key="r.id" class="factor"
          :data-read-id="r.id"
          :class="{pending:handoffId===r.id,awaiting:handoffId===r.id&&transferSettled!==r.id}">
          <BioBases :sequence="r.observed" :size="25"/>
          <span class="factor-sign">×</span>
          <strong>{{multiplicities[r.observed]}} / {{genome.length}}</strong>
          <small>{{multiplicities[r.observed]}} of {{genome.length}} starts</small>
        </div>
        <p v-if="!records.length" class="minor">Each arriving read contributes a factor.</p>
      </div>
      <div class="joint"><span>LIKELIHOOD OF ALL {{count}} READS</span><strong>{{likelihoodText}}</strong></div>
      <div class="minor">Multiply the probabilities of independent reads.</div>
    </template>
    <template v-else>
    <div class="read-count">{{count}} read{{count===1?'':'s'}} collected</div>
    <svg class="observed-cloud" viewBox="0 0 420 290" role="img"
      :aria-label="'One unordered cloud of '+observedRows.length+' observed reads'">
      <path class="cloud-shape" d="M64 76 C68 36 117 22 158 37 C193 13 242 14 273 33 C324 23 372 50 375 92 C410 113 410 165 381 188 C388 230 346 257 297 246 C262 269 226 273 190 254 C148 271 107 264 77 230 C35 228 20 196 43 163 C16 133 27 92 64 76 Z"/>
      <text v-if="!observedRows.length" x="210" y="152" class="cloud-hint">Sampled reads will gather here</text>
      <g v-for="r in observedRows" :key="r.id" class="cloud-read" :data-read-id="r.id"
        :class="{awaiting:handoffId===r.id}" :style="{transform:observedTransform(r.id)}">
        <!-- Render the landed capsule with the SAME HTML and CSS as the
             flying capsule. SVG circles and text had slightly different
             centering and font metrics, causing a visible snap on landing. -->
        <foreignObject class="cloud-capsule" x="-6" y="-6" width="93" height="40" overflow="visible">
          <div xmlns="http://www.w3.org/1999/xhtml" class="sampled-pill cloud-pill">
            <span v-for="(base,j) in r.observed" :key="j" class="sample-slot filled"
              :style="{background:colors[base],animation:'none',transform:'none'}">{{base}}</span>
          </div>
        </foreignObject>
      </g>
    </svg>
    </template>
  </div>
  <div class="controls anim-dock">
    <button @click="manualSample" :disabled="animating">Sample one read</button><button @click="play">{{running?'Pause animation':'Play animation'}}</button><button @click="reset" :disabled="animating">Reset</button>
    <label v-if="noisy">Randomization rate <select v-model.number="errorRate" :disabled="animating" @change="reset"><option :value="0.05">5%</option><option :value="0.20">20%</option><option :value="0.50">50%</option><option :value="0.75">75%</option><option :value="1">100%</option></select></label>
  </div>
</section>
</template>
<style scoped>
.seq-panel{display:grid;grid-template-columns:minmax(0,1.8fr) minmax(0,1fr);gap:12px;align-items:start}
.seq-headings{grid-column:1/-1;display:grid;grid-template-columns:minmax(0,1.8fr) minmax(0,1fr);gap:12px;align-items:center}
.visual-headings{width:100%;max-width:560px;margin-inline:auto;display:grid;grid-template-columns:1fr 1fr}
.column-heading{color:#a9bed0;text-align:center;font:700 16px/24px Arial,sans-serif;letter-spacing:.075em}
.seq-panel .sequencing-visual{align-self:start}
.seq-panel .pile{align-self:start}
.sequencing-visual{position:relative;min-height:310px}.fallback{display:grid;grid-template-columns:minmax(0,1fr) 145px;align-items:center;gap:12px}.hiddenVisual{visibility:hidden!important}.source,.pile{min-width:0;min-height:310px;text-align:center}.flow{text-align:center;align-self:center;min-height:170px}
.source-circle{position:relative;width:100%;max-width:320px;margin:auto;transform:translateY(-24px)}
.source-circle :deep(.bio-circle){display:block;width:100%;height:auto}
.fallback-lens-host{position:absolute;inset:0;width:100%;height:100%;pointer-events:none}
.eyebrow{font-size:13px;letter-spacing:.1em;color:#a9bed0;font-weight:700}.eyebrow span{display:block;font-size:24px;color:#eaf1f8;letter-spacing:0;margin:5px}
.minor{font-size:16px;color:#a9bed0;line-height:1.4}
.read-count{font:500 17px/24px Arial,sans-serif;color:#eaf1f8;margin:1px 0 7px;text-align:center;font-variant-numeric:tabular-nums}
.observed-cloud{width:100%;height:251px;display:block;overflow:visible}
.cloud-shape{fill:#204258;stroke:#6d98ad;stroke-width:2;stroke-dasharray:6 7;opacity:.72}
.cloud-read{transform-origin:0 0;transition:opacity .18s}
.cloud-read.awaiting{visibility:hidden}
.cloud-pill{position:static;left:auto;top:auto;transform:none;z-index:auto}
.cloud-pill .sample-slot{animation:none}
.cloud-hint{font:500 16px Arial,sans-serif;fill:#a9bed0;text-anchor:middle}
/* Reserve four complete 40px capsules plus three 7px gaps. Allow taller rows to expand. */
.likelihood-rows{min-height:188px;margin:12px 0 10px;display:grid;align-content:start;gap:7px}
.factor{display:grid;grid-template-columns:102px 15px 49px 1fr;gap:5px;align-items:center;text-align:left;animation:factor-appear .6s ease-out}
/* Use the same backing and base geometry before and after the handoff. */
.factor :deep(.bio-bases){box-sizing:border-box;width:93px;height:40px;padding:0;gap:0;justify-content:space-evenly}
.factor :deep(.bio-bases > span){font:700 16px/1 ui-monospace,monospace}
.factor.awaiting :deep(.bio-bases){visibility:hidden}
.factor.pending > :not(:first-child){visibility:hidden}
.matching-hold{display:grid;gap:4px;color:#b6df72;animation:hold var(--hold) linear}@keyframes hold{from{opacity:.99}to{opacity:1}}
.factor-sign{color:#a9bed0}.factor strong{font-size:17px;color:#f4bf66;white-space:nowrap}.factor small{font-size:12px;color:#a9bed0;white-space:nowrap}
.joint{border-top:1px solid #526d82;padding:10px 0 5px;display:grid;gap:5px}
.joint span{font-size:12px;font-weight:700;letter-spacing:.05em;color:#a9bed0}
.joint strong{font-size:30px;color:#48d3ae;font-variant-numeric:tabular-nums}
.sampled-pill{position:absolute;left:72.3%;top:46%;transform:translate(-50%,-50%);
  width:93px;height:40px;box-sizing:border-box;border-radius:9px;
  background:#f7fbff;border:1.5px solid #d2dfe7;
  display:flex;justify-content:space-evenly;align-items:center;
  box-shadow:0 3px 7px #07182788;z-index:5}
.sampled-pill.transferring{visibility:hidden}
.sample-slot{width:25px;height:25px;flex:0 0 25px;box-sizing:border-box;
  border-radius:50%;display:grid;place-items:center;
  border:1px dashed #b4c5d3;color:#102334;
  font:700 16px/1 ui-monospace,monospace}
.sample-slot.filled{border:none;animation:base-scanned .22s ease-out both}
.flight{display:flex;flex-direction:column;align-items:center;gap:6px}
.sampled-read{display:flex;gap:3px;align-items:center;justify-content:center;min-height:35px;
  background:#f7fbff;border:1.5px solid #d2dfe7;border-radius:9px;padding:4px 5px;width:max-content;margin:auto}
.sampled-base{width:27px;height:27px;display:grid;place-items:center;border-radius:50%;color:#102334;font:700 16px/1 ui-monospace,monospace;animation:base-scanned .22s ease-out both}
@keyframes base-scanned{from{opacity:0;transform:translateY(-7px) scale(.85)}to{opacity:1;transform:translateY(0) scale(1)}}
.controls{grid-column:1/-1;display:flex;justify-content:center;gap:10px;align-items:center}
button,select{background:#20394e;color:#f0f6fc;border:1px solid #526d82;border-radius:7px;padding:8px 14px;font-size:17px}
button:disabled{opacity:.5}button:hover{background:#31546b}label{font-size:14px;color:#d8e4ed}
@keyframes fly{from{transform:translateX(-42px);opacity:.15}to{transform:translateX(0);opacity:1}}@keyframes factor-appear{from{opacity:0}to{opacity:1}}@keyframes appear{from{transform:translateY(-8px);opacity:0}to{transform:translateY(0);opacity:1}}
@media(prefers-reduced-motion:reduce){
  .read,.factor,.sampled-base{animation:none;opacity:1}
  .matching-hold{animation-duration:1ms;animation-delay:0ms}
}
</style>
