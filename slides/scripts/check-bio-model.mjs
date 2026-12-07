import assert from 'node:assert/strict'
import {readAt,spectrum,law,ratio,noisyLaw,tv,witness,draws,counts} from '../lib/assembly-model.mjs'
assert.equal(readAt('ACGTA',3,4),'AAC')
assert.deepEqual(spectrum('AAAC',2),{AA:2,AC:1,CA:1})
assert.equal(ratio(witness.reads,witness.truth,witness.other,3),2)
assert.deepEqual(law('AACAG',2),law('AAGAC',2))
assert.deepEqual(law('AAAC',2),law('AAACAAAC',2))
assert.equal(ratio(['AA','AA','AA','AA','AA','AA','AC','CA'],'AAAC','AAAAAAAC',2),729/256)
for(const e of [0,.05,.2,.75,1]){
 const a=noisyLaw('AACC',2,e),b=noisyLaw('ACAC',2,e)
 assert.ok(Math.abs(Object.values(a).reduce((x,y)=>x+y,0)-1)<1e-12)
 assert.ok(e===.75?tv(a,b)<1e-12:tv(a,b)>0)
 assert.ok(tv(noisyLaw('AACAG',2,e),noisyLaw('AAGAC',2,e))<1e-12)
}
assert.deepEqual(draws('AAAC',2,8,42),draws('AAAC',2,32,42).slice(0,8))
console.log('biologists: model checks passed')

// Pacing regression: every narrated phase must be readable, and the
// repeated sequence must hold its conclusion before returning to the start.
const {pacing,stepDelay,nextStep}=await import('../lib/bio-pacing.mjs')
assert.ok(pacing.entry>=1500)
assert.ok(pacing.sampleGap>=150&&pacing.sampleGap<=600)
for(const preset of ['overlap','bridge','likelihood','frequencies','overfit','spelling']){
 const timing=pacing[preset]
 assert.ok(timing.interval>=2000)
 assert.ok(timing.endHold>=6500&&timing.endHold>timing.interval)
 const last=preset==='bridge'?5:3
 assert.equal(stepDelay(0,last,timing),timing.interval)
 assert.equal(stepDelay(last,last,timing),timing.endHold)
}
assert.deepEqual([0,1,2,3].map(x=>nextStep(x,3)),[1,2,3,0])
assert.equal(nextStep(3,3,false),3)
console.log('biologists: pacing checks passed')


const {sequencingGenome}=await import('../lib/assembly-model.mjs')
assert.equal(sequencingGenome.length,8)
assert.equal(Object.values(spectrum(sequencingGenome,3)).reduce((a,b)=>a+b,0),8)
assert.equal(readAt(sequencingGenome,3,7),'AAC')
const {readFileSync}=await import('node:fs')
const bioDeck=readFileSync(new URL('../biologists.md',import.meta.url),'utf8')
assert.doesNotMatch(bioDeck,/unrestricted|unknown.length|length ceiling|geometric.prior|NP.hard|BioOverfit|BioSpelling|mode="round"|mode="powers"/i)
const inOrder=['<BioSequencing />','<BioOverlap />','<BioNotSoGreedy />','<BioBridge />','Is the problem the algorithm','<BioSequencing likelihood />','A question from 2016','<BioLikelihood />','<BioFrequencies />','<BioInfiniteAmbiguity />','<BioSequencing noisy />','<BioNoiseSignal />']
let previous=-1
for(const marker of inOrder){
 const index=bioDeck.indexOf(marker)
 assert.ok(index>previous,`Narrative marker missing or out of order: ${marker}`)
 previous=index
}
assert.match(bioDeck,/Not-So-Greedy[\s\S]*information-optimal/i)
console.log('biologists: narrative order, known-length scope and source checks passed')

// The Not-So-Greedy concept slide is a static, directed read-overlap graph.
const {graphGenome,graphReadLength,graphReads,graphNodes,graphEdges,graphWalk}=await import('../lib/bio-not-so-greedy-model.mjs')
assert.equal(graphGenome,sequencingGenome)
assert.equal(graphReadLength,3)
assert.deepEqual(graphReads,Array.from({length:graphGenome.length},(_,i)=>readAt(graphGenome,graphReadLength,i)))
assert.equal(graphReads.length,8)
assert.equal(graphNodes.length,7)
assert.equal(graphEdges.length,8)
assert.equal(graphReads.filter(w=>w==='ACG').length,2)
for(const {from,to} of graphEdges){
 assert.ok(graphNodes.includes(from)&&graphNodes.includes(to))
 assert.equal(from.slice(1),to.slice(0,2))
}
for(let i=1;i<graphWalk.length;i++){
 assert.ok(graphEdges.some(e=>e.from===graphWalk[i-1]&&e.to===graphWalk[i]))
}
assert.equal(graphWalk.at(-1),graphWalk[0])
const nsgComponent=readFileSync(new URL('../components/BioNotSoGreedy.vue',import.meta.url),'utf8')
assert.doesNotMatch(nsgComponent,/useBioSteps|<button|@click|animation:/)
assert.match(nsgComponent,/marker-end/)
console.log('biologists: static directed Not-So-Greedy graph and source reads checked')


const {cloud,selected,fragment,shortReads,arrangements,bridgeRead,contextWindows,repeatAlignments,repeatSelected}=await import('../lib/bio-overlap-model.mjs')
assert.equal(cloud.length,16)
assert.ok(cloud.every(r=>spectrum(sequencingGenome,3)[r.word]>0))
assert.deepEqual(selected.map(i=>cloud[i].word),['ACG','CGT','GTA'])
assert.equal(selected.map(i=>cloud[i].word).reduce((a,b)=>a+b.at(-1)),fragment)
for(const a of arrangements)assert.deepEqual(contextWindows(a),[...shortReads].sort())
assert.equal(arrangements.filter(a=>a.includes(bridgeRead)).length,1)
assert.ok(pacing.overlap.entry+pacing.overlap.delays[0]<1000)
console.log('biologists: cloud and repeat pairing checks passed')

for(const pairing of repeatAlignments){
 assert.deepEqual(pairing.flat().sort((a,b)=>a-b),[...repeatSelected].sort((a,b)=>a-b))
 for(const rows of pairing)for(let i=1;i<rows.length;i++)assert.equal(cloud[rows[i-1]].word.slice(1),cloud[rows[i]].word.slice(0,2))
}
assert.deepEqual(arrangements,[['AACGT','TACGA'],['AACGA','TACGT']])
assert.equal(Object.keys(spectrum('ACGTTGCA',2)).length,8)
const {likelihoodStarts,likelihoodOfReads}=await import('../lib/assembly-model.mjs')
const exampleReads=likelihoodStarts.map(i=>readAt(sequencingGenome,3,i))
assert.deepEqual(exampleReads,['ACG','CGT','ACG','AAC'])
assert.deepEqual(exampleReads.map((_,i)=>likelihoodOfReads(sequencingGenome,3,exampleReads.slice(0,i+1))),[[1,4],[1,32],[1,128],[1,1024]])
console.log('biologists: repeat alignments, unique-overlap example, and likelihood updates checked')

const {matchingStarts}=await import('../lib/assembly-model.mjs')
assert.deepEqual(matchingStarts(sequencingGenome,'ACG'),[0,4])
assert.deepEqual(matchingStarts(sequencingGenome,'CGT'),[1])
assert.deepEqual(matchingStarts(sequencingGenome,'AAC'),[7])
assert.deepEqual(matchingStarts(sequencingGenome,'TTT'),[])
assert.ok(pacing.likelihoodSampling>1000*(pacing.highlight+pacing.extraction+pacing.matchingStartsHold))
console.log('biologists: all compatible start positions and likelihood timing checked')


const {batches,depths,truthCounts,otherCounts,log2TruthAdvantage,ambiguous,unique,inventory,matchingCircles}=await import('../lib/bio-infinite-model.mjs')
assert.deepEqual(batches.map(b=>b.n),depths)
assert.deepEqual(batches[0].count,counts(witness.reads))
assert.equal(log2TruthAdvantage(batches[0].count),-1)
for(const [i,b] of batches.entries()){
 assert.equal(Object.values(b.count).reduce((a,c)=>a+c,0),b.n)
 assert.ok(b.preview.every(w=>truthCounts[w]>0))
 if(i>0)for(const [w,c] of Object.entries(batches[i-1].count))assert.ok(b.count[w]>=c)
 const exponent=log2TruthAdvantage(b.count)
 if(b.n<=128)assert.equal(ratio([...Object.entries(b.count).flatMap(([w,n])=>Array(n).fill(w))],witness.truth,witness.other,3),2**-exponent)
}
assert.ok(Math.max(...Object.keys(truthCounts).map(w=>Math.abs(batches.at(-1).count[w]/depths.at(-1)-truthCounts[w]/8)))<.01)
assert.notDeepEqual(truthCounts,otherCounts)
assert.deepEqual(inventory(ambiguous[0]),inventory(ambiguous[1]))
assert.deepEqual(matchingCircles(unique),[unique])
assert.deepEqual(matchingCircles(ambiguous[0]),[...ambiguous].sort())
console.log('biologists: cumulative sequencing, exact limit and rotation-class examples checked')

// Exhaustively score same-length circular genomes and verify the
// reproducible one-read-at-a-time reconstruction animation.
const {candidateCount,oneReadExperiments,oneReadTotal,words,maximumLikelihoodGenome,populationMLE}=await import('../lib/bio-infinite-model.mjs')
assert.equal(candidateCount,8230)
assert.equal(oneReadTotal,192)
assert.deepEqual(words,['AAA','AAC','ACC','CAA','CAC','CCA'])
assert.equal(oneReadExperiments.length,4)
const truthClass=[...witness.truth].map((_,i)=>witness.truth.slice(i)+witness.truth.slice(0,i)).sort()[0]
assert.equal(populationMLE.genome,truthClass)
assert.equal(populationMLE.ties,1)
for(const {stream,snapshots} of oneReadExperiments){
 assert.equal(stream.length,oneReadTotal)
 assert.equal(snapshots.length,oneReadTotal+1)
 assert.deepEqual(snapshots[0].count,{})
 for(let i=0;i<stream.length;i++){
  const draw=stream[i],before=snapshots[i].count,after=snapshots[i+1].count
  assert.equal(readAt(witness.truth,witness.length,draw.start),draw.word)
  for(const w of words)assert.equal((after[w]||0)-(before[w]||0),Number(w===draw.word))
  assert.deepEqual(snapshots[i+1].mle,maximumLikelihoodGenome(after))
 }
 const firstUnique=snapshots.find(s=>s.mle?.isTruth&&s.mle.ties===1)?.n
 assert.ok(firstUnique>32&&firstUnique<=90)
 assert.equal(snapshots[32].mle.isTruth,false)
 assert.equal(snapshots.at(-1).mle.isTruth,true)
 assert.equal(snapshots.at(-1).mle.ties,1)
 const differentWrong=new Set(snapshots.slice(1,firstUnique).filter(s=>!s.mle.isTruth).map(s=>s.mle.genome))
 assert.ok(differentWrong.size>=3)
 for(const {mle} of snapshots.slice(1)){
  if(mle.comparison===0){
   assert.equal(mle.isTruth,false)
   assert.equal(mle.truthAmongTies,true)
   assert.ok(mle.ties>=2)
  }
 }
}
assert.equal(oneReadExperiments[0].snapshots.find(s=>s.mle?.isTruth&&s.mle.ties===1)?.n,70)
const defaultChanges=oneReadExperiments[0].snapshots.slice(1).filter((s,i,a)=>i===0||s.mle.genome!==a[i-1].mle.genome).map(s=>[s.n,s.mle.genome])
assert.deepEqual(defaultChanges,[[1,'AAAACAAC'],[2,'AACCAACC'],[24,'AACCACCC'],[70,truthClass]])
assert.equal(oneReadExperiments[0].snapshots[69].mle.ties,3)
assert.equal(oneReadExperiments[0].snapshots[70].mle.ties,1)
const tvd=s=>words.reduce((v,w)=>v+Math.abs((s.count[w]||0)/s.n-truthCounts[w]/8),0)/2
assert.ok(tvd(oneReadExperiments[0].snapshots[70])<0.13)
assert.ok(tvd(oneReadExperiments[0].snapshots[192])<0.06)
assert.ok(tvd(oneReadExperiments[0].snapshots[192])<tvd(oneReadExperiments[0].snapshots[70]))
console.log('biologists: one-read likelihood, ties, and late convergence checks passed')

// Explicitly test which phase each delay belongs to: odd phases move a
// read; even phases update the sample and hold the result before the next.
const {frequencyStepDelays,frequencyFlightMs,frequencyPauseMs,frequencyIntroHoldMs,frequencyFinalHoldMs}=await import('../lib/bio-frequency-timing.mjs')
const frequencyDelays=frequencyStepDelays(oneReadTotal)
assert.equal(frequencyDelays.length,2*oneReadTotal+2)
assert.equal(frequencyDelays[1],frequencyFlightMs(0))
assert.equal(frequencyDelays[2],frequencyIntroHoldMs)
assert.equal(frequencyDelays[3],frequencyFlightMs(1))
assert.equal(frequencyDelays[4],frequencyIntroHoldMs)
for(let r=3;r<oneReadTotal-1;r++){
 assert.ok(frequencyFlightMs(r)<=frequencyFlightMs(r-1))
 assert.ok(frequencyPauseMs(r+1,oneReadTotal)<=frequencyPauseMs(r,oneReadTotal))
}
assert.equal(frequencyDelays[2*oneReadTotal],frequencyFinalHoldMs)
assert.ok(frequencyDelays[2*oneReadTotal-1]>0)
assert.equal(frequencyDelays[2*oneReadTotal+1],10000)
console.log('biologists: two-second holds after reads 1, 2 and 192; gradual acceleration checked')

// Both sequencing renderers must show a substitution at the moment of
// optical observation, not alter a correct letter after it reaches the read.
const sequencingView=readFileSync(new URL('../components/BioSequencing.vue',import.meta.url),'utf8')
const manimSequencing=readFileSync(new URL('../lib/manim-sequencing.mjs',import.meta.url),'utf8')
const magnifier=readFileSync(new URL('../lib/bio-genome-lens.mjs',import.meta.url),'utf8')
assert.match(sequencingView,/lens\.showMisread\(index,record\.observed\[i\]\)/)
assert.match(sequencingView,/:class="\{filled:i<fallbackScanned\}"/)
assert.match(manimSequencing,/lensView\.showMisread\(index,record\.observed\[scanIndex\]\)/)
assert.match(manimSequencing,/onScanned\(record\.id,scanIndex\+1\)/)
assert.doesNotMatch(sequencingView,/replacement-base|original-base|substitution-status/)
assert.doesNotMatch(manimSequencing,/changedIndices=changed\.flatMap|substitution.*after|REPORTED READ/)
assert.match(magnifier,/function showMisread\(index,observed\)/)
assert.match(magnifier,/function clearMisread\(\)/)
assert.match(magnifier,/data-bio-error-warning/)
assert.match(magnifier,/mark\.textContent='!'/)
assert.match(magnifier,/lensRadius\*\.82/)
assert.ok(Math.hypot(40*.82,40*.82)<40+14,
  'The error badge should visibly overlap the magnifier rim')
assert.match(magnifier,/svg\.appendChild\(warning\)/,
  'The overlapping warning must render above the chrome and glass')
assert.ok(pacing.misreadHold>=1.1)
assert.match(sequencingView,/const seed=props\.noisy\?25:17/)
assert.match(sequencingView,/noisy:props\.noisy/)
assert.match(sequencingView,/await pause\(pacing\.misreadHold\*1000\)/)
assert.match(manimSequencing,/scene\.wait\(pacing\.misreadHold\)/)
const {rng,alphabet}=await import('../lib/assembly-model.mjs')
const sampleNoisyReads=(seed,q,n)=>{
 const next=rng(seed)
 return Array.from({length:n},()=>{
   const start=Math.floor(next()*sequencingGenome.length)
   const clean=readAt(sequencingGenome,3,start)
   const observed=[...clean].map(base=>next()>=q?base:alphabet[Math.floor(next()*alphabet.length)]).join('')
   return {clean,observed}
 })
}
assert.deepEqual(sampleNoisyReads(25,.20,2),[
 {clean:'CGT',observed:'CGT'},
 {clean:'ACG',observed:'AGG'}
])

assert.match(magnifier,/positions\.forEach/)
assert.match(magnifier,/magnified\.setAttribute\('transform'/)
assert.match(magnifier,/clip-path/)
assert.match(magnifier,/cancelMove\(\)/)
assert.match(manimSequencing,/lensView\.moveTo/)
assert.match(sequencingView,/createGenomeLens/)
assert.doesNotMatch(sequencingView,/lens-letter-0|lens-letter-1|lens-letter-2/)
console.log('biologists: optical substitution warning, progressive reads, and cancelable lens motion checked')

// The sequencing flight transfers the same circular read into the
// observed-data pile; it must not add separate square read tiles.
const manimView=readFileSync(new URL('../components/BioManimSequencing.vue',import.meta.url),'utf8')
assert.match(sequencingView,/const observedRows=computed/)
assert.match(sequencingView,/async function transferObserved\(record\)/)
assert.match(sequencingView,/\.cloud-read\.awaiting\{visibility:hidden\}/)
assert.match(sequencingView,/:class="\{awaiting:handoffId===r\.id\}"/)
assert.match(sequencingView,/@handoff="acceptHandoff"/)
// The flying capsule and its landed cloud counterpart must use identical
// HTML/CSS rather than swapping to subtly different SVG text and circles.
assert.match(sequencingView,/class="cloud-capsule"/)
assert.match(sequencingView,/<foreignObject class="cloud-capsule"[^>]*overflow="visible"/)
// The HTML capsule slightly extends past its SVG foreignObject viewport;
// clipping it cuts the last base and the right-hand border on landing.
assert.match(sequencingView,/class="sampled-pill cloud-pill"/)
assert.match(sequencingView,/class="sample-slot filled"/)
assert.match(sequencingView,/target\?\.querySelector\('\.cloud-capsule'\)/)
assert.match(sequencingView,/void nextTick\(\(\)=>removeFlights\(\)\)/)
assert.doesNotMatch(sequencingView,/await animation\.finished\.catch\(\(\)=>\{\}\)\s+removeFlights\(\)/)
assert.doesNotMatch(sequencingView,/class="observed-base"|class="read-back"/)
// One unordered cloud with stable random placement; overlaps are allowed.
assert.match(sequencingView,/function readPose\(id\)/)
assert.match(sequencingView,/const cloudPositions=new Map\(\)/)
assert.match(sequencingView,/weightedCloudPose\(\[\.\.\.cloudPositions\.values\(\)\],id\)/)
assert.match(sequencingView,/cloudPositions\.clear\(\)/)
const {weightedCloudPose,cloudOverlap}=await import('../lib/bio-read-cloud.mjs')
const {rng:cloudRng}=await import('../lib/assembly-model.mjs')
const weighted=[],uniform=[]
for(let id=1;id<=20;id++){
  const pose=weightedCloudPose(weighted,id)
  assert.deepEqual(pose,weightedCloudPose(weighted,id),'placement should be reproducible')
  assert.ok(pose.x>=100&&pose.x<=320&&pose.y>=77&&pose.y<=213,'read inside cloud interior')
  weighted.push(pose)
  const random=cloudRng((Math.imul(id>>>0,0x9e3779b1)^0xb5297a4d)>>>0)
  const theta=2*Math.PI*random(),radius=Math.sqrt(random())
  uniform.push({x:210+110*radius*Math.cos(theta),
    y:145+68*radius*Math.sin(theta),angle:48*random()-24})
}
const overlapTotal=(poses,n)=>poses.slice(0,n).reduce((score,pose,i)=>
  score+cloudOverlap(poses.slice(0,i),pose),0)
assert.ok(overlapTotal(weighted,8)<.7*overlapTotal(uniform,8),
  'Weighted placement should reduce early crowding')
assert.ok(overlapTotal(weighted,20)>0,'Overlap must remain possible')
console.log('biologists: soft-weighted unordered cloud disperses early reads and permits overlap')
assert.match(sequencingView,/const observedTransform=id=>/)
assert.doesNotMatch(sequencingView,/const observedAngle=id=>readPose\(id\)\.angle/)
assert.match(sequencingView,/const angle=matrix\?Math\.atan2\(matrix\.b,matrix\.a\)/)
assert.match(sequencingView,/v-for="r in observedRows"/)
assert.match(sequencingView,/:style="\{transform:observedTransform\(r\.id\)\}"/)
assert.match(sequencingView,/class="observed-cloud"/)
assert.match(sequencingView,/class="cloud-shape"/)
assert.match(sequencingView,/class="sampled-pill"/)
assert.match(sequencingView,/class="sample-slot"/)
assert.match(sequencingView,/const capsule=source.cloneNode\(true\)/)
assert.match(sequencingView,/const svgBackground=!props\.likelihood&&target\?\.querySelector\('\.cloud-capsule'\)/)
assert.match(sequencingView,/const matrix=svgBackground\?\.getScreenCTM\?\.\(\)/)
assert.match(sequencingView,/target\?\.querySelector\('\.cloud-pill'\)/)
assert.match(sequencingView,/const center=\{x:destination\.left\+destination\.width\/2/)
assert.doesNotMatch(sequencingView,/new DOMPoint\(/)
assert.match(sequencingView,/const intrinsicWidth=source\.offsetWidth/)
assert.match(sequencingView,/const startScale=from\.width\/intrinsicWidth/)
assert.match(sequencingView,/const endScale=matrix/)
assert.match(sequencingView,/Math\.hypot\(matrix\.a,matrix\.b\)\*bounds\.width\/intrinsicWidth/)
assert.match(sequencingView,/const angle=matrix\?Math\.atan2\(matrix\.b,matrix\.a\)/)
assert.match(sequencingView,/scale\('\+startScale\+'\)'/)
assert.match(sequencingView,/scale\('\+endScale\+'\)'/)
assert.match(sequencingView,/base\.style\.animation='none'/)
assert.match(sequencingView,/<BioBases :sequence="r\.observed" :size="25"\/>/)
assert.match(sequencingView,/\.factor :deep\(\.bio-bases\)\{box-sizing:border-box;width:93px;height:40px/)
assert.doesNotMatch(sequencingView,/const scaleX=|const scaleY=|scale\('\+scaleX\+/,
  'A sequenced read must never stretch independently along its two axes')
assert.match(sequencingView,/const lensExit=lens\.moveTo\(-65,330,\.58\)/)
assert.match(sequencingView,/const handoff=transferObserved\(record\)/)
assert.match(sequencingView,/await Promise\.all\(\[lensExit,handoff\]\)/)
assert.match(manimSequencing,/const lensExit=lensView\.moveTo\(-75,370/)
assert.match(manimSequencing,/const handoff=onHandoff\(record\)/)
assert.match(manimSequencing,/await Promise\.all\(\[lensExit,handoff\]\)/)
assert.doesNotMatch(sequencingView,/cloudSlots|cloudOrder|observedClouds|cloud-viewport|cloud-sheet|readList|onReadListScroll|scrollTop|overflow-y:auto/)
assert.doesNotMatch(sequencingView,/Only the read strings are given to the assembler/)
assert.doesNotMatch(manimSequencing,/label\(genome\.length\+' equally likely starts'/)
assert.match(sequencingView,/transform:translateY\(-24px\)/)
assert.match(manimSequencing,/moveTo\(\[-2\.7,\.46,0\]\)/)
assert.match(manimSequencing,/onScanned\(record\.id,scanIndex\+1\)/)
assert.match(manimView,/@scanned|onScanned:|emit\('scanned'/)
assert.doesNotMatch(sequencingView,/class="read-list"|class="read-index"/)
assert.doesNotMatch(sequencingView,/<svg viewBox="0 0 120 55"/)
assert.doesNotMatch(sequencingView,/class="read"><BioBases :sequence="r\.observed"/)
const overlapCloud=readFileSync(new URL('../components/BioOverlap.vue',import.meta.url),'utf8')
assert.match(overlapCloud,/class="cloud-read-back"/)
assert.match(overlapCloud,/r="12\.5"/)
console.log('biologists: shared scattered cloud layout, white read cards, and circular bases checked')

// Read styling is an intentional common vocabulary across the whole talk:
// one white capsule contains circular colored bases. The source genome
// itself stays a circle of bases without a read backing.
const readComponents=[
  'BioBases.vue',
  'BioOverlap.vue',
  'BioBridge.vue',
  'BioNotSoGreedy.vue',
  'BioLikelihood.vue',
  'BioFrequencies.vue',
  'BioInfiniteAmbiguity.vue'
].map(name=>[name,readFileSync(new URL('../components/'+name,import.meta.url),'utf8')])
for(const [name,component] of readComponents){
 assert.match(component,/#f7fbff/,name+' lacks white read backing')
 assert.match(component,/<circle|border-radius:50%/,name+' lacks circular nucleotides')
}
const nsgRead=readComponents.find(([name])=>name==='BioNotSoGreedy.vue')[1]
assert.match(nsgRead,/\.read\{display:flex;gap:2px;padding:4px 5px;background:#f7fbff/)
assert.match(nsgRead,/node\.word[^]*<circle :cx="/)
const repeatRead=readComponents.find(([name])=>name==='BioBridge.vue')[1]
assert.match(repeatRead,/class="read-back"/)
assert.match(repeatRead,/v-for="id in repeatSelected"[^]*<circle :cx=/)
const otherRead=readComponents.find(([name])=>name==='BioLikelihood.vue')[1]
assert.match(otherRead,/class="observed-read"[^]*fill="#f7fbff"/)
const frequencyRead=readComponents.find(([name])=>name==='BioFrequencies.vue')[1]
assert.match(frequencyRead,/transform="translate\(259 -11\)"[^]*<circle v-for=/)
const infiniteRead=readComponents.find(([name])=>name==='BioInfiniteAmbiguity.vue')[1]
assert.match(infiniteRead,/fill="#f7fbff"[^]*<circle v-for=/)
const shortLongSlide=bioDeck.slice(bioDeck.indexOf('# Are longer noisy reads worse?'))
assert.match(shortLongSlide,/<BioBases sequence="AC" :size="47"\/>/)
assert.match(shortLongSlide,/<BioBases sequence="ACGT" :size="47"\/>/)
assert.match(bioDeck,/# How does sequencing work\?\s*\n\s*<BioSequencing \/>/)
assert.doesNotMatch(bioDeck,/# What exactly did we observe\?/)
assert.match(bioDeck,/<!--\s*\nWe sequence fragments\. The genome itself is hidden\./)
assert.doesNotMatch(sequencingView,/>SAMPLED READ<|>SAMPLED READ\s*</)
console.log('biologists: read capsules unified across presentation; opening text moved to notes')
assert.match(manimView,/onHandoff:record=>new Promise/)
const sequencingScene=manimSequencing.split('export function makeOverlapScene')[0]
assert.doesNotMatch(sequencingScene,/new Arrow\(/)
assert.match(sequencingScene,/const handoff=onHandoff\(record\)/)
assert.match(sequencingScene,/const handoff=onHandoff\(record\)/)
assert.match(sequencingScene,/onScanned\(record\.id,scanIndex\+1\)/)
assert.match(sequencingScene,/const handoff=onHandoff\(record\)/)
// The likelihood benchmark reuses the same three empty circles and
// moves the completed capsule into the probability column before scoring.
assert.match(sequencingView,/const factorRows=computed\(/)
assert.match(sequencingView,/:data-read-id="r\.id"/)
assert.match(sequencingView,/class="factor"[^]*:class="\{pending:handoffId===r\.id,awaiting:/)
assert.match(sequencingView,/v-if="pending" ref="samplePill"/)
assert.match(sequencingView,/const background=props\.likelihood\s*\? target\?\.querySelector\('\.bio-bases'\)/)
assert.match(sequencingView,/\.factor\.awaiting :deep\(\.bio-bases\)\{visibility:hidden\}/)
assert.match(sequencingView,/\.factor\.pending > :not\(:first-child\)\{visibility:hidden\}/)
assert.match(sequencingView,/if\(pending\.value\?\.id===record\.id\)transferSettled\.value=record\.id/)
assert.match(manimSequencing,/await Promise\.all\(\[lensExit,handoff\]\)[^]*if\(record\.likelihood\)/)
assert.doesNotMatch(manimSequencing,/const destination=\[1\.6\+scanIndex\*\.9/)
console.log('biologists: circular read capsule fills and transfers into likelihood factor before scoring')
console.log('biologists: circular observed reads, handoff animation and removed arrow checked')

// Presenter parameterization: q is the probability of uniform replacement,
// which can redraw the original nucleotide with probability 1/4. Its forced
// substitution parameter is epsilon=3q/4, so 100% RANDOMIZATION corresponds
// to 75% actual mismatches, not 100% actual mismatches.
const {replacementLaw,matchingPairProbability}=await import('../lib/assembly-model.mjs')
for(const q of [0,.05,.2,.25,.5,.75,.9,.99,1]){
 const a=replacementLaw('AACC',2,q)
 const b=replacementLaw('ACAC',2,q)
 const forcedA=noisyLaw('AACC',2,3*q/4)
 for(const w of Object.keys(a)){
  assert.ok(Math.abs(a[w]-forcedA[w])<1e-12)
 }
 assert.ok(Math.abs(matchingPairProbability('AACC',q)-(0.5-q/2+q*q/4))<1e-12)
 assert.ok(Math.abs(matchingPairProbability('ACAC',q)-(q/2-q*q/4))<1e-12)
 assert.ok(Math.abs(matchingPairProbability('AACC',q)-matchingPairProbability('ACAC',q)-(1-q)**2/2)<1e-12)
 assert.ok(q===1?tv(a,b)<1e-12:tv(a,b)>0)
 assert.ok(tv(replacementLaw('AACAG',2,q),replacementLaw('AAGAC',2,q))<1e-12)
 if(q===1)for(const val of Object.values(a))assert.ok(Math.abs(val-1/16)<1e-12)
}
let previousGap=Infinity,previousTV=Infinity
for(let i=0;i<=100;i++){
 const q=i/100
 const gap=matchingPairProbability('AACC',q)-matchingPairProbability('ACAC',q)
 const totalVariation=tv(replacementLaw('AACC',2,q),replacementLaw('ACAC',2,q))
 assert.ok(gap<=previousGap+1e-12)
 assert.ok(totalVariation<=previousTV+1e-12)
 previousGap=gap;previousTV=totalVariation
}
assert.ok(Math.abs(matchingPairProbability('AACC',.2)-.41)<1e-12)
assert.ok(Math.abs(matchingPairProbability('ACAC',.2)-.09)<1e-12)
const newNoiseSlide=readFileSync(new URL('../components/BioNoiseSignal.vue',import.meta.url),'utf8')
const genomeNoiseSlide=readFileSync(new URL('../components/BioSequencing.vue',import.meta.url),'utf8')
assert.match(bioDeck,/<BioNoiseSignal \/>/)
assert.match(newNoiseSlide,/Randomization rate/)
assert.match(genomeNoiseSlide,/Randomization rate/)
assert.match(genomeNoiseSlide,/return alphabet\[Math.floor\(next\(\)\*alphabet.length\)\]/)
console.log('biologists: uniform replacement is monotone and loses identifiability only at 100% randomization')

// The noisy identifiability slide must expose the ACTUAL inversion mechanism,
// not merely two observed percentages approaching each other. At population
// level, the output per nucleotide is q/4 uniform background plus a
// source-specific residual of 1-q. Removing the background, then dividing by
// 1-q, recovers the input for any q<1, but fails when q=1.
for(const q of [0,.2,.5,.75,.9,.99,1]){
 for(const source of ['A','C','G','T']){
  const observed=Object.fromEntries(['A','C','G','T'].map(output=>[output,q/4+(source===output?1-q:0)]))
  assert.ok(Math.abs(Object.values(observed).reduce((a,b)=>a+b,0)-1)<1e-12)
  for(const output of ['A','C','G','T']){
   const residual=observed[output]-q/4
   if(q<1)assert.ok(Math.abs(residual/(1-q)-Number(source===output))<1e-12)
   else assert.ok(Math.abs(residual)<1e-12)
  }
 }
}
assert.match(newNoiseSlide,/Probability of correct reconstruction/)
assert.match(newNoiseSlide,/view=ref\('expanded'\)/)
assert.match(newNoiseSlide,/view\.value==='fixed'\?200:/)
assert.match(newNoiseSlide,/Expanded view/)
assert.match(newNoiseSlide,/Read-count axis range/)
assert.match(newNoiseSlide,/maxReads\.value/)
assert.match(newNoiseSlide,/Number of reads sequenced/)
assert.doesNotMatch(newNoiseSlide,/Schematic exponential curves|reads to reach/)
// Expanded axis scales exactly with the exponent, so the curve shape never changes.
assert.match(newNoiseSlide,/5\/exponent\.value/)
assert.match(newNoiseSlide,/Randomization rate/)
assert.doesNotMatch(newNoiseSlide,/noiseContests|Strongest wrong alternative|background-part/)
console.log('biologists: clean and noisy success-curve axes and slider checked')

// The schematic is not an exact finite-sample estimate. It must communicate
// the qualitative theorem: 1 - P(correct unique ML) decays exponentially
// at any fixed q<1, but q=1 retains no identifying information.
const {illustrativeCleanExponent,illustrativeExponent,illustrativeSuccess,illustrativeReadsForNinety}=await import('../lib/bio-noise-decay-model.mjs')
assert.equal(illustrativeExponent(0),illustrativeCleanExponent)
assert.equal(illustrativeExponent(1),0)
assert.equal(illustrativeReadsForNinety(1),null)
let prevExponent=Infinity
for(let step=0;step<=100;step++){
 const q=step/100,k=illustrativeExponent(q)
 assert.ok(k>=0 && k<=prevExponent+1e-12)
 prevExponent=k
 assert.equal(illustrativeSuccess(0,q),0)
 assert.ok(illustrativeSuccess(200,q)>=0&&illustrativeSuccess(200,q)<=1)
 if(q===1){
  assert.equal(illustrativeSuccess(1e12,q),0)
  continue
 }
 const n90=illustrativeReadsForNinety(q)
 assert.ok(n90>0)
 assert.ok(illustrativeSuccess(n90,q)>=.9-1e-12)
 assert.ok(illustrativeSuccess(n90-1,q)<.9+1e-12)
 // For every extra block of n reads, the *failure* probability shrinks
 // by the same factor: exact exponential shape of the illustrative model.
 const n=100
 const fail1=1-illustrativeSuccess(n,q)
 const fail2=1-illustrativeSuccess(2*n,q)
 assert.ok(Math.abs(fail2-fail1*fail1)<1e-10)
}
console.log('biologists: illustrative exponential success curve and 100% endpoint checked')

// The default 0–200-read viewport holds read coverage fixed, while the
// alternative expanded viewport changes only the axis range and never
// the underlying probability model. The illustrative probability of
// correct reconstruction at the same read depth decreases with q.
let previousSuccessAt200=Infinity
for(let step=0;step<=100;step++){
 const probability=illustrativeSuccess(200,step/100)
 assert.ok(probability<=previousSuccessAt200+1e-12)
 previousSuccessAt200=probability
}
assert.equal(illustrativeSuccess(200,1),0)
console.log('biologists: fixed 200-read and expanded views, consistent success model checked')
