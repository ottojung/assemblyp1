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
assert.ok(pacing.sampling>1000*(pacing.highlight+pacing.extraction+pacing.beforeNoise+pacing.substitution))
for(const preset of ['overlap','bridge','likelihood','frequencies','overfit','spelling']){
 const timing=pacing[preset]
 assert.ok(timing.interval>=2000)
 assert.ok(timing.endHold>=6500&&timing.endHold>timing.interval)
 assert.equal(stepDelay(0,3,timing),timing.interval)
 assert.equal(stepDelay(3,3,timing),timing.endHold)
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
assert.doesNotMatch(bioDeck,/unrestricted|unknown.length|length ceiling|geometric.prior|Not.So.Greedy|algorithm|NP.hard|BioOverfit|BioSpelling|mode="round"|mode="powers"/i)
console.log('biologists: known-length scope and eight-base source checks passed')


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
