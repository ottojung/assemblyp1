import { alphabet, counts, draws, readAt, spectrum, witness, rng } from './assembly-model.mjs'

// Continue the actual eight-read counterexample with independent uniform draws.
export const depths = [8,32,128,512,4096,32768]
export const sampleSeeds=[null,5,6,10]
function makeBatches(seed){
 const stream=seed===null
  ? [...witness.reads,...draws(witness.truth,witness.length,depths.at(-1)-8,42)]
  : draws(witness.truth,witness.length,depths.at(-1),seed)
 return depths.map((n,i)=>({
  n, count:counts(stream.slice(0,n)),
  preview:stream.slice(i?depths[i-1]:0,(i?depths[i-1]:0)+8),
  added:n-(i?depths[i-1]:0)
 }))
}
export const batches=makeBatches(null)
export const sampleBatches=sampleSeeds.map(seed=>seed===null?batches:makeBatches(seed))
export const truthCounts=spectrum(witness.truth,witness.length)
export const otherCounts=spectrum(witness.other,witness.length)
// ACA belongs to a decoy, but the true genome can never produce it.
// Show only read types that can actually be observed from the truth.
export const words=Object.keys(truthCounts).sort()
export const log2TruthAdvantage=c=>(c.ACC||0)+(c.CCA||0)-(c.AAA||0)
// Fixed, symmetric hyperbolic compression of the signed log2 likelihood
// margin. Four bits (a 16-fold ratio) are halfway to either endpoint.
// The endpoints represent infinite evidence, not any finite sample.
export function evidencePosition(a){
 if(!Number.isFinite(a))return Math.sign(a)
 return Math.sign(a)*Math.min(1-Number.EPSILON,Math.abs(a)/(4+Math.abs(a)))
}

export const ambiguous=['AACAG','AAGAC']
// Same genome and read lengths as the preceding frequency demonstration.
// Both distinct rotation classes have exactly the same 3-read distribution.
export const ambiguousFrequencyCase={truth:'AAACAACC',other:'AAACCAAC',length:3}
export const ambiguousFrequencyCounts=spectrum(ambiguousFrequencyCase.truth,ambiguousFrequencyCase.length)

export const unique='AACGT'
export const windows=g=>Array.from({length:g.length},(_,i)=>readAt(g,2,i))
export const inventory=g=>windows(g).sort()
export const canonical=g=>[...g].map((_,i)=>g.slice(i)+g.slice(0,i)).sort()[0]
// Tiny exact enumeration for regression tests, not a presentation algorithm.
export function matchingCircles(g){
 const target=inventory(g).join(',')
 const result=new Set()
 function visit(prefix){
  if(prefix.length===g.length){if(inventory(prefix).join(',')===target)result.add(canonical(prefix));return}
  for(const base of alphabet)visit(prefix+base)
 }
 visit('')
 return [...result].sort()
}

// Exact ML over every same-length oriented circular rotation class.
// All candidates have the same denominator 8^n, so compare integer products.
function enumerateCandidates(){
 const out=[]
 function visit(g){
  if(g.length===witness.truth.length){
   if(g===canonical(g))out.push({genome:g,counts:spectrum(g,witness.length)})
   return
  }
  for(const base of alphabet)visit(g+base)
 }
 visit('')
 return out
}
const candidates=enumerateCandidates()
export const candidateCount=candidates.length
export function bestCompetitor(count,genomeCase=witness){
 const trueClass=canonical(genomeCase.truth)
 const sourceCounts=genomeCase===witness?truthCounts:ambiguousFrequencyCounts
 const observed=Object.entries(count).filter(([,n])=>n>0)
 const score=s=>observed.reduce((p,[w,n])=>p*BigInt(s[w]||0)**BigInt(n),1n)
 const logScore=s=>observed.reduce((p,[w,n])=>p+n*Math.log2(s[w]||0),0)
 let best=0n, chosen=null, ties=0
 for(const c of candidates){
  if(c.genome===trueClass)continue
  if(observed.some(([w])=>!c.counts[w]))continue
  const value=score(c.counts)
  if(value>best){best=value;chosen=c;ties=1}
  else if(value===best)ties++
 }
 if(!chosen)return {genome:null,ties:0,comparison:1,log2Advantage:Infinity}
 const truth=score(sourceCounts)
 return {genome:chosen.genome,ties,comparison:truth>best?1:truth<best?-1:0,
  log2Advantage:truth===best?0:logScore(sourceCounts)-logScore(chosen.counts)}
}
export const populationCompetitor=bestCompetitor(truthCounts)
export const sampleCompetitors=sampleBatches.map(series=>series.map(b=>bestCompetitor(b.count)))

// Maximize the likelihood over ALL same-length circular rotation classes,
// including the true genome. On a tie involving the truth, draw a *different*
// maximizer so the image does not falsely suggest unique reconstruction.
// The example is still an exact MLE; it is not a fabricated competitor.
export function maximumLikelihoodGenome(count,genomeCase=witness){
 const strongestOther=bestCompetitor(count,genomeCase)
 const comparison=strongestOther.comparison
 const uniquelyTrue=comparison>0
 return {
  genome:uniquelyTrue?canonical(genomeCase.truth):strongestOther.genome,
  isTruth:uniquelyTrue,
  truthAmongTies:comparison===0,
  ties:uniquelyTrue?1:comparison===0?strongestOther.ties+1:strongestOther.ties,
  comparison,
  log2TruthAdvantage:strongestOther.log2Advantage,
 }
}
export const sampleMLEs=sampleBatches.map(series=>series.map(b=>maximumLikelihoodGenome(b.count)))
export const populationMLE=maximumLikelihoodGenome(truthCounts)
export const ambiguousPopulationMLE=maximumLikelihoodGenome(ambiguousFrequencyCounts,ambiguousFrequencyCase)

// Each trial is a complete, reproducible sequence of *individual* uniformly
// sampled circular start positions. The seeds were selected for a pedagogically
// useful (but statistically possible) path through several wrong MLEs.
// A single fixed seed keeps the slide deterministic; it draws AAA a little
// more often than average, so the wrong genome from the previous slide leads for a while.
export const oneReadSeeds=[12513]
export const oneReadTotal=192
function oneReadExperiment(seed,genomeCase=witness){
 const next=rng(seed), stream=[]
 for(let i=0;i<oneReadTotal;i++){
  const start=Math.floor(next()*genomeCase.truth.length)
  stream.push({start,word:readAt(genomeCase.truth,genomeCase.length,start)})
 }
 const snapshots=[{n:0,count:{},mle:null}]
 const observed={}
 for(let i=0;i<stream.length;i++){
  const w=stream[i].word
  observed[w]=(observed[w]||0)+1
  snapshots.push({n:i+1,count:{...observed},mle:maximumLikelihoodGenome(observed,genomeCase)})
 }
 return {seed,stream,snapshots}
}
export const oneReadExperiments=oneReadSeeds.map(seed=>oneReadExperiment(seed))
export const ambiguousReadExperiment=oneReadExperiment(12513,ambiguousFrequencyCase)
