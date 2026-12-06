import { alphabet, counts, draws, readAt, spectrum, witness } from './assembly-model.mjs'

// Continue the actual eight-read counterexample with independent uniform draws.
export const depths = [8,32,128,512,4096,32768]
const stream = [...witness.reads,...draws(witness.truth,witness.length,depths.at(-1)-8,42)]
export const batches = depths.map((n,i)=>({
  n, count:counts(stream.slice(0,n)),
  preview:stream.slice(i?depths[i-1]:0,(i?depths[i-1]:0)+8),
  added:n-(i?depths[i-1]:0)
}))
export const truthCounts=spectrum(witness.truth,witness.length)
export const otherCounts=spectrum(witness.other,witness.length)
export const words=Object.keys({...truthCounts,...otherCounts}).sort()
export const log2TruthAdvantage=c=>(c.ACC||0)+(c.CCA||0)-(c.AAA||0)
export const ambiguous=['AACAG','AAGAC']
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
