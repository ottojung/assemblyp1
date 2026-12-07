import {alphabet,sequencingGenome,spectrum} from './assembly-model.mjs'

// The proven finite-family Hellinger bound (paper, Corollary
// "Exponential exact-ML recovery"): for iid reads from the true genome S,
//   Pr{some non-rotation of S ties or beats S} <= sum_D rho(p_S,p_D)^n,
// where D runs over every other circular genome of the same length (up to
// rotation) and rho is the Hellinger affinity of the two READ laws.
// Under uniform randomization q each reported base is redrawn uniformly with
// probability q, so every read law is pushed through the noise channel.
// This module evaluates that bound exactly for the sequencing demo genome:
// it is a theoretical guarantee (a lower bound on success), not a simulation.
const READ_LENGTH=3
const genome=sequencingGenome
const words=Array.from({length:READ_LENGTH},()=>alphabet).reduce((a,b)=>a.flatMap(x=>b.map(y=>x+y)),[''])
const wordIndex=new Map(words.map((w,i)=>[w,i]))
const canonical=g=>[...g].map((_,i)=>g.slice(i)+g.slice(0,i)).sort()[0]

function sparseLaw(g){
 const spec=spectrum(g,READ_LENGTH)
 return Object.entries(spec).map(([w,c])=>[wordIndex.get(w),c/g.length])
}
const trueLaw=sparseLaw(genome)
const competitors=[]
;(function visit(g){
 if(g.length===genome.length){
  if(g===canonical(g)&&g!==canonical(genome))competitors.push(sparseLaw(g))
  return
 }
 for(const base of alphabet)visit(g+base)
})('')
export const competitorCount=competitors.length

// kernel[x][y]: probability that clean read x is reported as y when each
// base is redrawn uniformly with probability q (including its own value).
function kernel(q){
 const e=3*q/4
 return words.map(x=>words.map(y=>[...x].reduce((v,a,i)=>v*(a===y[i]?1-e:e/3),1)))
}
function noisy(sparse,K){
 const out=new Float64Array(words.length)
 for(const [x,p] of sparse)for(let y=0;y<out.length;y++)out[y]+=p*K[x][y]
 return out
}
const cache=new Map()
// Hellinger affinity of the noisy read laws of the truth and every competitor.
export function affinities(q){
 if(q<0||q>1)throw new RangeError('randomization rate must be between 0 and 1')
 const key=Math.round(q*1000)
 if(cache.has(key))return cache.get(key)
 const K=kernel(key/1000),pS=noisy(trueLaw,K)
 const result=Float64Array.from(competitors,c=>{
  const pD=noisy(c,K)
  let rho=0
  for(let y=0;y<pS.length;y++)rho+=Math.sqrt(pS[y]*pD[y])
  return Math.min(1,rho)
 })
 cache.set(key,result)
 return result
}
// Union bound on the probability that maximum likelihood is NOT uniquely correct.
export const failureBound=(reads,q)=>{
 if(reads<0)throw new RangeError('number of reads must be nonnegative')
 let total=0
 for(const rho of affinities(q))total+=rho**reads
 return total
}
// Guaranteed probability of unique correct reconstruction (vacuous = 0 for few reads).
export const guaranteedSuccess=(reads,q)=>Math.max(0,1-failureBound(reads,q))
// Smallest read count at which the guarantee reaches `target` (null if never).
export function readsForGuarantee(q,target=.99){
 const rhos=affinities(q)
 if(Math.max(...rhos)>=1)return null
 const ok=n=>guaranteedSuccess(n,q)>=target
 let hi=1
 while(!ok(hi))hi*=2
 let lo=Math.floor(hi/2)
 while(hi-lo>1){const mid=Math.floor((lo+hi)/2);if(ok(mid))hi=mid;else lo=mid}
 return hi
}
