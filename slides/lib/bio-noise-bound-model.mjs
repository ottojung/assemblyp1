import table from './bio-noise-bound-table.mjs'

// Hellinger union bound on a distinguishable candidate tying or beating truth.
// For q<1, uniform randomization preserves equality of clean read laws.
// Keep one candidate per distinct law, excluding the truth's entire class.
// Average over all length-8 strings (rotation classes weighted by orbit size).
// At q=1, all clean-law classes tie: the strict class-recovery guarantee is 0.
export const noiseGrid=table.grid
const keyOf=q=>{
 if(!(q>=0&&q<=1))throw new RangeError('randomization rate must be between 0 and 1')
 return Math.round(q*100)
}
function curve(q){
 const key=keyOf(q)
 if(key===100)return null
 const c=table.curves[key]
 if(!c)throw new RangeError('no tabulated curve for randomization rate '+q)
 return c
}
function lookup(values,n){
 const g=noiseGrid
 if(n<g[0])return 0
 if(n>=g.at(-1))return values.at(-1)
 let lo=0,hi=g.length-1
 while(hi-lo>1){const mid=(lo+hi)>>1;if(g[mid]<=n)lo=mid;else hi=mid}
 // A left-grid lookup is a conservative bound by monotonicity.
 return values[lo]
}
const zero={mean:0,p10:0,p50:0,p90:0}
// Guaranteed success averaged over all genomes, plus the 10th/50th/90th
// percentile genome, after n reads at randomization rate q.
export function guarantee(reads,q){
 if(reads<0)throw new RangeError('number of reads must be nonnegative')
 const c=curve(q)
 if(!c)return zero
 return {mean:lookup(c.mean,reads),p10:lookup(c.p10,reads),p50:lookup(c.p50,reads),p90:lookup(c.p90,reads)}
}
// The mathematical limiting guarantee is 1 at every q<1; the finite
// table is rounded down and may approach but not attain it.
export const plateau=q=>curve(q)?1:0
// First tabulated read count at which the average bound reaches fraction.
export function readsForPlateau(q,fraction=.99){
 const c=curve(q)
 if(!c||c.mean.at(-1)<=0)return null
 const target=fraction
 const i=c.mean.findIndex(v=>v>=target)
 return i<0?null:noiseGrid[i]
}
