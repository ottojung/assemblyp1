// Generates lib/bio-noise-bound-table.json: the proven Hellinger guarantee
// (paper, Corollary "Exponential exact-ML recovery") evaluated for EVERY
// circular genome of length 8 (read length 3, uniform randomization q).
// For a true genome S:   success(n) >= 1 - sum_{D != S} rho(p_S, p_D)^n
// where rho is the Hellinger affinity of the noisy read laws and D runs over
// all other circular genomes of the same length (up to rotation).
// Usage: node gen-noise-bound-table.mjs q1 q2 ...   (prints JSON to stdout)
import {alphabet,spectrum} from '../lib/assembly-model.mjs'

const LENGTH=8,READ=3
const words=Array.from({length:READ},()=>alphabet).reduce((a,b)=>a.flatMap(x=>b.map(y=>x+y)),[''])
const wordIndex=new Map(words.map((w,i)=>[w,i]))
const canonical=g=>[...g].map((_,i)=>g.slice(i)+g.slice(0,i)).sort()[0]
const orbit=new Map()
;(function visit(g){
 if(g.length===LENGTH){const c=canonical(g);orbit.set(c,(orbit.get(c)||0)+1);return}
 for(const b of alphabet)visit(g+b)
})('')
const classes=[...orbit.keys()]
const weights=classes.map(c=>orbit.get(c))          // strings per rotation class
const totalWeight=weights.reduce((a,b)=>a+b,0)
const sparse=classes.map(c=>Object.entries(spectrum(c,READ)).map(([w,k])=>[wordIndex.get(w),k/LENGTH]))
const W=words.length

// n grid: every integer up to 200, then 40 points per decade up to 1e9.
const grid=[];for(let n=1;n<=200;n++)grid.push(n)
for(let e=Math.log10(200);e<9+1e-9;e+=1/40){const n=Math.round(10**e);if(n>grid.at(-1))grid.push(n)}

function curves(q){
 const e=3*q/4
 const K=words.map(x=>words.map(y=>[...x].reduce((v,a,i)=>v*(a===y[i]?1-e:e/3),1)))
 const root=sparse.map(sp=>{
  const out=new Float64Array(W)
  for(const [x,p] of sp)for(let y=0;y<W;y++)out[y]+=p*K[x][y]
  for(let y=0;y<W;y++)out[y]=Math.sqrt(out[y])
  return out
 })
 const N=classes.length,G=grid.length
 const success=Array.from({length:G},()=>new Float64Array(N))
 const logRho=new Float64Array(N-1)
 for(let s=0;s<N;s++){
  let k=0
  for(let d=0;d<N;d++){
   if(d===s)continue
   let rho=0
   for(let y=0;y<W;y++)rho+=root[s][y]*root[d][y]
   logRho[k++]=Math.log(Math.min(rho,1))
  }
  const sorted=Float64Array.from(logRho).sort().reverse()   // largest rho first
  for(let i=0;i<G;i++){
   const n=grid[i];let total=0
   for(let j=0;j<sorted.length;j++){
    const t=n*sorted[j]
    if(t<-34)break
    total+=Math.exp(t)
    if(total>=1)break
   }
   success[i][s]=Math.max(0,1-total)
  }
 }
 const order=Array.from({length:N},(_,i)=>i)
 const stat=(vals)=>{
  const mean=order.reduce((a,i)=>a+vals[i]*weights[i],0)/totalWeight
  const idx=[...order].sort((a,b)=>vals[a]-vals[b])
  const quant=f=>{let acc=0;for(const i of idx){acc+=weights[i];if(acc>=f*totalWeight)return vals[i]}return vals[idx.at(-1)]}
  return [mean,quant(.1),quant(.5),quant(.9)]
 }
 const rows=success.map(stat)
 const r=x=>Math.round(x*1e5)/1e5
 return {q,mean:rows.map(v=>r(v[0])),p10:rows.map(v=>r(v[1])),p50:rows.map(v=>r(v[2])),p90:rows.map(v=>r(v[3]))}
}
const qs=process.argv.slice(2).map(Number)
console.log(JSON.stringify({grid,classes:classes.length,results:qs.map(curves)}))
