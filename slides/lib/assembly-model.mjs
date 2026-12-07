// Small exact-model helpers shared by the biologists' visualizations.
// Circular, oriented reads; independent uniform starting positions.
export const alphabet = ['A', 'C', 'G', 'T']
export const colors = { A: '#48d3ae', C: '#6eafff', G: '#f4bf66', T: '#f190b4' }
export function readAt(genome, length, start) {
  return Array.from({ length }, (_, i) => genome[(start + i) % genome.length]).join('')
}
export function spectrum(genome, length) {
  const result = {}
  for (let i = 0; i < genome.length; i++) {
    const word = readAt(genome, length, i)
    result[word] = (result[word] || 0) + 1
  }
  return result
}
export function law(genome, length) {
  return Object.fromEntries(Object.entries(spectrum(genome, length)).map(([w,c]) => [w,c/genome.length]))
}
export function counts(words) {
  const result = {}
  for (const word of words) result[word] = (result[word] || 0) + 1
  return result
}
export function ratio(sample, truth, other, length) {
  const p = law(truth,length), q = law(other,length)
  return sample.reduce((r,w) => r * ((q[w] || 0) / p[w]),1)
}
export function rng(seed) {
  let state = seed >>> 0
  return () => {
    state = (Math.imul(state, 1664525) + 1013904223) >>> 0
    return state / 4294967296
  }
}
export function draws(genome, length, n, seed) {
  const next = rng(seed)
  return Array.from({length:n}, () => readAt(genome,length,Math.floor(next()*genome.length)))
}
export function noisyLaw(genome,length,e) {
  const words = Array.from({length},()=>alphabet).reduce((a,b)=>a.flatMap(x=>b.map(y=>x+y)),[''])
  const p = law(genome,length)
  return Object.fromEntries(words.map(y=>[y,Object.entries(p).reduce((sum,[x,prob])=>
    sum + prob * [...x].reduce((v,a,i)=>v*(a===y[i]?1-e:e/3),1),0)]))
}
// Presenter-friendly uniform-replacement parameterization. With probability
// q each reported base is redrawn uniformly from A/C/G/T, INCLUDING its
// original value. Thus the actual mismatch probability is 3q/4; this is
// exactly the old forced-substitution channel at epsilon = 3q/4.
// At q=1 every base is uniform and original information is erased.
export function replacementLaw(genome,length,q) {
  if(!(q>=0&&q<=1))throw new RangeError('randomization rate must be in [0,1]')
  return noisyLaw(genome,length,3*q/4)
}
// Probability that a length-2 reported read consists of equal bases.
export function matchingPairProbability(genome,q) {
  const distribution=replacementLaw(genome,2,q)
  return alphabet.reduce((sum,base)=>sum+distribution[base+base],0)
}
export function tv(p,q) {
  return Object.keys({...p,...q}).reduce((s,k)=>s+Math.abs((p[k]||0)-(q[k]||0)),0)/2
}
export const witness = { truth:'AAACCACC', other:'AAAACACC', length:3,
  // Ordered so the true genome leads for most of the sequencing and the
  // competitor overtakes it only on the last read (ratios .5 .25 .25 .25 .5 .5 1 2).
  reads:['ACC','CCA','AAC','CAC','AAA','CAA','AAA','AAA'] }

// Shared eight-base source for the clean and noisy sequencing demonstrations.
export const sequencingGenome = 'ACGTACGA'

// Four illustrative draws (with replacement), with two different read probabilities.
export const likelihoodStarts = [0,1,4,7]
export function likelihoodOfReads(genome,length,reads){
  const multiplicities=spectrum(genome,length)
  const numerator=reads.reduce((p,r)=>p*(multiplicities[r]||0),1)
  const denominator=genome.length**reads.length
  const gcd=(a,b)=>b===0?a:gcd(b,a%b)
  const divisor=gcd(numerator,denominator)
  return [numerator/divisor,denominator/divisor]
}

// Every circular start that can generate the observed read.
export function matchingStarts(genome, read) {
  return Array.from({length:genome.length},(_,i)=>i).filter(i=>readAt(genome,read.length,i)===read)
}
