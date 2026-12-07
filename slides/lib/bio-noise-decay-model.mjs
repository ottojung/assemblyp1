// Schematic teaching curve, not a measured finite-sample ML success law.
// The theorem supplies exponential convergence at every fixed q<1,
// but the actual rate and small-sample probability depend on the genome.
export const illustrativeCleanExponent = 0.025
export const illustrativeExponent = q => {
 if(q<0||q>1)throw new RangeError('randomization rate must be between 0 and 1')
 return illustrativeCleanExponent*(1-q)**2
}
export const illustrativeSuccess = (reads,q) => {
 if(reads<0)throw new RangeError('number of reads must be nonnegative')
 return -Math.expm1(-illustrativeExponent(q)*reads)
}
export const illustrativeReadsForNinety = q =>
 q===1 ? null : Math.ceil(Math.log(10)/illustrativeExponent(q))
