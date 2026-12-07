// Visual-only placement for an unordered pile of sequencing reads.
// Every draw is stochastic, with soft repulsion from earlier capsules.
// A soft probability weight (rather than rejection) keeps overlap possible.
import {rng} from './assembly-model.mjs'

export function cloudOverlap(placed,pose){
  return placed.reduce((sum,previous)=>{
    // The backed three-base read is roughly 68x30 units after scaling;
    // this Gaussian favors breathing room even before the cards touch.
    const dx=(pose.x-previous.x)/48
    const dy=(pose.y-previous.y)/31
    return sum+Math.exp(-.5*(dx*dx+dy*dy))
  },0)
}
export function weightedCloudPose(placed,id,candidates=40){
  const seed=(Math.imul(id>>>0,0x9e3779b1)^0xb5297a4d)>>>0
  const random=rng(seed)
  let cumulative=0,chosen=null
  for(let i=0;i<candidates;i++){
    const theta=2*Math.PI*random()
    const radius=Math.sqrt(random())
    const pose={
      x:210+110*radius*Math.cos(theta),
      y:145+68*radius*Math.sin(theta),
      angle:48*random()-24
    }
    // Exponential weights give open locations a strong preference,
    // but never a probability of exactly zero.
    const weight=Math.exp(-Math.min(25,5*cloudOverlap(placed,pose)))
    cumulative+=weight
    if(random()*cumulative<weight)chosen=pose
  }
  return chosen
}
