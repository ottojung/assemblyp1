import { readAt, sequencingGenome } from './assembly-model.mjs'

// A directed overlap graph for the same eight-base example used earlier.
// Each edge represents a two-base suffix/prefix match between length-three reads.
// This is a conceptual graph illustration, not the exact NSG sparse-graph routine.
export const graphGenome=sequencingGenome
export const graphReadLength=3
export const graphReads=Array.from({length:graphGenome.length},(_,i)=>readAt(graphGenome,graphReadLength,i))
export const graphNodes=[...new Set(graphReads)]
export const graphEdges=graphNodes.flatMap(from=>graphNodes
  .filter(to=>from.slice(1)===to.slice(0,2))
  .map(to=>({from,to})))
export const graphWalk=[...graphReads,graphReads[0]]
