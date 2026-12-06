import { readAt, sequencingGenome } from './assembly-model.mjs'

// An illustrative sample of real circular windows, including duplicates.
// Selected rows appear at three separated positions in the read cloud.
const starts = [5,0,7,4,3,6,0,1,4,2,7,5,1,6,2,3]
export const cloud = starts.map((start,id)=>({id,word:readAt(sequencingGenome,3,start)}))
export const selected = [1,7,14]
export const fragment = 'ACGTA'

// Two possible local pairings of the same four short reads. These are
// local contexts, not claims about two complete circular genomes.
export const shortReads = ['CAA','TAA','AAG','AAC']
export const arrangements = [['CAAG','TAAC'],['CAAC','TAAG']]
export const bridgeRead = 'CAAG'
export const contextWindows = contexts => contexts.flatMap(s=>[s.slice(0,3),s.slice(1,4)]).sort()
