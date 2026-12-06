import { readAt, sequencingGenome } from './assembly-model.mjs'

// An illustrative sample of real circular windows, including duplicates.
// Selected rows appear at three separated positions in the read cloud.
const starts = [5,0,7,4,3,6,0,1,4,2,7,5,1,6,2,3]
export const cloud = starts.map((start,id)=>({id,word:readAt(sequencingGenome,3,start)}))
export const selected = [1,7,14]
export const fragment = 'ACGTA'

// Shared geometry on both consecutive slides.
export const scattered = [
  [62,34,-13],[177,47,8],[302,28,-9],[365,82,14],
  [104,94,11],[245,91,-13],[45,145,-7],[154,151,-14],
  [323,142,7],[235,164,11],[66,205,12],[176,218,-8],
  [287,211,-10],[368,237,12],[106,258,-4],[230,265,5]
]
export function cloudTransform(id){
  const [x,y,angle]=scattered[id]
  return 'translate('+x+'px,'+y+'px) rotate('+angle+'deg) scale(.88) translate(-40px,-14px)'
}
// The same six reads can be locally paired in two ways across ACG.
export const repeatAlignments = [
  [[2,1,7],[4,8,0]],
  [[2,1,0],[4,8,7]],
]
export const repeatSelected = repeatAlignments[0].flat()
export const spellAlignment = ids => ids.map(i=>cloud[i].word).reduce((a,b)=>a+b.at(-1))
export const arrangements = repeatAlignments.map(rows=>rows.map(spellAlignment))
export const shortReads = repeatSelected.map(i=>cloud[i].word)
export const contextWindows = contexts => contexts.flatMap(s=>Array.from({length:s.length-2},(_,i)=>s.slice(i,i+3))).sort()
export const bridgeRead = 'AACGT'
