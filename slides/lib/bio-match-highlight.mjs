// Shared visual vocabulary for all compatible read occurrences (not individual sampling).
export const matchColor='#b6df72'
export const matchOpacity=.38

// A clockwise circular span from the first nucleotide center to the last.
export function matchArc(cx,cy,r,n,start,length){
  const point=i=>[cx+r*Math.sin(i*2*Math.PI/n),cy-r*Math.cos(i*2*Math.PI/n)]
  const a=point(start)
  if(length<=1)return 'M '+a.join(' ')+' l .001 0'
  const b=point(start+length-1)
  return 'M '+a.join(' ')+' A '+r+' '+r+' 0 '+(length-1>n/2?1:0)+' 1 '+b.join(' ')
}

let overlayId=0
// The source genome is already drawn. Mask its nucleotide discs so the SVG
// band has the same appearance as a background path behind SVG nucleotides.
export function mountMatchHighlight(host,starts,length,n){
  const ns='http://www.w3.org/2000/svg'
  const make=(name,attrs,parent)=>{
    const el=document.createElementNS(ns,name)
    for(const [key,value] of Object.entries(attrs))el.setAttribute(key,String(value))
    parent?.appendChild(el)
    return el
  }
  const svg=make('svg',{viewBox:'0 0 560 310','aria-hidden':'true','data-match-highlight':'true'},host)
  Object.assign(svg.style,{position:'absolute',inset:'0',width:'100%',height:'100%',pointerEvents:'none'})
  const id='bio-match-mask-'+(++overlayId)
  const defs=make('defs',{},svg)
  const mask=make('mask',{id,maskUnits:'userSpaceOnUse',x:0,y:0,width:560,height:310},defs)
  make('rect',{width:560,height:310,fill:'white'},mask)
  for(let i=0;i<n;i++){
    const a=i*2*Math.PI/n
    make('circle',{cx:145+87.5*Math.sin(a),cy:132-87.5*Math.cos(a),r:20.5,fill:'black'},mask)
  }
  const group=make('g',{opacity:matchOpacity,mask:'url(#'+id+')',fill:'none',stroke:matchColor,'stroke-width':51,'stroke-linecap':'round'},svg)
  for(const start of starts)make('path',{d:matchArc(145,132,87.5,n,start,length)},group)
  return svg
}
