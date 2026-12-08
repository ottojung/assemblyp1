// A continuously magnified view of the *whole* circular genome.
// The moving circular clip reveals the enlarged ring and neighboring bases
// even halfway between nucleotide centers, instead of a blank lens.
import { colors } from './assembly-model.mjs'

const SVG='http://www.w3.org/2000/svg'
let nextId=0
function el(name,attrs={},parent){
  const node=document.createElementNS(SVG,name)
  for(const [key,value] of Object.entries(attrs))node.setAttribute(key,String(value))
  if(parent)parent.appendChild(node)
  return node
}
// Reuse the same vector artwork in the unmagnified source and optical view.
// SVG edges and letters remain sharp at any slide scale or device pixel ratio.
function drawGenome(parent,genome,{center,radius,positions,baseRadius}){
  el('circle',{cx:center[0],cy:center[1],r:radius,
    stroke:'#486177','stroke-width':2,fill:'none'},parent)
  positions.forEach(([x,y],i)=>{
    el('circle',{cx:x,cy:y,r:baseRadius,fill:colors[genome[i]]},parent)
    const letter=el('text',{x,y:y+baseRadius*.40,'text-anchor':'middle',
      'font-family':'Arial, sans-serif','font-weight':'750',
      'font-size':baseRadius*1.08,fill:'#102334'},parent)
    letter.textContent=genome[i]
  })
}

export function mountSourceGenome(host,genome,geometry){
  const {width,height}=geometry
  const svg=el('svg',{viewBox:`0 0 ${width} ${height}`,'aria-hidden':'true',
    'data-bio-source-genome':'true'},host)
  Object.assign(svg.style,{position:'absolute',inset:'0',width:'100%',
    height:'100%',pointerEvents:'none'})
  drawGenome(svg,genome,geometry)
  return svg
}

export function createGenomeLens(host,genome,{
  width,height,center,radius,positions,baseRadius,lensRadius,zoom=2.15
}){
  const previousPosition=host.style.position
  const changePosition=getComputedStyle(host).position==='static'
  if(changePosition)host.style.position='relative'
  const svg=el('svg',{viewBox:`0 0 ${width} ${height}`,width:'100%',height:'100%',
    'aria-hidden':'true'},host)
  Object.assign(svg.style,{position:'absolute',inset:'0',pointerEvents:'none',overflow:'visible',zIndex:'10'})
  const defs=el('defs',{},svg)
  const clipId='bio-genome-lens-'+(++nextId)
  const clip=el('clipPath',{id:clipId,clipPathUnits:'userSpaceOnUse'},defs)
  const aperture=el('circle',{r:lensRadius},clip)
  const revealed=el('g',{'clip-path':`url(#${clipId})`},svg)
  el('rect',{x:0,y:0,width,height,fill:'#102334'},revealed)
  const magnified=el('g',{},revealed)
  drawGenome(magnified,genome,{center,radius,positions,baseRadius})
  // Perceived substitutions exist only in the optical view. The true
  // genome beneath the lens stays unchanged. This is the sequencer reading
  // the wrong nucleotide, not a mutation of the source DNA.
  const misreads=new Map()
  const warning=el('g',{'data-bio-error-warning':'true',display:'none'},svg)
  // The optics remain the actual magnified DNA. Separate decorative layers
  // make the surrounding instrument read as glass, metal, and a real grip.
  const metalId='bio-lens-metal-'+nextId
  const metal=el('linearGradient',{id:metalId,x1:'0%',y1:'0%',x2:'90%',y2:'100%'},defs)
  for(const [offset,color] of [
    ['0%','#f8faff'],['24%','#a8c2d1'],['51%','#47697a'],
    ['71%','#efc97e'],['100%','#6a879a']
  ])el('stop',{offset,'stop-color':color},metal)
  const gripId='bio-lens-grip-'+nextId
  const grip=el('linearGradient',{id:gripId,x1:'0%',y1:'0%',x2:'100%',y2:'100%'},defs)
  for(const [offset,color] of [
    ['0%','#142e42'],['32%','#55788a'],['60%','#243f50'],['100%','#0a1c2b']
  ])el('stop',{offset,'stop-color':color},grip)
  const glassId='bio-lens-glass-'+nextId
  const glass=el('radialGradient',{id:glassId,cx:'27%',cy:'23%',r:'80%'},defs)
  el('stop',{offset:'0%','stop-color':'#f5fdff','stop-opacity':'.095'},glass)
  el('stop',{offset:'64%','stop-color':'#bce7f6','stop-opacity':'.025'},glass)
  el('stop',{offset:'100%','stop-color':'#e2f8ff','stop-opacity':'.14'},glass)

  // Build the stationary lens shape around (0,0), then translate the whole
  // instrument during scanning; clip and magnification follow the same center.
  const hardware=el('g',{'data-bio-lens':'instrument'},svg)
  el('line',{
    x1:lensRadius*.77,y1:lensRadius*.77,
    x2:lensRadius*1.84,y2:lensRadius*1.84,
    stroke:'#061724','stroke-width':18,'stroke-linecap':'round'
  },hardware)
  el('line',{
    x1:lensRadius*.77,y1:lensRadius*.77,
    x2:lensRadius*1.84,y2:lensRadius*1.84,
    stroke:`url(#${gripId})`,'stroke-width':14,'stroke-linecap':'round'
  },hardware)
  el('line',{
    x1:lensRadius*.82-2,y1:lensRadius*.82-2,
    x2:lensRadius*1.81-2,y2:lensRadius*1.81-2,
    stroke:'#e0eefa','stroke-width':2,'stroke-linecap':'round',opacity:'.55'
  },hardware)
  const collar=el('g',{transform:`translate(${lensRadius*.81} ${lensRadius*.81}) rotate(-45)`},hardware)
  el('rect',{x:-10,y:-9,width:20,height:18,rx:4,
    fill:`url(#${metalId})`,stroke:'#274254','stroke-width':1.5},collar)
  el('circle',{r:lensRadius+3.4,fill:'none',stroke:'#041723','stroke-width':8,opacity:'.67'},hardware)
  el('circle',{r:lensRadius+1.1,fill:'none',stroke:`url(#${metalId})`,'stroke-width':7},hardware)
  el('circle',{r:lensRadius-3.2,fill:'none',stroke:'#142e3d','stroke-width':2},hardware)
  el('circle',{r:lensRadius-5.0,fill:`url(#${glassId})`,stroke:'none'},hardware)
  // Reflections sit only on the lens surface and never replace the DNA.
  const arcR=lensRadius-5
  el('path',{d:`M ${-arcR*.84} ${-arcR*.44} A ${arcR} ${arcR} 0 0 1 ${arcR*.16} ${-arcR*.96}`,
    fill:'none',stroke:'#fbffff','stroke-width':2.6,'stroke-linecap':'round',opacity:'.76'},hardware)
  el('path',{d:`M ${arcR*.58} ${arcR*.76} A ${arcR} ${arcR} 0 0 1 ${arcR*.18} ${arcR*.97}`,
    fill:'none',stroke:'#fff1cd','stroke-width':1.7,'stroke-linecap':'round',opacity:'.55'},hardware)
  el('ellipse',{cx:-arcR*.43,cy:-arcR*.59,rx:5.5,ry:2.0,
    fill:'#ffffff',opacity:'.4',transform:'rotate(-40)'},hardware)
  // Render the badge above the chrome (the rim is appended after its group).
  svg.appendChild(warning)
  // Pin the warning over the upper-right edge of the glass, above the
  // chrome and lens contents. A little overlap makes the error unmistakable.
  const badge=el('g',{transform:`translate(${lensRadius*.82} ${-lensRadius*.82})`},warning)
  el('circle',{r:14,fill:'#fbbf56',stroke:'#612e12','stroke-width':2.2},badge)
  const mark=el('text',{x:0,y:9,'text-anchor':'middle',
    'font-family':'Arial, sans-serif','font-size':27,'font-weight':900,
    fill:'#572711'},badge)
  mark.textContent='!'
  let x=-100,y=-100,frame=0,disposed=false,finishMove=null
  // The sequencer's mistaken letter is placed in the magnified genome
  // before the lens travels to it, so the base looks wrong from the start.
  function previewMisread(index,observed){
    if(disposed||observed===genome[index]||misreads.has(index))return
    const [px,py]=positions[index]
    const group=el('g',{'data-bio-misread':'true'},magnified)
    el('circle',{cx:px,cy:py,r:baseRadius,fill:colors[observed]},group)
    const t=el('text',{x:px,y:py+baseRadius*.40,'text-anchor':'middle',
      'font-family':'Arial, sans-serif','font-weight':'750',
      'font-size':baseRadius*1.08,fill:'#102334'},group)
    t.textContent=observed
    misreads.set(index,group)
  }
  // The lens shows what the sequencer perceives for the whole read from the
  // moment it exists; the badge only flags the mistake once the lens is on it.
  function showMisread(index,observed){
    if(disposed)return
    previewMisread(index,observed)
    if(observed!==genome[index])warning.setAttribute('display','')
  }
  function clearMisread(){
    warning.setAttribute('display','none')
  }
  function setPosition(nx,ny){
    if(disposed)return
    x=nx;y=ny
    aperture.setAttribute('cx',x);aperture.setAttribute('cy',y)
    magnified.setAttribute('transform',
      `translate(${x} ${y}) scale(${zoom}) translate(${-x} ${-y})`)
    hardware.setAttribute('transform',`translate(${x} ${y})`)
    warning.setAttribute('transform',`translate(${x} ${y})`)
  }
  // Entry and exit are real translations, with no fade-to-blank.
  // Always settle canceled movement promises, including on hot reload.
  function cancelMove(){
    cancelAnimationFrame(frame);frame=0
    if(finishMove){const finish=finishMove;finishMove=null;finish()}
  }
  function moveTo(tx,ty,duration=0){
    cancelMove()
    if(disposed)return Promise.resolve()
    if(!duration){setPosition(tx,ty);return Promise.resolve()}
    const fromX=x,fromY=y,started=performance.now()
    return new Promise(resolve=>{
      finishMove=resolve
      const tick=now=>{
        if(disposed)return cancelMove()
        const p=Math.min(1,(now-started)/(duration*1000))
        const eased=p*p*(3-2*p)
        setPosition(fromX+(tx-fromX)*eased,fromY+(ty-fromY)*eased)
        if(p<1)frame=requestAnimationFrame(tick)
        else cancelMove()
      }
      frame=requestAnimationFrame(tick)
    })
  }
  return {setPosition,moveTo,previewMisread,showMisread,clearMisread,dispose(){
    disposed=true;cancelMove();svg.remove()
    if(changePosition)host.style.position=previousPosition
  }}
}
