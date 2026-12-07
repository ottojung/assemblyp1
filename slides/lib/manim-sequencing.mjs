// The renderer consumes the actual simulation record. It never samples DNA itself.
import { Scene, Circle, Line, Text, Shift, FadeIn, FadeOut, Create, Arrow } from 'manim-web'
import { colors, matchingStarts } from './assembly-model.mjs'
import { pacing } from './bio-pacing.mjs'
import { createGenomeLens } from './bio-genome-lens.mjs'

const BG='#102334', muted='#a9bed0', white='#eaf1f8', gold='#f4bf66'
export function makeSequencingScene(container, genome, {reducedMotion=false, onChoices=()=>{}, onScanned=()=>{}, onHandoff=async()=>{}}={}) {
  const scene=new Scene(container,{width:560,height:310,frameWidth:11.2,frameHeight:6.2,backgroundColor:BG,pixelRatio:1.5,targetFps:45})
  const point=i=>{
    const angle=Math.PI/2-2*Math.PI*i/genome.length
    return [-2.7+1.75*Math.cos(angle),.46+1.75*Math.sin(angle),0]
  }
  const label=(text,x,y,fontSize=18,color=white)=>new Text({text,fontSize,fontFamily:'Arial, sans-serif',fontWeight:'bold',color}).moveTo([x,y,0])
  const tile=(base,p,r=.34)=>[
    new Circle({radius:r,color:colors[base],fillOpacity:1,strokeWidth:1}).moveTo(p),
    label(base,p[0],p[1],23,BG),
  ]
  const ring=new Circle({radius:1.75,color:'#486177',strokeWidth:3}).moveTo([-2.7,.46,0])
  const dots=[...genome].flatMap((b,i)=>tile(b,point(i),.39))
  // Shared DOM headings align the three columns in both WebGL and fallback.
  scene.add(ring,...dots)
  scene.render()
  let transient=[],lensView=null,generation=0,disposed=false,busy=false
  function clear(){
    lensView?.dispose();lensView=null
    if(transient.length){
      scene.remove(...transient)
      // These objects are never reused; release their GPU allocations between reads.
      for(const item of transient)item.dispose()
      transient=[]
    }
    scene.render()
  }
  async function show(record){
    if(disposed||busy)return false
    clear()
    if(!record)return true
    busy=true
    const token=++generation
    const valid=()=>!disposed&&token===generation
    const baseTransferDuration=reducedMotion?.001:pacing.extraction/3
    try {
      const indices=[...record.clean].map((_,i)=>(record.start+i)%genome.length)
      // Scanned bases remain unmarked on the source; the growing read
      // column already records exactly which nucleotides were sampled.
      // A lens over a magnified copy of the full genome. Its content stays
      // visible during travel, including between nucleotide centers.
      const pixels=p=>[280+p[0]*50,155-p[1]*50]
      lensView=createGenomeLens(container,genome,{
        width:560,height:310,center:[145,132],radius:87.5,
        positions:[...genome].map((_,i)=>pixels(point(i))),
        baseRadius:19.5,lensRadius:40,zoom:1.85
      })
      lensView.setPosition(600,-45)
      // A mistaken base already looks wrong in the lens while it travels there.
      // The lens perceives the whole read, mistakes included, from the start.
      record.noisy&&[...record.clean].forEach((_,i)=>{
        if(record.observed[i]!==record.clean[i])lensView.previewMisread(indices[i],record.observed[i])
      })
      const first=pixels(point(indices[0]))
      await lensView.moveTo(...first,reducedMotion?.001:pacing.magnifierArrival+pacing.magnifierStep)
      if(!valid())return false
      // Both sequencing and likelihood use one DOM read capsule. The
      // capsule's three empty circles fill as the magnifying glass scans.
      for(const [scanIndex,index] of indices.entries()){
        const target=point(index)
        if(scanIndex>0){
          await lensView.moveTo(...pixels(target),reducedMotion?.001:pacing.magnifierStep)
          if(!valid())return false
        }
        const misread=record.noisy&&record.observed[scanIndex]!==record.clean[scanIndex]
        if(misread){
          lensView.showMisread(index,record.observed[scanIndex])
          if(!reducedMotion)await scene.wait(pacing.misreadHold)
          if(!valid())return false
        }
        onScanned(record.id,scanIndex+1)
        if(!reducedMotion)await scene.wait(baseTransferDuration)
        if(!valid())return false
        if(!reducedMotion)await scene.wait(pacing.magnifierHold)
        if(!valid())return false
        lensView.clearMisread()
      }
      // Lens exit and complete-capsule transfer begin together, rather
      // than waiting for the lens to disappear before moving the read.
      const lensExit=lensView.moveTo(-300,700,reducedMotion?.001:pacing.magnifierExit*1.6)
      const handoff=onHandoff(record)
      await Promise.all([lensExit,handoff])
      if(!valid())return false
      lensView.dispose();lensView=null
      if(record.likelihood){
        // The read has landed, but its probability is not yet assigned.
        // Highlight every compatible origin, not just the sampled origin.
        const starts=matchingStarts(genome,record.observed)
        const matched=new Set(starts.flatMap(start=>[...record.observed].map((_,i)=>(start+i)%genome.length)))
        // Join adjacent highlighted bases so every occurrence reads as
        // a continuous span, including matches crossing the circular origin.
        const links=starts.flatMap(start=>Array.from({length:record.observed.length-1},(_,j)=>{
          const a=point((start+j)%genome.length), b=point((start+j+1)%genome.length)
          const d=Math.hypot(b[0]-a[0],b[1]-a[1]), t=.44/d
          return new Line({start:[a[0]+(b[0]-a[0])*t,a[1]+(b[1]-a[1])*t,0],end:[b[0]+(a[0]-b[0])*t,b[1]+(a[1]-b[1])*t,0],color:gold,strokeWidth:6})
        }))
        const outlines=[...matched].map(i=>new Circle({
          radius:.48,color:gold,strokeWidth:4
        }).moveTo(point(i)))
        const caption=label(starts.length+' matching read'+(starts.length===1?'':'s'),2.5,-.8,18,gold)
        const key=label('All matching bases highlighted',2.5,-1.43,13,muted)
        transient.push(...links,...outlines,caption,key)
        scene.add(...links,...outlines,caption,key)
        scene.render()
        onChoices(record.id,starts)
        if(!reducedMotion)await scene.wait(pacing.matchingStartsHold)
        if(!valid())return false
      }
      return valid()
    }finally{busy=false}
  }
  return {show,clear,dispose(){disposed=true;generation++;lensView?.dispose();lensView=null;scene.dispose()}}
}


// Three actual reads of ACGTA. Align their suffix/prefix overlaps.
export function makeOverlapScene(container,{reducedMotion=false}={}) {
  const scene=new Scene(container,{width:780,height:270,frameWidth:13,frameHeight:4.5,backgroundColor:BG,pixelRatio:1.5,targetFps:45})
  const reads=['ACG','CGT','GTA'], starts=[-4.3,-1.8,-3.5], aligned=[-4.3,-3.45,-2.6]
  const ys=[1.5,.65,-.2], spacing=.85
  const label=(text,p,fontSize=20,color=white)=>new Text({text,fontSize,fontFamily:'Arial, sans-serif',fontWeight:'bold',color}).moveTo(p)
  const tile=(b,x,y)=>[new Circle({radius:.32,color:colors[b],fillOpacity:1,strokeWidth:1}).moveTo([x,y,0]),label(b,[x,y,0],23,BG)]
  const rows=reads.map((read,j)=>[...read].flatMap((b,i)=>tile(b,starts[j]+spacing*i,ys[j])))
  const result=[...'ACGTA'].flatMap((b,i)=>tile(b,aligned[0]+spacing*i,-1.55))
  result.push(label('ASSEMBLED FRAGMENT',[2.5,-1.55,0],15,muted))
  const hint=label('Find matching ends',[2.7,.85,0],24,muted)
  const success=label('Two matching bases',[2.7,.85,0],24,gold)
  const success2=label('in each overlap',[2.7,.32,0],20,muted)
  scene.add(...rows.flat(),hint)
  scene.render()
  let disposed=false,revealed=false
  const duration=reducedMotion?.001:pacing.alignment
  async function show(value){
    if(disposed||value===revealed)return
    const direction=value?1:-1
    if(!value){scene.remove(...result,success,success2);scene.add(hint)}
    await scene.play(...rows.flatMap((row,j)=>row.map(o=>new Shift(o,{direction:[direction*(aligned[j]-starts[j]),0,0],duration}))))
    if(disposed)return
    if(value){
      scene.remove(hint)
      await scene.play(...[...result,success,success2].map(o=>new FadeIn(o,{duration:reducedMotion?.001:pacing.assembledReveal})))
    }
    revealed=value
  }
  return {show,dispose(){disposed=true;scene.dispose()}}
}
