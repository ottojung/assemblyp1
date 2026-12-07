<script setup>
import { ref } from 'vue'
import { useBioSteps } from '../lib/bio-autoplay.mjs'
import { pacing } from '../lib/bio-pacing.mjs'
import { colors, sequencingGenome } from '../lib/assembly-model.mjs'
import { cloud, cloudTransform, repeatSelected, repeatAlignments } from '../lib/bio-overlap-model.mjs'
// 0 genome, 1 repeats highlighted, 2 genome slides left, 3 read cloud appears,
// 4 reads on the repeat picked out, 5 two possible stackings of reads
const phase=ref(0)
const {playing,toggle,next,reset}=useBioSteps(phase,5,{...pacing.bridge,loop:false})
const captions=[
  'Here is a genome. Look for a stretch that appears twice.',
  'The same three bases, ACG, appear twice, in different surroundings.',
  'Sequencing will cut this genome into short reads.',
  'Sequencing gives us a cloud of short reads from it.',
  'Only these six reads sit on the repeat. None is long enough to reach across it.',
  'Both fit the overlaps, but only one is in the genome. Overlaps alone cannot tell which.'
]
// Genome as a ring of bases; the repeat ACG covers bases 0-2 and 4-6.
// Drawn like the genome on 'Our controlled experiment' (BioCircle), then moved into place.
const cx=145, cy=145, R=104
const angle=i=>(-90+i*45)*Math.PI/180
const ring=[...sequencingGenome].map((base,i)=>({base,x:cx+R*Math.cos(angle(i)),y:cy+R*Math.sin(angle(i))}))
const arc=(a,b)=>'M'+ring[a].x+' '+ring[a].y+' A '+R+' '+R+' 0 0 1 '+ring[b].x+' '+ring[b].y
const repeatArcs=[arc(0,2),arc(4,6)]
const repeatLabels=[1,5].map(i=>({x:cx+(R+52)*Math.cos(angle(i)),y:cy+(R+52)*Math.sin(angle(i))+5}))
// Two stackings of three reads: AAC, ACG, then CGT (spells AACGT) or CGA (spells AACGA).
const stackings=[repeatAlignments[0][0],repeatAlignments[1][0]]
const copyIds=stackings[1].filter(id=>stackings[0].includes(id))
const spelled=stackings.map(ids=>ids.map(i=>cloud[i].word).reduce((a,b)=>a+b.at(-1)))
// Same style as the overlap slide: reads stacked at 1.43x, a bar, then lettered squares.
const stackX=side=>375+side*245
const stackPos=(side,row)=>'translate('+(stackX(side)+row*40)+'px,'+(14+row*54)+'px) scale(1.43)'
function transform(id,copy=false){
  if(phase.value<5)return 'translate(380px,0px) '+cloudTransform(id)
  const side=copy?1:(stackings[0].includes(id)?0:1)
  return stackPos(side,stackings[side].indexOf(id))
}
function hidden(id){
  if(phase.value<3)return true
  if(phase.value===4)return false
  if(phase.value<5)return false
  return !stackings.flat().includes(id)
}
</script>
<template>
<section class="repeat-demo" :data-phase="phase">
  <svg viewBox="0 0 830 290" role="img" :aria-label="captions[phase]">
    <g class="ring" :style="{transform:phase>=2?'translateX(-245px)':'translateX(0px)',opacity:1}">
      <g transform="translate(270 -7)">
        <circle cx="145" cy="145" r="104" fill="none" stroke="#486177" stroke-width="2" stroke-dasharray="4 5"/>
        <path d="M 208 62 A 104 104 0 0 1 244 113" stroke="#9aafc2" stroke-width="2" fill="none"/>
        <path d="M 235 106 L 244 113 L 246 102" stroke="#9aafc2" stroke-width="2" fill="none"/>
        <g class="fade" :opacity="phase>=1?1:0">
          <path v-for="(d,i) in repeatArcs" :key="'arc'+i" :d="d" class="repeat-arc"/>
          <text v-for="(t,i) in repeatLabels" :key="'lab'+i" :x="t.x" :y="t.y" class="repeat-label">repeat</text>
        </g>
        <g v-for="(b,i) in ring" :key="'g'+i" :transform="'translate('+b.x+' '+b.y+')'">
          <circle r="24" fill="#13283a"/>
          <circle r="19" :fill="colors[b.base]"/>
          <text y="6" text-anchor="middle" style="font-size:19px;font-family:Arial,sans-serif" font-weight="750" fill="#102334">{{b.base}}</text>
        </g>
      </g>
    </g>
    <g v-for="r in cloud" :key="'source'+r.id" :class="['read',{picked:repeatSelected.includes(r.id)&&phase===4,dim:!repeatSelected.includes(r.id)&&phase===4,vanished:hidden(r.id)||(!repeatSelected.includes(r.id)&&phase>=4)}]" :style="{transform:transform(r.id)}">
      <rect x="-6" y="-6" width="93" height="40" rx="9" class="read-back"/>
      <rect x="-6" y="-6" width="93" height="40" rx="9" class="selection" fill="none" stroke="#f4bf66" stroke-width="1.8"/>
      <g v-for="(base,i) in r.word" :key="i">
        <circle :cx="i*28+12.5" cy="14" r="12.5" :fill="colors[base]"/>
        <text :x="i*28+12.5" y="20" class="base">{{base}}</text>
      </g>
    </g>
    <g v-for="id in repeatSelected" :key="'copy'+id" :class="['read',{vanished:phase<5||!copyIds.includes(id)}]" :style="{transform:transform(id,true)}">
      <rect x="-6" y="-6" width="93" height="40" rx="9" class="read-back"/>
      <g v-for="(base,i) in cloud[id].word" :key="i">
        <circle :cx="i*28+12.5" cy="14" r="12.5" :fill="colors[base]"/>
        <text :x="i*28+12.5" y="20" class="base">{{base}}</text>
      </g>
    </g>
    <g v-for="(word,side) in spelled" :key="'word'+side" class="fade" :opacity="phase>=5?1:0">
      <path :d="'M'+stackX(side)+' 186H'+(stackX(side)+196)" stroke="#7891a7" stroke-width="1.5"/>
      <g v-for="(base,i) in word" :key="i">
        <rect :x="stackX(side)+i*40" y="198" width="36" height="34" rx="5" :fill="colors[base]"/>
        <text :x="stackX(side)+18+i*40" y="222" class="assembled-base">{{base}}</text>
      </g>
      <text :x="stackX(side)+98" y="258" text-anchor="middle" :class="['verdict',side===0?'right':'wrong']">{{side===0?'✓ in the genome':'✗ not in the genome'}}</text>
    </g>
    <text x="605" y="130" text-anchor="middle" class="or fade" :opacity="phase>=5?1:0">or</text>
  </svg>
  <div class="anim-dock">
  <p class="caption">{{captions[phase]}}</p>
  <div class="actions"><button @click="toggle">{{playing?'Pause animation':'Play animation'}}</button><button @click="next" :disabled="phase===5">Next step</button><button @click="reset">Reset</button></div>
  </div>
</section>
</template>
<style scoped>
.repeat-demo{text-align:center}.repeat-demo svg{width:100%;height:290px;display:block}
.base{font:700 17px ui-monospace,monospace;fill:#102334;text-anchor:middle}
.assembled-base{font:700 23px ui-monospace,monospace;fill:#102334;text-anchor:middle}
.verdict{font:700 16px Arial,sans-serif}.verdict.right{fill:#48d3ae}.verdict.wrong{fill:#ff8a80}
.or{font:700 19px Arial,sans-serif;fill:#a9bed0}
.ring{transition:transform 1.5s ease-in-out,opacity .6s}
.repeat-arc{fill:none;stroke:#f4bf66;stroke-opacity:.38;stroke-width:52;stroke-linecap:round}
.repeat-label{font:700 17px Arial,sans-serif;fill:#f4bf66;text-anchor:middle}
.read-back{fill:#f7fbff;stroke:#d2dfe7;stroke-width:1.5}
.read{transition:transform 1.5s ease-in-out,opacity .55s;transform-origin:0 0}.dim{opacity:.35}.vanished{opacity:0}.selection{opacity:0;transition:opacity .3s}.picked .selection{opacity:1}.fade{transition:opacity .6s}
.caption{font-size:19px;color:#eaf1f8;min-height:29px;margin:1px 0 9px!important}.actions{display:flex;justify-content:center;gap:10px}button{background:#20394e;color:#f0f6fc;border:1px solid #526d82;border-radius:7px;padding:7px 13px;font-size:15px}button:disabled{opacity:.45}
@media(prefers-reduced-motion:reduce){.read,.selection,.fade,.ring{transition:none}}
</style>
