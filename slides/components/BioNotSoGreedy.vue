<script setup>
import { colors } from '../lib/assembly-model.mjs'
import { graphGenome, graphReads, graphNodes, graphEdges } from '../lib/bio-not-so-greedy-model.mjs'

const positions={
 ACG:[215,158],CGT:[330,67],GTA:[358,173],TAC:[320,278],
 CGA:[105,67],GAA:[73,173],AAC:[108,278]
}
const paths={
 'ACG-CGT':'M240 138 Q281 95 300 77',
 'CGT-GTA':'M353 82 Q380 117 369 150',
 'GTA-TAC':'M358 195 Q354 240 339 258',
 'TAC-ACG':'M291 277 Q255 237 227 181',
 'ACG-CGA':'M188 138 Q151 96 134 77',
 'CGA-GAA':'M83 83 Q57 113 65 150',
 'GAA-AAC':'M75 195 Q79 235 96 258',
 'AAC-ACG':'M138 277 Q171 233 201 181'
}
// Reads form a loose cloud (x%, y px, tilt), as on the sequencing slides.
const cloudPoses=[[30,6,-9],[72,20,7],[26,50,8],[70,76,-8],[34,104,-6],[74,132,9],[28,158,7],[66,186,-7]]
const readStyle=i=>{const [x,y,a]=cloudPoses[i%cloudPoses.length];return {left:x+'%',top:y+'px',transform:'translate(-50%,0) rotate('+a+'deg)'}}
const nodes=graphNodes.map(word=>({word,x:positions[word][0],y:positions[word][1]}))
const edges=graphEdges.map(({from,to})=>({
 from,to,path:paths[from+'-'+to],left:['CGA','GAA','AAC'].includes(to)
}))
</script>

<template>
<section class="not-so-greedy">
 <div class="stages">
  <div class="stage reads-stage">
   <h3>Sequencing reads</h3>
   <div class="read-grid">
    <div v-for="(word,i) in graphReads" :key="i" class="read" :style="readStyle(i)">
     <span v-for="(base,j) in word" :key="j" class="base" :style="{background:colors[base]}">{{base}}</span>
    </div>
   </div>
   <div class="minor">Eight reads, with a repeat</div>
  </div>

  <div class="arrow" aria-hidden="true">→</div>

  <div class="stage graph-stage">
   <h3>Directed overlap graph</h3>
   <svg viewBox="0 0 430 327" role="img" aria-label="Directed overlap graph with seven distinct three-base read nodes and eight arrows. ACG branches toward CGT and CGA, forming two connected directed cycles.">
    <defs>
     <marker id="nsg-arrow-teal" viewBox="0 0 12 12" refX="10" refY="6" markerWidth="5" markerHeight="5" orient="auto">
      <path d="M1 1 L11 6 L1 11 Z" fill="#48d3ae"/>
     </marker>
     <marker id="nsg-arrow-blue" viewBox="0 0 12 12" refX="10" refY="6" markerWidth="5" markerHeight="5" orient="auto">
      <path d="M1 1 L11 6 L1 11 Z" fill="#6eafff"/>
     </marker>
    </defs>
    <path v-for="edge in edges" :key="edge.from+'-'+edge.to" :d="edge.path" fill="none"
      :stroke="edge.left?'#6eafff':'#48d3ae'" stroke-width="3" stroke-linecap="round"
      :marker-end="edge.left?'url(#nsg-arrow-blue)':'url(#nsg-arrow-teal)'"/>
    <g v-for="node in nodes" :key="node.word" :transform="'translate('+node.x+' '+node.y+')'">
     <rect x="-30" y="-19" width="60" height="38" rx="9" fill="#f7fbff"
       :stroke="node.word==='ACG'?'#f4bf66':'#d2dfe7'" :stroke-width="node.word==='ACG'?3:1.6"/>
     <g v-for="(base,j) in node.word" :key="j">
       <circle :cx="-18+j*18" r="8.5" :fill="colors[base]"/>
       <text :x="-18+j*18" y="5" text-anchor="middle" class="node-label">{{base}}</text>
     </g>
    </g>
   </svg>
   <div class="minor">Arrows join matching two-base overlaps</div>
  </div>

  <div class="arrow" aria-hidden="true">→</div>

  <div class="stage genome-stage">
   <h3>Reconstructed genome</h3>
   <BioCircle :genome="graphGenome" label="One solution"/>
   <div class="genome-string">{{graphGenome}}</div>
  </div>
 </div>
 <p class="takeaway">Not-So-Greedy turns assembly into a <strong>graph problem</strong>.</p>
</section>
</template>

<style scoped>
.not-so-greedy{text-align:center}
.stages{display:grid;grid-template-columns:minmax(0,.9fr) 22px minmax(0,1.85fr) 22px minmax(0,.95fr);gap:8px;align-items:center}
.stage{min-width:0;height:340px;padding:9px 7px;background:#1c3548;border:1px solid #3a5369;border-top:3px solid #48d3ae;border-radius:10px}
.stage h3{font:700 18px Arial,sans-serif;color:#eaf1f8;margin:0 0 9px}
.arrow{font-size:27px;color:#48d3ae}
.read-grid{position:relative;height:222px;margin:18px 0 20px}
.read-grid .read{position:absolute}
.read{display:flex;gap:2px;padding:4px 5px;background:#f7fbff;
 border:1.5px solid #d2dfe7;border-radius:9px;box-shadow:0 2px 3px #091b2b55}
.base{width:25px;height:25px;border-radius:50%;color:#102334;display:grid;place-items:center;font:750 17px Arial,sans-serif}
.graph-stage svg{display:block;width:100%;height:258px}
.node-label{font:700 14px ui-monospace,monospace;fill:#102334}
.minor{font:500 13px Arial,sans-serif;color:#a9bed0;line-height:1.35}
.genome-stage :deep(svg){width:100%;height:224px;display:block}
.genome-string{font:700 17px ui-monospace,monospace;color:#eaf1f8;margin-top:0}
.takeaway{font-size:23px;color:#eaf1f8;margin:20px 0 0!important}
.takeaway strong{color:#f4bf66}
</style>
