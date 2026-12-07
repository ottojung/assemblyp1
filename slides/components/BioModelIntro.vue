<script setup>
import { sequencingGenome } from '../lib/assembly-model.mjs'
defineProps({likelihood:Boolean})
</script>
<template>
<section class="model-intro" :class="{likelihood}">
  <div class="diagram">
    <BioCircle :genome="likelihood?'AAAC':sequencingGenome" :start="likelihood?0:-1" :length="likelihood?2:0" :label="'Candidate'" :show-label="likelihood"/>
    <div v-if="likelihood" class="diagram-caption">Four equally likely start positions</div>
  </div>
  <div v-if="likelihood" class="explanation">
    <div class="prob" v-for="[word,frequency] in [['AA','2 / 4'],['AC','1 / 4'],['CA','1 / 4']]" :key="word"><BioBases :sequence="word" :size="38"/><strong>{{frequency}}</strong><span>possible starts</span></div>
    <div class="result">P(AA then AC) = ½ × ¼ = <strong>⅛</strong></div>
  </div>
  <div v-else class="explanation">
    <div class="assumption" v-for="[n,title,detail] in [['01','One circular genome','Known genome length; rotations are equivalent.'],['02','Same read length','The orientation is known.'],['03','Uniform random starts','Independent draws, with replacement.'],['04','No sequencing errors','We will relax this assumption later.']]" :key="n"><span class="number">{{n}}</span><div><strong>{{title}}</strong><small>{{detail}}</small></div></div>
  </div>
  <div v-if="!likelihood" class="scale">
    <div class="scale-card" v-for="[title,real,here] in [['Genome size','About 10,000 bases','8 bases'],['Read length','About 150 bases','3 bases']]" :key="title">
      <strong>{{title}}</strong>
      <div class="scale-row"><span>Real data</span><b>{{real}}</b></div>
      <div class="scale-row"><span>This talk</span><b class="here">{{here}}</b></div>
    </div>
  </div>
</section>
</template>
<style scoped>
.model-intro{display:grid;grid-template-columns: minmax(0,1fr) minmax(0,1.45fr);gap:40px;align-items:center;margin-top:18px}
.diagram{text-align:center}.diagram :deep(svg){height:290px;width:100%;display:block}.diagram-caption{font-size:17px;color:#a9bed0}
.explanation{display:grid;gap:12px}.assumption{display:flex;gap:15px;align-items:center;padding:10px 0;border-bottom:1px solid #395367}
.number{color:#48d3ae;font-size:18px;font-weight:700}.assumption strong{font-size:23px;color:#edf5fa;display:block;line-height:1.2}.assumption small{display:block;font-size:16px;color:#a9bed0;margin-top:4px}
.prob{display:grid;grid-template-columns:95px 85px 1fr;align-items:center;gap:10px;padding:10px 0;border-bottom:1px solid #395367}.prob strong{font-size:26px}.prob>span:last-child{font-size:18px;color:#a9bed0}
.model-intro:not(.likelihood){margin-top:6px;gap:14px 40px}
.model-intro:not(.likelihood) .diagram :deep(svg){height:236px}
.model-intro:not(.likelihood) .explanation{gap:4px}
.model-intro:not(.likelihood) .assumption{padding:6px 0}
.scale{grid-column:1/-1;display:grid;grid-template-columns:1fr 1fr;gap:20px}
.scale-card{padding:10px 18px 14px;background:#1c3548;border:1px solid #3a5369;border-top:3px solid #48d3ae;border-radius:10px;text-align:left}
.scale-card>strong{display:block;font-size:20px;color:#edf5fa;margin-bottom:6px}
.scale-row{display:flex;gap:14px;align-items:baseline;padding:3px 0}.scale-row span{width:90px;font-size:16px;color:#a9bed0}.scale-row b{font-size:21px;color:#edf5fa}.scale-row b.here{color:#f4bf66}
.result{font-size:23px;margin-top:8px;padding:12px 15px;background:#1c3548;border-radius:8px}
</style>
