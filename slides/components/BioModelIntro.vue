<script setup>
import { sequencingGenome } from '../lib/assembly-model.mjs'
defineProps({likelihood:Boolean})
</script>
<template>
<section class="model-intro" :class="{likelihood}">
  <div class="diagram">
    <BioCircle :genome="likelihood?'AAAC':sequencingGenome" :start="likelihood?0:-1" :length="likelihood?2:0" :label="likelihood?'Candidate':'One genome'"/>
    <div class="diagram-caption">{{likelihood?'Four equally likely start positions':'One circular DNA molecule'}}</div>
  </div>
  <div v-if="likelihood" class="explanation">
    <div class="prob" v-for="[word,frequency] in [['AA','2 / 4'],['AC','1 / 4'],['CA','1 / 4']]" :key="word"><BioBases :sequence="word" :size="38"/><strong>{{frequency}}</strong><span>possible starts</span></div>
    <div class="result">P(AA then AC) = ½ × ¼ = <strong>⅛</strong></div>
  </div>
  <div v-else class="explanation">
    <div class="assumption" v-for="[n,title,detail] in [['01','One circular genome','Known genome length; rotations are equivalent.'],['02','Same read length','The orientation is known.'],['03','Uniform random starts','Independent draws, with replacement.'],['04','No sequencing errors','We will relax this assumption later.']]" :key="n"><span class="number">{{n}}</span><div><strong>{{title}}</strong><small>{{detail}}</small></div></div>
  </div>
</section>
</template>
<style scoped>
.model-intro{display:grid;grid-template-columns: minmax(0,1fr) minmax(0,1.45fr);gap:40px;align-items:center;margin-top:18px}
.diagram{text-align:center}.diagram :deep(svg){height:290px;width:100%;display:block}.diagram-caption{font-size:17px;color:#a9bed0}
.explanation{display:grid;gap:12px}.assumption{display:flex;gap:15px;align-items:center;padding:10px 0;border-bottom:1px solid #395367}
.number{color:#48d3ae;font-size:18px;font-weight:700}.assumption strong{font-size:23px;color:#edf5fa;display:block;line-height:1.2}.assumption small{display:block;font-size:16px;color:#a9bed0;margin-top:4px}
.prob{display:grid;grid-template-columns:95px 85px 1fr;align-items:center;gap:10px;padding:10px 0;border-bottom:1px solid #395367}.prob strong{font-size:26px}.prob>span:last-child{font-size:18px;color:#a9bed0}
.result{font-size:23px;margin-top:8px;padding:12px 15px;background:#1c3548;border-radius:8px}
</style>
