<script setup>
import {ref} from 'vue'
import {useBioSteps} from '../lib/bio-autoplay.mjs'
import {ambiguous,unique,inventory} from '../lib/bio-infinite-model.mjs'
const phase=ref(0),last=3
const {playing,toggle,next,reset}=useBioSteps(phase,last,{entry:200,interval:3400,endHold:12000,delays:[2000,3500,3500]})
</script>
<template>
<section class="criterion" :data-phase="phase">
 <div class="compare">
  <div v-for="(g,i) in [unique,ambiguous[0]]" :key="g" class="case">
   <h3>Exact read inventory {{i+1}}</h3>
   <div class="inventory"><BioBases v-for="w in inventory(g)" :key="w" :sequence="w" :size="22"/></div>
   <p class="small">Five possible starts · each read occurs once</p>
   <svg viewBox="0 0 350 38" width="100%" height="38"><path v-if="i===0||phase<3" d="M175 2V29M169 23l6 6 6-6" fill="none" stroke="#a9bed0" stroke-width="2"/><path v-if="i===1&&phase>=3" d="M175 2V10H85V29M79 23l6 6 6-6M175 10H265V29M259 23l6 6 6-6" fill="none" stroke="#a9bed0" stroke-width="2"/></svg>
   <div class="circles" :class="{show:phase>=i+1}">
    <div v-for="(candidate,j) in i===0?[unique]:ambiguous" :key="candidate" class="candidate" :class="{visible:i===0?phase>=1:phase>=2+j}">
     <BioCircle :genome="candidate" :label="candidate" />
    </div>
   </div>
   <div class="verdict" :class="{show:phase>= (i===0?1:3)}" :data-unique="i===0">
    {{i===0?'One possible circle → identifiable':'Two possible circles → indistinguishable'}}
   </div>
  </div>
 </div>
 <div class="anim-dock">
 <div class="caption">{{phase===0?'At known length, the limiting read frequencies give us this exact inventory.':phase===1?'The first inventory permits only one circular spelling, up to rotation.':phase===2?'The second inventory permits this circle — but is it the only one?':'Exact reconstruction is possible precisely when only one circular spelling fits.'}}</div>
 <div class="actions"><button @click="toggle">{{playing?'Pause animation':'Play animation'}}</button><button @click="next" :disabled="phase===last">Next step</button><button @click="reset">Reset</button></div>
 </div>
</section>
</template>
<style scoped>
.criterion{text-align:center}.compare{display:grid;grid-template-columns:1fr 1fr;gap:16px}.case{border:1px solid #39536a;background:#142b3e;border-radius:10px;padding:10px}.case h3{font-size:17px;margin:0 0 7px;color:#eaf1f8}.inventory{display:flex;gap:13px;justify-content:center}.small{font-size:13px;color:#a9bed0;margin:5px 0!important}.circles{height:165px;display:flex;justify-content:center;align-items:center;gap:8px}.candidate{width:158px;opacity:0;transform:translateY(-10px);transition:opacity .8s,transform .8s}.candidate.visible{opacity:1;transform:translateY(0)}.candidate :deep(svg){height:155px}.verdict{opacity:0;transition:opacity .6s;font-size:15px;font-weight:700;color:#f4bf66}.verdict[data-unique=true]{color:#48d3ae}.verdict.show{opacity:1}.caption{min-height:47px;display:grid;place-items:center;font-size:18px}.actions{display:flex;justify-content:center;gap:10px}button{background:#20394e;color:#f0f6fc;border:1px solid #526d82;border-radius:7px;padding:7px 13px;font-size:15px}button:disabled{opacity:.45}
@media(prefers-reduced-motion:reduce){.candidate,.verdict{transition:none}}
</style>
