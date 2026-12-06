<script setup>
import {ref} from 'vue'
import {useBioAutoplay} from '../lib/bio-autoplay.mjs'
const bridged=ref(false)
const cancel=useBioAutoplay(()=>{bridged.value=true})
function toggle(){cancel();bridged.value=!bridged.value}
</script>
<template>
<section class="bridge">
  <div class="row"><span>Copy 1</span><BioBases sequence="CAAG" :size="53"/><span class="annotation">C on the left, G on the right</span></div>
  <div class="row"><span>Copy 2</span><BioBases sequence="TAAC" :size="53"/><span class="annotation">T on the left, C on the right</span></div>
  <div class="lens" :class="{wide:bridged}"/>
  <div class="read"><span>Observed read</span><Transition name="fade" mode="out-in"><BioBases :key="bridged" :sequence="bridged?'CAAG':'AA'" :size="53"/></Transition></div>
  <button @click="toggle">{{bridged?'Return to short read':'Reveal both flanks'}}</button>
  <p>{{bridged?'This read bridges the first copy.':'AA matches either repeat copy.'}}</p>
</section>
</template>
<style scoped>
.bridge{position:relative;width:790px;margin:20px auto;text-align:center}.row,.read{display:grid;grid-template-columns:165px 221px 1fr;align-items:center;text-align:left;margin:18px 0;gap:12px}.row>span:first-child,.read>span:first-child{font-size:18px;color:#a9bed0;text-align:right}.annotation{font-size:16px;color:#a9bed0}.lens{position:absolute;top:-7px;left:230px;width:112px;height:140px;border:2px dashed #f4bf66;border-radius:10px;pointer-events:none;transition:all .5s ease}.lens.wide{left:173px;width:224px}.read{margin-top:32px}.read :deep(.bio-bases){justify-self:center}button{background:#20394e;color:#f0f6fc;border:1px solid #526d82;border-radius:7px;padding:8px 14px;font-size:15px}.bridge p{font-size:19px;color:#eaf1f8}.fade-enter-active,.fade-leave-active{transition:opacity .2s}.fade-enter-from,.fade-leave-to{opacity:0}
@media(prefers-reduced-motion:reduce){.lens,.fade-enter-active,.fade-leave-active{transition:none}}
</style>
