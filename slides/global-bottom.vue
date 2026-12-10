<script setup>
import {computed} from 'vue'
import {useNav,configs} from '@slidev/client'

// Slide counter for the biologists deck only ("3 / 20" in the bottom-right corner).
const {currentPage,total}=useNav()
const isBioDeck=configs.title==='How good can genome assembly be?'
const show=computed(()=>isBioDeck&&currentPage.value>1)
</script>
<template>
  <div v-if="show" class="slide-counter" aria-label="Slide number">{{currentPage}} / {{total}}</div>
</template>
<style scoped>
.slide-counter{position:absolute;right:18px;bottom:10px;font:500 14px ui-sans-serif,system-ui,sans-serif;color:#7f97ab;letter-spacing:.03em;pointer-events:none;font-variant-numeric:tabular-nums;z-index:20}
</style>
