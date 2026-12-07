<script setup>
import { colors } from '../lib/assembly-model.mjs'
defineProps({ sequence: {type:String,required:true}, size:{type:Number,default:30}, changed:{type:Number,default:-1} })
</script>
<template>
  <span class="bio-bases" :style="{ '--base-size': size+'px' }" :aria-label="sequence">
    <span v-for="(base,i) in sequence" :key="i" :style="{background:colors[base]}" :class="{changed:i===changed}">{{base}}</span>
  </span>
</template>
<style scoped>
/* One read = one white backing containing colored circular nucleotides. */
.bio-bases{display:inline-flex;gap:3px;vertical-align:middle;white-space:nowrap;
  align-items:center;padding:4px 5px;border-radius:9px;background:#f7fbff;
  border:1.5px solid #d2dfe7;box-shadow:0 2px 3px #091b2b55}
.bio-bases>span{display:inline-grid;place-items:center;width:var(--base-size);height:var(--base-size);
  border-radius:50%;color:#102334;font:700 calc(var(--base-size)*.61)/1 ui-monospace,monospace}
.bio-bases .changed{outline:3px solid #f4bf66;outline-offset:2px}
</style>
