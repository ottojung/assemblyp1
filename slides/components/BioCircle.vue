<script setup>
import { computed } from 'vue'
import { colors } from '../lib/assembly-model.mjs'
const props=defineProps({genome:{type:String,required:true},start:{type:Number,default:-1},length:{type:Number,default:0},label:{type:String,default:'Circular genome'},matching:{type:Array,default:()=>[]}})
const points=computed(()=>[...props.genome].map((base,i)=>{
  const angle=2*Math.PI*i/props.genome.length-Math.PI/2
  return {base,x:145+104*Math.cos(angle),y:145+104*Math.sin(angle),selected:props.start>=0&&(i-props.start+props.genome.length)%props.genome.length<props.length,matchingStart:props.matching.includes(i),matchingBase:props.matching.some(start=>(i-start+props.genome.length)%props.genome.length<props.length)}
}))
</script>
<template>
<svg viewBox="0 0 290 290" role="img" :aria-label="label+': '+genome" class="bio-circle">
  <circle cx="145" cy="145" r="104" fill="none" stroke="#486177" stroke-width="2" stroke-dasharray="4 5"/>
  <path d="M 208 62 A 104 104 0 0 1 244 113" stroke="#9aafc2" stroke-width="2" fill="none"/>
  <path d="M 235 106 L 244 113 L 246 102" stroke="#9aafc2" stroke-width="2" fill="none"/>
  <g v-for="(p,i) in points" :key="i" :transform="'translate('+p.x+' '+p.y+')'">
    <circle r="24" fill="#13283a" :stroke="p.matchingStart?'#f4bf66':p.matchingBase?'#48d3ae':p.selected?'#f6f8fc':'transparent'" :stroke-width="p.matchingStart?4:2" class="halo" :data-matching-start="p.matchingStart?i:undefined"/>
    <circle r="19" :fill="colors[p.base]"/>
    <text y="6" text-anchor="middle" style="font-size:19px;font-family:Arial,sans-serif" font-weight="750" fill="#102334">{{p.base}}</text>
  </g>
  <text x="145" y="139" text-anchor="middle" fill="#eaf1f8" style="font-size:14px;font-family:Arial,sans-serif" font-weight="600">{{label}}</text>
  <text x="145" y="158" text-anchor="middle" fill="#a9bed0" style="font-size:13px;font-family:Arial,sans-serif">{{genome.length}} bases</text>
</svg>
</template>
<style scoped>.bio-circle{width:100%;max-height:310px;overflow:visible}.halo{transition:stroke .7s}</style>
