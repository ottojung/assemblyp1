// A finite, replayable demonstration on entering a Slidev slide.
// Never animate the next-slide preview or keep a timer running off-slide.
import { onMounted, onBeforeUnmount, watch, ref } from 'vue'
import { useIsSlideActive } from '@slidev/client'

export function useBioAutoplay(start, stop) {
  const active = useIsSlideActive()
  let timer, seen = false
  function cancel() { clearTimeout(timer); timer = undefined; stop?.() }
  function enter() {
    if (seen || !active.value || matchMedia('(prefers-reduced-motion: reduce)').matches) return
    seen = true
    timer = setTimeout(() => { timer = undefined; if (active.value) start() }, 650)
  }
  onMounted(enter)
  watch(active, value => value ? enter() : cancel())
  onBeforeUnmount(cancel)
  return cancel
}


// Step-driven demos have an optional finite autoplay and retain manual controls.
export function useBioSteps(step, last, {interval=850, auto=true}={}) {
  let timer
  function stop(){clearInterval(timer);timer=undefined;playing.value=false}
  function start(){
    stop()
    if(step.value>=last)step.value=0
    playing.value=true
    timer=setInterval(()=>{
      step.value=Math.min(step.value+1,last)
      if(step.value===last)stop()
    },interval)
  }
  const playing=ref(false)
  const cancel=useBioAutoplay(()=>{if(auto)start()},stop)
  function toggle(){const was=playing.value;cancel();if(!was)start()}
  function next(){cancel();step.value=Math.min(last,step.value+1)}
  function reset(){cancel();step.value=0}
  function finish(){cancel();step.value=last}
  return {playing,toggle,next,reset,finish}
}
