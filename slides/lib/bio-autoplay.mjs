// Autoplay only on the current slide, never in the next-slide preview.
// On a slide revisit, resume the demonstration after a reading pause.
import { onMounted, onBeforeUnmount, watch, ref, computed } from 'vue'
import { useIsSlideActive, useSlideContext } from '@slidev/client'
import { pacing, stepDelay, nextStep } from './bio-pacing.mjs'

export function useBioAutoplay(start, stop, {entry=pacing.entry}={}) {
  const current = useIsSlideActive()
  const { $renderContext } = useSlideContext()
  const active = computed(() => current.value && ['slide','presenter'].includes($renderContext.value))
  let timer, seen = false
  function cancel() { clearTimeout(timer); timer = undefined; stop?.() }
  function enter() {
    if (seen || !active.value || matchMedia('(prefers-reduced-motion: reduce)').matches) return
    seen = true
    timer = setTimeout(() => { timer = undefined; if (active.value) start() }, entry)
  }
  onMounted(enter)
  watch(active, value => { if(value)enter();else{cancel();seen=false} })
  onBeforeUnmount(cancel)
  return cancel
}

// Repeat from the initial state only after a generous final-state hold.
// Pause and manual steps cancel the pending tick, rather than competing with it.
export function useBioSteps(step, last, {
  interval=2400, endHold=7500, auto=true, loop=true, restartOnPlay=true, blocked=()=>false, entry=pacing.entry, delays=[]
}={}) {
  let timer
  const playing=ref(false)
  function stop(){clearTimeout(timer);timer=undefined;playing.value=false}
  function tick(){
    if(!playing.value)return
    if(blocked()){timer=setTimeout(tick,200);return}
    if(step.value>=last&&!loop){stop();return}
    step.value=nextStep(step.value,last,loop)
    // A non-looping demo stops on its final step; it restarts only by hand.
    if(!loop&&step.value>=last){stop();return}
    schedule()
  }
  function schedule(){timer=setTimeout(tick,(step.value<last&&delays[step.value]!=null?delays[step.value]:stepDelay(step.value,last,{interval,endHold})))}
  function start(){stop();if(!loop&&step.value>=last)return;playing.value=true;schedule()}
  const cancel=useBioAutoplay(()=>{if(auto)start()},stop,{entry})
  function toggle(){const was=playing.value;cancel();if(!was){if(!loop&&step.value>=last){if(!restartOnPlay)return;step.value=0}start()}}
  function next(){cancel();if(!blocked())step.value=Math.min(last,step.value+1)}
  function reset(){cancel();if(!blocked())step.value=0}
  function finish(){cancel();if(!blocked())step.value=last}
  return {playing,toggle,next,reset,finish}
}
