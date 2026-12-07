// Presenter-paced timings, shared by the Vue and Manim scenes.
export const pacing = Object.freeze({
  entry: 1800,
  // Short pause between a read landing in the cloud and the next read starting.
  sampleGap: 400,
  highlight: .8,
  // Sampling: lens inspects three bases, exporting each one immediately.
  magnifierArrival: .24,
  magnifierStep: .44,
  magnifierHold: .12,
  misreadHold: 1.2, // Keep the incorrect letter and exclamation visible before recording.
  magnifierExit: .58,
  extraction: .95,
  beforeNoise: .65,
  matchingStartsHold: 1.8,
  likelihoodSampling: 6500,
  substitution: .85,
  alignment: 1.8,
  assembledReveal: .8,
  overlap: { entry: 150, delays: [450, 1550, 2200, 2400], interval: 3400, endHold: 9000 },
  bridge: { entry: 150, delays: [2200, 2600, 2400, 2600, 3200], interval: 3000, endHold: 10000 },
  likelihood: { interval: 2400, endHold: 8500 },
  frequencies: { interval: 2400, endHold: 7500 },
  overfit: { interval: 4000, endHold: 9000 },
  spelling: { interval: 2600, endHold: 7500 },
})
export function stepDelay(step, last, { interval, endHold }) {
  return step >= last ? endHold : interval
}
export function nextStep(step, last, loop = true) {
  return step >= last ? (loop ? 0 : last) : step + 1
}
