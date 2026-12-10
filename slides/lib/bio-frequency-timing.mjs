// Timing for the one-read-at-a-time sequencing montage.  The read is
// counted only after the flight finishes.  Delays on even steps are the
// visible *pause after arrival*, before extracting the following read.
export const frequencyIntroHoldMs = 2000
export const frequencyFinalHoldMs = 2000
export const frequencyLimitingHoldMs = 10000
export function frequencyFlightMs(readIndex,fastStart=false) {
  // First two reads are intentionally unhurried. Gradually accelerate each
  // subsequent individual read until the fast sequencing montage.
  if (!fastStart && readIndex < 2) return 440
  return Math.round(65 + 335 * Math.exp(-(readIndex - (fastStart?0:2)) / 12))
}
export function frequencyPauseMs(readCount, total,fastStart=false) {
  if (readCount === total) return frequencyFinalHoldMs
  if (!fastStart && readCount <= 2) return frequencyIntroHoldMs
  return Math.round(20 + 580 * Math.exp(-(readCount - (fastStart?1:3)) / 9))
}
export function frequencyStepDelays(total,fastStart=false) {
  return Array.from({ length: 2 * total + 2 }, (_, phase) => {
    if (phase === 0) return 650
    if (phase === 2 * total + 1) return frequencyLimitingHoldMs
    return phase % 2 ? frequencyFlightMs((phase - 1) / 2,fastStart) : frequencyPauseMs(phase / 2, total,fastStart)
  })
}
