// Exact c = 2 two-arc lag-solution census for #506/O3.
//
// Companion searcher for docs/research/x10-o3-crot-506.md.  Standard library
// only, exact integer arithmetic, no randomness.  Words are uint64 bit masks
// (bit t = letter at position t); a lag check is a popcount of a masked
// rotation, i.e. the exact circular pair-count equality.
//
// Labelled convention (same as x10-o3-twoarc-506.md Sec. 4.1): one entry per
// (m, L, d, u, z) with 1 <= d < m, u in {0,1}^d (by default one representative
// per rotation class of u), z a distinct multiset permutation of
// P = w[:G], G = m-d, w = u^q u[:r] the length-m prefix of the d-periodic
// word, S = w + w[G:m] + z, T = w + w.  A tuple is a lag solution if every
// circular pair count of S at lag s equals that of T for 1 <= s < L
// (s = 0 is automatic because S and T have the same letter multiset); in the
// binary alphabet it is enough to compare the 11-counts.
//
// Each gap word z is enumerated once per (m, d, u): bad(z) is the smallest
// s >= 1 with a failing lag (m if none), so z is a solution for L exactly
// when L <= bad(z).  With pruning on (default) and m >= 2d, the lag s = G is
// imposed for every L > G, and Theorem C2-PREF-STRONG of x10-o3-rot-506.md
// (audited; narrowed to m >= 2d by R-O3ROT-1) gives D_G(z) = -ham(z, P):
// hence a z != P can only be a solution for L <= G.  -no-prune disables it.
//
// Usage:
//
//	go run verify_506_x10_o3_crot_census.go [-m MAXM] [-all-u] [-ge-l]
//	                                       [-no-prune] [-quiet]
//
// Defaults: -m 24 (the full census is exponential in m; -ge-l is fast to 30).
// Output: a "# m=..." summary line per m with per-L solution counts, a MULTI
// line for every instance with more than one valid gap word (with rotation
// offsets k of every solution, z = rot_k(P)), a NONROT line for every valid
// gap word that is not a rotation of P, a BADSPEC line for every valid gap
// word whose length-L spectrum is not twice that of w, and a TOTAL line.
package main

import (
	"flag"
	"fmt"
	"math/bits"
	"sort"
)

func rotr(x uint64, n, s int) uint64 {
	s %= n
	if s == 0 {
		return x
	}
	mask := (uint64(1) << n) - 1
	return ((x >> uint(s)) | (x << uint(n-s))) & mask
}

func popcount(x uint64) int { return bits.OnesCount64(x) }

func necklaceMin(u uint64, d int) uint64 {
	best := u
	for i := 1; i < d; i++ {
		if z := rotr(u, d, i); z < best {
			best = z
		}
	}
	return best
}

func windowSpectrum(word []int, L int) []uint64 {
	n := len(word)
	out := make([]uint64, n)
	for i := 0; i < n; i++ {
		var win uint64
		for j := 0; j < L; j++ {
			win = (win << 1) | uint64(word[(i+j)%n])
		}
		out[i] = win
	}
	sort.Slice(out, func(a, b int) bool { return out[a] < out[b] })
	return out
}

type sol struct {
	z   uint64
	bad int // z is a solution for every L <= bad
	cap int // and, with pruning, only for L <= cap
}

func main() {
	minM := flag.Int("from", 2, "inclusive lower bound on m")
	maxM := flag.Int("m", 24, "inclusive upper bound on m")
	allU := flag.Bool("all-u", false, "enumerate every u instead of one per rotation")
	geL := flag.Bool("ge-l", false, "restrict to the G >= L regime of C2-ROT")
	dlo := flag.Int("dlo", 1, "inclusive lower bound on d")
	dhi := flag.Int("dhi", 1<<30, "inclusive upper bound on d")
	noPrune := flag.Bool("no-prune", false, "disable the C2-PREF-STRONG pruning")
	quiet := flag.Bool("quiet", false, "only print the per-m and total lines")
	flag.Parse()

	totalValid, totalMulti, totalNonrot, totalBad := 0, 0, 0, 0
	for m := *minM; m <= *maxM; m++ {
		mValid, mMulti, mNonrot, mBad := 0, 0, 0, 0
		perL := map[int]int{}
		Lmin := (5*m)/6 + 1
		for d := 1; d < m; d++ {
			if d < *dlo || d > *dhi {
				continue
			}
			G := m - d
			if *geL && G < Lmin {
				continue
			}
			for u := uint64(0); u < (uint64(1) << uint(d)); u++ {
				if !*allU && necklaceMin(u, d) != u {
					continue
				}
				var w uint64
				for t := 0; t < m; t++ {
					w |= ((u >> uint(t%d)) & 1) << uint(t)
				}
				n := 2 * m
				T := w | (w << uint(m))
				target := make([]int, m)
				for s := 0; s < m; s++ {
					target[s] = popcount(T & rotr(T, n, s))
				}
				var P, v uint64
				for t := 0; t < G; t++ {
					P |= ((w >> uint(t)) & 1) << uint(t)
				}
				for t := 0; t < d; t++ {
					v |= ((w >> uint(G+t)) & 1) << uint(t)
				}
				pre := w | (v << uint(m))
				ones := popcount(P)
				limit := uint64(1) << uint(G)
				prune := !*noPrune && m >= 2*d
				var sols []sol
				test := func(z uint64) {
					S := pre | (z << uint(m+d))
					bad := m
					for s := 1; s < m; s++ {
						if popcount(S&rotr(S, n, s)) != target[s] {
							bad = s
							break
						}
					}
					if bad < Lmin {
						return
					}
					cap := m
					if prune && z != P && G < cap {
						cap = G
					}
					if cap < Lmin {
						return
					}
					sols = append(sols, sol{z, bad, cap})
				}
				if ones == 0 {
					test(0)
				} else {
					for z := (uint64(1) << uint(ones)) - 1; z < limit; {
						test(z)
						c := z & -z
						r := z + c
						z = (((r ^ z) >> 2) / c) | r
					}
				}
				for L := Lmin; L <= m; L++ {
					if *geL && G < L {
						continue
					}
					var here []sol
					for _, s := range sols {
						if L <= s.bad && L <= s.cap {
							here = append(here, s)
						}
					}
					if len(here) == 0 {
						continue
					}
					mValid += len(here)
					perL[L] += len(here)
					if len(here) > 1 {
						mMulti++
						if !*quiet {
							fmt.Printf("MULTI m=%d L=%d d=%d u=%b G=%d count=%d", m, L, d, u, G, len(here))
							for _, s := range here {
								off := -1
								for k := 0; k < G; k++ {
									if rotr(P, G, k) == s.z {
										off = k
										break
									}
								}
								fmt.Printf(" z=%b k=%d", s.z, off)
							}
							fmt.Println()
						}
					}
					for _, s := range here {
						isRot := false
						for k := 0; k < G; k++ {
							if rotr(P, G, k) == s.z {
								isRot = true
								break
							}
						}
						if !isRot {
							mNonrot++
							if !*quiet {
								fmt.Printf("NONROT m=%d L=%d d=%d u=%b G=%d z=%b\n", m, L, d, u, G, s.z)
							}
						}
						S := pre | (s.z << uint(m+d))
						sw := make([]int, n)
						for i := 0; i < n; i++ {
							sw[i] = int((S >> uint(i)) & 1)
						}
						ww := make([]int, m)
						for i := 0; i < m; i++ {
							ww[i] = int((w >> uint(i)) & 1)
						}
						specT := append(windowSpectrum(ww, L), windowSpectrum(ww, L)...)
						sort.Slice(specT, func(a, b int) bool { return specT[a] < specT[b] })
						specS := windowSpectrum(sw, L)
						bad := len(specS) != len(specT)
						if !bad {
							for i := range specS {
								if specS[i] != specT[i] {
									bad = true
									break
								}
							}
						}
						if bad {
							mBad++
							if !*quiet {
								fmt.Printf("BADSPEC m=%d L=%d d=%d u=%b G=%d z=%b\n", m, L, d, u, G, s.z)
							}
						}
					}
				}
			}
		}
		keys := make([]int, 0, len(perL))
		for k := range perL {
			keys = append(keys, k)
		}
		sort.Ints(keys)
		fmt.Printf("# m=%d valid=%d multi=%d nonrot=%d bad=%d perL", m, mValid, mMulti, mNonrot, mBad)
		for _, k := range keys {
			fmt.Printf(" %d:%d", k, perL[k])
		}
		fmt.Println()
		totalValid += mValid
		totalMulti += mMulti
		totalNonrot += mNonrot
		totalBad += mBad
	}
	fmt.Printf("TOTAL valid=%d multi=%d nonrot=%d bad=%d\n", totalValid, totalMulti, totalNonrot, totalBad)
}
