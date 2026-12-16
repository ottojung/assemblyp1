// Exact pair search in the binary L = 7 universe B(2,6) (#506, milestone 2, O1).
//
// This is the auxiliary searcher behind the partial-universe numbers quoted in
// docs/research/x10-o1-fibre-506.md Sec. 3.4 and the Ledger.  It is not part of
// docs/research/verify_506_x10_o1_fibre.py (which is the committed exact
// verifier and cross-checks this program at small length caps).
//
// Run:   go run verify_506_x10_o1_fibre_search.go 6 32
//
// It enumerates every simple cycle of B(2,6) (vertices are 6-mers, a cycle is a
// circular word with distinct 6-mers, all lengths n >= 1) of length at most
// maxlen+1, computes for each cycle the exact normalized degree-2 and degree-3
// marginals (as collision-free-enough 64-bit hashes of the exact normalized
// integer data: equal signatures always give equal hashes, so the grouping has
// no false negatives), groups cycles by the pair of hashes and reports every
// group member pair whose vertex sets meet in exactly one vertex.
//
// Output at maxlen = 32 (2026-12-16, fixed code):
//   cycles=5054722
//   colliding groups=87638 maxgroup=6 totalPairs=95017 sharedOne=0
// i.e. 95017 equal-2,3 pairs and no shared-one pair among the 5.05 million
// cycles of length <= 33 (the complete B(2,6) universe is larger).  An
// earlier attempt to extend the run to length 41 was killed (SIGKILL)
// without output and is not used anywhere.
// Validated against the Python verifier: at length cap 21 both find 42826
// cycles and 64 equal-2,3 pairs; at cap 17, 6377 cycles and 8 pairs.

package main

import (
	"fmt"
	"os"
	"sort"
	"strconv"
	"time"
)

var K, maxlen int
var path []int
var letters []int
var cnt2 [7][2][2]int
var cnt3 [7][7][2][2][2]int

type rec struct {
	d2, d3 uint64
	mask   uint64
}

var recs []rec

func mix(x uint64) uint64 {
	x ^= x >> 33
	x *= 0xff51afd7ed558ccd
	x ^= x >> 33
	x *= 0xc4ceb9fe1a85ec53
	x ^= x >> 33
	return x
}

func gcd(a, b int) int {
	for b != 0 {
		a, b = b, a%b
	}
	return a
}

func hashes(n int) (uint64, uint64) {
	var h2 uint64 = 1469598103934665603
	var h3 uint64 = 1469598103934665603
	for t := 1; t <= K; t++ {
		for a := 0; a < 2; a++ {
			for b := 0; b < 2; b++ {
				c := cnt2[t][a][b]
				if c == 0 {
					continue
				}
				g := gcd(c, n)
				h2 ^= mix(uint64(t)*1000000 + uint64(a)*10000 + uint64(b)*100 + uint64(c/g)*1000 + uint64(n/g))
				h2 *= 1099511628211
			}
		}
	}
	for s := 1; s <= K; s++ {
		for t := s + 1; t <= K; t++ {
			for a := 0; a < 2; a++ {
				for b := 0; b < 2; b++ {
					for c := 0; c < 2; c++ {
						v := cnt3[s][t][a][b][c]
						if v == 0 {
							continue
						}
						g := gcd(v, n)
						h3 ^= mix(uint64(s)*100000000 + uint64(t)*1000000 + uint64(a)*100000 + uint64(b)*10000 + uint64(c)*1000 + uint64(v/g)*100 + uint64(n/g))
						h3 *= 1099511628211
					}
				}
			}
		}
	}
	return h2, h3
}

func dfs(v int, mask uint64, s int) {
	for b := 0; b < 2; b++ {
		nv := ((v & ((1 << (K - 1)) - 1)) << 1) | b
		if nv == s {
			n := len(letters)
			for t := 1; t <= K && t < n; t++ {
				for i := n - t; i < n; i++ {
					cnt2[t][letters[i]][letters[(i+t)%n]]++
				}
			}
			for s1 := 1; s1 <= K; s1++ {
				for t := s1 + 1; t <= K; t++ {
					for i := 0; i < n; i++ {
						if i+t >= n {
							cnt3[s1][t][letters[i]][letters[(i+s1)%n]][letters[(i+t)%n]]++
						}
					}
				}
			}
			d2, d3 := hashes(n)
			recs = append(recs, rec{d2, d3, mask})
			for t := 1; t <= K && t < n; t++ {
				for i := n - t; i < n; i++ {
					cnt2[t][letters[i]][letters[(i+t)%n]]--
				}
			}
			for s1 := 1; s1 <= K; s1++ {
				for t := s1 + 1; t <= K; t++ {
					for i := 0; i < n; i++ {
						if i+t >= n {
							cnt3[s1][t][letters[i]][letters[(i+s1)%n]][letters[(i+t)%n]]--
						}
					}
				}
			}
		} else if nv > s && mask&(1<<uint(nv)) == 0 && len(path) < maxlen {
			letters = append(letters, (nv>>(K-1))&1)
			path = append(path, nv)
			j := len(letters) - 1
			for t := 1; t <= K && t <= j; t++ {
				cnt2[t][letters[j-t]][letters[j]]++
			}
			for s1 := 1; s1 <= K; s1++ {
				for t := s1 + 1; t <= K; t++ {
					if t <= j {
						cnt3[t-s1][t][letters[j-t]][letters[j-s1]][letters[j]]++
					}
				}
			}
			dfs(nv, mask|(1<<uint(nv)), s)
			for t := 1; t <= K && t <= j; t++ {
				cnt2[t][letters[j-t]][letters[j]]--
			}
			for s1 := 1; s1 <= K; s1++ {
				for t := s1 + 1; t <= K; t++ {
					if t <= j {
						cnt3[t-s1][t][letters[j-t]][letters[j-s1]][letters[j]]--
					}
				}
			}
			letters = letters[:len(letters)-1]
			path = path[:len(path)-1]
		}
	}
}

func popcnt(x uint64) int {
	c := 0
	for x != 0 {
		x &= x - 1
		c++
	}
	return c
}

func main() {
	K, _ = strconv.Atoi(os.Args[1])
	maxlen, _ = strconv.Atoi(os.Args[2])
	t0 := time.Now()
	N := 1 << K
	for s := 0; s < N; s++ {
		path = path[:0]
		letters = []int{(s >> (K - 1)) & 1}
		dfs(s, uint64(1)<<uint(s), s)
	}
	fmt.Printf("cycles=%d time=%s\n", len(recs), time.Since(t0))
	sort.Slice(recs, func(i, j int) bool {
		if recs[i].d2 != recs[j].d2 {
			return recs[i].d2 < recs[j].d2
		}
		return recs[i].d3 < recs[j].d3
	})
	fmt.Printf("sorted time=%s\n", time.Since(t0))
	ngroups, maxgroup, totalPairs, sharedOne := 0, 0, 0, 0
	i := 0
	for i < len(recs) {
		j := i
		for j < len(recs) && recs[j].d2 == recs[i].d2 && recs[j].d3 == recs[i].d3 {
			j++
		}
		g := j - i
		if g > 1 {
			ngroups++
			if g > maxgroup {
				maxgroup = g
			}
			totalPairs += g * (g - 1) / 2
			for x := i; x < j; x++ {
				for y := x + 1; y < j; y++ {
					if popcnt(recs[x].mask&recs[y].mask) == 1 {
						sharedOne++
						fmt.Printf("SHARED-ONE PAIR %x %x\n", recs[x].mask, recs[y].mask)
					}
				}
			}
		}
		i = j
	}
	fmt.Printf("colliding groups=%d maxgroup=%d totalPairs=%d sharedOne=%d time=%s\n", ngroups, maxgroup, totalPairs, sharedOne, time.Since(t0))
}
