// Exact pair search in a binary de Bruijn universe B(2,K) (#506, milestone 2, O1).
//
// Streaming extension of the committed searcher verify_506_x10_o1_fibre_search.go:
// it records, per simple cycle, two independent 64-bit hashes of the exact
// normalized degree-2 and degree-3 marginals plus the vertex mask, and after
// sorting reports (a) groups of equal normalized signature ("colliding
// groups"), (b) every group containing two different cycle lengths
// ("MIXED-LEN", the length-rigidity question), and (c) every pair inside a
// group whose vertex sets meet in exactly one vertex ("SHARED-ONE").
//
// Equal normalized data always give equal hashes (the hash mixes the reduced
// fraction numerator/denominator of every entry), so the grouping has no false
// negatives; a 128-bit hash collision could only create a false *positive*,
// and every MIXED-LEN or SHARED-ONE candidate printed is re-checked exactly by
// the Python side before being used. Per-length cycle counts are printed and
// written to the summary file, so a longer run certifies every shorter cap.
//
// Run: go run verify_506_x10_o1_rig2_search.go 6 37 summary.txt
//
// Standard library only. Peak memory at K=6, maxlen=37 is about 0.9 GB.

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
var cnt2 [9][2][2]int
var cnt3 [9][9][2][2][2]int

type rec struct {
	h2, h3 uint64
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

// fill == false: count only (no records). fill == true: append records.
var fill bool
var counts [1 << 9]int

func dfs(v int, mask uint64, s int) {
	for b := 0; b < 2; b++ {
		nv := ((v & ((1 << (K - 1)) - 1)) << 1) | b
		if nv == s {
			n := len(letters)
			if !fill {
				counts[n]++
				continue
			}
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
	outname := os.Args[3]
	t0 := time.Now()
	N := 1 << K

	// Pass 1: count simple cycles per length so the record slice is exact.
	fill = false
	for s := 0; s < N; s++ {
		path = path[:0]
		letters = []int{(s >> (K - 1)) & 1}
		dfs(s, uint64(1)<<uint(s), s)
	}
	total := 0
	for n := 1; n <= maxlen+1; n++ {
		total += counts[n]
	}
	fmt.Printf("count pass: cycles=%d time=%s\n", total, time.Since(t0))

	// Pass 2: enumerate with the exact normalized-signature hashes.
	fill = true
	recs = make([]rec, 0, total)
	for s := 0; s < N; s++ {
		path = path[:0]
		letters = []int{(s >> (K - 1)) & 1}
		dfs(s, uint64(1)<<uint(s), s)
	}
	fmt.Printf("cycles=%d time=%s\n", len(recs), time.Since(t0))

	f, err := os.Create(outname)
	if err != nil {
		panic(err)
	}
	defer f.Close()
	fmt.Fprintf(f, "K=%d maxlen=%d cycles=%d\n", K, maxlen, len(recs))
	pc := map[int]int{}
	for _, r := range recs {
		pc[popcnt(r.mask)]++
	}
	var lens []int
	for n := range pc {
		lens = append(lens, n)
	}
	sort.Ints(lens)
	for _, n := range lens {
		fmt.Fprintf(f, "len %d: %d\n", n, pc[n])
		fmt.Printf("len %d: %d\n", n, pc[n])
	}

	sort.Slice(recs, func(i, j int) bool {
		if recs[i].h2 != recs[j].h2 {
			return recs[i].h2 < recs[j].h2
		}
		if recs[i].h3 != recs[j].h3 {
			return recs[i].h3 < recs[j].h3
		}
		return recs[i].mask < recs[j].mask
	})
	fmt.Printf("sorted time=%s\n", time.Since(t0))

	ngroups, maxgroup, totalPairs, sharedOne, mixedGroups, mixedPairs := 0, 0, 0, 0, 0, 0
	i := 0
	for i < len(recs) {
		j := i
		for j < len(recs) && recs[j].h2 == recs[i].h2 && recs[j].h3 == recs[i].h3 {
			j++
		}
		g := j - i
		if g > 1 {
			ngroups++
			if g > maxgroup {
				maxgroup = g
			}
			totalPairs += g * (g - 1) / 2
			mixedHere := false
			for x := i; x < j; x++ {
				for y := x + 1; y < j; y++ {
					nx, ny := popcnt(recs[x].mask), popcnt(recs[y].mask)
					if nx != ny {
						mixedPairs++
						if !mixedHere {
							mixedGroups++
							mixedHere = true
						}
						fmt.Printf("MIXED-LEN %d %d masks %x %x\n", nx, ny, recs[x].mask, recs[y].mask)
					}
					if popcnt(recs[x].mask&recs[y].mask) == 1 {
						sharedOne++
						fmt.Printf("SHARED-ONE %d %d masks %x %x\n", nx, ny, recs[x].mask, recs[y].mask)
					}
				}
			}
		}
		i = j
	}
	fmt.Printf("colliding groups=%d maxgroup=%d totalPairs=%d mixedGroups=%d mixedPairs=%d sharedOne=%d time=%s\n",
		ngroups, maxgroup, totalPairs, mixedGroups, mixedPairs, sharedOne, time.Since(t0))
	fmt.Fprintf(f, "colliding groups=%d maxgroup=%d totalPairs=%d mixedGroups=%d mixedPairs=%d sharedOne=%d\n",
		ngroups, maxgroup, totalPairs, mixedGroups, mixedPairs, sharedOne)
}
