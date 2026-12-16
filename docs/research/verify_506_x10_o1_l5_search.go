// Exact pair search in B(q,k) for window lengths L = 5, 6 (#506, milestone 2, O1).
//
// This is the auxiliary searcher behind the non-binary censuses quoted in
// docs/research/x10-o1-l5-506.md Sec. 5.  It is not part of
// docs/research/verify_506_x10_o1_l5.py (which is the committed exact
// verifier and cross-checks this program at small caps).
//
// Run:   go run verify_506_x10_o1_l5_search.go q k maxlen
//
// It enumerates every simple cycle of B(q,k) (vertices are k-mers, a cycle is
// a circular word with distinct k-mers, all lengths n >= 1) of length at most
// maxlen, each cycle once (minimum vertex), computes for each cycle a 64-bit
// hash of the exact normalized degree-2 and degree-3 marginals (equal data
// always gives equal hashes, so the grouping has no false negatives),
// groups cycles by the hash, exact-rechecks every grouped pair with
// cross-multiplied integer counts (no floating point), and reports every
// pair with gcd(|C|,|Y|) > 1 together with the shared-vertex histogram.
// Hash collisions can only merge groups; every reported pair is exact.
//
// Documented runs (2026-12-16; single-threaded; billy-dev):
//
//	2 4 16 -> cycles=179 equalPairs(gcd>1)=12 sharedOne=0 hist=12:1 13:2 14:3 15:4 16:2
//	          (reproduces the complete B(2,4) universe of the fibre packet)
//	2 6 24 -> cycles=163225 equalPairs(gcd>1)=386 sharedOne=0
//	          hist=0:1 2:1 4:6 5:2 6:5 8:18 9:4 10:13 11:18 12:36 13:6 14:14 15:14 16:16 18:1 19:2 20:8 21:12 22:29 23:62 24:118
//	          (reproduces the committed Python verifier's partial B(2,6) run
//	          and the audit's histogram exactly)
//	3 4 10 -> cycles=6841 equalPairs=0 sharedOne=0
//	3 4 12 -> cycles=42334 equalPairs=3 sharedOne=0 hist=12:3
//	3 4 16 -> cycles=1581700 equalPairs=48 sharedOne=0 hist=12:3 13:6 14:9 15:12 16:18
//	3 4 18 -> cycles=9336856 equalPairs=258 sharedOne=0 hist=12:3 13:6 14:9 15:12 16:18 17:54 18:156
//	4 4  8 -> cycles=10804 equalPairs=0 sharedOne=0
//	4 4 10 -> cycles=129510 equalPairs=0 sharedOne=0
//	4 4 12 -> cycles=1613194 equalPairs=6 sharedOne=0 hist=12:6
//	3 5 10 -> cycles=8590 equalPairs=0 sharedOne=0
//	3 5 12 -> cycles=59905 equalPairs=3 sharedOne=0 hist=4:3
//	3 5 14 -> cycles=428461 equalPairs=6 sharedOne=0 hist=4:3 6:3
//	3 5 16 -> cycles=3103161 equalPairs=24 sharedOne=0 hist=4:3 6:3 7:6 8:6 16:6
//	4 5  8 -> cycles=11296 equalPairs=0 sharedOne=0
//	4 5 10 -> cycles=141726 equalPairs=0 sharedOne=0
//	4 5 12 -> cycles=1844542 equalPairs=6 sharedOne=0 hist=4:6
//	4 3  8 -> cycles=8548 equalPairs=0 sharedOne=0
//	4 3 10 -> cycles=87828 equalPairs=0 sharedOne=0
//	4 3 12 -> cycles=892682 equalPairs=0 sharedOne=0
//
// Not reached (arena out of memory under a 2.5 GB cap; recorded as open
// boundaries in the note, not as results): 3 5 18, 4 4 14, and the earlier
// 3 4 20 attempt.  The complete B(2,6) universe is not attempted here.
package main

import (
	"fmt"
	"os"
	"sort"
	"strconv"
	"time"
)

var q, K, L, maxlen int
var V int
var letters []byte // current path letters: K start digits + appended edge letters
var used []bool
var arena []byte
var recHash []uint64
var recOff []uint32
var recLen []uint16
var cycles int

func gcd(a, b int) int {
	for b != 0 {
		a, b = b, a%b
	}
	return a
}

func mix(h uint64, x uint64) uint64 {
	h ^= x + 0x9e3779b97f4a7c15
	h *= 1099511628211
	h ^= h >> 29
	return h
}

// hash of normalized degree-2,3 marginals of circular word w (len n)
func sigHash(w []byte) uint64 {
	n := len(w)
	h := uint64(1469598103934665603)
	// extended array for wrap-free indexing
	d := make([]byte, n+L)
	for i := range d {
		d[i] = w[i%n]
	}
	for t := 1; t < L; t++ {
		cnt := make([]int, q*q)
		for i := 0; i < n; i++ {
			cnt[int(d[i])*q+int(d[i+t])]++
		}
		for pat, c := range cnt {
			if c == 0 {
				continue
			}
			g := gcd(c, n)
			h = mix(h, uint64(t*100000+pat*100+c/g))
			h = mix(h, uint64(n/g))
		}
	}
	for s := 1; s < L; s++ {
		for t := s + 1; t < L; t++ {
			cnt := make([]int, q*q*q)
			for i := 0; i < n; i++ {
				cnt[(int(d[i])*q+int(d[i+s]))*q+int(d[i+t])]++
			}
			for pat, c := range cnt {
				if c == 0 {
					continue
				}
				g := gcd(c, n)
				h = mix(h, uint64((s*100+t)*100000+pat*100+c/g))
				h = mix(h, uint64(n/g))
			}
		}
	}
	return h
}

func exactEqual(a, b []byte) bool {
	na, nb := len(a), len(b)
	da := make([]byte, na+L)
	for i := range da {
		da[i] = a[i%na]
	}
	db := make([]byte, nb+L)
	for i := range db {
		db[i] = b[i%nb]
	}
	// degree 2
	for t := 1; t < L; t++ {
		ca := make([]int, q*q)
		cb := make([]int, q*q)
		for i := 0; i < na; i++ {
			ca[int(da[i])*q+int(da[i+t])]++
		}
		for i := 0; i < nb; i++ {
			cb[int(db[i])*q+int(db[i+t])]++
		}
		for p := range ca {
			if ca[p]*nb != cb[p]*na {
				return false
			}
		}
	}
	for s := 1; s < L; s++ {
		for t := s + 1; t < L; t++ {
			ca := make([]int, q*q*q)
			cb := make([]int, q*q*q)
			for i := 0; i < na; i++ {
				ca[(int(da[i])*q+int(da[i+s]))*q+int(da[i+t])]++
			}
			for i := 0; i < nb; i++ {
				cb[(int(db[i])*q+int(db[i+s]))*q+int(db[i+t])]++
			}
			for p := range ca {
				if ca[p]*nb != cb[p]*na {
					return false
				}
			}
		}
	}
	return true
}

func sharedVerts(a, b []byte) int {
	m := K
	enc := func(w []byte, i int) int {
		n := len(w)
		v := 0
		for j := 0; j < m; j++ {
			v = v*q + int(w[(i+j)%n])
		}
		return v
	}
	set := make(map[int]bool)
	for i := 0; i < len(a); i++ {
		set[enc(a, i)] = true
	}
	cnt := 0
	seen := make(map[int]bool)
	for i := 0; i < len(b); i++ {
		v := enc(b, i)
		if set[v] && !seen[v] {
			cnt++
		}
		seen[v] = true
	}
	return cnt
}

func dfs(v int, start int, depth int) {
	// depth = number of edges taken so far; letters len = K+depth; current vertex v
	for b := 0; b < q; b++ {
		nv := (v*q + b) % V
		letters = append(letters, byte(b))
		nd := depth + 1
		if nv == start {
			if nd <= maxlen {
				w := letters[:nd] // circular word length nd (first nd letters)
				// copy to arena
				recOff = append(recOff, uint32(len(arena)))
				arena = append(arena, w...)
				recLen = append(recLen, uint16(nd))
				recHash = append(recHash, sigHash(w))
				cycles++
			}
		} else if nv > start && !used[nv] && nd < maxlen {
			used[nv] = true
			dfs(nv, start, nd)
			used[nv] = false
		}
		letters = letters[:len(letters)-1]
	}
}

func main() {
	q, _ = strconv.Atoi(os.Args[1])
	K, _ = strconv.Atoi(os.Args[2])
	maxlen, _ = strconv.Atoi(os.Args[3])
	L = K + 1
	V = 1
	for i := 0; i < K; i++ {
		V *= q
	}
	used = make([]bool, V)
	t0 := time.Now()
	for s := 0; s < V; s++ {
		// digits of s (K digits base q), most significant first
		dig := make([]byte, K)
		x := s
		for i := K - 1; i >= 0; i-- {
			dig[i] = byte(x % q)
			x /= q
		}
		letters = append([]byte{}, dig...)
		used[s] = true
		dfs(s, s, 0)
		used[s] = false
	}
	fmt.Printf("q=%d k=%d L=%d maxlen=%d cycles=%d enumTime=%v\n", q, K, L, maxlen, cycles, time.Since(t0))
	// sort indices by hash
	idx := make([]int, cycles)
	for i := range idx {
		idx[i] = i
	}
	sort.Slice(idx, func(a, b int) bool { return recHash[idx[a]] < recHash[idx[b]] })
	word := func(i int) []byte { o := recOff[i]; return arena[o : o+uint32(recLen[i])] }
	pairs, pairsG, sharedOne, sharedOneG := 0, 0, 0, 0
	hist := make(map[int]int)
	i := 0
	for i < cycles {
		j := i
		for j < cycles && recHash[idx[j]] == recHash[idx[i]] {
			j++
		}
		if j-i >= 2 {
			for a := i; a < j; a++ {
				for b := a + 1; b < j; b++ {
					wa, wb := word(idx[a]), word(idx[b])
					if !exactEqual(wa, wb) {
						continue
					}
					pairs++
					sc := sharedVerts(wa, wb)
					g := gcd(len(wa), len(wb)) > 1
					if g {
						pairsG++
						hist[sc]++
					}
					if sc == 1 {
						sharedOne++
						if g {
							sharedOneG++
							fmt.Printf(" SHARED-ONE gcd>1: %v / %v\n", wa, wb)
						}
					}
				}
			}
		}
		i = j
	}
	keys := make([]int, 0, len(hist))
	for k := range hist {
		keys = append(keys, k)
	}
	sort.Ints(keys)
	fmt.Printf("equalPairs(all)=%d equalPairs(gcd>1)=%d sharedOne(all)=%d sharedOne(gcd>1)=%d hist(gcd>1)=", pairs, pairsG, sharedOne, sharedOneG)
	for _, k := range keys {
		fmt.Printf("%d:%d ", k, hist[k])
	}
	fmt.Printf("\ntotalTime=%v\n", time.Since(t0))
}
