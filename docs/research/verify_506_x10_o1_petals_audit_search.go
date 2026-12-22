// Independent audit searcher for simple cycles of the binary de Bruijn graph
// B(2,K) (#506, M2, O1, E10).  Written from scratch for
// verify_506_x10_o1_petals_audit.py: no code is shared with the packet
// searchers.  It enumerates every simple cycle (start at the minimum vertex, no
// vertex repeated), computes the exact normalized degree-2 and degree-3
// marginals as a canonical SHA-256 digest (zero counts omitted, each nonzero
// count hashed as the reduced fraction c/g : n/g), sorts, and for every digest
// class re-checks equality exactly by cross-multiplication c1*n2 == c2*n1.
// Reported: per-length cycle counts, exact equal groups, max group size, pairs,
// mixed-length pairs, shared-one pairs, and the per-length table.
//
// Run: go run auditsearch.go K maxlen out.txt
package main

import (
	"crypto/sha256"
	"encoding/binary"
	"fmt"
	"os"
	"sort"
	"strconv"
)

var K, maxlen, N int
var path []int
var letters []int
var counts []int

type rec struct {
	sig [32]byte
	n   int
	w   uint64
}

var recs []rec

func gcd(a, b int) int {
	for b != 0 {
		a, b = b, a%b
	}
	return a
}

func rot(x uint64, t, n int) uint64 {
	if t == 0 {
		return x
	}
	m := (uint64(1) << uint(n)) - 1
	return ((x >> uint(t)) | (x << uint(n-t))) & m
}

// signature builds the canonical digest of the normalized (2,3)-marginals.
func signature(n int, w uint64) [32]byte {
	h := sha256.New()
	var buf [8]byte
	put := func(x int) {
		binary.BigEndian.PutUint64(buf[:], uint64(x))
		h.Write(buf[:])
	}
	m := (uint64(1) << uint(n)) - 1
	zero := ^w & m
	one := w
	at := func(a int) uint64 {
		if a == 1 {
			return one
		}
		return zero
	}
	// degree 2: offset sets (0,t), t = 1..K, all offsets taken modulo n
	for t := 1; t <= K; t++ {
		for a := 0; a < 2; a++ {
			for b := 0; b < 2; b++ {
				c := popcount(at(a) & rot(at(b), t%n, n))
				if c == 0 {
					continue
				}
				g := gcd(c, n)
				put(2)
				put(t)
				put(a)
				put(b)
				put(c / g)
				put(n / g)
			}
		}
	}
	// degree 3: offset sets (0,s,t), 1 <= s < t <= K
	for s := 1; s <= K; s++ {
		for t := s + 1; t <= K; t++ {
			for a := 0; a < 2; a++ {
				for b := 0; b < 2; b++ {
					for c := 0; c < 2; c++ {
						v := popcount(at(a) & rot(at(b), s%n, n) & rot(at(c), t%n, n))
						if v == 0 {
							continue
						}
						g := gcd(v, n)
						put(3)
						put(s)
						put(t)
						put(a)
						put(b)
						put(c)
						put(v / g)
						put(n / g)
					}
				}
			}
		}
	}
	var out [32]byte
	copy(out[:], h.Sum(nil))
	return out
}

func popcount(x uint64) int {
	c := 0
	for x != 0 {
		x &= x - 1
		c++
	}
	return c
}

// exactEqual compares the normalized (2,3)-marginals of two circular words.
func exactEqual(n1 int, w1 uint64, n2 int, w2 uint64) bool {
	m1 := (uint64(1) << uint(n1)) - 1
	m2 := (uint64(1) << uint(n2)) - 1
	at1 := func(a int) uint64 {
		if a == 1 {
			return w1
		}
		return ^w1 & m1
	}
	at2 := func(a int) uint64 {
		if a == 1 {
			return w2
		}
		return ^w2 & m2
	}
	for t := 1; t <= K; t++ {
		for a := 0; a < 2; a++ {
			for b := 0; b < 2; b++ {
				c1 := popcount(at1(a) & rot(at1(b), t%n1, n1))
				c2 := popcount(at2(a) & rot(at2(b), t%n2, n2))
				if c1*n2 != c2*n1 {
					return false
				}
			}
		}
	}
	for s := 1; s <= K; s++ {
		for t := s + 1; t <= K; t++ {
			for a := 0; a < 2; a++ {
				for b := 0; b < 2; b++ {
					for c := 0; c < 2; c++ {
						v1 := popcount(at1(a) & rot(at1(b), s%n1, n1) & rot(at1(c), t%n1, n1))
						v2 := popcount(at2(a) & rot(at2(b), s%n2, n2) & rot(at2(c), t%n2, n2))
						if v1*n2 != v2*n1 {
							return false
						}
					}
				}
			}
		}
	}
	return true
}

// vertices returns the set of K-mers of the circular word.
func vertices(n int, w uint64) []int {
	out := make([]int, 0, n)
	for i := 0; i < n; i++ {
		v := 0
		for j := 0; j < K; j++ {
			bit := (w >> uint((i+j)%n)) & 1
			v |= int(bit) << uint(j)
		}
		out = append(out, v)
	}
	return out
}

func sharedVertices(n1 int, w1 uint64, n2 int, w2 uint64) int {
	seen := map[int]bool{}
	for _, v := range vertices(n1, w1) {
		seen[v] = true
	}
	c := 0
	for _, v := range vertices(n2, w2) {
		if seen[v] {
			c++
		}
	}
	return c
}

func has(mask [2]uint64, v int) bool       { return mask[v>>6]&(1<<uint(v&63)) != 0 }
func with(mask [2]uint64, v int) [2]uint64 { mask[v>>6] |= 1 << uint(v&63); return mask }

func dfs(v int, mask [2]uint64, s int) {
	for b := 0; b < 2; b++ {
		nv := ((v & ((1 << (K - 1)) - 1)) << 1) | b
		if nv == s {
			n := len(letters)
			counts[n]++
			var w uint64
			for i := 0; i < n; i++ {
				w |= uint64(letters[i]) << uint(i)
			}
			recs = append(recs, rec{signature(n, w), n, w})
		} else if nv > s && !has(mask, nv) && len(letters) < maxlen {
			letters = append(letters, (nv>>(K-1))&1)
			dfs(nv, with(mask, nv), s)
			letters = letters[:len(letters)-1]
		}
	}
}

func main() {
	K, _ = strconv.Atoi(os.Args[1])
	maxlen, _ = strconv.Atoi(os.Args[2])
	out := os.Args[3]
	N = 1 << K
	counts = make([]int, maxlen+1)
	// Pass 1: count.
	for s := 0; s < N; s++ {
		letters = []int{(s >> (K - 1)) & 1}
		var m0 [2]uint64
		m0[s>>6] = 1 << uint(s&63)
		dfs(s, m0, s)
	}
	total := 0
	for n := 1; n <= maxlen; n++ {
		total += counts[n]
	}
	counts = make([]int, maxlen+1)
	recs = make([]rec, 0, total)
	// Pass 2: enumerate.
	for s := 0; s < N; s++ {
		letters = []int{(s >> (K - 1)) & 1}
		var m0 [2]uint64
		m0[s>>6] = 1 << uint(s&63)
		dfs(s, m0, s)
	}
	fmt.Printf("cycles=%d\n", len(recs))

	f, err := os.Create(out)
	if err != nil {
		panic(err)
	}
	defer f.Close()
	fmt.Fprintf(f, "K=%d maxlen=%d cycles=%d\n", K, maxlen, len(recs))
	for n := 1; n <= maxlen; n++ {
		if counts[n] > 0 {
			fmt.Fprintf(f, "len %d: %d\n", n, counts[n])
			fmt.Printf("len %d: %d\n", n, counts[n])
		}
	}

	sort.Slice(recs, func(i, j int) bool {
		si, sj := recs[i].sig, recs[j].sig
		for k := 0; k < 32; k++ {
			if si[k] != sj[k] {
				return si[k] < sj[k]
			}
		}
		return recs[i].w < recs[j].w
	})

	ngroups, maxgroup, pairs, mixedGroups, mixedPairs, sharedOne := 0, 0, 0, 0, 0, 0
	i := 0
	for i < len(recs) {
		j := i + 1
		for j < len(recs) && recs[j].sig == recs[i].sig {
			j++
		}
		// exact recheck inside the digest class
		members := []int{i}
		for x := i + 1; x < j; x++ {
			eq := false
			for _, y := range members {
				if exactEqual(recs[y].n, recs[y].w, recs[x].n, recs[x].w) {
					eq = true
					break
				}
			}
			if eq {
				members = append(members, x)
			} else {
				fmt.Printf("FALSE-POSITIVE digest class at %d\n", x)
			}
		}
		if len(members) > 1 {
			ngroups++
			if len(members) > maxgroup {
				maxgroup = len(members)
			}
			pairs += len(members) * (len(members) - 1) / 2
			mixedHere := false
			for x := 0; x < len(members); x++ {
				for y := x + 1; y < len(members); y++ {
					if recs[members[x]].n != recs[members[y]].n {
						mixedPairs++
						if !mixedHere {
							mixedGroups++
							mixedHere = true
						}
						fmt.Printf("MIXED-LEN %d %d\n", recs[members[x]].n, recs[members[y]].n)
					}
					if sharedVertices(recs[members[x]].n, recs[members[x]].w, recs[members[y]].n, recs[members[y]].w) == 1 {
						sharedOne++
						fmt.Printf("SHARED-ONE %d %d\n", recs[members[x]].n, recs[members[y]].n)
					}
				}
			}
		}
		i = j
	}
	fmt.Printf("groups=%d maxgroup=%d pairs=%d mixedGroups=%d mixedPairs=%d sharedOne=%d\n",
		ngroups, maxgroup, pairs, mixedGroups, mixedPairs, sharedOne)
	fmt.Fprintf(f, "groups=%d maxgroup=%d pairs=%d mixedGroups=%d mixedPairs=%d sharedOne=%d\n",
		ngroups, maxgroup, pairs, mixedGroups, mixedPairs, sharedOne)
}
