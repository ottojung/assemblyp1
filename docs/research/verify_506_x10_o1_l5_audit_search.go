// Independent exact pair census in B(q,k), window length L = k+1.
//
// Written for the audit of docs/research/x10-o1-l5-506.md (#506, milestone 2,
// O1).  No code is shared with the packet verifier or the packet Go searcher:
// this program is a two-pass streaming design of its own (a counting hash map
// in pass 1, a second enumeration keeping only the words of buckets with
// multiplicity >= 2, then exact cross-multiplied integer rechecks), with its
// own signature hash.
//
// Convention (the one stated in the packet note): a simple cycle is a circular
// word with all k-mers distinct, every length n >= 1 (loops included), counted
// once, from its minimum vertex.  A pair is kept when gcd(|C|,|Y|) > 1 and the
// normalized degree-2 and degree-3 marginals agree pattern by pattern, the
// offset sets taken through 0 (equivalent to all offset sets by rotation
// invariance).  A hash collision can only merge buckets, never lose a true
// pair, because every grouped pair is rechecked exactly.
//
// Run: go run verify_506_x10_o1_l5_audit_search.go q k maxlen [detailcap]
// Prints the cycle count, cycle-length histogram, pair count, shared-vertex
// histogram, pair-length histogram, and one detail line per pair of cycles
// with both lengths <= detailcap (words, lengths, shared vertices, degree-4
// equality).
package main

import (
	"fmt"
	"math/big"
	"os"
	"sort"
	"strconv"
	"time"
)

var (
	q, K, L, maxlen, detailcap, V int
	letters                       []byte
	used                          []bool
	cycles                        int64
	cycLen                        []int64
)

func gcd(a, b int) int {
	for b != 0 {
		a, b = b, a%b
	}
	return a
}

func mix(x uint64) uint64 {
	x += 0x9e3779b97f4a7c15
	x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9
	x = (x ^ (x >> 27)) * 0x94d049bb133111eb
	return x ^ (x >> 31)
}

// signature hash of the exact normalized degree-2,3 marginals of w.
func sigHash(w []byte) uint64 {
	n := len(w)
	d := make([]byte, n+L)
	for i := range d {
		d[i] = w[i%n]
	}
	h := uint64(0x243f6a8885a308d3)
	cnt2 := make([]int, q*q)
	cnt3 := make([]int, q*q*q)
	for t := 1; t < L; t++ {
		for i := range cnt2 {
			cnt2[i] = 0
		}
		for i := 0; i < n; i++ {
			cnt2[int(d[i])*q+int(d[i+t])]++
		}
		for p, c := range cnt2 {
			if c == 0 {
				continue
			}
			g := gcd(c, n)
			h = mix(h ^ mix(uint64(t)<<40^uint64(p)<<8^uint64(c/g)))
			h = mix(h ^ uint64(n/g))
		}
	}
	for s := 1; s < L; s++ {
		for t := s + 1; t < L; t++ {
			for i := range cnt3 {
				cnt3[i] = 0
			}
			for i := 0; i < n; i++ {
				cnt3[(int(d[i])*q+int(d[i+s]))*q+int(d[i+t])]++
			}
			for p, c := range cnt3 {
				if c == 0 {
					continue
				}
				g := gcd(c, n)
				h = mix(h ^ mix(uint64(s*100+t)<<40^uint64(p)<<8^uint64(c/g)))
				h = mix(h ^ uint64(n/g))
			}
		}
	}
	return h
}

func exactEqual(a, b []byte) bool {
	na, nb := len(a), len(b)
	da := make([]byte, na+L)
	db := make([]byte, nb+L)
	for i := range da {
		da[i] = a[i%na]
	}
	for i := range db {
		db[i] = b[i%nb]
	}
	ca2 := make([]int, q*q)
	cb2 := make([]int, q*q)
	for t := 1; t < L; t++ {
		for i := range ca2 {
			ca2[i], cb2[i] = 0, 0
		}
		for i := 0; i < na; i++ {
			ca2[int(da[i])*q+int(da[i+t])]++
		}
		for i := 0; i < nb; i++ {
			cb2[int(db[i])*q+int(db[i+t])]++
		}
		for p := range ca2 {
			if ca2[p]*nb != cb2[p]*na {
				return false
			}
		}
	}
	ca3 := make([]int, q*q*q)
	cb3 := make([]int, q*q*q)
	for s := 1; s < L; s++ {
		for t := s + 1; t < L; t++ {
			for i := range ca3 {
				ca3[i], cb3[i] = 0, 0
			}
			for i := 0; i < na; i++ {
				ca3[(int(da[i])*q+int(da[i+s]))*q+int(da[i+t])]++
			}
			for i := 0; i < nb; i++ {
				cb3[(int(db[i])*q+int(db[i+s]))*q+int(db[i+t])]++
			}
			for p := range ca3 {
				if ca3[p]*nb != cb3[p]*na {
					return false
				}
			}
		}
	}
	return true
}

func exactEqual4(a, b []byte) bool {
	na, nb := len(a), len(b)
	da := make([]byte, na+L)
	db := make([]byte, nb+L)
	for i := range da {
		da[i] = a[i%na]
	}
	for i := range db {
		db[i] = b[i%nb]
	}
	for s := 1; s < L; s++ {
		for t := s + 1; t < L; t++ {
			for u := t + 1; u < L; u++ {
				ca := make([]int, q*q*q*q)
				cb := make([]int, q*q*q*q)
				for i := 0; i < na; i++ {
					ca[((int(da[i])*q+int(da[i+s]))*q+int(da[i+t]))*q+int(da[i+u])]++
				}
				for i := 0; i < nb; i++ {
					cb[((int(db[i])*q+int(db[i+s]))*q+int(db[i+t]))*q+int(db[i+u])]++
				}
				for p := range ca {
					if ca[p]*nb != cb[p]*na {
						return false
					}
				}
			}
		}
	}
	return true
}

// determinant by Bareiss fraction-free elimination over big.Int.
func determinant(M [][]*big.Int) *big.Int {
	n := len(M)
	if n == 0 {
		return big.NewInt(1)
	}
	A := make([][]*big.Int, n)
	for i := range M {
		A[i] = make([]*big.Int, n)
		for j := range M[i] {
			A[i][j] = new(big.Int).Set(M[i][j])
		}
	}
	sign := 1
	prev := big.NewInt(1)
	for k := 0; k < n-1; k++ {
		if A[k][k].Sign() == 0 {
			piv := -1
			for i := k + 1; i < n; i++ {
				if A[i][k].Sign() != 0 {
					piv = i
					break
				}
			}
			if piv < 0 {
				return big.NewInt(0)
			}
			A[k], A[piv] = A[piv], A[k]
			sign = -sign
		}
		for i := k + 1; i < n; i++ {
			for j := k + 1; j < n; j++ {
				num := new(big.Int).Mul(A[i][j], A[k][k])
				num.Sub(num, new(big.Int).Mul(A[i][k], A[k][j]))
				A[i][j] = num.Quo(num, prev)
			}
		}
		prev = A[k][k]
	}
	res := new(big.Int).Set(A[n-1][n-1])
	if sign < 0 {
		res.Neg(res)
	}
	return res
}

// exact Euler-fibre quotient Q(1,1) = t_w prod(out-1)! / prod c! of the pair.
func quotient(a, b []byte) *big.Rat {
	edges := make(map[string]int)
	vertSet := make(map[string]bool)
	for _, w := range [][]byte{a, b} {
		n := len(w)
		for i := 0; i < n; i++ {
			e := make([]byte, L)
			for j := 0; j < L; j++ {
				e[j] = w[(i+j)%n]
			}
			edges[string(e)]++
			vertSet[string(e[:L-1])] = true
			vertSet[string(e[1:])] = true
		}
	}
	verts := make([]string, 0, len(vertSet))
	for v := range vertSet {
		verts = append(verts, v)
	}
	sort.Strings(verts)
	idx := make(map[string]int, len(verts))
	for i, v := range verts {
		idx[v] = i
	}
	nv := len(verts)
	outdeg := make([]int, nv)
	lap := make([][]*big.Int, nv)
	for i := range lap {
		lap[i] = make([]*big.Int, nv)
		for j := range lap[i] {
			lap[i][j] = new(big.Int)
		}
	}
	for e, c := range edges {
		u, v := idx[e[:L-1]], idx[e[1:]]
		outdeg[u] += c
		lap[v][v].Add(lap[v][v], big.NewInt(int64(c)))
		if u != v {
			lap[v][u].Sub(lap[v][u], big.NewInt(int64(c)))
		}
	}
	rows := make([]int, 0, nv-1)
	for i := 0; i < nv; i++ {
		if i != idx[verts[0]] {
			rows = append(rows, i)
		}
	}
	minor := make([][]*big.Int, len(rows))
	for i, r := range rows {
		minor[i] = make([]*big.Int, len(rows))
		for j, c := range rows {
			minor[i][j] = lap[r][c]
		}
	}
	tw := determinant(minor)
	num := new(big.Int).Set(tw)
	fact := func(n int) *big.Int {
		r := big.NewInt(1)
		for i := 2; i <= n; i++ {
			r.Mul(r, big.NewInt(int64(i)))
		}
		return r
	}
	for _, d := range outdeg {
		num.Mul(num, fact(d-1))
	}
	den := big.NewInt(1)
	for _, c := range edges {
		den.Mul(den, fact(c))
	}
	return new(big.Rat).SetFrac(num, den)
}

func wordString(w []byte) string {
	s := make([]byte, len(w))
	for i, x := range w {
		s[i] = '0' + x
	}
	return string(s)
}

func sharedVerts(a, b []byte) int {
	na, nb := len(a), len(b)
	set := make(map[int]bool, na)
	for i := 0; i < na; i++ {
		v := 0
		for j := 0; j < K; j++ {
			v = v*q + int(a[(i+j)%na])
		}
		set[v] = true
	}
	seen := make(map[int]bool, nb)
	cnt := 0
	for i := 0; i < nb; i++ {
		v := 0
		for j := 0; j < K; j++ {
			v = v*q + int(b[(i+j)%nb])
		}
		if set[v] && !seen[v] {
			cnt++
		}
		seen[v] = true
	}
	return cnt
}

func main() {
	q, _ = strconv.Atoi(os.Args[1])
	K, _ = strconv.Atoi(os.Args[2])
	maxlen, _ = strconv.Atoi(os.Args[3])
	detailcap = 0
	if len(os.Args) > 4 {
		detailcap, _ = strconv.Atoi(os.Args[4])
	}
	L = K + 1
	V = 1
	for i := 0; i < K; i++ {
		V *= q
	}
	letters = make([]byte, K+maxlen+1)
	used = make([]bool, V)
	cycLen = make([]int64, maxlen+1)
	tab := make(map[uint64]uint32, 1<<22)
	t0 := time.Now()

	var dfs func(v, start, depth int)
	dfs = func(v, start, depth int) {
		for b := 0; b < q; b++ {
			nv := (v*q + b) % V
			letters[K+depth] = byte(b)
			nd := depth + 1
			if nv == start {
				if nd <= maxlen {
					cycles++
					cycLen[nd]++
					tab[sigHash(letters[:nd])]++
				}
			} else if nv > start && !used[nv] && nd < maxlen {
				used[nv] = true
				dfs(nv, start, nd)
				used[nv] = false
			}
		}
	}
	for s := 0; s < V; s++ {
		x := s
		for i := K - 1; i >= 0; i-- {
			letters[i] = byte(x % q)
			x /= q
		}
		used[s] = true
		dfs(s, s, 0)
		used[s] = false
	}
	fmt.Printf("q=%d k=%d L=%d maxlen=%d cycles=%d enumTime=%v buckets=%d\n",
		q, K, L, maxlen, cycles, time.Since(t0), len(tab))
	fmt.Printf("cycleLenHist=")
	for n := 1; n <= maxlen; n++ {
		if cycLen[n] > 0 {
			fmt.Printf("%d:%d ", n, cycLen[n])
		}
	}
	fmt.Printf("\n")

	type rec struct {
		h uint64
		w []byte
	}
	var recs []rec
	var dfs2 func(v, start, depth int)
	dfs2 = func(v, start, depth int) {
		for b := 0; b < q; b++ {
			nv := (v*q + b) % V
			letters[K+depth] = byte(b)
			nd := depth + 1
			if nv == start {
				if nd <= maxlen {
					h := sigHash(letters[:nd])
					if tab[h] >= 2 {
						w := make([]byte, nd)
						copy(w, letters[:nd])
						recs = append(recs, rec{h: h, w: w})
					}
				}
			} else if nv > start && !used[nv] && nd < maxlen {
				used[nv] = true
				dfs2(nv, start, nd)
				used[nv] = false
			}
		}
	}
	for s := 0; s < V; s++ {
		x := s
		for i := K - 1; i >= 0; i-- {
			letters[i] = byte(x % q)
			x /= q
		}
		used[s] = true
		dfs2(s, s, 0)
		used[s] = false
	}
	sort.Slice(recs, func(i, j int) bool { return recs[i].h < recs[j].h })
	pairsAll, pairsG, sharedOneAll, sharedOneG := int64(0), int64(0), int64(0), int64(0)
	hist := make(map[int]int64)
	pairLen := make(map[[2]int]int64)
	detail, detailLenEq, detailD4Diff := int64(0), int64(0), int64(0)
	for i := 0; i < len(recs); {
		j := i
		for j < len(recs) && recs[j].h == recs[i].h {
			j++
		}
		for a := i; a < j; a++ {
			for b := a + 1; b < j; b++ {
				wa, wb := recs[a].w, recs[b].w
				if !exactEqual(wa, wb) {
					continue
				}
				pairsAll++
				sc := sharedVerts(wa, wb)
				g := gcd(len(wa), len(wb)) > 1
				if sc == 1 {
					sharedOneAll++
				}
				if g {
					pairsG++
					hist[sc]++
					la, lb := len(wa), len(wb)
					if la > lb {
						la, lb = lb, la
					}
					pairLen[[2]int{la, lb}]++
					if sc == 1 {
						sharedOneG++
					}
					if detailcap > 0 && len(wa) <= detailcap && len(wb) <= detailcap {
						detail++
						if len(wa) == len(wb) {
							detailLenEq++
						}
						d4 := exactEqual4(wa, wb)
						if !d4 {
							detailD4Diff++
						}
						fmt.Printf("PAIR k=%d len=%d,%d d4eq=%v Q11=%s A=%s B=%s\n",
							sc, len(wa), len(wb), d4, quotient(wa, wb).RatString(),
							wordString(wa), wordString(wb))
					}
				}
			}
		}
		i = j
	}
	fmt.Printf("pairsAll=%d pairsG=%d sharedOneAll=%d sharedOneG=%d hist=",
		pairsAll, pairsG, sharedOneAll, sharedOneG)
	keys := make([]int, 0, len(hist))
	for k := range hist {
		keys = append(keys, k)
	}
	sort.Ints(keys)
	for _, k := range keys {
		fmt.Printf("%d:%d ", k, hist[k])
	}
	fmt.Printf("\npairLenHist=")
	lkeys := make([][2]int, 0, len(pairLen))
	for k := range pairLen {
		lkeys = append(lkeys, k)
	}
	sort.Slice(lkeys, func(i, j int) bool {
		if lkeys[i][0] != lkeys[j][0] {
			return lkeys[i][0] < lkeys[j][0]
		}
		return lkeys[i][1] < lkeys[j][1]
	})
	for _, k := range lkeys {
		fmt.Printf("(%d,%d):%d ", k[0], k[1], pairLen[k])
	}
	fmt.Printf("\ndetailPairs=%d detailLenEq=%d detailD4Diff=%d totalTime=%v\n",
		detail, detailLenEq, detailD4Diff, time.Since(t0))
}
