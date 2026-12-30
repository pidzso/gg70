package main

import (
	"fmt"
	"math/big"
	"sort"
	"strings"
)

// presentation of the kernel, simplified by Tietze moves; every move preserves the group
type Tz struct {
	ng    int
	rel   [][]int
	alive []bool
}

func (T *Tz) gens() []int {
	var L []int
	for g := 1; g <= T.ng; g++ {
		if T.alive[g] {
			L = append(L, g)
		}
	}
	return L
}

func (T *Tz) str() string {
	return strings.ReplaceAll(fmt.Sprint(T.rel), " ", ",")
}

func (T *Tz) clean() {
	seen := map[string]bool{}
	var R [][]int
	for _, w := range T.rel {
		w = reduceWord(w, nil)
		if len(w) == 0 {
			continue
		}
		k := cyc(w)
		if seen[k] {
			continue
		}
		seen[k] = true
		R = append(R, w)
	}
	sort.SliceStable(R, func(i, j int) bool { return len(R[i]) < len(R[j]) })
	T.rel = R
}

func inverse(w []int) []int {
	r := make([]int, len(w))
	for i, a := range w {
		r[len(w)-1-i] = -a
	}
	return r
}

// cheap: only eliminations that do not lengthen the presentation
func (T *Tz) simplify(cheap bool) {
	if T.alive == nil {
		T.alive = make([]bool, T.ng+1)
		for i := 1; i <= T.ng; i++ {
			T.alive[i] = true
		}
	}
	T.clean()
	for step := 0; step < 100000; step++ {
		if len(T.rel) == 0 {
			return
		}
		occ := make([]int, T.ng+1)
		tot := 0
		for _, r := range T.rel {
			tot += len(r)
			for _, a := range r {
				occ[abs(a)]++
			}
		}
		if tot > 20000 {
			return
		}
		best, bi, bg := 1<<30, -1, 0
		for i, r := range T.rel {
			if len(r) > 12 && bi >= 0 {
				break
			}
			for j, a := range r {
				once := true
				for l, b := range r {
					if l != j && abs(b) == abs(a) {
						once = false
						break
					}
				}
				if !once {
					continue
				}
				c := (len(r)-2)*(occ[abs(a)]-1) - len(r)
				if c < best {
					best, bi, bg = c, i, abs(a)
				}
			}
			if best < 0 && len(r) <= 3 {
				break
			}
		}
		if cheap && (bi < 0 || best > 0) {
			return
		}
		if bi < 0 {
			if T.shorten() {
				continue
			}
			return
		}
		if best > 0 && T.shorten() {
			continue
		}
		r := T.rel[bi]
		j := 0
		for abs(r[j]) != bg {
			j++
		}
		rest := append(append([]int{}, r[j+1:]...), r[:j]...)
		var val []int // value of +bg
		if r[j] > 0 {
			val = inverse(rest)
		} else {
			val = rest
		}
		iv := inverse(val)
		var R [][]int
		for i, w := range T.rel {
			if i == bi {
				continue
			}
			var o []int
			for _, a := range w {
				if a == bg {
					o = append(o, val...)
				} else if a == -bg {
					o = append(o, iv...)
				} else {
					o = append(o, a)
				}
			}
			R = append(R, o)
		}
		T.rel = R
		T.alive[bg] = false
		T.clean()
	}
}

// replace subwords longer than half of a relator by the shorter complement (and equal halves are left)
func (T *Tz) shorten() bool {
	ch := false
	for i := 0; i < len(T.rel) && i < 60; i++ {
		r := T.rel[i]
		n := len(r)
		if n > 40 {
			break
		}
		h := n/2 + 1
		tab := map[string][]int{}
		for _, w := range [][]int{r, inverse(r)} {
			for s := 0; s < n; s++ {
				k := make([]int, h)
				for t := range k {
					k[t] = w[(s+t)%n]
				}
				c := make([]int, 0, n-h)
				for t := h; t < n; t++ {
					c = append(c, w[(s+t)%n])
				}
				tab[ks(k)] = inverse(c)
			}
		}
		for j := range T.rel {
			if j == i {
				continue
			}
			for again := true; again; {
				again = false
				w := T.rel[j]
				if len(w) < h {
					break
				}
				for s := 0; s < len(w); s++ {
					k := make([]int, h)
					for t := range k {
						k[t] = w[(s+t)%len(w)]
					}
					if c, ok := tab[ks(k)]; ok {
						o := append([]int{}, c...)
						for t := h; t < len(w); t++ {
							o = append(o, w[(s+t)%len(w)])
						}
						T.rel[j] = reduceWord(o, nil)
						ch, again = true, true
						break
					}
				}
			}
		}
	}
	if ch {
		T.clean()
	}
	return ch
}

func ks(k []int) string {
	b := make([]byte, 0, 3*len(k))
	for _, a := range k {
		b = append(b, byte(a), byte(a>>8), byte(a>>16))
	}
	return string(b)
}

// rank and torsion of the abelianization
func (T *Tz) h1() (int, string) {
	G := T.gens()
	ix := map[int]int{}
	for i, g := range G {
		ix[g] = i
	}
	var M [][]*big.Int
	seen := map[string]bool{}
	for _, r := range T.rel {
		row := make([]int, len(G))
		nz := false
		for _, a := range r {
			if a > 0 {
				row[ix[a]]++
			} else {
				row[ix[-a]]--
			}
		}
		for _, a := range row {
			if a != 0 {
				nz = true
			}
		}
		k := fmt.Sprint(row)
		if nz && !seen[k] {
			seen[k] = true
			b := make([]*big.Int, len(row))
			for i, a := range row {
				b[i] = big.NewInt(int64(a))
			}
			M = append(M, b)
		}
	}
	d := smith(M, len(G))
	tor := ""
	for _, x := range d {
		if x.CmpAbs(big.NewInt(1)) != 0 {
			tor += x.String() + " "
		}
	}
	return len(G) - len(d), tor
}

// nonzero diagonal entries after integer row and column reduction (their product is right; divisibility not enforced)
func smith(M [][]*big.Int, nc int) []*big.Int {
	var D []*big.Int
	r := 0
	for c := 0; c < nc && r < len(M); {
		// smallest nonzero entry in the remaining block
		pi, pj := -1, -1
		for i := r; i < len(M); i++ {
			for j := c; j < nc; j++ {
				if M[i][j].Sign() != 0 && (pi < 0 || M[i][j].CmpAbs(M[pi][pj]) < 0) {
					pi, pj = i, j
				}
			}
		}
		if pi < 0 {
			break
		}
		M[r], M[pi] = M[pi], M[r]
		for i := range M {
			M[i][c], M[i][pj] = M[i][pj], M[i][c]
		}
		clean := true
		t, u := new(big.Int), new(big.Int)
		for i := r + 1; i < len(M); i++ {
			if M[i][c].Sign() == 0 {
				continue
			}
			t.Quo(M[i][c], M[r][c])
			for j := c; j < nc; j++ {
				u.Mul(t, M[r][j])
				M[i][j] = new(big.Int).Sub(M[i][j], u)
			}
			if M[i][c].Sign() != 0 {
				clean = false
			}
		}
		for j := c + 1; j < nc; j++ {
			if M[r][j].Sign() == 0 {
				continue
			}
			t.Quo(M[r][j], M[r][c])
			for i := r; i < len(M); i++ {
				u.Mul(t, M[i][c])
				M[i][j] = new(big.Int).Sub(M[i][j], u)
			}
			if M[r][j].Sign() != 0 {
				clean = false
			}
		}
		if clean {
			D = append(D, new(big.Int).Set(M[r][c]))
			r++
			c++
		}
	}
	return D
}

// three generators, all commutators among the relators, every relator trivial in Z^3
func (T *Tz) isZ3() bool {
	G := T.gens()
	if len(G) != 3 {
		return false
	}
	have := map[string]bool{}
	for _, r := range T.rel {
		s := map[int]int{}
		for _, a := range r {
			if a > 0 {
				s[a]++
			} else {
				s[-a]--
			}
		}
		for _, x := range s {
			if x != 0 {
				return false
			}
		}
		have[cyc(r)] = true
	}
	for i := 0; i < 3; i++ {
		for j := 0; j < i; j++ {
			a, b := G[i], G[j]
			if !have[cyc([]int{a, b, -a, -b})] && !have[cyc([]int{a, -b, -a, b})] {
				return false
			}
		}
	}
	return true
}
