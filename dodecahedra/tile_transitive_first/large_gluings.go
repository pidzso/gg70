package main

import "math/bits"

// Gluings with very many admissible branchings: every crystallographic group H has dim Hom(H, F_2) <= 6 and
// dim Hom(H, F_3) <= 4 (three from the lattice, at most 3 respectively 1 from the point group). Both dimensions of the
// orbifold group depend only on which edge orders are even, respectively divisible by 3.
func (q *Q) homologyFilter(L *Leaf) func(v []int) bool {
	P := q.pres(make([]int, q.n), L)
	if P == nil || P.ng > 63 || len(L.rs) > 64 { // the bit rows below hold 64 generators and 64 edge orbits: no filter otherwise
		return func(v []int) bool { return true }
	}
	m2 := map[uint64]bool{}
	m3 := map[uint64]bool{}
	return func(v []int) bool {
		var a, b uint64
		for e, x := range v {
			if x%2 == 0 {
				a |= 1 << uint(e)
			}
			if x%3 == 0 {
				b |= 1 << uint(e)
			}
		}
		r, h := m2[a]
		if !h {
			var piv [64]uint64
			rk := 0
			for _, w := range P.rel {
				if w.v == 0 && a>>uint(w.e)&1 == 1 || w.v != 0 && w.v%2 == 0 {
					continue
				}
				var row uint64
				for _, g := range w.w {
					row ^= 1 << uint(abs(g))
				}
				for row != 0 {
					l := bits.TrailingZeros64(row)
					if piv[l] == 0 {
						piv[l] = row
						rk++
						break
					}
					row ^= piv[l]
				}
			}
			r = P.ng-rk <= 6
			m2[a] = r
		}
		if !r {
			return false
		}
		r, h = m3[b]
		if !h {
			var M [][]int
			for _, w := range P.rel {
				if w.v == 0 && b>>uint(w.e)&1 == 1 || w.v != 0 && w.v%3 == 0 {
					continue
				}
				row := make([]int, P.ng)
				for _, g := range w.w {
					if g > 0 {
						row[g-1]++
					} else {
						row[-g-1]--
					}
				}
				M = append(M, row)
			}
			r = len(nullMod(M, P.ng, 3)) <= 4
			m3[b] = r
		}
		return r
	}
}
