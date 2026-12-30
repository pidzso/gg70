package main

// Linear relaxation of the lifting problem. Oh = N x| C with N = diagonal matrices, C = permutation matrices, and
// D6h = N x C with N = centre, C a dihedral group of order 6. For a given homomorphism to C = S3 the N-parts of the generators
// are unknown vectors over F_2, and every relator gives linear conditions: its N-part lies in the affine hull of the set
// allowed by the required order. No solution of the linear system = no lift.

type heq struct {
	f int // functional on N (bit mask)
	c int // value
}

type Lin struct {
	k    int
	cos  []int   // element -> coset index used by Quo
	np   []int   // element -> N-part bits
	act  [][]int // act[coset][bit] = image bits of the basis vector under conjugation by the complement element
	at   [][]int // at[coset][n] = element
	word [7][]*[]heq
	gen  map[[4]int]*[]heq
}

var lins []*Lin

func mkLin(G *PG, U *Quo) *Lin {
	L := &Lin{cos: U.img, gen: map[[4]int]*[]heq{}}
	var N []int
	for i := range G.mat {
		if U.img[i] == 0 {
			N = append(N, i)
		}
	}
	// complement: a subgroup of order 6 meeting N trivially
	var C []int
	for a := range G.mat {
		for b := range G.mat {
			if C != nil || G.ord[a] != 3 || G.ord[b] != 2 {
				continue
			}
			H := G.closure([]int{a, b})
			if len(H) != 6 {
				continue
			}
			ok := true
			for _, h := range H {
				ok = ok && (h == 0 || U.img[h] != 0)
			}
			if ok {
				C = H
			}
		}
	}
	// basis of N
	bits := map[int]int{0: 0}
	for _, x := range N {
		if _, ok := bits[x]; ok {
			continue
		}
		m := map[int]int{}
		for y, b := range bits {
			m[y] = b
			m[G.mul[y][x]] = b | 1<<uint(L.k)
		}
		bits = m
		L.k++
	}
	if len(bits) != len(N) || len(C)*len(N) != G.n {
		panic("no splitting")
	}
	basis := make([]int, L.k)
	for x, b := range bits {
		for i := range basis {
			if b == 1<<uint(i) {
				basis[i] = x
			}
		}
	}
	comp := make([]int, 6)
	for _, c := range C {
		comp[U.img[c]] = c
	}
	L.np = make([]int, G.n)
	L.at = make([][]int, 6)
	L.act = make([][]int, 6)
	for k, c := range comp {
		L.at[k] = make([]int, len(N))
		for x, b := range bits {
			e := G.mul[x][c]
			L.np[e] = b
			L.at[k][b] = e
		}
		for i := 0; i < L.k; i++ {
			L.act[k] = append(L.act[k], bits[G.mul[G.mul[c][basis[i]]][G.inv[c]]])
		}
	}
	for v := 1; v <= 6; v++ {
		for k := 0; k < 6; k++ {
			L.word[v] = append(L.word[v], L.hull(k, func(e int) bool { return G.ord[e] == v }))
		}
	}
	for k := 0; k < 6; k++ {
		for _, d := range []int{-1, 1} {
			for r := 0; r < 2; r++ {
				for v := 0; v <= 6; v++ {
					L.gen[[4]int{k, d, r, v}] = L.hull(k, func(e int) bool {
						return G.det[e] == d && (r == 0 || G.refl[e]) && (v == 0 || G.ord[e] == v)
					})
				}
			}
		}
	}
	return L
}

// equations of the affine hull of the allowed N-parts in a coset; nil if nothing is allowed
func (L *Lin) hull(k int, ok func(e int) bool) *[]heq {
	var A []int
	for n, e := range L.at[k] {
		if ok(e) {
			A = append(A, n)
		}
	}
	if len(A) == 0 {
		return nil
	}
	R := []heq{}
	for f := 1; f < 1<<uint(L.k); f++ {
		c := parity(f & A[0])
		all := true
		for _, n := range A {
			all = all && parity(f&n) == c
		}
		if all {
			R = append(R, heq{f, c})
		}
	}
	return &R
}

func parity(x int) int {
	p := 0
	for ; x != 0; x &= x - 1 {
		p ^= 1
	}
	return p
}

// can the homomorphism res to S3 with the forced orders fv be lifted, as far as linear algebra over F_2 can see?
func (P *Pres) linear(L *Lin, U *Quo, res, fv []int) bool {
	const one = uint64(1) << 63
	var piv [64]uint64
	add := func(r uint64) bool {
		for r&^one != 0 {
			b := 0
			for r>>uint(b)&1 == 0 {
				b++
			}
			if piv[b] == 0 {
				piv[b] = r
				return true
			}
			r ^= piv[b]
		}
		return r == 0
	}
	k := L.k
	for g := 1; g <= P.ng; g++ {
		r := 0
		if P.refl[g] {
			r = 1
		}
		h := L.gen[[4]int{res[g], P.det[g], r, 0}]
		if h == nil {
			return false
		}
		for _, q := range *h {
			row := uint64(q.f) << uint(k*(g-1))
			if q.c == 1 {
				row |= one
			}
			if !add(row) {
				return false
			}
		}
	}
	for _, r := range P.rel {
		v := r.v
		if v == 0 {
			v = fv[r.e]
			if v == 0 {
				continue
			}
		}
		// N-part of the word as k linear forms
		var F [3]uint64
		c := 0
		term := func(g, m int) { // add the image of n_g under the complement element of coset m
			for i := 0; i < k; i++ {
				a := L.act[m][i]
				for j := 0; j < k; j++ {
					if a>>uint(j)&1 == 1 {
						F[j] ^= 1 << uint(k*(g-1)+i)
					}
				}
			}
		}
		for _, a := range r.w {
			if a > 0 {
				term(a, c)
				c = U.mul[c][res[a]]
			} else {
				c = U.mul[c][U.inv[res[-a]]]
				term(-a, c)
			}
		}
		h := L.word[v][c]
		if h == nil {
			return false
		}
		for _, q := range *h {
			var row uint64
			for j := 0; j < k; j++ {
				if q.f>>uint(j)&1 == 1 {
					row ^= F[j]
				}
			}
			if q.c == 1 {
				row ^= one
			}
			if !add(row) {
				return false
			}
		}
	}
	return true
}
