package main

import "fmt"

// drop a central generator (one that commutes with every other generator by a relator) from relators with exponent sum 0
func (T *Tz) central() bool {
	G := T.gens()
	have := map[string]bool{}
	for _, r := range T.rel {
		if len(r) == 4 {
			have[cyc(r)] = true
		}
	}
	ch := false
	for _, a := range G {
		ok := true
		for _, b := range G {
			if a != b && !have[cyc([]int{a, b, -a, -b})] {
				ok = false
			}
		}
		if !ok {
			continue
		}
		for i, r := range T.rel {
			if len(r) == 4 && r[0] == -r[2] && r[1] == -r[3] {
				continue
			}
			e, n := 0, 0
			var w []int
			for _, x := range r {
				if x == a {
					e++
					n++
				} else if x == -a {
					e--
					n++
				} else {
					w = append(w, x)
				}
			}
			if n > 0 && e == 0 {
				T.rel[i] = w
				ch = true
			}
		}
	}
	if ch {
		T.clean()
	}
	return ch
}

// small nonabelian groups as permutation groups
type FG struct {
	name string
	n    int
	mul  [][]int
	inv  []int
	cls  []int
}

func permGroup(name string, deg int, gens [][]int) *FG {
	id := make([]int, deg)
	for i := range id {
		id[i] = i
	}
	el := [][]int{id}
	ix := map[string]int{fmt.Sprint(id): 0}
	comp := func(a, b []int) []int {
		c := make([]int, deg)
		for i := range c {
			c[i] = b[a[i]]
		}
		return c
	}
	for i := 0; i < len(el); i++ {
		for _, g := range gens {
			c := comp(el[i], g)
			k := fmt.Sprint(c)
			if _, ok := ix[k]; !ok {
				ix[k] = len(el)
				el = append(el, c)
			}
		}
	}
	G := &FG{name: name, n: len(el), inv: make([]int, len(el))}
	for i, a := range el {
		r := make([]int, len(el))
		for j, b := range el {
			r[j] = ix[fmt.Sprint(comp(a, b))]
			if r[j] == 0 {
				G.inv[i] = j
			}
		}
		G.mul = append(G.mul, r)
	}
	seen := make([]bool, G.n)
	for i := range el {
		if !seen[i] {
			G.cls = append(G.cls, i)
			for h := range el {
				seen[G.mul[G.mul[h][i]][G.inv[h]]] = true
			}
		}
	}
	return G
}

// linear group over F_p acting on nonzero vectors
func linGroup(name string, p, d int, gens [][]int) *FG {
	n := 1
	for i := 0; i < d; i++ {
		n *= p
	}
	var ps [][]int
	for _, g := range gens {
		pm := make([]int, n)
		for v := 0; v < n; v++ {
			x := make([]int, d)
			t := v
			for i := range x {
				x[i] = t % p
				t /= p
			}
			w := 0
			for i := d - 1; i >= 0; i-- {
				s := 0
				for j := 0; j < d; j++ {
					s += x[j] * g[j*d+i]
				}
				w = w*p + ((s%p)+p)%p
			}
			pm[v] = w
		}
		ps = append(ps, pm)
	}
	return permGroup(name, n, ps)
}

var fgs []*FG

func initFG() {
	fgs = []*FG{
		permGroup("S3", 3, [][]int{{1, 0, 2}, {1, 2, 0}}),
		permGroup("D4", 4, [][]int{{1, 2, 3, 0}, {2, 1, 0, 3}}),
		linGroup("Q8", 3, 2, [][]int{{0, 1, -1, 0}, {1, 1, 1, -1}}),
		permGroup("D5", 5, [][]int{{1, 2, 3, 4, 0}, {0, 4, 3, 2, 1}}),
		permGroup("A4", 4, [][]int{{1, 2, 0, 3}, {1, 0, 3, 2}}),
		permGroup("D7", 7, [][]int{{1, 2, 3, 4, 5, 6, 0}, {0, 6, 5, 4, 3, 2, 1}}),
		linGroup("H3", 3, 3, [][]int{{1, 1, 0, 0, 1, 0, 0, 0, 1}, {1, 0, 0, 0, 1, 1, 0, 0, 1}}),
		permGroup("F20", 5, [][]int{{1, 2, 3, 4, 0}, {0, 2, 4, 1, 3}}),
		permGroup("F21", 7, [][]int{{1, 2, 3, 4, 5, 6, 0}, {0, 2, 4, 6, 1, 3, 5}}),
		permGroup("S4", 4, [][]int{{1, 2, 3, 0}, {1, 0, 2, 3}}),
		linGroup("SL23", 3, 2, [][]int{{1, 1, 0, 1}, {1, 0, 1, 1}}),
		permGroup("A5", 5, [][]int{{1, 2, 3, 4, 0}, {1, 2, 0, 3, 4}}),
		permGroup("S5", 5, [][]int{{1, 2, 3, 4, 0}, {1, 0, 2, 3, 4}}),
		linGroup("H5", 5, 3, [][]int{{1, 1, 0, 0, 1, 0, 0, 0, 1}, {1, 0, 0, 0, 1, 1, 0, 0, 1}}),
		linGroup("SL25", 5, 2, [][]int{{1, 1, 0, 1}, {1, 0, 1, 1}}),
		linGroup("L27", 2, 3, [][]int{{1, 1, 0, 0, 1, 0, 0, 0, 1}, {0, 1, 0, 0, 0, 1, 1, 0, 0}}),
		permGroup("A6", 6, [][]int{{1, 2, 3, 4, 0, 5}, {0, 1, 2, 4, 5, 3}}),
	}
}

// a homomorphism with nonabelian image proves that the group is not Z^3
func (T *Tz) nonabelianQuotient() string {
	if fgs == nil {
		initFG()
	}
	G := T.gens()
	if len(G) > 5 {
		return ""
	}
	for _, F := range fgs {
		if len(G) == 4 && F.n > 60 || len(G) == 5 && F.n > 12 {
			continue
		}
		val := make([]int, T.ng+1)
		// relators indexed by the last generator they need
		at := make([][][]int, len(G))
		pos := map[int]int{}
		for i, g := range G {
			pos[g] = i
		}
		for _, r := range T.rel {
			k := 0
			for _, a := range r {
				if pos[abs(a)] > k {
					k = pos[abs(a)]
				}
			}
			at[k] = append(at[k], r)
		}
		found := false
		var rec func(i int)
		rec = func(i int) {
			if found {
				return
			}
			if i == len(G) {
				for a := range G {
					for b := 0; b < a; b++ {
						x, y := val[G[a]], val[G[b]]
						if F.mul[x][y] != F.mul[y][x] {
							found = true
						}
					}
				}
				return
			}
			try := func(e int) {
				val[G[i]] = e
				for _, r := range at[i] {
					c := 0
					for _, a := range r {
						if a > 0 {
							c = F.mul[c][val[a]]
						} else {
							c = F.mul[c][F.inv[val[-a]]]
						}
					}
					if c != 0 {
						return
					}
				}
				rec(i + 1)
			}
			if i == 0 {
				for _, e := range F.cls {
					try(e)
				}
			} else {
				for e := 0; e < F.n && !found; e++ {
					try(e)
				}
			}
		}
		rec(0)
		if found {
			s := F.name
			for _, g := range G {
				s += fmt.Sprintf(" %d", val[g])
			}
			return s
		}
	}
	return ""
}

// For Z^3 every subgroup of index p has first homology Z^3. For each epimorphism to Z/p (p = 2, 3, 5) the first homology of
// the kernel is computed modulo 2, 3 and a large prime; a dimension different from 3 excludes Z^3.
func (T *Tz) coverTest() bool {
	G := T.gens()
	n := len(G)
	ix := map[int]int{}
	for i, g := range G {
		ix[g] = i
	}
	for _, p := range []int{2, 3, 5} {
		var M [][]int
		for _, r := range T.rel {
			row := make([]int, n)
			for _, a := range r {
				if a > 0 {
					row[ix[a]]++
				} else {
					row[ix[-a]]--
				}
			}
			M = append(M, row)
		}
		B := nullMod(M, n, p)
		if len(B) != 3 {
			return false
		}
		for c := 1; c < p*p*p; c++ {
			v := []int{c % p, c / p % p, c / p / p}
			// first nonzero coordinate 1
			j := 0
			for v[j] == 0 {
				j++
			}
			if v[j] != 1 {
				continue
			}
			chi := make([]int, n)
			for i := range chi {
				chi[i] = (v[0]*B[0][i] + v[1]*B[1][i] + v[2]*B[2][i]) % p
			}
			// generators (s, g), s in Z/p; tree: powers of one generator with nonzero chi
			j = 0
			for chi[j] == 0 {
				j++
			}
			var R [][]int
			for s, k := 0, 0; k < p-1; k++ {
				row := make([]int, p*n)
				row[s*n+j] = 1
				R = append(R, row)
				s = (s + chi[j]) % p
			}
			for _, r := range T.rel {
				for s0 := 0; s0 < p; s0++ {
					row := make([]int, p*n)
					s := s0
					for _, a := range r {
						if a > 0 {
							row[s*n+ix[a]]++
							s = (s + chi[ix[a]]) % p
						} else {
							s = (s + p - chi[ix[-a]]) % p
							row[s*n+ix[-a]]--
						}
					}
					R = append(R, row)
				}
			}
			for _, l := range []int{2, 3, 10007} {
				if len(nullMod(R, p*n, l)) != 3 {
					return false
				}
			}
		}
	}
	return true
}

// basis of the right nullspace modulo a prime
func nullMod(M [][]int, n, p int) [][]int {
	A := make([][]int, len(M))
	for i, r := range M {
		A[i] = make([]int, n)
		for j, x := range r {
			A[i][j] = ((x % p) + p) % p
		}
	}
	r := 0
	var pc []int
	isP := make([]bool, n)
	for c := 0; c < n && r < len(A); c++ {
		k := -1
		for i := r; i < len(A); i++ {
			if A[i][c] != 0 {
				k = i
				break
			}
		}
		if k < 0 {
			continue
		}
		A[r], A[k] = A[k], A[r]
		iv := 1
		for e, b := p-2, A[r][c]; e > 0; e >>= 1 {
			if e&1 == 1 {
				iv = iv * b % p
			}
			b = b * b % p
		}
		for j := c; j < n; j++ {
			A[r][j] = A[r][j] * iv % p
		}
		for i := range A {
			if f := A[i][c]; i != r && f != 0 {
				for j := c; j < n; j++ {
					A[i][j] = ((A[i][j]-f*A[r][j])%p + p) % p
				}
			}
		}
		pc = append(pc, c)
		isP[c] = true
		r++
	}
	var B [][]int
	for c := 0; c < n; c++ {
		if isP[c] {
			continue
		}
		v := make([]int, n)
		v[c] = 1
		for i, q := range pc {
			v[q] = (p - A[i][c]) % p
		}
		B = append(B, v)
	}
	return B
}
