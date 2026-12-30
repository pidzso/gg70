package main

// The closed 3-manifold M = T/ker(phi): tiles, glued face pairs (arcs), edges (relators).

type Cx struct {
	nt  int
	arc [][2]int // from tile, to tile
	rel [][]int  // arcs +-(i+1), closed walks
	st  []int    // start tile of a relator
}

func buildCx(T *Tester, G *PG, img []uint8) *Cx {
	X := T.X
	N := X.n * 48
	next := func(u, k int) int {
		x, p := int16(u/48), uint8(u%48)
		return int(T.nb(k, x))*48 + int(G.mul[p][T.lab(G, k, x)])
	}
	comp := func(ks ...int) ([]int, []int) {
		c := make([]int, N)
		for i := range c {
			c[i] = -1
		}
		var rep []int
		for x := 0; x < X.n; x++ {
			for _, p := range img {
				u := x*48 + int(p)
				if c[u] >= 0 {
					continue
				}
				c[u] = len(rep)
				q := []int{u}
				for i := 0; i < len(q); i++ {
					for _, k := range ks {
						w := next(q[i], k)
						if c[w] < 0 {
							c[w] = len(rep)
							q = append(q, w)
						}
					}
				}
				rep = append(rep, u)
			}
		}
		return c, rep
	}
	C := &Cx{}
	ti, tr := comp(0, 1, 2)
	C.nt = len(tr)
	// arcs: orbits of s0, s1, s3; the side of the representative is the start. A side is a class of s0, s1.
	fc, fr := comp(0, 1, 3)
	sd, _ := comp(0, 1)
	start := make([]int, len(fr))
	for i, u := range fr {
		C.arc = append(C.arc, [2]int{ti[u], ti[next(u, 3)]})
		start[i] = sd[u]
		if sd[next(u, 3)] == sd[u] {
			return nil // an element of the kernel fixes a face: torsion
		}
	}
	_, er := comp(0, 2, 3)
	for _, u := range er {
		var w []int
		z := u
		u0 := next(u, 0)
		for {
			if z == u0 {
				return nil // an element of the kernel turns an edge over: torsion
			}
			z = next(z, 2)
			f := fc[z]
			if sd[z] == start[f] {
				w = append(w, f+1)
			} else {
				w = append(w, -f-1)
			}
			if z == u0 {
				return nil
			}
			z = next(z, 3)
			if z == u {
				break
			}
		}
		C.rel = append(C.rel, w)
		C.st = append(C.st, ti[u])
	}
	return C
}

func (C *Cx) h1(p int64) int {
	rows := make([][]int64, len(C.rel))
	for i, w := range C.rel {
		r := make([]int64, len(C.arc))
		for _, a := range w {
			if a > 0 {
				r[a-1]++
			} else {
				r[-a-1]--
			}
		}
		for j := range r {
			r[j] = ((r[j] % p) + p) % p
		}
		rows[i] = r
	}
	return len(C.arc) - C.nt + 1 - rankp(rows, p)
}

func invp(a, p int64) int64 {
	r, e := int64(1), p-2
	for ; e > 0; e >>= 1 {
		if e&1 == 1 {
			r = r * a % p
		}
		a = a * a % p
	}
	return r
}

func rankp(rows [][]int64, p int64) int {
	if len(rows) == 0 {
		return 0
	}
	rk := 0
	for c := 0; c < len(rows[0]) && rk < len(rows); c++ {
		b := -1
		for i := rk; i < len(rows); i++ {
			if rows[i][c] != 0 {
				b = i
				break
			}
		}
		if b < 0 {
			continue
		}
		rows[rk], rows[b] = rows[b], rows[rk]
		v := int64(1)
		if p > 2 {
			v = invp(rows[rk][c], p)
		}
		var nz []int
		for j := c; j < len(rows[rk]); j++ {
			if rows[rk][j] != 0 {
				rows[rk][j] = rows[rk][j] * v % p
				nz = append(nz, j)
			}
		}
		for i := rk + 1; i < len(rows); i++ {
			if q := rows[i][c]; q != 0 {
				for _, j := range nz {
					rows[i][j] = (rows[i][j] + (p-q)*rows[rk][j]) % p
				}
			}
		}
		rk++
	}
	return rk
}

// cocycles arcs -> Z/p, zero on a spanning tree: a basis of H^1(M; Z/p)
func (C *Cx) cocycles(p int64) [][]int64 {
	tree := make([]bool, len(C.arc))
	in := make([]bool, C.nt)
	in[0] = true
	for ch := true; ch; {
		ch = false
		for i, a := range C.arc {
			if in[a[0]] != in[a[1]] {
				in[a[0]], in[a[1]] = true, true
				tree[i] = true
				ch = true
			}
		}
	}
	m := len(C.arc)
	var rows [][]int64
	for _, w := range C.rel {
		r := make([]int64, m)
		for _, a := range w {
			if a > 0 {
				r[a-1]++
			} else {
				r[-a-1] += p - 1
			}
		}
		for j := range r {
			r[j] %= p
		}
		rows = append(rows, r)
	}
	for i := range tree {
		if tree[i] {
			r := make([]int64, m)
			r[i] = 1
			rows = append(rows, r)
		}
	}
	// reduced echelon form
	rk := 0
	pc := make([]int, m)
	for i := range pc {
		pc[i] = -1
	}
	for c := 0; c < m && rk < len(rows); c++ {
		b := -1
		for i := rk; i < len(rows); i++ {
			if rows[i][c] != 0 {
				b = i
				break
			}
		}
		if b < 0 {
			continue
		}
		rows[rk], rows[b] = rows[b], rows[rk]
		v := int64(1)
		if p > 2 {
			v = invp(rows[rk][c], p)
		}
		for j := range rows[rk] {
			rows[rk][j] = rows[rk][j] * v % p
		}
		for i := range rows {
			if q := rows[i][c]; i != rk && q != 0 {
				for j := range rows[i] {
					rows[i][j] = (rows[i][j] + (p-q)*rows[rk][j]) % p
				}
			}
		}
		pc[c] = rk
		rk++
	}
	var out [][]int64
	for f := 0; f < m; f++ {
		if pc[f] >= 0 {
			continue
		}
		v := make([]int64, m)
		v[f] = 1
		for c := 0; c < m; c++ {
			if pc[c] >= 0 {
				v[c] = (p - rows[pc[c]][f]) % p
			}
		}
		out = append(out, v)
	}
	return out
}

// regular cover with group (Z/p)^k given by k cocycles; k = 1 here
func (C *Cx) cover(z []int64, p int) *Cx {
	D := &Cx{nt: C.nt * p}
	for i, a := range C.arc {
		for s := 0; s < p; s++ {
			D.arc = append(D.arc, [2]int{a[0]*p + s, a[1]*p + (s+int(z[i]))%p})
		}
	}
	for i, w := range C.rel {
		for s0 := 0; s0 < p; s0++ {
			s := s0
			var r []int
			for _, a := range w {
				if a > 0 {
					r = append(r, (a-1)*p+s+1)
					s = (s + int(z[a-1])) % p
				} else {
					s = (s + p - int(z[-a-1])) % p
					r = append(r, -((-a-1)*p + s + 1))
				}
			}
			if s != s0 {
				panic("cocycle")
			}
			D.rel = append(D.rel, r)
			D.st = append(D.st, C.st[i]*p+s0)
		}
	}
	return D
}

// true if every homology test agrees with M = 3-torus
func kernelTest(T *Tester, G *PG, img []uint8) bool {
	C := buildCx(T, G, img)
	if C == nil {
		return false
	}
	return C.torusLike([]int{2, 3})
}

func (C *Cx) torusLike(ps []int) bool {
	for _, p := range []int64{2, 3, 5, 7, 11, 10007} {
		if C.h1(p) != 3 {
			return false
		}
	}
	for _, p := range ps {
		z := C.cocycles(int64(p))
		if len(z) != 3 {
			panic("cocycles")
		}
		for a := 0; a < p; a++ {
			for b := 0; b < p; b++ {
				for c := 0; c < p; c++ {
					// first nonzero coefficient 1
					if !(a == 1 || a == 0 && b == 1 || a == 0 && b == 0 && c == 1) {
						continue
					}
					y := make([]int64, len(C.arc))
					for i := range y {
						y[i] = (int64(a)*z[0][i] + int64(b)*z[1][i] + int64(c)*z[2][i]) % int64(p)
					}
					D := C.cover(y, p)
					for _, q := range []int64{2, 3, 5, 10007} {
						if D.h1(q) != 3 {
							return false
						}
					}
				}
			}
		}
	}
	return true
}
