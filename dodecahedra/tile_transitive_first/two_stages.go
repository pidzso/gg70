package main

// Two-stage search: a homomorphism to Oh or D6h is first enumerated modulo the normal subgroup N (diagonal matrices of Oh,
// centre of D6h); the quotient is S3 in both cases.

type Quo struct {
	n    int
	img  []int // element -> coset
	mul  [][]int
	inv  []int
	ord  []int
	conj [][]int
	refl []bool // coset contains a reflection
}

var quos []*Quo

func mkQuo(G *PG) *Quo {
	var N []int
	if G.name == "Oh" {
		for i, m := range G.mat {
			if m[1] == 0 && m[2] == 0 && m[3] == 0 && m[5] == 0 && m[6] == 0 && m[7] == 0 {
				N = append(N, i)
			}
		}
	} else {
		for i := range G.mat {
			c := true
			for j := range G.mat {
				c = c && G.mul[i][j] == G.mul[j][i]
			}
			if c {
				N = append(N, i)
			}
		}
	}
	q := &Quo{img: make([]int, G.n)}
	for i := range q.img {
		q.img[i] = -1
	}
	var rep []int
	for i := range G.mat {
		if q.img[i] < 0 {
			for _, x := range N {
				q.img[G.mul[i][x]] = q.n
			}
			rep = append(rep, i)
			q.n++
		}
	}
	if q.n != 6 {
		panic("quotient is not S3")
	}
	q.refl = make([]bool, q.n)
	for i, r := range G.refl {
		if r {
			q.refl[q.img[i]] = true
		}
	}
	q.inv = make([]int, q.n)
	for i, a := range rep {
		r := make([]int, q.n)
		for j, b := range rep {
			r[j] = q.img[G.mul[a][b]]
			if r[j] == 0 {
				q.inv[i] = j
			}
		}
		q.mul = append(q.mul, r)
		o, k := 1, i
		for k != 0 {
			k = q.img[G.mul[rep[k]][a]]
			o++
		}
		q.ord = append(q.ord, o)
	}
	for h := range rep {
		r := make([]int, q.n)
		for x := range r {
			r[x] = q.mul[q.mul[h][x]][q.inv[h]]
		}
		q.conj = append(q.conj, r)
	}
	return q
}

// orders v (1,2,3,4,6) with v*r >= 3 that are multiples of o; the k-th one (k=0,1), 99 if none
func multDeg(r, o, k int) int {
	for _, v := range []int{1, 2, 3, 4, 6} {
		if v*r >= 3 && v%o == 0 {
			if k == 0 {
				return v
			}
			k--
		}
	}
	return 99
}

// enumerate homomorphisms to the quotient; f gets the images and the forced orders
func (q *Q) stage1(P *Pres, U *Quo, L *Leaf, S *BrSet, f func(val, fv []int)) {
	ne := len(L.rs)
	val := make([]int, P.ng+1)
	for i := range val {
		val[i] = -1
	}
	fv := make([]int, ne)
	only := -1
	var rec func(cent []int)
	rec = func(cent []int) {
		stat2[3]++
		var setA [40]int
		set := setA[:0]
		var fv0 [64]int
		copy(fv0[:], fv)
		ok := true
		bg, bs := 0, 1<<30
		var oA [64]int
		o := oA[:ne]
		for ch := true; ch && ok; {
			ch = false
			bg, bs = 0, 1<<30
			for i := range o {
				o[i] = 1
			}
			for _, r := range P.rel {
				un, ug, two := 0, 0, false
				for _, a := range r.w {
					if val[abs(a)] < 0 {
						un++
						if ug != 0 && ug != abs(a) {
							two = true
						}
						ug = abs(a)
					}
				}
				v := r.v
				if v == 0 {
					v = fv[r.e]
				}
				if un == 0 {
					c := 0
					for _, a := range r.w {
						if a > 0 {
							c = U.mul[c][val[a]]
						} else {
							c = U.mul[c][U.inv[val[-a]]]
						}
					}
					if v != 0 && v%U.ord[c] != 0 {
						ok = false
						break
					}
					if r.v == 0 {
						o[r.e] = U.ord[c]
					}
					continue
				}
				if un == 1 && v == 1 {
					c, d, s := 0, 0, 0
					for _, a := range r.w {
						if abs(a) == ug {
							s = 1
							if a < 0 {
								s = -1
							}
							continue
						}
						e := val[abs(a)]
						if a < 0 {
							e = U.inv[e]
						}
						if s == 0 {
							c = U.mul[c][e]
						} else {
							d = U.mul[d][e]
						}
					}
					e := U.mul[U.inv[c]][U.inv[d]]
					if s < 0 {
						e = U.inv[e]
					}
					if P.refl[ug] && !U.refl[e] {
						ok = false
						break
					}
					val[ug] = e
					set = append(set, ug)
					ch = true
					continue
				}
				sc := 100*un + len(r.w)
				if !two {
					sc = 100 + len(r.w)
				}
				if v != 1 {
					sc += 150
				}
				if sc < bs {
					bs, bg = sc, ug
				}
			}
			if !ok || ch {
				continue
			}
			if S != nil {
				n := 0
				for _, v := range fv {
					if v == 0 {
						n++
					}
				}
				if !S.narrow(L, o, fv, false) {
					ok = false
					continue
				}
				for _, v := range fv {
					if v == 0 {
						n--
					}
				}
				ch = n != 0
				continue
			}
			// curvature with the least orders that are multiples of the known image orders
			for w := range L.cnt {
				k := 0.0
				for e, c := range L.cnt[w] {
					if c > 0 {
						v := fv[e]
						if v == 0 {
							v = multDeg(L.rs[e], o[e], 0)
						}
						k += float64(c) * (1/float64(v*L.rs[e]) - q.off)
					}
				}
				if k < kmin {
					ok = false
					break
				}
				for e, c := range L.cnt[w] {
					if c > 0 && fv[e] == 0 {
						v0, v1 := multDeg(L.rs[e], o[e], 0), multDeg(L.rs[e], o[e], 1)
						if k+float64(c)*(1/float64(v1*L.rs[e])-1/float64(v0*L.rs[e])) < kmin {
							fv[e] = v0
							ch = true
						}
					}
				}
			}
		}
		if ok {
			if bg == 0 {
				for a := 1; a <= P.ng; a++ {
					if val[a] < 0 {
						bg = a
					}
				}
			}
			if bg == 0 {
				f(val, fv)
			} else {
				for e := 0; e < U.n; e++ {
					if P.refl[bg] && !U.refl[e] || only >= 0 && e != 0 && e != only {
						continue
					}
					least := true
					var c []int
					for _, h := range cent {
						if U.conj[h][e] < e {
							least = false
							break
						}
						if U.conj[h][e] == e {
							c = append(c, h)
						}
					}
					if !least {
						continue
					}
					val[bg] = e
					rec(c)
					val[bg] = -1
				}
			}
		}
		for _, a := range set {
			val[a] = -1
		}
		copy(fv, fv0[:])
	}
	// The point group preserves a line (Lemma 8.5(c), set for Oh only). Then it has no element of order 3 and is conjugate
	// inside Oh into D4h, whose image in S3 has order 2, or it has one, and then it is equivalent over Q to a subgroup of D6h
	// (C3, S6, D3, C3v, D3d), which the search in D6h finds without this restriction.
	if P.line {
		t := 0
		for U.ord[t] != 2 {
			t++
		}
		only = t
		rec([]int{0, t})
		return
	}
	rec([]int{0, 1, 2, 3, 4, 5})
}
