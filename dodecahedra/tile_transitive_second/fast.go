package main

// The same tests as in flatness.go, written out for trivial S and three faces at a corner: links and positions on
// corners instead of chambers. What this version does not reject goes through the general version as well.

type Fast struct {
	on    bool
	val   [40]uint8 // 2g: image of generator g, 2g+1: its inverse
	cor   []int16   // corner of a chamber
	nb    [][3]int16
	li    [][3]uint8 // index into val of the label across the three faces
	vrep  []int16
	xi    []uint8 // index into val for a chamber
	sts   [][]State
	seen  []int32
	tr    [][3]int64
	stamp int32
	rows  [][3]int16
}

func (T *Tester) fastInit() {
	X := T.X
	F := &T.fa
	F.on = false
	if len(X.S) != 1 || X.P.q != 3 || !late || compat {
		return
	}
	F.on = true
	if F.cor == nil {
		F.cor = make([]int16, X.n)
		for i := range F.cor {
			F.cor[i] = -1
		}
		n := int16(0)
		for x := 0; x < X.n; x++ {
			if F.cor[x] >= 0 {
				continue
			}
			y := int16(x)
			for i := 0; i < 3; i++ {
				F.cor[y] = n
				y = X.s[1][y]
				F.cor[y] = n
				y = X.s[2][y]
			}
			n++
		}
		F.nb = make([][3]int16, n)
		F.li = make([][3]uint8, n)
		F.seen = make([]int32, int(n)*48)
		F.tr = make([][3]int64, int(n)*48)
		F.xi = make([]uint8, X.n)
	}
	for x := range F.xi {
		i := uint8(2 * T.tok[x].gen)
		if T.tok[x].inv {
			i++
		}
		F.xi[x] = i
	}
	done := make([]bool, len(F.nb))
	for x := 0; x < X.n; x++ {
		c := F.cor[x]
		if done[c] {
			continue
		}
		done[c] = true
		for i, y := range []int16{int16(x), X.s[2][x], X.s[2][X.s[1][x]]} {
			F.nb[c][i] = F.cor[T.s3[y]]
			F.li[c][i] = F.xi[y]
		}
	}
}

func (T *Tester) propagate1(G *PG) bool {
	F := &T.fa
	for len(T.queue) > 0 {
		e := T.queue[len(T.queue)-1]
		T.queue = T.queue[:len(T.queue)-1]
		R := &T.rel[e]
		if T.unk[e] == 0 {
			q := uint8(0)
			for _, i := range R.vi {
				q = G.mul[q][F.val[i]]
			}
			if T.lazy[e] {
				if !T.lazyOK(e, G.ord[q]) {
					return false
				}
			} else if G.ord[q] != T.v[e] {
				return false
			}
			continue
		}
		if T.unk[e] != 1 {
			continue
		}
		pre, post := uint8(0), uint8(0)
		pos := -1
		for k, i := range R.vi {
			if T.a[i>>1] < 0 {
				pos = k
			} else if pos < 0 {
				pre = G.mul[pre][F.val[i]]
			} else {
				post = G.mul[post][F.val[i]]
			}
		}
		g := G.inv[G.mul[post][pre]]
		i := R.vi[pos]
		if i&1 == 1 {
			g = G.inv[g]
		}
		if !T.dom[i>>1][g] {
			return false
		}
		T.assign(int(i>>1), int(g))
	}
	return true
}

// true: rejected (and counted); false: go on with the general version
func (T *Tester) fullFast(G *PG) bool {
	X := T.X
	F := &T.fa
	for len(F.sts) < T.nv {
		F.sts = append(F.sts, nil)
	}
	for j := 0; j < T.nv; j++ {
		F.stamp++
		lim := T.vsz[j] / 6 * T.vn[j]
		c0 := F.cor[T.vrep[j]]
		l := append(F.sts[j][:0], State{c0, 0})
		F.seen[int(c0)*48] = F.stamp
		for i := 0; i < len(l); i++ {
			row := &G.mul[l[i].p]
			nb, li := &F.nb[l[i].x], &F.li[l[i].x]
			for k := 0; k < 3; k++ {
				q := row[F.val[li[k]]]
				u := int(nb[k])*48 + int(q)
				if F.seen[u] != F.stamp {
					if len(l) == lim {
						F.sts[j] = l
						return true
					}
					F.seen[u] = F.stamp
					l = append(l, State{nb[k], q})
				}
			}
		}
		F.sts[j] = l
		if len(l) != lim {
			return true
		}
	}
	var in [48]bool
	var imgA [48]uint8
	in[0] = true
	img := imgA[:1]
	six, three := false, false
	for i := 0; i < len(img); i++ {
		six = six || G.six[img[i]]
		three = three || G.ord[img[i]] == 3
		for _, g := range T.a {
			q := G.mul[img[i]][g]
			if !in[q] {
				in[q] = true
				img = append(img, q)
			}
		}
	}
	if T.useLemma {
		if T.k == 1 && !three {
			return true
		}
		for x := range T.gm { // needed by mirrorRules
			T.gm[x] = F.val[F.xi[x]]
		}
		if !T.mirrorRules(G, img) {
			return true
		}
	} else if T.k == 1 && !six {
		return true
	}
	nc := 3 * T.ng
	fs := int64(3)
	var fp, en int64
	for _, p := range img {
		fp += G.tr[p]
		en += G.tr[p] * G.tr[p]
	}
	fp /= int64(len(img))
	en /= int64(len(img))
	maxrk := nc - int(en+fs-fp)
	I := &T.inc1
	I.reset(nc)
	rows := T.rbuf[:0]
	put := func(r *[60]int64) {
		for i := 0; i < nc; i++ {
			if r[i] != 0 {
				s := make([]int64, nc)
				copy(s, r[:nc])
				rows = append(rows, s)
				I.add(s)
				return
			}
		}
	}
	for j, x := range T.grep {
		if X.face[T.s3[x]] != X.face[x] {
			continue
		}
		A := &G.m[T.a[j]]
		for a := 0; a < 3; a++ {
			var r [60]int64
			for b := 0; b < 3; b++ {
				r[3*j+b] = A[a][b]
			}
			r[3*j+a]++
			put(&r)
		}
	}
	small := false
	for e := 0; e < T.ne && !small; e++ {
		var W [3][60]int64
		q := uint8(0)
		for _, i := range T.rel[e].vi {
			g := 3 * int(i>>1)
			if i&1 == 0 {
				A := &G.m[q]
				for a := 0; a < 3; a++ {
					W[a][g] += A[a][0]
					W[a][g+1] += A[a][1]
					W[a][g+2] += A[a][2]
				}
				q = G.mul[q][F.val[i]]
			} else {
				q = G.mul[q][F.val[i]]
				A := &G.m[q]
				for a := 0; a < 3; a++ {
					W[a][g] -= A[a][0]
					W[a][g+1] -= A[a][1]
					W[a][g+2] -= A[a][2]
				}
			}
		}
		if v := T.v[e]; v > 1 {
			var N Mat
			B := uint8(0)
			for i := 0; i < v; i++ {
				for a := 0; a < 3; a++ {
					for b := 0; b < 3; b++ {
						N[a][b] += G.m[B][a][b]
					}
				}
				B = G.mul[B][q]
			}
			var Y [3][60]int64
			for a := 0; a < 3; a++ {
				for b := 0; b < 3; b++ {
					if m := N[a][b]; m != 0 {
						for c := 0; c < nc; c++ {
							Y[a][c] += m * W[b][c]
						}
					}
				}
			}
			W = Y
		}
		for a := 0; a < 3; a++ {
			put(&W[a])
		}
		small = I.rk > maxrk
	}
	T.rbuf = rows
	T.st.homs++
	T.mark(0)
	if small {
		T.st.rH1small++
		return true
	}
	undo := func() { // the general version counts it again
		T.st.homs--
	}
	Z := nullspace(rows, nc)
	if int64(len(Z))-fs+fp > en {
		T.st.rH1big++
		return true
	}
	c := make([]int64, nc)
	for try := 0; try < 8; try++ {
		for i := range c {
			c[i] = 0
		}
		for _, z := range Z {
			T.rnd ^= T.rnd << 13
			T.rnd ^= T.rnd >> 7
			T.rnd ^= T.rnd << 17
			k := int64(T.rnd%11) - 5
			for i := range c {
				c[i] += k * z[i]
			}
		}
		d := T.lattice(G, img, c)
		if d == 0 {
			continue
		}
		if T.degreeFast(G, img, c, d) {
			undo()
			return false
		}
		T.st.rVol++
		return true
	}
	undo()
	return false
}

func (T *Tester) degreeFast(G *PG, img []uint8, c []int64, d int64) bool {
	X := T.X
	F := &T.fa
	var tv [40][3]int64
	for j := 0; j < T.ng; j++ {
		t := [3]int64{c[3*j], c[3*j+1], c[3*j+2]}
		tv[2*j] = t
		w := mv(&G.m[F.val[2*j+1]], t)
		tv[2*j+1] = [3]int64{-w[0], -w[1], -w[2]}
	}
	var pos [32][3]uint64
	var have [32]bool
	for j := 0; j < T.nv; j++ {
		l := F.sts[j]
		F.stamp++
		u0 := int(l[0].x)*48 + int(l[0].p)
		F.seen[u0] = F.stamp
		F.tr[u0] = [3]int64{}
		var sum [3]int64
		for _, s := range l {
			u := F.tr[int(s.x)*48+int(s.p)]
			sum[0] += u[0]
			sum[1] += u[1]
			sum[2] += u[2]
			row := &G.mul[s.p]
			for k := 0; k < 3; k++ {
				li := F.li[s.x][k]
				w := mv(&G.m[s.p], tv[li])
				w[0] += u[0]
				w[1] += u[1]
				w[2] += u[2]
				i := int(F.nb[s.x][k])*48 + int(row[F.val[li]])
				if F.seen[i] == F.stamp {
					if F.tr[i] != w {
						panic("link translation")
					}
				} else {
					F.seen[i] = F.stamp
					F.tr[i] = w
				}
			}
		}
		n := len(l)
		if T.ninv[n] == 0 {
			T.ninv[n] = mpow(uint64(n), MP-2)
		}
		var v0 [3]uint64
		for a := range v0 {
			v0[a] = mmul(mof(sum[a]), T.ninv[n])
		}
		for _, s := range l {
			if have[s.x] {
				continue
			}
			have[s.x] = true
			u := F.tr[int(s.x)*48+int(s.p)]
			var z [3]uint64
			for a := range z {
				z[a] = msub(v0[a], mof(u[a]))
			}
			pos[s.x] = mvm(&G.m[G.inv[s.p]], z)
		}
	}
	var tm [40][3]uint64
	for i := 0; i < 2*T.ng; i++ {
		tm[i] = [3]uint64{mof(tv[i][0]), mof(tv[i][1]), mof(tv[i][2])}
	}
	var tot uint64
	for x := 0; x < X.n; x++ {
		if X.sgn[x] < 0 {
			continue // same value as the chamber s0 x
		}
		v, w, t := &pos[F.cor[x]], &pos[F.cor[X.s[0][x]]], &tm[F.xi[x]]
		m0 := msub(mmul(v[1], w[2]), mmul(v[2], w[1]))
		m1 := msub(mmul(v[2], w[0]), mmul(v[0], w[2]))
		m2 := msub(mmul(v[0], w[1]), mmul(v[1], w[0]))
		tot = madd(tot, madd(madd(mmul(m0, t[0]), mmul(m1, t[1])), mmul(m2, t[2])))
	}
	lhs := mmul(tot, uint64(2*len(img)))
	rhs := mmul(mof(d), 24)
	return lhs == rhs || lhs == msub(0, rhs)
}
