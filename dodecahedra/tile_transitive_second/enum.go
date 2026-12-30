package main

import (
	"fmt"
	"math/big"
)

// Enumeration of all s3 (gluings) on X. At every node one face orbit is chosen from the state and all
// its partners are tried, so every labelled gluing is met exactly once. Only at the root the partners of
// face orbit 0 are taken up to the stabilizer of face orbit 0 in Aut X, with their orbit size as weight.

const SC = int64(1) << 40

var vals = [5]int{1, 2, 3, 4, 6}

// ends of open chains, S trivial: oth[x] = other end seen from x, or -1 if the chain ends there in a mirror or
// a half-turn; w = number of wedges; raw = six times the sum of 1/m over all chambers, in units 1/SC
type Ends struct {
	oth, w []int16
	op     []int16 // positive chambers of the open faces
	raw    int64
}

type Enum struct {
	X       *Sys
	strict  bool
	mir3    bool // refuse a corner with three mirror faces
	s3      []int16
	ms, nx  []int32
	ln      []int32 // period so far (lower bound)
	op      []bool
	vis     []int32
	stamp   int32
	iv      []int64
	c1, c2  []int16
	nodes   int64
	leaves  int64
	wsum    int64
	list    map[string]int64 // canonical key -> weighted number of labelled leaves met
	onleaf  func()
	stk     []int16
	heur    int
	depthN  [20]int64
	front   map[string]int64
	free    bool // S trivial: the chains of edges are followed at their ends
	y0      [][]int16
	fpos    [][]int16 // one chamber per edge of a face
	noconf  bool
	cur     Ends    // open chain ends of the state last seen by edges()
	lev     []*Ends // copies per depth
	tmp     Ends
	und     []int16
	v0, v1  []int64 // share (times six) of an open chain of w wedges, without and with a mirror or half-turn end
	c0, c2x []int64 // the same for a chain closed with period w and 2w
	quick   bool
	nq      int64
	base    int64
	pf      [20]bool // faces that must be glued to another face
	pl      Plan
	kd      [128]uint8
	pick    []int16
	noMir   bool // mirror faces are excluded by the type order
	border  bool // a closed vertex orbit has a sum so near to 1/12 that the exact test decides
	selft   int
	typ     [][]int32 // rank of the Aut-type of every option, nil if types are not used
	tmin    int32     // only options of rank >= tmin
	tsize   []int64   // number of options of a type (unordered)
	trep    []Opt
}

func newEnum(X *Sys, strict bool) *Enum {
	E := &Enum{X: X, strict: strict}
	E.s3 = make([]int16, X.n)
	for i := range E.s3 {
		E.s3[i] = -1
	}
	E.ms = make([]int32, X.n)
	E.nx = make([]int32, X.n)
	E.ln = make([]int32, X.n)
	E.op = make([]bool, X.n)
	E.vis = make([]int32, X.n)
	E.iv = make([]int64, 8*X.n+64)
	for i := 1; i < len(E.iv); i++ {
		E.iv[i] = SC/int64(i) + 1
	}
	E.c1 = make([]int16, X.n)
	E.c2 = make([]int16, X.n)
	for x := 0; x < X.n; x++ {
		E.c1[x] = X.s[1][x]
		E.c2[x] = X.s[1][X.s[2][x]]
	}
	E.list = map[string]int64{}
	E.free = X.n == X.P.n
	if E.free {
		// y0tab[x][y]: partner of the first chamber of the face of x if x goes to y, -1 if impossible
		E.y0 = make([][]int16, X.n)
		for x := 0; x < X.n; x++ {
			E.y0[x] = make([]int16, X.n)
			for y := range E.y0[x] {
				E.y0[x][y] = -1
			}
		}
		for f := range X.opts {
			for i := range X.opts[f] {
				o := &X.opts[f][i]
				for j, x := range o.x {
					E.y0[x][o.y[j]] = o.y[0]
				}
			}
		}
		for f := 0; f < X.nf; f++ {
			var l []int16
			for _, x := range X.fch[f] {
				if x < X.s[0][x] {
					l = append(l, x)
				}
			}
			E.fpos = append(E.fpos, l)
		}
		mk := func(e *Ends) {
			e.oth = make([]int16, X.n)
			e.w = make([]int16, X.n)
		}
		mk(&E.cur)
		mk(&E.tmp)
		for i := 0; i < 22; i++ {
			e := new(Ends)
			mk(e)
			E.lev = append(E.lev, e)
		}
		for w := int64(0); w <= 31; w++ {
			if w == 0 {
				E.v0, E.v1, E.c0, E.c2x = []int64{0}, []int64{0}, []int64{0}, []int64{0}
				continue
			}
			mx := func(a, b int64) int64 {
				if a > b {
					return a
				}
				return b
			}
			l1, _ := least(int(w))
			l2, _ := least(int(2 * w))
			E.v0 = append(E.v0, 24*SC*w/mx(3, w)+1)
			E.v1 = append(E.v1, 24*SC*w/mx(4, 2*w)+1)
			E.c0 = append(E.c0, 24*SC*w/int64(l1)+1)
			E.c2x = append(E.c2x, 24*SC*w/int64(l2)+1)
		}
		E.quick = true
		E.base = int64(X.n) * (6*SC/int64(X.P.q) + 1 - 3*SC)
	}
	return E
}

// least admissible values of m23 for a closed orbit with period r
func least(r int) (int32, int32) {
	a, b := 0, 0
	for _, v := range vals {
		if v*r >= 3 {
			if a == 0 {
				a = v * r
			} else {
				b = v * r
				break
			}
		}
	}
	if b == 0 {
		b = 1 << 20 / 1
		if a >= 3 && r > 1 {
			b = 6 * r
		}
	}
	return int32(a), int32(b)
}

// edges: fills ms (lower bound of m23) and nx (lower bound if the value ms is forbidden), op = still open
func (E *Enum) edges() {
	X := E.X
	E.stamp++
	st := E.stamp
	s2, s3 := X.s[2], E.s3
	s0 := X.s[0]
	var raw int64
	for x0 := 0; x0 < X.n; x0++ {
		if E.vis[x0] == st {
			continue
		}
		l := E.stk[:0]
		l = append(l, int16(x0))
		E.vis[x0] = st
		cyc := false
		open := 0
		flip, haveA := false, false
		var ea, eb int16
		y := int16(x0)
		for {
			z := s2[y]
			if z == y {
				break
			}
			if E.vis[z] == st {
				cyc = true
				break
			}
			E.vis[z] = st
			l = append(l, z)
			y = z
			z = s3[y]
			if z < 0 {
				open++
				ea = y
				haveA = true
				break
			}
			if z == s0[y] {
				flip = true
			}
			if z == y {
				break
			}
			if E.vis[z] == st {
				cyc = true
				break
			}
			E.vis[z] = st
			l = append(l, z)
			y = z
		}
		if !cyc {
			y = int16(x0)
			for {
				z := s3[y]
				if z < 0 {
					open++
					eb = y
					break
				}
				if z == s0[y] {
					flip = true
				}
				if z == y {
					break
				}
				E.vis[z] = st
				l = append(l, z)
				y = z
				z = s2[y]
				if z == y {
					break
				}
				E.vis[z] = st
				l = append(l, z)
				y = z
			}
		}
		c := len(l)
		var a, b, rr int32
		if open == 0 {
			r := c
			if cyc {
				r = c / 2
			}
			rr = int32(r)
			a, b = least(r)
		} else {
			r := c
			if open == 2 {
				r = (c + 1) / 2
			}
			rr = int32(r)
			a = 3
			if r > 3 {
				a = int32(r)
			}
			if E.free && (open == 1 || flip) {
				// S trivial: with a mirror or a half-turn across the edge the period is even
				a = int32(r+1) / 2 * 2
				if a < 4 {
					a = 4
				}
			}
			b = a + 1
		}
		if E.free && open > 0 {
			if flip {
				E.cur.oth[ea], E.cur.oth[eb] = -1, -1
				E.cur.w[ea], E.cur.w[eb] = int16(c/4), int16(c/4)
			} else if open == 2 {
				E.cur.oth[ea], E.cur.oth[eb] = eb, ea
				E.cur.w[ea], E.cur.w[eb] = int16(c/2), int16(c/2)
			} else {
				if haveA {
					eb = ea
				}
				E.cur.oth[eb], E.cur.w[eb] = -1, int16(c/2)
			}
		}
		raw += 6 * int64(c) * E.iv[a]
		for _, z := range l {
			E.ms[z] = a
			E.nx[z] = b
			E.ln[z] = rr
			E.op[z] = open > 0
		}
		E.stk = l[:0]
	}
	E.cur.raw = raw
}

// total curvature after the gluing o, from the edge chains alone; L = ends of the current state
func (E *Enum) quickOK(L *Ends, o *Opt) bool {
	s0 := E.X.s[0]
	T := &E.tmp
	und := E.und[:0]
	raw := L.raw
	if o.px == nil {
		sg := E.X.sgn
		o.px = []int16{}
		for i, x := range o.x {
			y := o.y[i]
			if sg[x] < 0 {
				continue
			}
			if o.f == o.g && y != x && y != s0[x] && !(minI(x, s0[x]) < minI(y, s0[y])) {
				continue // two different edges of f: each pair once
			}
			o.px = append(o.px, x)
			o.py = append(o.py, y)
		}
	}
	for i, x := range o.px {
		y := o.py[i]
		a, wa := T.oth[x], T.w[x]
		if wa == 0 {
			a, wa = L.oth[x], L.w[x]
		}
		if y == x || y == s0[x] {
			if a < 0 {
				raw += E.c2x[wa] - E.v1[wa]
			} else {
				raw += E.v1[wa] - E.v0[wa]
				c := s0[a]
				if T.w[a] == 0 {
					und = append(und, a, c)
				}
				T.oth[a], T.w[a], T.oth[c], T.w[c] = -1, wa, -1, wa
			}
			continue
		}
		b, wb := T.oth[y], T.w[y]
		if wb == 0 {
			b, wb = L.oth[y], L.w[y]
		}
		w := wa + wb
		if a == y {
			raw += E.c0[wa] - E.v0[wa]
			continue
		}
		if a == s0[y] {
			raw += E.c2x[wa] - E.v0[wa]
			continue
		}
		if a >= 0 {
			c := s0[a]
			if T.w[a] == 0 {
				und = append(und, a, c)
			}
			if b >= 0 {
				d := s0[b]
				if T.w[b] == 0 {
					und = append(und, b, d)
				}
				T.oth[a], T.w[a], T.oth[c], T.w[c] = b, w, d, w
				T.oth[b], T.w[b], T.oth[d], T.w[d] = a, w, c, w
				raw += E.v0[w] - E.v0[wa] - E.v0[wb]
			} else {
				T.oth[a], T.w[a], T.oth[c], T.w[c] = -1, w, -1, w
				raw += E.v1[w] - E.v0[wa] - E.v1[wb]
			}
		} else if b >= 0 {
			d := s0[b]
			if T.w[b] == 0 {
				und = append(und, b, d)
			}
			T.oth[b], T.w[b], T.oth[d], T.w[d] = -1, w, -1, w
			raw += E.v1[w] - E.v1[wa] - E.v0[wb]
		} else {
			raw += E.c2x[w] - E.v1[wa] - E.v1[wb]
		}
	}
	ok := raw+E.base >= SC/2-1<<20
	if ok && !E.noconf {
		ok = raw+E.base-E.loss(L, T, o.f, o.g) >= SC/2-1<<20
	}
	for _, x := range und {
		T.w[x] = 0
	}
	E.und = und[:0]
	return ok
}

func minI(a, b int16) int16 {
	if a < b {
		return a
	}
	return b
}

// six times the curvature share of chamber x, an upper bound, in units 1/SC
func (E *Enum) share(x int) int64 {
	if E.X.P.q == 3 {
		a, b, c := x, int(E.c1[x]), int(E.c2[x])
		ma, mb, mc := E.ms[a], E.ms[b], E.ms[c]
		sum := E.iv[ma] + E.iv[mb] + E.iv[mc]
		if E.strict {
			var p, q int
			k := 0
			if ma == 3 {
				k++
				p = a
			}
			if mb == 3 {
				k++
				if k == 1 {
					p = b
				} else {
					q = b
				}
			}
			if mc == 3 {
				k++
				if k == 1 {
					p = c
				} else {
					q = c
				}
			}
			if k == 2 {
				n := E.nx[p]
				if E.nx[q] < n {
					n = E.nx[q]
				}
				sum += E.iv[n] - E.iv[3]
			}
		}
		return 2*sum - SC
	}
	return 6*SC/int64(E.X.P.q) + 6 + 6*E.iv[E.ms[x]] - 3*SC
}

// curvature test; exact version for leaves is exactLeaf
func (E *Enum) bound() bool {
	E.border = false
	E.edges()
	X := E.X
	E.stamp++
	st := E.stamp
	var openSum int64
	anyopen := false
	const eps = 1 << 20
	var openRaw int64
	for x0 := 0; x0 < X.n; x0++ {
		if E.vis[x0] == st {
			continue
		}
		l := E.stk[:0]
		l = append(l, int16(x0))
		E.vis[x0] = st
		op := false
		var sum int64
		for i := 0; i < len(l); i++ {
			x := l[i]
			sum += E.share(int(x))
			z := X.s[1][x]
			if E.vis[z] != st {
				E.vis[z] = st
				l = append(l, z)
			}
			z = X.s[2][x]
			if E.vis[z] != st {
				E.vis[z] = st
				l = append(l, z)
			}
			z = E.s3[x]
			if z < 0 {
				op = true
			} else if E.vis[z] != st {
				E.vis[z] = st
				l = append(l, z)
			}
		}
		E.stk = l[:0]
		if op {
			anyopen = true
			openSum += sum
			if E.free {
				if E.strict {
					for _, x := range l {
						openRaw += 6*SC/int64(X.P.q) + 6 + 6*E.iv[E.ms[x]] - 3*SC
					}
				} else {
					openRaw += sum
				}
			}
		} else if sum < SC/2+eps {
			if sum < SC/2-eps {
				return false
			}
			E.border = true
		}
	}
	if anyopen && openSum < SC/2-eps {
		return false
	}
	if E.free && E.mir3 && !E.boundary() {
		return false
	}
	if E.free && !E.noconf && anyopen {
		if openRaw-E.loss(&E.cur, nil, -1, -1) < SC/2-eps {
			return false
		}
	}
	return true
}

func (E *Enum) corner3() bool { // a corner with three mirror faces
	X := E.X
	for x := 0; x < X.n; x++ {
		y := X.s[2][x]
		z := X.s[2][X.s[1][x]]
		if E.s3[x] == int16(x) && E.s3[y] == y && E.s3[z] == z {
			return true
		}
	}
	return false
}

func (E *Enum) exactLeaf() bool {
	E.edges()
	X := E.X
	E.stamp++
	st := E.stamp
	for x0 := 0; x0 < X.n; x0++ {
		if E.vis[x0] == st {
			continue
		}
		l := []int16{int16(x0)}
		E.vis[x0] = st
		sum := new(big.Rat)
		for i := 0; i < len(l); i++ {
			x := int(l[i])
			if X.P.q == 3 {
				ms := []int32{E.ms[x], E.ms[E.c1[x]], E.ms[E.c2[x]]}
				if E.strict {
					k := 0
					best := int32(0)
					bi := -1
					nxs := []int32{E.nx[x], E.nx[E.c1[x]], E.nx[E.c2[x]]}
					for j, m := range ms {
						if m == 3 {
							k++
							if bi < 0 || nxs[j] < best {
								bi, best = j, nxs[j]
							}
						}
					}
					if k == 2 {
						ms[bi] = best
					}
				}
				for _, m := range ms {
					sum.Add(sum, big.NewRat(2, int64(m)))
				}
				sum.Sub(sum, big.NewRat(1, 1))
			} else {
				sum.Add(sum, big.NewRat(6, int64(X.P.q)))
				sum.Add(sum, big.NewRat(6, int64(E.ms[x])))
				sum.Sub(sum, big.NewRat(3, 1))
			}
			for _, z := range []int16{X.s[1][x], X.s[2][x], E.s3[x]} {
				if E.vis[z] != st {
					E.vis[z] = st
					l = append(l, z)
				}
			}
		}
		if sum.Cmp(big.NewRat(1, 2)) < 0 {
			return false
		}
	}
	return true
}

func (E *Enum) canon() []byte {
	X := E.X
	best := make([]byte, X.nf)
	cur := make([]byte, X.nf)
	ainv := make([]int16, X.n)
	for i, a := range X.aut {
		for x, y := range a {
			ainv[y] = int16(x)
		}
		state := 0 // 0 equal so far, 1 smaller
		if i == 0 {
			state = 1
		}
		ok := true
		for f := 0; f < X.nf; f++ {
			v := byte(255)
			if z := E.s3[ainv[X.fch[f][0]]]; z >= 0 {
				v = byte(a[z])
			}
			if state == 0 {
				if v > best[f] {
					ok = false
					break
				}
				if v < best[f] {
					state = 1
				}
			}
			cur[f] = v
		}
		if ok && state == 1 {
			copy(best, cur)
		}
	}
	return best
}

func (E *Enum) set(o *Opt) {
	for i, x := range o.x {
		E.s3[x] = o.y[i]
		E.s3[o.y[i]] = x
	}
}
func (E *Enum) unset(o *Opt) {
	for i, x := range o.x {
		E.s3[x] = -1
		E.s3[o.y[i]] = -1
	}
}

func (E *Enum) leaf(w int64) {
	if E.border && !E.exactLeaf() {
		return
	}
	E.leaves++
	E.wsum += w
	E.list[string(E.canon())] += w
}

func (E *Enum) rec(depth int, w int64) {
	X := E.X
	E.depthN[depth]++
	// choice of the face orbit: ms is current for this state
	bf := -1
	var bs int64 = -1
	for f := 0; f < X.nf; f++ {
		if E.s3[X.fch[f][0]] >= 0 {
			continue
		}
		var s int64
		for _, x := range X.fch[f] {
			m := int64(E.ms[x])
			switch E.heur % 10 {
			case 0:
				s += m
			case 2:
				s += int64(E.ln[x])
			case 3:
				l := int64(E.ln[x])
				if l > 3 {
					l = 3
				}
				s += l * l * l
			case 4:
				l := int64(E.ln[x])
				s += l * l * l
			case 1:
				s += m * m
			}
		}
		s = s * 1000 / int64(len(X.fch[f]))
		if s > bs {
			bs = s
			bf = f
		}
	}
	if bf < 0 {
		E.leaf(w)
		return
	}
	if E.free && E.heur >= 30 && depth >= 1 {
		L := E.lev[depth]
		copy(L.oth, E.cur.oth)
		copy(L.w, E.cur.w)
		L.raw = E.cur.raw
		pf, ok := E.plan(L)
		if !ok {
			return
		}
		l := append(L.op[:0], E.pick...)
		L.op = l
		for _, i := range l {
			o := &X.opts[pf][i]
			if E.quickOK(L, o) {
				E.try(o, depth, w)
			}
		}
		return
	}
	if E.heur >= 10 && depth >= 1 {
		var L *Ends
		if E.free {
			L = E.lev[depth]
			copy(L.oth, E.cur.oth)
			copy(L.w, E.cur.w)
			L.raw = E.cur.raw
			L.op = L.op[:0]
			for f := 0; f < X.nf; f++ {
				if E.s3[X.fch[f][0]] < 0 {
					for _, x := range X.fch[f] {
						if x < X.s[0][x] {
							L.op = append(L.op, x)
						}
					}
				}
			}
		}
		// fail first: the face orbit with the fewest partners that pass the test
		best := 1 << 30
		var bl []int16
		for g := 0; g < X.nf+1; g++ {
			f := g - 1
			if g == 0 {
				f = bf // good first guess
			} else if f == bf && g > 0 && len(bl) > 0 {
				continue
			}
			if E.s3[X.fch[f][0]] >= 0 {
				continue
			}
			var l []int16
			for i := range X.opts[f] {
				o := &X.opts[f][i]
				if E.s3[o.y[0]] >= 0 || (E.typ != nil && E.typ[f][i] < E.tmin) || (o.f == o.g && E.pf[f]) {
					continue
				}
				if E.selft > 0 {
					E.selft--
					E.checkQuick(L, o)
				}
				if E.quick {
					E.nq++
					if !E.quickOK(L, o) {
						continue
					}
				}
				if E.quick && E.heur < 20 || E.feasible(o) {
					l = append(l, int16(i))
					if len(l) >= best {
						break
					}
				}
			}
			if len(l) < best {
				best = len(l)
				bl = l
				bf = f
				if best == 0 {
					return
				}
				if best == 1 {
					break
				}
			}
		}
		if E.quick && E.heur < 20 {
			for _, i := range bl {
				E.try(&X.opts[bf][i], depth, w)
			}
			return
		}
		for _, i := range bl {
			o := &X.opts[bf][i]
			E.set(o)
			if E.front != nil {
				E.front[string(E.canon())] += w
			} else {
				E.bound()
				E.rec(depth+1, w)
			}
			E.unset(o)
		}
		return
	}
	for i := range X.opts[bf] {
		o := &X.opts[bf][i]
		if E.s3[o.y[0]] >= 0 || (E.typ != nil && E.typ[bf][i] < E.tmin) {
			continue
		}
		E.try(o, depth, w)
	}
}

func (E *Enum) feasible(o *Opt) bool {
	E.nodes++
	E.set(o)
	ok := !(E.mir3 && o.f == o.g && o.x[0] == o.y[0] && E.corner3()) && E.bound()
	E.unset(o)
	return ok
}

func (E *Enum) try(o *Opt, depth int, w int64) {
	E.nodes++
	E.set(o)
	if !(E.mir3 && o.f == o.g && o.x[0] == o.y[0] && E.corner3()) && E.bound() {
		if E.front != nil {
			E.front[string(E.canon())] += w
		} else {
			E.rec(depth+1, w)
		}
	}
	E.unset(o)
}

// root types: orbits of the stabilizer of face orbit 0 on its options
type Root struct {
	o Opt
	w int64
}

func (E *Enum) roots() []Root {
	X := E.X
	x0 := X.fch[0][0]
	seen := map[int16]bool{}
	var r []Root
	// an option is determined by y0 = s3(x0); a in Aut with a(face 0) = face 0
	byY := map[int16]*Opt{}
	for i := range X.opts[0] {
		o := &X.opts[0][i]
		byY[o.y[0]] = o
	}
	for i := range X.opts[0] {
		o := &X.opts[0][i]
		if seen[o.y[0]] {
			continue
		}
		var cnt int64
		for _, a := range X.aut {
			if X.face[a[x0]] != 0 {
				continue
			}
			// image gluing at x0: a s3 a^-1 (x0)
			var ai int16
			for x, y := range a {
				if y == x0 {
					ai = int16(x)
				}
			}
			var y int16 = -1
			for j, x := range o.x {
				if x == ai {
					y = a[o.y[j]]
				}
			}
			if !seen[y] {
				seen[y] = true
				cnt++
			}
		}
		r = append(r, Root{*o, cnt})
	}
	return r
}

func (E *Enum) run() {
	E.stk = make([]int16, 0, E.X.n)
	for _, r := range E.roots() {
		o := r.o
		E.try(&o, 0, r.w)
	}
}

// control: the total of quickOK must equal the total of edges() for every option of the current state
func (E *Enum) checkQuick(L *Ends, o *Opt) {
	if E.s3[o.y[0]] >= 0 {
		return
	}
	E.set(o)
	E.edges()
	r := E.cur.raw
	E.unset(o)
	save := E.base
	E.base = 0
	nc := E.noconf
	E.noconf = true
	lo, hi := int64(-1)<<50, int64(1)<<50
	for hi-lo > 1 { // largest base for which the test fails
		m := (lo + hi) / 2
		E.base = m
		if E.quickOK(L, o) {
			hi = m
		} else {
			lo = m
		}
	}
	E.base = save
	E.noconf = nc
	q := SC/2 - 1<<20 - hi
	if d := q - r; d < -(1 << 16) {
		panic(fmt.Sprint("quick ", float64(q)/float64(SC), " ", float64(r)/float64(SC), " ", o))
	}
}

// Lower bound (times six) of the curvature that must still be lost by the open chains, as a sum over the open
// faces of the least cost of a gluing of that face: big chain (w >= 3, no special end) 0 if closed directly, 6 if
// not, less 2 if joined to a small chain (at most one refund for every end of a small chain); chain with one
// special end (mirror, half-turn) and w >= 2: 0 if its other end is special too, 6 if joined.
//
// Reason. A class of edges with w wedges, period r and order v has 4w chambers and share 4w/m, m = vr, in the sum of 1/m over all
// chambers. A cyclic class has r = w and share at most 4, or 4w/3 for w < 3. A class whose chain ends at both sides in a mirror or in a
// half-turn of its edge has an even period that is at least 2w, so m >= max(4, 2w) and its share is at most 2, and 1 for w = 1. Let u be
// the best share of an open chain: min(4, 4w/3) without special end, 2 (w >= 2) or 1 (w = 1) with one special end; in units of 1/6 these
// are 24, 8w, 12, 6. The loss of a final class is the sum of u over its chains minus its share. Let it have b big chains (w >= 3), small
// chains of total weight s, and t of its two special ends already present. Cyclic, b >= 1, not a single big chain closed directly:
// 24(b-1) + 8s. With special ends: 24b + 8s - 12 for t = 0 (b >= 1); 24b + 8s or 24b + 8s - 6 for t = 1; at least 24b + 8s for t = 2.
// These losses are at least the sum of the costs of the ends of the chains given above: for a cyclic class with b = 1 the costs are at
// most 8 <= 8s; with b >= 2 they are 12b - 2q with q <= 2s refunds, at most 24(b-1) + 8s. With special ends, where plan also
// charges 1 for an end of a small chain that becomes special: t = 0: at most 12b for s = 0 and 12b + 2 for s >= 1, and for b = 0
// at most 2, with loss at least 2; t = 1: at most 12b + 7 if the special end that is present has w >= 2 (loss 24b + 8s) and
// 12b + 1 if it has w = 1 (loss 24b + 8s - 6), where b = 0 has s >= 1 or the class is this chain alone, with cost 0; t = 2: at
// most 12b + 6k, where k of the two special ends that are present have w >= 2, and the loss is at least 24b + 8s + 6k.
func (E *Enum) loss(L, T *Ends, f, g int16) int64 {
	X := E.X
	var tot, small, bigs int64
	for h := 0; h < X.nf; h++ {
		if E.s3[X.fch[h][0]] >= 0 || int16(h) == f || int16(h) == g {
			continue
		}
		var wants [5]int16
		n := 0
		var B, H int64
		for _, x := range E.fpos[h] {
			a, w := L.oth[x], L.w[x]
			if T != nil && T.w[x] != 0 {
				a, w = T.oth[x], T.w[x]
			}
			if a < 0 {
				if w >= 2 {
					H++
				}
				continue
			}
			if w < 3 {
				small++
				continue
			}
			B++
			if y := E.y0[x][a]; y >= 0 && !(E.pf[h] && int(X.face[y]) == h) {
				wants[n] = y
				n++
			}
		}
		best := int64(0)
		for i := 0; i < n; i++ {
			c := int64(1)
			for j := 0; j < i; j++ {
				if wants[j] == wants[i] {
					c++
				}
			}
			if c > best {
				best = c
			}
		}
		c := 6*(B-best) + 6*H
		if H > 0 && !E.pf[h] { // a half-turn turns one edge of the face over, two if the face has an even number of edges
			c -= 6
			if H > 1 && X.P.p%2 == 0 {
				c -= 6
			}
		}
		if !E.noMir && !E.pf[h] && 6*B < c {
			c = 6 * B
		}
		bigs += B
		tot += c
	}
	if small > bigs {
		small = bigs
	}
	if tot -= 2 * small; tot < 0 {
		tot = 0
	}
	return tot * SC
}

// Boundary count, Lemma 8.6 (S trivial, strict, some mirror face): the mirror faces tile a boundary of Euler
// characteristic 0, so the sum over their corners of 1/3 - 1/d is k/6, k = number of mirror faces, d = number of
// mirror faces around the vertex in the boundary, at least 3. d >= (corners met so far), d multiple of the length
// of a closed walk.
func (E *Enum) boundary() bool {
	X := E.X
	s1, s2, s3 := X.s[1], X.s[2], E.s3
	k, op := int64(0), int64(0)
	for f := 0; f < X.nf; f++ {
		x := X.fch[f][0]
		if s3[x] < 0 {
			if !E.pf[f] {
				op++
			}
		} else if s3[x] == x {
			k++
		}
	}
	if k == 0 {
		return true
	}
	E.stamp++
	st := E.stamp
	var def int64
	walk := func(x int16) int16 { // from a mirror chamber through the edge to the next mirror chamber, -1 if open
		y := x
		for {
			y = s2[y]
			z := s3[y]
			if z < 0 {
				return -1
			}
			if z == y {
				return y
			}
			y = z
		}
	}
	for x0 := 0; x0 < X.n; x0++ {
		if s3[x0] != int16(x0) || E.vis[x0] == st {
			continue
		}
		b := 1
		E.vis[x0], E.vis[s1[x0]] = st, st
		closed := false
		c := int16(x0)
		for {
			y := walk(c)
			if y < 0 {
				break
			}
			if E.vis[y] == st {
				closed = true
				break
			}
			b++
			E.vis[y], E.vis[s1[y]] = st, st
			c = s1[y]
		}
		if !closed {
			c = s1[x0]
			for {
				y := walk(c)
				if y < 0 {
					break
				}
				b++
				E.vis[y], E.vis[s1[y]] = st, st
				c = s1[y]
			}
		}
		d := b
		if closed && b == 2 {
			d = 4
		} else if d < 3 {
			d = 3
		}
		def += int64(b) * (SC/3 - SC/int64(d))
	}
	return def <= (k+op)*SC/6+1<<16
}

type Plan struct {
	c    [12 * 256]int8 // cost of the ends of face h under option i
	min  [20]int32
	min2 [20]int32
	rev  [][]int16 // index of the same gluing among the options of the other face
	ini  bool
}

// Costs (times six, units SC) of single ends, see loss. kinds: 0 small, 1 big, 2 small with special end,
// 3 big with special end.
func (E *Enum) plan(L *Ends) (int, bool) {
	X := E.X
	P := &E.pl
	if !P.ini {
		P.ini = true
		P.rev = make([][]int16, X.nf)
		for f := range X.opts {
			P.rev[f] = make([]int16, len(X.opts[f]))
			for i := range X.opts[f] {
				o := &X.opts[f][i]
				if o.f == o.g {
					P.rev[f][i] = int16(i)
					continue
				}
				for j := range X.opts[o.g] {
					q := &X.opts[o.g][j]
					if q.g != o.f {
						continue
					}
					for k, y := range o.y {
						if y == q.x[0] && q.y[0] == o.x[k] {
							P.rev[f][i] = int16(j)
						}
					}
				}
			}
			// pairs of edges: x runs over one chamber per edge
			for i := range X.opts[f] {
				o := &X.opts[f][i]
				for j, x := range o.x {
					if x < X.s[0][x] {
						o.ex = append(o.ex, x)
						o.ey = append(o.ey, o.y[j])
					}
				}
			}
		}
		if X.nf > 12 {
			panic("plan is for at most 12 faces")
		}
	}
	s0 := X.s[0]
	kind := &E.kd
	for f := 0; f < X.nf; f++ {
		if E.s3[X.fch[f][0]] >= 0 {
			continue
		}
		for _, x := range X.fch[f] {
			k := uint8(0)
			if L.oth[x] < 0 {
				k = 2
				if L.w[x] >= 2 {
					k = 3
				}
			} else if L.w[x] >= 3 {
				k = 1
			}
			kind[x] = k
		}
	}
	one := func(x, y int16) int32 {
		switch kind[x] {
		case 1:
			if y == L.oth[x] {
				return 0
			}
			if y == x || y == s0[x] {
				return 6
			}
			if kind[y] == 0 {
				return 4
			}
			return 6
		case 3:
			if y == x || y == s0[x] {
				return 0
			}
			return 6
		case 0:
			if y == x || y == s0[x] {
				return 1
			}
		}
		return 0
	}
	slack := (L.raw + E.base - SC/2 + 1<<20)
	if slack < 0 {
		return 0, false
	}
	sl := int32(slack / SC) // integer costs
	var S1, S2 int32
	for f := 0; f < X.nf; f++ {
		if E.s3[X.fch[f][0]] >= 0 {
			continue
		}
		m := int32(1 << 20)
		for i := range X.opts[f] {
			o := &X.opts[f][i]
			if E.s3[o.y[0]] >= 0 || E.typ[f][i] < E.tmin || (o.f == o.g && E.pf[f]) {
				continue
			}
			c := int32(0)
			for j, x := range o.ex {
				c += one(x, o.ey[j])
			}
			P.c[f<<8|i] = int8(c)
			if c < m {
				m = c
			}
		}
		if m == 1<<20 {
			return 0, false
		}
		P.min[f] = m
		S1 += m
	}
	if S1 > sl {
		return 0, false
	}
	for f := 0; f < X.nf; f++ {
		if E.s3[X.fch[f][0]] >= 0 {
			continue
		}
		m := int32(1 << 20)
		for i := range X.opts[f] {
			o := &X.opts[f][i]
			if E.s3[o.y[0]] >= 0 || E.typ[f][i] < E.tmin || (o.f == o.g && E.pf[f]) {
				continue
			}
			c := int32(P.c[f<<8|i]) + int32(P.c[int(o.g)<<8|int(P.rev[f][i])]) // twice the cost per face
			if c < m {
				m = c
			}
		}
		P.min2[f] = m
		S2 += m
	}
	if S2 > 2*sl {
		return 0, false
	}
	best, bf := 1<<30, -1
	for f := 0; f < X.nf; f++ {
		if E.s3[X.fch[f][0]] >= 0 {
			continue
		}
		n := 0
		for i := range X.opts[f] {
			o := &X.opts[f][i]
			if E.s3[o.y[0]] >= 0 || E.typ[f][i] < E.tmin || (o.f == o.g && E.pf[f]) {
				continue
			}
			if E.planOK(P, f, i, S1, S2, sl) {
				n++
				if n >= best {
					break
				}
			}
		}
		if n < best {
			best, bf = n, f
			if n == 0 {
				return 0, false
			}
		}
	}
	E.pick = E.pick[:0]
	for i := range X.opts[bf] {
		o := &X.opts[bf][i]
		if E.s3[o.y[0]] >= 0 || E.typ[bf][i] < E.tmin || (o.f == o.g && E.pf[bf]) {
			continue
		}
		if E.planOK(P, bf, i, S1, S2, sl) {
			E.pick = append(E.pick, int16(i))
		}
	}
	return bf, true
}

func (E *Enum) planOK(P *Plan, f, i int, S1, S2, sl int32) bool {
	g := int(E.X.opts[f][i].g)
	c := int32(P.c[f<<8|i])
	if g == f {
		return c+S1-P.min[f] <= sl && 2*c+S2-P.min2[f] <= 2*sl
	}
	c += int32(P.c[g<<8|int(P.rev[f][i])])
	return c+S1-P.min[f]-P.min[g] <= sl && 2*c+S2-P.min2[f]-P.min2[g] <= 2*sl
}
