package main

import (
	"bufio"
	"encoding/hex"
	"fmt"
	"os"
	"sort"
	"time"
)

// Levels of the search tree up to Aut X. A partial gluing p and a(p) have equally many completions of every
// class, so one representative per class is kept, with the number of labelled nodes of that class as weight.
// The weighted number of labelled leaves of a class must then still equal its orbit size.

type Task struct {
	k string
	w int64
}

func (E *Enum) partial(k string) {
	X := E.X
	for i := range E.s3 {
		E.s3[i] = -1
	}
	for f := 0; f < X.nf; f++ {
		if k[f] == 255 {
			continue
		}
		o, ok := X.mkopt(f, int16(k[f]))
		if !ok {
			panic("partial")
		}
		E.set(&o)
	}
}

func (E *Enum) frontier(depth int) []Task {
	E.stk = make([]int16, 0, E.X.n)
	k0 := make([]byte, E.X.nf)
	for i := range k0 {
		k0[i] = 255
	}
	cur := []Task{{string(k0), 1}}
	for d := 0; d < depth; d++ {
		m := map[string]int64{}
		for _, t := range cur {
			E.partial(t.k)
			E.front = m
			if !E.bound() {
				panic("frontier")
			}
			E.rec(d, t.w)
			E.front = nil
		}
		cur = cur[:0]
		for k, w := range m {
			cur = append(cur, Task{k, w})
		}
		sort.Slice(cur, func(a, b int) bool { return cur[a].k < cur[b].k })
	}
	return cur
}

// types of single gluings under Aut X, ranked by ord
func (E *Enum) mktypes(ord int) {
	X := E.X
	id := map[[2]int16]int32{} // (f, y0) -> raw type
	var raw [][]Opt
	for f := range X.opts {
		for i := range X.opts[f] {
			o := X.opts[f][i]
			if _, ok := id[[2]int16{o.f, o.y[0]}]; ok {
				continue
			}
			t := int32(len(raw))
			var l []Opt
			add := func(p Opt) {
				k := [2]int16{p.f, p.y[0]}
				if _, ok := id[k]; ok {
					return
				}
				id[k] = t
				l = append(l, p)
				if p.g != p.f { // the same gluing seen from the other face
					for j, y := range p.y {
						if y == X.fch[p.g][0] {
							id[[2]int16{p.g, p.x[j]}] = t
						}
					}
				}
			}
			add(o)
			for _, a := range X.aut {
				x, y := a[o.x[0]], a[o.y[0]]
				// image gluing: a(x) -> a(y)
				f2 := X.face[x]
				img := E.partnerOfFirst(x, y)
				p, ok := X.mkopt(int(f2), img)
				if !ok {
					panic("type")
				}
				add(p)
			}
			raw = append(raw, l)
		}
	}
	n := len(raw)
	key := make([]int64, n)
	for t := range raw {
		// how many chains get longer than a face pair with a common edge would give: rank by the curvature bound
		E.partial(string(E.blank()))
		E.set(&raw[t][0])
		E.edges()
		var s int64
		for x := 0; x < X.n; x++ {
			s += int64(E.ln[x])
		}
		E.unset(&raw[t][0])
		switch ord {
		case 0:
			key[t] = int64(t)
		case 1:
			key[t] = -int64(t)
		case 2:
			key[t] = s*1000 + int64(t)
		case 3:
			key[t] = -s*1000 + int64(t)
		case 4:
			key[t] = int64(len(raw[t]))*1000 + int64(t)
		case 5:
			key[t] = -int64(len(raw[t]))*1000 + int64(t)
		}
	}
	idx := make([]int, n)
	for i := range idx {
		idx[i] = i
	}
	sort.Slice(idx, func(a, b int) bool { return key[idx[a]] < key[idx[b]] })
	rank := make([]int32, n)
	E.tsize = make([]int64, n)
	E.trep = make([]Opt, n)
	for r, t := range idx {
		rank[t] = int32(r)
		E.tsize[r] = int64(len(raw[t]))
		E.trep[r] = raw[t][0]
	}
	E.typ = make([][]int32, X.nf)
	for f := range X.opts {
		for i := range X.opts[f] {
			E.typ[f] = append(E.typ[f], rank[id[[2]int16{int16(f), X.opts[f][i].y[0]}]])
		}
	}
}

func (E *Enum) blank() []byte {
	k0 := make([]byte, E.X.nf)
	for i := range k0 {
		k0[i] = 255
	}
	return k0
}

// partner of the first chamber of the face of x under the gluing x -> y
func (E *Enum) partnerOfFirst(x, y int16) int16 {
	X := E.X
	img := map[int16]int16{x: y}
	l := []int16{x}
	for i := 0; i < len(l); i++ {
		for k := 0; k < 2; k++ {
			z := X.s[k][l[i]]
			if _, ok := img[z]; !ok {
				img[z] = X.s[k][img[l[i]]]
				l = append(l, z)
			}
		}
	}
	return img[X.fch[X.face[x]][0]]
}

// multiplicity of the least type in a complete gluing
func (E *Enum) ntype(k []byte) (int32, int64) {
	X := E.X
	s3 := X.fromKey(k)
	best, n := int32(1<<30), int64(0)
	for f := range X.opts {
		if int(X.face[s3[X.fch[f][0]]]) < f {
			continue
		}
		for i := range X.opts[f] {
			if X.opts[f][i].y[0] == s3[X.fch[f][0]] {
				t := E.typ[f][i]
				if t < best {
					best, n = t, 0
				}
				if t == best {
					n++
				}
			}
		}
	}
	return best, n
}

// enumeration by least type t0..t1; the weight of a class must be (orbit size) * (number of gluings of the least type)
func (E *Enum) runTypes(si, ord, depth, t0, t1, from int, sec float64, out string, strict bool) {
	E.stk = make([]int16, 0, E.X.n)
	E.mktypes(ord)
	X := E.X
	var fo *bufio.Writer
	if out != "" {
		f, err := os.OpenFile(out, os.O_CREATE|os.O_WRONLY|os.O_APPEND, 0644)
		if err != nil {
			panic(err)
		}
		defer f.Close()
		fo = bufio.NewWriter(f)
		defer fo.Flush()
	}
	fmt.Printf("types %d sizes %v\n", len(E.tsize), E.tsize)
	st := time.Now()
	for t := t0; t < t1 && t < len(E.tsize); t++ {
		tt := time.Now()
		n0 := E.nodes
		E.tmin = int32(t)
		for i := range X.opts[0] {
			if o := &X.opts[0][i]; o.y[0] == o.x[0] {
				E.noMir = E.typ[0][i] < E.tmin
			}
		}
		E.list = map[string]int64{}
		E.partial(string(E.blank()))
		E.set(&E.trep[t])
		if (E.mir3 && E.corner3()) || !E.bound() {
			fmt.Printf("type %d impossible\n", t)
			continue
		}
		cur := []Task{{string(E.canon()), E.tsize[t]}}
		for d := 1; d < depth; d++ {
			m := map[string]int64{}
			for _, z := range cur {
				E.partial(z.k)
				E.bound()
				E.front = m
				E.rec(d, z.w)
				E.front = nil
			}
			cur = cur[:0]
			for k, w := range m {
				cur = append(cur, Task{k, w})
			}
			sort.Slice(cur, func(a, b int) bool { return cur[a].k < cur[b].k })
		}
		ks := []string{}
		for i, z := range cur {
			if t == t0 && i < from {
				continue
			}
			if time.Since(st).Seconds() > sec {
				fmt.Printf("STOPPED type %d before task %d of %d, nodes %d quick %d %v\n", t, i, len(cur), E.nodes, E.nq, E.depthN)
				return
			}
			E.partial(z.k)
			E.bound()
			E.rec(depth, z.w)
			if fo != nil {
				ks = ks[:0]
				for k := range E.list {
					ks = append(ks, k)
				}
				sort.Strings(ks)
				for _, k := range ks {
					fmt.Fprintf(fo, "%d %s %d\n", si, hex.EncodeToString([]byte(k)), E.list[k])
				}
				fmt.Fprintf(fo, "# done type %d task %d of %d\n", t, i, len(cur))
				if i%50 == 0 {
					fo.Flush()
				}
				E.list = map[string]int64{}
			}
		}
		bad := 0
		for k, w := range E.list {
			_, n := E.ntype([]byte(k))
			if X.orbit([]byte(k))*n != w {
				bad++
			}
		}
		fmt.Printf("type %d size %d face %d->%d tasks %d nodes %d gluings %d mismatches %d time %.1f\n", t, E.tsize[t], E.trep[t].x[0], E.trep[t].y[0], len(cur), E.nodes-n0, len(E.list), bad, time.Since(tt).Seconds())
	}
	fmt.Printf("nodes by depth %v\n", E.depthN)
}

// reads a list written by runTypes, adds up the weights of every class and compares them with the orbit size
// times the number of gluings of the least type; writes the classes
func (E *Enum) aggregate(si, ord int, in, out string) {
	E.stk = make([]int16, 0, E.X.n)
	E.mktypes(ord)
	f, err := os.Open(in)
	if err != nil {
		panic(err)
	}
	defer f.Close()
	m := map[string]int64{}
	sc := bufio.NewScanner(f)
	done := map[[2]int]int{}
	size := map[int]int{}
	dup := 0
	for sc.Scan() {
		s := sc.Text()
		if len(s) == 0 {
			continue
		}
		if s[0] == '#' {
			var t, i, n int
			fmt.Sscanf(s, "# done type %d task %d of %d", &t, &i, &n)
			if done[[2]int{t, i}]++; done[[2]int{t, i}] > 1 {
				dup++
			}
			size[t] = n
			continue
		}
		var a int
		var h string
		var w int64
		if n, _ := fmt.Sscan(s, &a, &h, &w); n != 3 || a != si {
			panic("line " + s)
		}
		k, _ := hex.DecodeString(h)
		m[string(k)] += w
	}
	miss := 0
	for t, n := range size {
		for i := 0; i < n; i++ {
			if done[[2]int{t, i}] == 0 {
				miss++
			}
		}
	}
	bad := 0
	var lab int64
	pt := map[int32]int{}
	var ks []string
	for k, w := range m {
		t, n := E.ntype([]byte(k))
		pt[t]++
		o := E.X.orbit([]byte(k))
		lab += o
		if o*n != w {
			bad++
		}
		ks = append(ks, k)
	}
	sort.Strings(ks)
	fmt.Printf("classes %d labelled %d weight mismatches %d; types with tasks %d of %d, tasks missing %d, tasks twice %d; by least type %v\n", len(m), lab, bad, len(size), len(E.tsize), miss, dup, pt)
	g, err := os.Create(out)
	if err != nil {
		panic(err)
	}
	defer g.Close()
	w := bufio.NewWriter(g)
	defer w.Flush()
	for _, k := range ks {
		fmt.Fprintf(w, "%d %s\n", si, hex.EncodeToString([]byte(k)))
	}
}

// Enumeration by the set of faces glued to themselves (mirror or half-turn). First all such sets up to Aut X, by
// an orderly search over the faces 0, 1, ...: value 255 = glued to another face, else the partner of the first
// chamber; a prefix is dropped if some automorphism makes it smaller. Then all pairings of the other faces.
// Every labelled gluing belongs to one set, so (orbit size of the set) * (leaves of a class) = orbit size of the class.
type self struct {
	E     *Enum
	ainv  [][]int16
	val   []int16
	idx   int // configurations met so far
	byq   [13]int
	from  int
	to    int
	stop  bool
	minq  int
	maxq  int
	t0    time.Time
	sec   float64
	fo    *bufio.Writer
	si    int
	count bool
	stab  int64
	nd    int64
}

func (S *self) minimal(i int) bool {
	E, X := S.E, S.E.X
	S.stab = 0
	for k, a := range X.aut {
		ai := S.ainv[k]
		eq := true
		for f := 0; f < i; f++ {
			z := ai[X.fch[f][0]]
			g := int(X.face[z])
			if g >= i {
				eq = false
				break
			}
			v := int16(255)
			if S.val[g] != 255 {
				v = a[E.s3[z]]
			}
			if v < S.val[f] {
				return false
			}
			if v > S.val[f] {
				eq = false
				break
			}
		}
		if eq {
			S.stab++
		}
	}
	return true
}

func (S *self) rec(i, q int) {
	E, X := S.E, S.E.X
	if S.stop || q > S.maxq || q+X.nf-i < S.minq {
		return
	}
	S.nd++
	if i == X.nf {
		if (X.nf-q)%2 != 0 || q < S.minq || q > S.maxq {
			return
		}
		k := S.idx
		S.idx++
		S.byq[q]++
		if S.count || k < S.from || k >= S.to {
			return
		}
		if k%16 == 0 && time.Since(S.t0).Seconds() > S.sec {
			fmt.Printf("STOPPED before configuration %d\n", k)
			S.stop = true
			return
		}
		w := int64(len(X.aut)) / S.stab
		if q == X.nf {
			E.leaf(w)
		} else {
			E.rec(1, w)
		}
		if len(E.list) > 0 {
			ks := make([]string, 0, len(E.list))
			for k := range E.list {
				ks = append(ks, k)
			}
			sort.Strings(ks)
			for _, z := range ks {
				if o := X.orbit([]byte(z)); o != E.list[z] {
					fmt.Printf("WEIGHT MISMATCH %x %d %d\n", z, o, E.list[z])
				}
				if S.fo != nil {
					fmt.Fprintf(S.fo, "%d %s\n", S.si, hex.EncodeToString([]byte(z)))
				}
			}
			E.list = map[string]int64{}
		}
		return
	}
	// options in increasing order of the value
	for j := range X.opts[i] {
		o := &X.opts[i][j]
		if o.f != o.g {
			continue
		}
		S.val[i] = o.y[0]
		E.set(o)
		if !(E.mir3 && o.x[0] == o.y[0] && E.corner3()) && S.minimal(i+1) && E.bound() {
			S.rec(i+1, q+1)
		}
		E.unset(o)
	}
	S.val[i] = 255
	E.pf[i] = true
	if S.minimal(i+1) && E.bound() {
		S.rec(i+1, q)
	}
	E.pf[i] = false
}

func (E *Enum) runSelf(si, minq, maxq, from, to int, sec float64, out string, count bool) {
	E.stk = make([]int16, 0, E.X.n)
	E.mktypes(0)
	E.tmin = 0
	E.partial(string(E.blank()))
	S := &self{E: E, val: make([]int16, E.X.nf), from: from, to: to, minq: minq, maxq: maxq, t0: time.Now(), sec: sec, si: si, count: count}
	for _, a := range E.X.aut {
		b := make([]int16, len(a))
		for x, y := range a {
			b[y] = int16(x)
		}
		S.ainv = append(S.ainv, b)
	}
	if out != "" && !count {
		f, err := os.OpenFile(out, os.O_CREATE|os.O_WRONLY|os.O_APPEND, 0644)
		if err != nil {
			panic(err)
		}
		defer f.Close()
		S.fo = bufio.NewWriter(f)
		defer S.fo.Flush()
	}
	E.edges()
	S.rec(0, 0)
	fmt.Printf("self-glued sets %d by number of faces %v, prefix nodes %d; search nodes %d leaves %d labelled %d by depth %v; time %.1f\n", S.idx, S.byq, S.nd, E.nodes, E.leaves, E.wsum, E.depthN, time.Since(S.t0).Seconds())
}
