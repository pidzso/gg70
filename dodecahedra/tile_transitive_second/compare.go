package main

import (
	"bufio"
	"encoding/hex"
	"fmt"
	"math"
	"os"
	"sort"
	"strings"
)

// Only for the comparison: the flags of the dodecahedron in the order of the first program's list (vertices from coordinates,
// faces sorted by the printed vertex list, flags = face, vertex, second vertex of the edge).
func firstFlags() [3][]int {
	phi := (1 + math.Sqrt(5)) / 2
	var v [][3]float64
	sg := func(i, k int) float64 { return float64(i>>uint(k)&1)*2 - 1 }
	for i := 0; i < 8; i++ {
		v = append(v, [3]float64{sg(i, 0), sg(i, 1), sg(i, 2)})
	}
	for i := 0; i < 4; i++ {
		a, b := sg(i, 0)/phi, sg(i, 1)*phi
		v = append(v, [3]float64{0, a, b}, [3]float64{a, b, 0}, [3]float64{b, 0, a})
	}
	adj := func(i, j int) bool {
		d := 0.0
		for k := 0; k < 3; k++ {
			d += (v[i][k] - v[j][k]) * (v[i][k] - v[j][k])
		}
		return i != j && math.Abs(d-4/phi/phi) < 1e-6
	}
	// faces: normals are the 12 vertices of an icosahedron
	keys := []string{}
	faces := map[string][]int{}
	for i := 0; i < 4; i++ {
		a, b := sg(i, 0), sg(i, 1)*phi
		for _, n := range [][3]float64{{0, a, b}, {a, b, 0}, {b, 0, a}} {
			for _, m := range [][3]float64{n, {n[0], n[2], n[1]}, {n[1], n[0], n[2]}, {n[2], n[1], n[0]}} {
				best := -9.0
				for _, x := range v {
					best = math.Max(best, x[0]*m[0]+x[1]*m[1]+x[2]*m[2])
				}
				var on []int
				for j, x := range v {
					if x[0]*m[0]+x[1]*m[1]+x[2]*m[2] > best-1e-6 {
						on = append(on, j)
					}
				}
				if len(on) == 5 {
					k := fmt.Sprint(on)
					if faces[k] == nil {
						faces[k] = on
						keys = append(keys, k)
					}
				}
			}
		}
	}
	if len(keys) != 12 {
		panic(fmt.Sprint("faces ", len(keys)))
	}
	sort.Strings(keys)
	type fl struct{ v, w, f int }
	var F []fl
	id := map[fl]int{}
	for f, k := range keys {
		for _, a := range faces[k] {
			for _, b := range faces[k] {
				if adj(a, b) {
					id[fl{a, b, f}] = len(F)
					F = append(F, fl{a, b, f})
				}
			}
		}
	}
	if len(F) != 120 {
		panic("flags")
	}
	var s [3][]int
	for k := range s {
		s[k] = make([]int, 120)
	}
	for i, x := range F {
		s[0][i] = id[fl{x.w, x.v, x.f}]
		for _, c := range faces[keys[x.f]] {
			if c != x.w && adj(x.v, c) {
				s[1][i] = id[fl{x.v, c, x.f}]
			}
		}
		for g := range keys {
			if g != x.f {
				if j, ok := id[fl{x.v, x.w, g}]; ok {
					s[2][i] = j
				}
			}
		}
	}
	return s
}

func compare(X *Sys, file string, lists string, out string) {
	s := firstFlags()
	to := make([]int16, 120) // flag of the first program -> chamber of X
	for i := range to {
		to[i] = -1
	}
	to[0] = 0
	q := []int{0}
	for i := 0; i < len(q); i++ {
		for k := 0; k < 3; k++ {
			y, z := s[k][q[i]], X.s[k][to[q[i]]]
			if to[y] < 0 {
				to[y] = z
				q = append(q, y)
			} else if to[y] != z {
				panic("flag map")
			}
		}
	}
	// first flag of every face of the first program, faces in the order of first occurrence
	face := make([]int, 120)
	for i := range face {
		face[i] = -1
	}
	var base []int
	for x := 0; x < 120; x++ {
		if face[x] >= 0 {
			continue
		}
		l := []int{x}
		face[x] = len(base)
		for i := 0; i < len(l); i++ {
			for k := 0; k < 2; k++ {
				if y := s[k][l[i]]; face[y] < 0 {
					face[y] = len(base)
					l = append(l, y)
				}
			}
		}
		base = append(base, x)
	}
	data, err := os.ReadFile(file)
	if err != nil {
		panic(err)
	}
	E := newEnum(X, true)
	E.mir3 = true
	theirs := map[string]bool{}
	for i := 0; i+12 <= len(data); i += 12 {
		for j := range E.s3 {
			E.s3[j] = -1
		}
		for f := 0; f < 12; f++ {
			x, y := to[base[f]], to[int(data[i+f])]
			o, ok := X.mkopt(int(X.face[x]), E.partnerOfFirst(x, y))
			if !ok {
				panic("record")
			}
			for j, a := range o.x {
				if (E.s3[a] >= 0 && E.s3[a] != o.y[j]) || (E.s3[o.y[j]] >= 0 && E.s3[o.y[j]] != a) {
					panic("record is not an involution")
				}
			}
			E.set(&o)
		}
		theirs[string(E.canon())] = true
	}
	mine := map[string]bool{}
	for _, f := range strings.Split(lists, ",") {
		g, err := os.Open(f)
		if err != nil {
			panic(err)
		}
		sc := bufio.NewScanner(g)
		for sc.Scan() {
			var a int
			var h string
			fmt.Sscan(sc.Text(), &a, &h)
			k, _ := hex.DecodeString(h)
			if mine[string(k)] {
				panic("class twice in the lists of this program")
			}
			mine[string(k)] = true
		}
		g.Close()
	}
	g, _ := os.Create(out)
	defer g.Close()
	w := bufio.NewWriter(g)
	defer w.Flush()
	only := 0
	var ks []string
	for k := range theirs {
		if !mine[k] {
			ks = append(ks, k)
		}
	}
	sort.Strings(ks)
	for _, k := range ks {
		fmt.Fprintf(w, "14 %s\n", hex.EncodeToString([]byte(k)))
	}
	byq := [13]int{}
	for k := range mine {
		if !theirs[k] {
			only++
			q := 0
			for f := 0; f < 12; f++ {
				if int(X.face[k[f]]) == f {
					q++
				}
			}
			byq[q]++
		}
	}
	fmt.Printf("records of the first list %d, classes %d; classes of the second list %d; common %d; only in the first list %d; only in the second list %d, by number of self-glued faces %v\n", len(data)/12, len(theirs), len(mine), len(mine)-only, len(ks), only, byq)
}

// why are the gluings of a list not found by this program? Counts by the first test that fails.
func why(X *Sys, in string) {
	f, err := os.Open(in)
	if err != nil {
		panic(err)
	}
	defer f.Close()
	E := newEnum(X, true)
	E.stk = make([]int16, 0, X.n)
	E.mir3 = true
	c := map[string]int{}
	ex := map[string]string{}
	sc := bufio.NewScanner(f)
	for sc.Scan() {
		var a int
		var h string
		fmt.Sscan(sc.Text(), &a, &h)
		k, _ := hex.DecodeString(h)
		E.s3 = X.fromKey(k)
		r := "passes all tests"
		if E.corner3() {
			r = "corner with three mirror faces"
		} else if !E.exactLeaf() {
			r = "vertex sum below 1/12"
		} else if !E.boundary() {
			r = "violates Lemma 8.6"
		} else if !E.bound() {
			r = "bound"
		}
		c[r]++
		if ex[r] == "" {
			ex[r] = h
		}
	}
	fmt.Println(in, c, ex)
}
