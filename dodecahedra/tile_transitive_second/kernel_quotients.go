package main

import "fmt"

// Last test for what is left (trivial S): a homomorphism psi of G to a finite group Q such that psi(ker phi) is not
// abelian. ker phi is Z^3 for the holonomy phi of a crystallographic group, so this is an exact rejection.
var useQuot bool

type FG struct {
	name string
	el   []Perm
	id   map[Perm]int
	mul  [][]int16
	inv  []int16
	ord  []int
}

func newFG(name string, gens []Perm) *FG {
	F := &FG{name: name, el: closure(gens), id: map[Perm]int{}}
	for i, g := range F.el {
		F.id[g] = i
	}
	n := len(F.el)
	F.inv = make([]int16, n)
	for i := range F.el {
		r := make([]int16, n)
		for j := range F.el {
			r[j] = int16(F.id[pmul(F.el[i], F.el[j])])
			if r[j] == 0 {
				F.inv[i] = int16(j)
			}
		}
		F.mul = append(F.mul, r)
		F.ord = append(F.ord, pord(F.el[i]))
	}
	return F
}

func quotGroups() []*FG {
	return []*FG{
		newFG("S4", []Perm{{1, 0, 2, 3, 4, 5, 6}, {1, 2, 3, 0, 4, 5, 6}}),
		newFG("A5", []Perm{{1, 2, 0, 3, 4, 5, 6}, {1, 2, 3, 4, 0, 5, 6}}),
		newFG("S5", []Perm{{1, 0, 2, 3, 4, 5, 6}, {1, 2, 3, 4, 0, 5, 6}}),
		newFG("PSL(2,7)", []Perm{{1, 2, 3, 4, 5, 6, 0}, {0, 2, 1, 3, 6, 5, 4}}),
		newFG("A6", []Perm{{1, 2, 0, 3, 4, 5, 6}, {0, 2, 3, 4, 5, 1, 6}}),
	}
}

func (T *Tester) nonabelian(G *PG) string {
	if len(T.X.S) != 1 {
		return ""
	}
	for _, Q := range quotGroups() {
		a := make([]int, T.ng)
		for i := range a {
			a[i] = -1
		}
		count := 0
		found := ""
		var rec func(first bool)
		word := func(e int) (int, int, int, int16, int16) { // unknown places, position, generator index, pre, post
			unk, pos := 0, -1
			pre, post := int16(0), int16(0)
			for k, i := range T.rel[e].vi {
				if a[i>>1] < 0 {
					unk++
					pos = k
					continue
				}
				q := int16(a[i>>1])
				if i&1 == 1 {
					q = Q.inv[q]
				}
				if unk == 0 {
					pre = Q.mul[pre][q]
				} else {
					post = Q.mul[post][q]
				}
			}
			return unk, pos, 0, pre, post
		}
		selfg := make([]bool, T.ng)
		for j, x := range T.grep {
			selfg[j] = T.X.face[T.s3[x]] == T.X.face[x]
		}
		okv := func(j, p int) bool { return !selfg[j] || Q.ord[p] <= 2 }
		rec = func(first bool) {
			if found != "" || count > 2000000 {
				return
			}
			var set []int
			undo := func() {
				for _, j := range set {
					a[j] = -1
				}
			}
			best, bg := 1<<30, -1
			for ch := true; ch; {
				ch = false
				best, bg = 1<<30, -1
				for e := range T.rel {
					u, pos, _, pre, post := word(e)
					if u == 0 {
						if T.v[e]%Q.ord[pre] != 0 {
							undo()
							return
						}
						continue
					}
					i := T.rel[e].vi[0]
					for _, z := range T.rel[e].vi {
						if a[z>>1] < 0 {
							i = z
							break
						}
					}
					if u == 1 && T.v[e] == 1 {
						i = T.rel[e].vi[pos]
						g := Q.inv[Q.mul[post][pre]]
						if i&1 == 1 {
							g = Q.inv[g]
						}
						if !okv(int(i>>1), int(g)) {
							undo()
							return
						}
						a[i>>1] = int(g)
						set = append(set, int(i>>1))
						ch = true
						break
					}
					if u < best {
						best, bg = u, int(i>>1)
					}
				}
			}
			if bg < 0 {
				for j := range a {
					if a[j] < 0 {
						bg = j
					}
				}
			}
			if bg < 0 {
				count++
				// joint image in P x Q
				type pq struct {
					p uint8
					q int16
				}
				seen := map[pq]bool{{0, 0}: true}
				l := []pq{{0, 0}}
				for i := 0; i < len(l); i++ {
					for j := range a {
						z := pq{G.mul[l[i].p][T.a[j]], Q.mul[l[i].q][a[j]]}
						if !seen[z] {
							seen[z] = true
							l = append(l, z)
						}
					}
				}
				var N []int16
				for _, z := range l {
					if z.p == 0 {
						N = append(N, z.q)
					}
				}
				for _, x := range N {
					for _, y := range N {
						if Q.mul[x][y] != Q.mul[y][x] {
							found = fmt.Sprintf("%s, image of ker phi has order %d, psi=%v", Q.name, len(N), a)
							undo()
							return
						}
					}
				}
				undo()
				return
			}
			for p := range Q.el {
				if okv(bg, p) {
					a[bg] = p
					rec(false)
					a[bg] = -1
				}
			}
			undo()
		}
		rec(true)
		if found != "" {
			return found
		}
		fmt.Printf("  %s: %d homomorphisms, kernel image always abelian\n", Q.name, count)
	}
	return ""
}
