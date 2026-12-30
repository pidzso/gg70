package main

import "math/bits"

// Branch sets: the admissible vectors of edge orders of a gluing as bit sets, used for exact forward checking.
type BrSet struct {
	w   int
	all []uint64
	b   [][7][]uint64 // b[e][v]: branchings with order v at edge orbit e
	o   [][7][]uint64 // o[e][k]: branchings whose order at e is a multiple of k
}

func mkBr(L *Leaf) *BrSet {
	n := len(L.branches)
	S := &BrSet{w: (n + 63) / 64}
	S.all = make([]uint64, S.w)
	for i := 0; i < n; i++ {
		S.all[i/64] |= 1 << uint(i%64)
	}
	S.b = make([][7][]uint64, len(L.rs))
	S.o = make([][7][]uint64, len(L.rs))
	for e := range L.rs {
		for v := 1; v <= 6; v++ {
			S.b[e][v] = make([]uint64, S.w)
			S.o[e][v] = make([]uint64, S.w)
		}
		for i, br := range L.branches {
			S.b[e][br[e]][i/64] |= 1 << uint(i%64)
			for v := 1; v <= 6; v++ {
				if br[e]%v == 0 {
					S.o[e][v][i/64] |= 1 << uint(i%64)
				}
			}
		}
	}
	return S
}

// known[e] = exact order (exact) or a divisor of the order; 0 or 1 = nothing known in the divisor case, 0 in the exact case.
// Returns false if no branching is left; sets fv[e] where all remaining branchings agree.
func (S *BrSet) narrow(L *Leaf, known, fv []int, exact bool) bool {
	var A [64]uint64
	c := A[:S.w]
	copy(c, S.all)
	for e, v := range known {
		if fv[e] != 0 {
			for i, x := range S.b[e][fv[e]] {
				c[i] &= x
			}
		}
		if exact && v != 0 {
			for i, x := range S.b[e][v] {
				c[i] &= x
			}
		} else if !exact && v > 1 {
			for i, x := range S.o[e][v] {
				c[i] &= x
			}
		}
	}
	f := -1
	for i, x := range c {
		if x != 0 {
			f = 64*i + bits.TrailingZeros64(x)
			break
		}
	}
	if f < 0 {
		return false
	}
	br := L.branches[f]
	for e := range known {
		if fv[e] != 0 {
			continue
		}
		same := true
		for i, x := range S.b[e][br[e]] {
			if c[i]&^x != 0 {
				same = false
				break
			}
		}
		if same {
			fv[e] = br[e]
		}
	}
	return true
}
