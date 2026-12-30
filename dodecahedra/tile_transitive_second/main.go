// Second program for the tile-transitive tilings by one topological polyhedron: enumeration of the gluings with a check of completeness
// by counting, and the test whether the group of a symbol is a crystallographic group.
//
// usage: tile_transitive_second -mode=MODE -solid=SOLID [options]
//
//	enum      enumerate all gluings for the stabilizer classes from -lo to -hi and test them
//	list      enumerate only, write the gluings to the file -o
//	test      test the gluings of the list -in, records -from to -to; what has degree one is written to the file -o
//	types     trivial stabilizer: enumeration by the least type of a gluing step, in parts (-firsttype, -from), written to -o
//	merge     adds up the parts written by types, checks the counts and writes the classes to -o
//	self      trivial stabilizer: enumeration by the set of faces glued to themselves, -selfmin to -selfmax such faces, in parts (-from)
//	selfcount only the number of these sets
//	compare   compares the list -in of the first program with the lists -lists of this one; the classes only in -in go to -o
//	why       which test of this program the gluings of the list -in fail
//
// A run that reaches the time limit -sec prints STOPPED and the number with which -from continues it; files -o are appended.
package main

import (
	"bufio"
	"encoding/hex"
	"flag"
	"fmt"
	"os"
	"sort"
	"time"
)

// rebuild s3 from a key (partner of the first chamber of every face orbit)
func (X *Sys) fromKey(k []byte) []int16 {
	s3 := make([]int16, X.n)
	for i := range s3 {
		s3[i] = -1
	}
	for f := 0; f < X.nf; f++ {
		o, ok := X.mkopt(f, int16(k[f]))
		if !ok {
			panic("key")
		}
		for i, x := range o.x {
			if (s3[x] >= 0 && s3[x] != o.y[i]) || (s3[o.y[i]] >= 0 && s3[o.y[i]] != x) {
				panic("key not an involution")
			}
			s3[x] = o.y[i]
			s3[o.y[i]] = x
		}
	}
	return s3
}

func (X *Sys) orbit(k []byte) int64 {
	E := newEnum(X, false)
	E.s3 = X.fromKey(k)
	set := map[string]bool{}
	ainv := make([]int16, X.n)
	for _, a := range X.aut {
		for x, y := range a {
			ainv[y] = int16(x)
		}
		b := make([]byte, X.nf)
		for f := range b {
			b[f] = byte(a[E.s3[ainv[X.fch[f][0]]]])
		}
		set[string(b)] = true
	}
	return int64(len(set))
}

func main() {
	poly := flag.String("solid", "tetra", "tetra octa cube icosa dodeca")
	mode := flag.String("mode", "enum", "enum list test types merge self selfcount compare why")
	lo := flag.Int("lo", 0, "first stabilizer class")
	hi := flag.Int("hi", 999, "last stabilizer class")
	strict := flag.Bool("strict", false, "strict tilings only")
	lemma := flag.Bool("mirror", false, "enumeration: use Lemma 8.5(a) when S has no reflection and Lemma 8.6 when S is trivial")
	heur := flag.Int("rule", 0, "rule that chooses the next face; changes the run time only")
	out := flag.String("o", "", "output file of the list or of the survivors")
	in := flag.String("in", "", "list to be tested")
	from := flag.Int("from", 0, "first record")
	to := flag.Int("to", 1<<30, "end record")
	sec := flag.Float64("sec", 1100, "time limit in seconds")
	selft := flag.Int("selftest", 0, "number of self tests of the quick form of the bound")
	minq := flag.Int("selfmin", 0, "least number of self-glued faces (mode self)")
	maxq := flag.Int("selfmax", 20, "largest number of self-glued faces (mode self)")
	flag.BoolVar(&useQuot, "quotients", false, "nonabelian quotients of the kernel for what is left (trivial S)")
	flag.BoolVar(&late, "late", false, "test the links after the affine test; then the symbols are counted before the test of the links")
	flag.BoolVar(&lemma23, "lemma85bc", false, "test: use Lemma 8.5(b), (c)")
	flag.BoolVar(&compat, "likefirst", false, "use the restrictions of the first program (explains the different counts)")
	lists := flag.String("lists", "", "lists of this program, separated by commas (mode compare)")
	ord := flag.Int("order", 0, "order of the types (modes types and merge)")
	tlo := flag.Int("firsttype", 0, "first type (mode types)")
	thi := flag.Int("endtype", 999, "end type (mode types)")
	dep := flag.Int("depth", 3, "number of steps after which the search is cut into parts (mode types)")
	verb := flag.Int("v", 0, "verbosity")
	flag.Parse()
	t0 := time.Now()
	P := newPoly(*poly)
	subs := P.subgroups()
	fmt.Printf("%s |W| %d classes of stabilizers %d\n", P.name, P.n, len(subs))
	var fo *bufio.Writer
	if *out != "" && *mode != "types" && *mode != "merge" && *mode != "compare" && *mode != "self" {
		fl := os.O_CREATE | os.O_WRONLY | os.O_APPEND
		f, err := os.OpenFile(*out, fl, 0644)
		if err != nil {
			panic(err)
		}
		fo = bufio.NewWriter(f)
		defer f.Close()
		defer fo.Flush()
	}
	totG := 0
	var tot Stats
	for si, S := range subs {
		if si < *lo || si > *hi {
			continue
		}
		X := newSys(P, S)
		if *mode == "test" {
			totG += testFile(X, si, *in, *from, *to, *strict, *lemma, *sec, fo, *verb, &tot)
			continue
		}
		E := newEnum(X, *strict)
		E.heur = *heur
		E.selft = *selft
		E.mir3 = *lemma && !X.refl
		if *mode == "why" {
			why(X, *in)
			continue
		}
		if *mode == "compare" {
			compare(X, *in, *lists, *out)
			continue
		}
		if *mode == "merge" {
			E.aggregate(si, *ord, *in, *out)
			continue
		}
		if *mode == "self" || *mode == "selfcount" {
			E.runSelf(si, *minq, *maxq, *from, *to, *sec, *out, *mode == "selfcount")
			continue
		}
		if *mode == "types" {
			E.runTypes(si, *ord, *dep, *tlo, *thi, *from, *sec, *out, *strict)
			continue
		}
		t1 := time.Now()
		E.run()
		bad := 0
		keys := make([]string, 0, len(E.list))
		for k, w := range E.list {
			if X.orbit([]byte(k)) != w {
				bad++
			}
			keys = append(keys, k)
		}
		sort.Strings(keys)
		totG += len(keys)
		fmt.Printf("S%d order %d refl %v chambers %d faces %d aut %d: nodes %d leaves %d labelled %d gluings %d orbit-size mismatches %d time %.1f\n",
			si, len(S), X.refl, X.n, X.nf, len(X.aut), E.nodes, E.leaves, E.wsum, len(keys), bad, time.Since(t1).Seconds())
		if *verb > 0 {
			fmt.Println("  nodes by depth", E.depthN)
		}
		if *mode == "list" && fo != nil {
			for _, k := range keys {
				fmt.Fprintf(fo, "%d %s\n", si, hex.EncodeToString([]byte(k)))
			}
		}
		if *mode == "enum" {
			T := newTester(X, *strict)
			T.verb = *verb
			for _, k := range keys {
				T.glue([]byte(k), si, fo)
			}
			T.st.print()
			tot.add(&T.st)
		}
	}
	fmt.Printf("total gluings %d\n", totG)
	tot.print()
	fmt.Printf("time %.1f s\n", time.Since(t0).Seconds())
}
