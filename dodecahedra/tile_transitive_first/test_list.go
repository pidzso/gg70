package main

import (
	"bufio"
	"fmt"
	"os"
	"strconv"
	"strings"
	"time"
)

// test SOLID CLASS LIST PREFIX SECONDS: tests the gluings of a list written with -list; PREFIX.log records how far the list is tested,
// PREFIX.sym gets the symbols that are not rejected, and the same command continues at the recorded place
func testListMain() {
	p := build(args[2])
	for _, g := range pgs {
		g.dod = p.name == "dodeca"
	}
	strict = opt("strict") != ""
	k, _ := strconv.Atoi(args[3])
	q := p.quotient(p.subgroups()[k])
	curQ = q
	data, err := os.ReadFile(args[4])
	if err != nil {
		panic(err)
	}
	pre := args[5]
	lim, _ := strconv.Atoi(args[6])
	n := len(data) / q.nf
	start := 0
	var c [6]int64
	if b, err := os.ReadFile(pre + ".log"); err == nil {
		for _, l := range strings.Split(strings.TrimSpace(string(b)), "\n") {
			w := strings.Fields(l)
			if len(w) > 8 && w[0] == "upto" {
				start, _ = strconv.Atoi(w[1])
				for i := 0; i < 5; i++ {
					v, _ := strconv.ParseInt(w[4+i], 10, 64)
					c[i] += v
				}
			}
		}
	}
	// duplicates of the whole list are removed by the canonical form
	seen := map[string]bool{}
	sf, _ := os.OpenFile(pre+".sym", os.O_APPEND|os.O_CREATE|os.O_WRONLY, 0644)
	lf, _ := os.OpenFile(pre+".log", os.O_APPEND|os.O_CREATE|os.O_WRONLY, 0644)
	w := bufio.NewWriter(sf)
	base := make([]int, q.nf)
	for x := q.n - 1; x >= 0; x-- {
		base[q.face[x]] = x
	}
	zero := make([]int, q.n)
	t0 := time.Now()
	var d [6]int64
	set := func(i int) {
		r := data[i*q.nf : (i+1)*q.nf]
		for j := range q.s[3] {
			q.s[3][j] = -1
		}
		for f, y := range r {
			st := []int{base[f]}
			q.s[3][base[f]] = int(y)
			for a := 0; a < len(st); a++ {
				for g := 0; g < 2; g++ {
					u, v := q.s[g][st[a]], q.s[g][q.s[3][st[a]]]
					if q.s[3][u] < 0 {
						q.s[3][u] = v
						st = append(st, u)
					} else if q.s[3][u] != v {
						panic("bad record")
					}
				}
			}
		}
		for x, y := range q.s[3] {
			if q.s[3][y] != x {
				panic("not an involution")
			}
		}
	}
	for i := 0; i < start; i++ {
		set(i)
		seen[hash128(q.canon(zero)[:q.n])] = true
	}
	flush := func(i int) {
		w.Flush()
		fmt.Fprintf(lf, "upto %d of %d %d %d %d %d %d\n", i, n, d[0], d[1], d[2], d[3], d[4])

		for j := range d {
			c[j] += d[j]
			d[j] = 0
		}
	}
	only := map[int]bool{}
	for _, s := range strings.Split(opt("only"), ",") {
		if v, err := strconv.Atoi(s); err == nil {
			only[v] = true
		}
	}
	for i := start; i < n; i++ {
		if len(only) > 0 && !only[i] {
			continue
		}
		if time.Since(t0) > time.Duration(lim)*time.Second {
			flush(i)
			fmt.Printf("stopped at %d of %d\n", i, n)
			return
		}
		set(i)
		tr := time.Now()
		h0 := stat[0]
		timedOut = false
		q.process(k, seen, &d, w)
		if timedOut {
			fmt.Fprintf(w, "record %d SKIPPED after %v s\n", i, maxT)
		}
		if dt := time.Since(tr).Seconds(); dt > 5 {
			fmt.Fprintf(os.Stderr, "record %d: %.1f s, %d homomorphisms tested\n", i, dt, stat[0]-h0)
		}
		if opt("each") != "" {
			flush(i + 1)
		}
		if i%2000 == 1999 {
			flush(i + 1)
		}
	}
	flush(n)
	fmt.Printf("complete: records %d, gluings %d symbols with homomorphism %d euclidean %d undecided %d, different %d, time %v\n", n, c[0], c[1], c[3], c[4], len(seen), time.Since(t0))
}
