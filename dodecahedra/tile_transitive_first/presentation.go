package main

import (
	"bufio"
	"fmt"
	"os"
	"strconv"
	"strings"
)

// presentation SOLID FILE: presentation of the orbifold group and the matrices of the homomorphism of every line
func presMain(solid, file string) {
	p := build(solid)
	Ss := p.subgroups()
	f, err := os.Open(file)
	if err != nil {
		panic(err)
	}
	defer f.Close()
	sc := bufio.NewScanner(f)
	sc.Buffer(make([]byte, 1<<20), 1<<24)
	for sc.Scan() {
		l := sc.Text()
		if !strings.Contains(l, " verdict ") {
			continue
		}
		k, _ := strconv.Atoi(l[1:strings.Index(l, " ")])
		q := p.quotient(Ss[k])
		q.s[3] = ints(between(l, " s3 [", "]"))
		m := ints(between(l, " m [", "]"))
		ph := strings.TrimSpace(between(l, " phi ", ""))
		var G *PG
		for _, g := range pgs {
			if strings.HasPrefix(ph, g.name+" ") {
				G = g
			}
		}
		val := ints(ph[strings.Index(ph, "["):])
		P := q.pres(m, nil)
		fmt.Printf("{\"ng\":%d,\"rel\":[", P.ng)
		for i, r := range P.rel {
			if i > 0 {
				fmt.Print(",")
			}
			fmt.Printf("[%d,%s]", r.v, strings.ReplaceAll(fmt.Sprint(r.w), " ", ","))
		}
		fmt.Print("],\"phi\":[")
		for i, v := range val {
			if i > 0 {
				fmt.Print(",")
			}
			fmt.Print(strings.ReplaceAll(fmt.Sprint(G.mat[v]), " ", ","))
		}
		fmt.Println("]}")
	}
}

func ints(s string) []int {
	var r []int
	for _, w := range strings.Fields(strings.Trim(s, "[] ")) {
		a, _ := strconv.Atoi(w)
		r = append(r, a)
	}
	return r
}

func between(l, a, b string) string {
	i := strings.LastIndex(l, a)
	t := l[i+len(a):]
	if b == "" {
		return t
	}
	return t[:strings.Index(t, b)]
}
