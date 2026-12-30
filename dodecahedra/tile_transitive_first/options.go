package main

import (
	"fmt"
	"os"
	"strings"
)

// Words of the command line that begin with "-" are options, -name or -name=value, and may stand anywhere.
var known = map[string]string{
	"strict":   "only strict tilings: vertex links without loops and multiple edges, Lemmas 7.1, 8.5 and 8.6",
	"rule":     "rule that chooses the next face to be glued, a number from 0 to 5; it changes the run time only",
	"list":     "write the gluings to PREFIX-Sk.sym (one byte per face orbit) and do not test them",
	"nolinks":  "with -list: do not test vertex links during the search",
	"maxsec":   "leave a gluing after this number of seconds; it is counted as undecided, and test reports it as skipped",
	"only":     "test: only these records of the list, separated by commas",
	"each":     "test: record the counts after every gluing",
	"noprune":  "control: vertex orbits are tested only when the gluing is complete; with -strict for dodecahedra Lemma 8.5(a) is then not applied",
	"late":     "control: the links are tested only at the end",
	"boundary": "control: print the boundary count for crystallographic symbols with trivial stabilizer",
	"progress": "print counters on stderr",
}

var opts = readOptions()
var args = readWords()

func readOptions() map[string]string {
	r := map[string]string{}
	for _, s := range os.Args[1:] {
		if strings.HasPrefix(s, "-") {
			k, v, ok := strings.Cut(s[1:], "=")
			if !ok {
				v = "1"
			}
			if known[k] == "" {
				fmt.Println("unknown option", s)
				os.Exit(2)
			}
			r[k] = v
		}
	}
	return r
}

func readWords() []string {
	r := []string{""}
	for _, s := range os.Args[1:] {
		if !strings.HasPrefix(s, "-") {
			r = append(r, s)
		}
	}
	return r
}

func opt(name string) string { return opts[name] }
