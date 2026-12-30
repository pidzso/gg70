package main

import (
	"fmt"
	"os"
	"time"
)

var curQ *Q

// option -progress: counters of the search on stderr every 20 seconds
func progress() {
	for {
		time.Sleep(20 * time.Second)
		if curQ != nil {
			if listOnly {
				fmt.Fprintln(os.Stderr, "gluings by number of mirror faces", listCnt[:13], "boundary count", bstat)
			}
			fmt.Fprintf(os.Stderr, "nodes %d leaves %d branchings %d homomorphisms %d H1 ok %d\n", curQ.nodes, curQ.leafs, stat[5], stat[0], stat[1])
		}
	}
}
