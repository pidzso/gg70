package main

import "syscall"

func lowPriority() {
	k := syscall.NewLazyDLL("kernel32.dll")
	h, _, _ := k.NewProc("GetCurrentProcess").Call()
	k.NewProc("SetPriorityClass").Call(h, 0x40)
}
