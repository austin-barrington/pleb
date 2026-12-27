package main

import (
	"crypto/sha256"
	"fmt"
)

func main() {
	data := make([]byte, 1024)
	for i := range data {
		data[i] = 0x61
	}
	total := 0
	var last [32]byte
	for round := 0; round < 5; round++ {
		last = sha256.Sum256(data)
		total += len(fmt.Sprintf("0x%02x", last[0])) + len(fmt.Sprintf("0x%02x", last[31]))
	}
	fmt.Printf("0x%02x 0x%02x %d\n", last[0], last[1], total)
}
