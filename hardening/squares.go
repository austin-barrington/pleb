package main

import "fmt"

var count int64 = 30_000

func main() {
	var total int64
	for i := int64(1); i <= count; i++ {
		total += i * i
	}
	fmt.Println(total)
}
