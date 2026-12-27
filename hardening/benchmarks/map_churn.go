package main

import (
	"fmt"
	"strconv"
)

func main() {
	table := make(map[string]int64)
	for i := int64(0); i < 5000; i++ {
		table["k"+strconv.FormatInt(i, 10)] = i
	}
	var total int64
	for i := int64(0); i < 5000; i++ {
		if v, ok := table["k"+strconv.FormatInt(i, 10)]; ok {
			total += v
		}
	}
	for i := int64(0); i < 2500; i++ {
		table["k"+strconv.FormatInt(i, 10)] = i * 2
	}
	for i := int64(0); i < 1000; i++ {
		k := "k" + strconv.FormatInt(i, 10)
		if v, ok := table[k]; ok {
			total += v
			delete(table, k)
		}
	}
	fmt.Printf("%d %d\n", len(table), total)
}
