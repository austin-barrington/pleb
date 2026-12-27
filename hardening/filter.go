package main

import "fmt"

var count int64 = 2_500

func main() {
	values := make([]int64, 0, count)
	for i := int64(1); i <= count; i++ {
		values = append(values, i)
	}
	filtered := make([]int64, 0, len(values))
	for _, value := range values {
		if value%2 == 0 {
			filtered = append(filtered, value)
		}
	}
	var total int64
	for _, value := range filtered {
		total += value
	}
	fmt.Println(total)
}
