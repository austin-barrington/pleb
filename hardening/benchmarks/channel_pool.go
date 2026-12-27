package main

import (
	"fmt"
	"sync"
)

func main() {
	ch := make(chan int64, 64)
	var wg sync.WaitGroup
	for w := int64(0); w < 4; w++ {
		wg.Add(1)
		lo := w*2500 + 1
		hi := lo + 2499
		go func(a, b int64) {
			defer wg.Done()
			for i := a; i <= b; i++ {
				ch <- i
			}
		}(lo, hi)
	}
	var total int64
	for i := 0; i < 10000; i++ {
		total += <-ch
	}
	wg.Wait()
	fmt.Println(total)
}
