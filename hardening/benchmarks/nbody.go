package main

import "fmt"

func main() {
	px, py, vx, vy, dt := 1.0, 0.5, 0.0, 0.8, 0.001
	for i := 0; i < 20000; i++ {
		ax := -px*0.5 - py*0.01
		ay := -py*0.5 + px*0.01
		vx += ax * dt
		vy += ay * dt
		px += vx * dt
		py += vy * dt
	}
	scaled := px*1000000.0 + py*100000.0
	s := fmt.Sprintf("%.10f", scaled)
	fmt.Println(s[:6])
}
