package main

import (
	"bytes"
	"encoding/json"
	"fmt"
	"strconv"
)

func main() {
	var b bytes.Buffer
	b.WriteByte('[')
	for i := 0; i < 200; i++ {
		if i > 0 {
			b.WriteByte(',')
		}
		b.WriteString(`{"id":` + strconv.Itoa(i) + `,"name":"item_` + strconv.Itoa(i) + `","ok":true}`)
	}
	b.WriteByte(']')
	body := b.Bytes()
	length := 0
	for round := 0; round < 5; round++ {
		var doc any
		if err := json.Unmarshal(body, &doc); err != nil {
			panic(err)
		}
		out, err := json.Marshal(doc)
		if err != nil {
			panic(err)
		}
		length = len(out)
	}
	fmt.Println(length)
}
