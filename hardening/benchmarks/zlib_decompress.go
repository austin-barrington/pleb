package main

import (
	"bytes"
	"compress/zlib"
	"fmt"
	"hash/adler32"
	"io"
)

func main() {
	line := []byte("{\"k\":\"pleb_zlib_row\",\"n\":42,\"ok\":true}\n")
	raw := make([]byte, 0, len(line)*1600)
	for i := 0; i < 1600; i++ {
		raw = append(raw, line...)
	}
	var buf bytes.Buffer
	zw := zlib.NewWriter(&buf)
	if _, err := zw.Write(raw); err != nil {
		panic(err)
	}
	if err := zw.Close(); err != nil {
		panic(err)
	}
	comp := buf.Bytes()
	total := 0
	var last uint32
	for r := 0; r < 30; r++ {
		zr, err := zlib.NewReader(bytes.NewReader(comp))
		if err != nil {
			panic(err)
		}
		out, err := io.ReadAll(zr)
		zr.Close()
		if err != nil {
			panic(err)
		}
		total += len(out)
		if r == 29 {
			last = adler32.Checksum(out)
		}
	}
	fmt.Printf("%d %d\n", total, last)
}
