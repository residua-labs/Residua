module github.com/knusbaum/go9p

go 1.16

// Replacement for knusbaum/go9p v1.18.0 (MIT, Copyright (c) 2016 Kyle Nusbaum).
// Plan9Auth and its unlicensed auth library are not included. The remaining
// requirements are the ones v1.18.0 selected, apart from that library.

require (
	9fans.net/go v0.0.2
	github.com/emersion/go-sasl v0.0.0-20200509203442-7bfe0ed36a21
	github.com/fhs/mux9p v0.3.1
)
