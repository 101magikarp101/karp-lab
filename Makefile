CXX ?= c++
CXXFLAGS ?= -O3 -std=c++20 -Wall -Wextra -Wpedantic
B := build
BIN := $(B)/differences
.PHONY: all test benchmark
all: $(BIN)

$(B):
	mkdir -p $@

$(B)/differences: verifiers/differences.cpp | $(B)
	$(CXX) $(CXXFLAGS) $< -o $@

benchmark: $(B)/differences
	python3 -O verifiers/sums.py --through 154 --colours 14 problems/benchmarks/*.tsv
	cat problems/benchmarks/*.tsv | $(B)/differences 154 14

test: all benchmark
	python3 -m unittest discover -s tests -v
