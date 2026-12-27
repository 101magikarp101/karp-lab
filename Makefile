CXX ?= c++
CXXFLAGS ?= -O3 -std=c++20 -Wall -Wextra -Wpedantic
B := build
BIN := $(B)/differences $(B)/prime_obstruction $(B)/modular $(B)/core $(B)/quotient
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

$(B)/prime_obstruction: verifiers/prime_obstruction.cpp | $(B)
	$(CXX) $(CXXFLAGS) -march=native $< -o $@

$(B)/modular: solvers/modular.cpp | $(B)
	$(CXX) $(CXXFLAGS) -march=native $< -o $@

$(B)/core: solvers/core.cpp | $(B)
	$(CXX) $(CXXFLAGS) -march=native $< -o $@

$(B)/quotient: solvers/quotient.cpp | $(B)
	$(CXX) $(CXXFLAGS) -march=native $< -o $@
