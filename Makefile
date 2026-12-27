CXX ?= c++
CXXFLAGS ?= -O3 -std=c++20 -Wall -Wextra -Wpedantic
B := build
BIN := $(B)/differences $(B)/prime_obstruction $(B)/distances $(B)/modular $(B)/core $(B)/quotient $(B)/reflection_tail $(B)/develop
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

$(B)/distances: verifiers/distances.cpp | $(B)
	$(CXX) $(CXXFLAGS) -march=native $< -o $@

$(B)/modular: solvers/modular.cpp | $(B)
	$(CXX) $(CXXFLAGS) -march=native $< -o $@

$(B)/core: solvers/core.cpp | $(B)
	$(CXX) $(CXXFLAGS) -march=native $< -o $@

$(B)/quotient: solvers/quotient.cpp | $(B)
	$(CXX) $(CXXFLAGS) -march=native $< -o $@

.PHONY: verify15 crosscheck181 paper
verify15: $(B)/differences $(B)/prime_obstruction
	python3 -O verifiers/sums.py --through 180 --colours 15 problems/benchmarks/yang.tsv records/cyclic15.tsv
	cat problems/benchmarks/yang.tsv records/cyclic15.tsv | $(B)/differences 180 15
	$(B)/prime_obstruction 181 13 > $(B)/check181.jsonl
	python3 -c 'import json; r=json.loads(open("build/check181.jsonl").readlines()[-1]); print(r); exit(r != dict(p=181,goal=13,full_domain=True,result="empty",witness=[]))'

.PHONY: verify16
CYCLIC := problems/benchmarks/yang.tsv records/cyclic15.tsv records/cyclic16.tsv
verify16: $(B)/differences
	python3 -O verifiers/sums.py --through 206 --colours 16 $(CYCLIC)
	cat $(CYCLIC) | $(B)/differences 206 16
	python3 -m unittest tests.test_certificates.Checks.test_cyclic_records

crosscheck181: $(B)/distances
	$(B)/distances 181 13 > $(B)/distances181.jsonl
	python3 -c 'import json; r=json.loads(open("build/distances181.jsonl").readlines()[-1]); print(r); exit(r != dict(p=181,goal=13,result="empty",witness=[]))'

paper:
	pdflatex -halt-on-error -interaction=batchmode -output-directory=paper paper/cyclic15.tex
	pdflatex -halt-on-error -interaction=batchmode -output-directory=paper paper/cyclic15.tex

.PHONY: lean
lean:
	lean lean/Cyclic.lean

$(B)/reflection_tail: solvers/reflection_tail.cpp | $(B)
	$(CXX) $(CXXFLAGS) -march=native $< -o $@

$(B)/develop: solvers/develop.cpp | $(B)
	$(CXX) $(CXXFLAGS) -march=native $< -o $@
