CXX ?= c++
CXXFLAGS ?= -O3 -std=c++20 -Wall -Wextra -Wpedantic
LEAN ?= $(or $(wildcard .cache/lean-4.24.0-linux/bin/lean),lean)
LEANC ?= $(patsubst %lean,%leanc,$(LEAN))
B := build
LB := $(B)/lean
CHECK_LEAN = LEAN_PATH=$(abspath $(LB)) $(LEAN) --root=lean
SOLVERS := modular core quotient reflection_tail develop reflect207 punctured207 repair207 mixed207 fivepairs207 partial11 paired207 triples207
BIN := $(addprefix $(B)/,differences prime_obstruction distances $(SOLVERS))
.PHONY: all library207 crosschecklibrary207 crosscheckseven207 test benchmark verify15 verify16 crosscheck181 crosscheck207 crosscheck209 lean lean-search paper z18

all: $(BIN)

library207: | $(B)
	python3 experiments/library207.py

$(B):
	mkdir -p $@

crosschecklibrary207: library207 $(B)/distances
	$(B)/distances 207 13 --list > $(B)/distance-rows207.txt 2> $(B)/distance-rows207.jsonl
	python3 experiments/library207.py --compare $(B)/distance-rows207.jsonl < $(B)/distance-rows207.txt

crosscheckseven207: library207 $(B)/seven207
	python3 experiments/checkseven.py > $(B)/check-seven.tsv

$(B)/partial11 $(B)/repair207: solvers/clique8.hpp

$(B)/test_clique8 $(B)/test_clique8_scalar: tests/clique8.cpp solvers/clique8.hpp | $(B)
	$(CXX) $(CXXFLAGS) -march=native $(if $(findstring _scalar,$@),-DCLIQUE_SCALAR) $< -o $@

$(B)/reflect207 $(B)/punctured207: solvers/reflect_rows207.hpp

$(B)/paired207 $(B)/mixed207 $(B)/fivepairs207: solvers/paired_rows207.hpp

$(B)/reflect207 $(B)/paired207 $(B)/mixed207: solvers/cover65.hpp

$(B)/seven207 $(B)/seven207_scalar: verifiers/seven207.cpp | $(B)
	$(CXX) $(CXXFLAGS) -march=native $(if $(findstring _scalar,$@),-DSEVEN_SCALAR) $< -o $@

$(B)/checktriples207: verifiers/triples207.cpp | $(B)
	$(CXX) $(CXXFLAGS) -march=native $< -o $@

$(B)/checkmixed207 $(B)/checkpaired207 $(B)/checkfivepairs207: verifiers/paired_rows207.hpp

$(B)/checkmixed207: verifiers/mixed207.cpp | $(B)
	$(CXX) $(CXXFLAGS) -march=native $< -o $@

$(B)/checkpaired207: verifiers/paired207.cpp | $(B)
	$(CXX) $(CXXFLAGS) -march=native $< -o $@

$(B)/checkfivepairs207: verifiers/fivepairs207.cpp | $(B)
	$(CXX) $(CXXFLAGS) -march=native $< -o $@

$(B)/differences: verifiers/differences.cpp | $(B)
	$(CXX) $(CXXFLAGS) $< -o $@

benchmark: $(B)/differences
	python3 -O verifiers/sums.py --through 154 --colours 14 problems/benchmarks/*.tsv
	cat problems/benchmarks/*.tsv | $(B)/differences 154 14

$(B)/test_cover65 $(B)/test_cover65_scalar: tests/cover65.cpp solvers/cover65.hpp | $(B)
	$(CXX) $(CXXFLAGS) -march=native $(if $(findstring _scalar,$@),-DCOVER65_SCALAR) $< -o $@

test: all benchmark $(B)/seven207 $(B)/seven207_scalar $(B)/test_clique8 $(B)/test_clique8_scalar $(B)/test_cover65 $(B)/test_cover65_scalar
	$(B)/seven207 --test
	$(B)/seven207_scalar --test
	$(B)/test_clique8
	$(B)/test_clique8_scalar
	$(B)/test_cover65
	$(B)/test_cover65_scalar
	python3 -m unittest discover -s tests -v

$(B)/prime_obstruction $(B)/distances $(B)/invariant207: $(B)/%: verifiers/%.cpp | $(B)
	$(CXX) $(CXXFLAGS) -march=native $< -o $@

$(addprefix $(B)/,$(SOLVERS)): $(B)/%: solvers/%.cpp | $(B)
	$(CXX) $(CXXFLAGS) -march=native $< -o $@

verify15: $(B)/differences $(B)/prime_obstruction
	python3 -O verifiers/sums.py --through 180 --colours 15 problems/benchmarks/yang.tsv records/cyclic15.tsv
	cat problems/benchmarks/yang.tsv records/cyclic15.tsv | $(B)/differences 180 15
	$(B)/prime_obstruction 181 13 > $(B)/check181.jsonl
	python3 -c 'import json; r=json.loads(open("build/check181.jsonl").readlines()[-1]); print(r); exit(r != dict(p=181,goal=13,full_domain=True,result="empty",witness=[]))'

CYCLIC := problems/benchmarks/yang.tsv records/cyclic15.tsv records/cyclic16.tsv
verify16: $(B)/differences
	python3 -O verifiers/sums.py --through 208 --colours 16 $(CYCLIC)
	cat $(CYCLIC) | $(B)/differences 208 16
	python3 -m unittest tests.test_certificates.Checks.test_cyclic_records

crosscheck181: $(B)/distances
	$(B)/distances 181 13 > $(B)/distances181.jsonl
	python3 -c 'import json; r=json.loads(open("build/distances181.jsonl").readlines()[-1]); print(r); exit(r != dict(p=181,goal=13,result="empty",witness=[]))'

crosscheck207: $(B)/distances
	$(B)/distances 207 14 --units > $(B)/distances207.jsonl
	python3 -c 'import json; r=json.loads(open("build/distances207.jsonl").readlines()[-1]); print(r); exit(r != dict(p=207,goal=14,result="empty",witness=[]))'

crosscheck209: $(B)/distances
	$(B)/distances 209 14 --units > $(B)/distances209.jsonl
	python3 -c 'import json; r=json.loads(open("build/distances209.jsonl").readlines()[-1]); print(r); exit(r != dict(p=209,goal=14,result="empty",witness=[]))'

paper:
	for f in cyclic/cyclic15 cyclic/cyclic16 z18/z18 z18/z18-bound197 z18/z18-eq196; do \
	  dir=$$(dirname $$f); \
	  pdflatex -halt-on-error -interaction=batchmode -output-directory=paper/$$dir paper/$$f.tex && \
	  pdflatex -halt-on-error -interaction=batchmode -output-directory=paper/$$dir paper/$$f.tex || exit 1; \
	done
	rm -f paper/*/*.aux paper/*/*.log paper/*/*.out

lean:
	$(LEAN) lean/cyclic/Cyclic.lean

$(LB):
	mkdir -p $@

$(LB)/Cyclic.olean: lean/cyclic/Cyclic.lean $(CYCLIC) | $(LB)
	$(CHECK_LEAN) -o $@ $<

$(LB)/Search.olean $(LB)/Search.c &: lean/cyclic/Search.lean | $(LB)
	$(CHECK_LEAN) -o $(LB)/Search.olean -c $(LB)/Search.c $<

$(LB)/Normalize.olean $(LB)/Normalize.c &: lean/cyclic/Normalize.lean $(LB)/Search.olean
	$(CHECK_LEAN) -o $(LB)/Normalize.olean -c $(LB)/Normalize.c $<

$(LB)/SearchSound.olean: $(LB)/Search.olean
$(LB)/Distances.olean: $(LB)/SearchSound.olean $(LB)/Cyclic.olean
$(LB)/Affine.olean: $(LB)/Distances.olean $(LB)/Normalize.olean
$(LB)/Cases.olean: $(LB)/Affine.olean
$(LB)/Profile.olean: $(LB)/Cyclic.olean

PROOF_MODULES := SearchSound Distances Affine Cases Profile
$(addprefix $(LB)/,$(addsuffix .olean,$(PROOF_MODULES))): $(LB)/%.olean: lean/cyclic/%.lean | $(LB)
	$(CHECK_LEAN) -o $@ $<

lean-search: $(LB)/Cases.olean $(LB)/Profile.olean
	$(CHECK_LEAN) lean/cyclic/SearchTests.lean

# Only C emitted by Lean is linked into the evaluation library.
$(LB)/libSearch.so: $(LB)/Search.c
	$(LEANC) -DLEAN_EXPORTING -O3 -fPIC -shared -o $@ $<

$(LB)/libNormalize.so: $(LB)/Search.c $(LB)/Normalize.c
	$(LEANC) -DLEAN_EXPORTING -O3 -fPIC -shared -o $@ $^

.SECONDARY: $(LB)/Triple181.olean $(LB)/Triple209.olean

$(LB)/Triple%.olean: lean/cyclic/Triple%.lean $(LB)/libSearch.so
	$(CHECK_LEAN) --plugin=$(abspath $(LB)/libSearch.so) -o $@ $<

$(LB)/Bound%.olean: lean/cyclic/Bound%.lean $(LB)/Triple%.olean $(LB)/Cases.olean $(LB)/libNormalize.so
	$(CHECK_LEAN) --plugin=$(abspath $(LB)/libNormalize.so) -o $@ $<

.PHONY: lean181 lean209 lean-z18
lean181: $(LB)/Bound181.olean
lean209: $(LB)/Bound209.olean
lean-z18: | $(LB)
	$(LEAN) --root=lean/z18 -o $(LB)/Z18.olean lean/z18/Z18.lean
	LEAN_PATH=$(abspath $(LB)) $(LEAN) --root=lean/z18 -o $(LB)/Z18Eq196.olean lean/z18/Z18Eq196.lean
	LEAN_PATH=$(abspath $(LB)) $(LEAN) --root=lean/z18 -o $(LB)/Small.olean lean/z18/Small.lean
	LEAN_PATH=$(abspath $(LB)) $(LEAN) --root=lean/z18 -o $(LB)/Rect.olean lean/z18/Rect.lean
	$(LEAN) --root=lean/z18 -o $(LB)/RectSearch.olean -c $(LB)/RectSearch.c lean/z18/RectSearch.lean
	$(LEANC) -DLEAN_EXPORTING -O3 -fPIC -shared -o $(LB)/libRectSearch.so $(LB)/RectSearch.c
	LEAN_PATH=$(abspath $(LB)) $(LEAN) --root=lean/z18 -o $(LB)/RectSound.olean lean/z18/RectSound.lean
	LEAN_PATH=$(abspath $(LB)) $(LEAN) --plugin=$(abspath $(LB)/libRectSearch.so) --root=lean/z18 -o $(LB)/Width9.olean lean/z18/Width9.lean

$(B)/checkrepair207: verifiers/repair207.cpp | $(B)
	$(CXX) $(CXXFLAGS) -march=native $< -o $@

.PHONY: crosscheckrepair207
crosscheckrepair207: library207 $(B)/differences $(B)/repair207 $(B)/checkrepair207
	python3 -m unittest tests.test_certificates.Checks.test_punctured207
	$(B)/repair207 records/punctured207.tsv < $(B)/207.txt > $(B)/repair207.tsv
	$(B)/checkrepair207 records/punctured207.tsv $(B)/repair207.tsv < $(B)/207.txt

.PHONY: crosscheckmixed207
crosscheckmixed207: library207 $(B)/mixed207 $(B)/checkmixed207
	$(B)/mixed207 < $(B)/207.txt > $(B)/mixed.tsv
	$(B)/checkmixed207 $(B)/mixed.tsv < $(B)/207.txt

.PHONY: crosscheckshort207
crosscheckshort207: library207 $(B)/mixed207 $(B)/checkmixed207
	$(B)/mixed207 --short < $(B)/207.txt > $(B)/mixed-short.tsv
	$(B)/checkmixed207 $(B)/mixed-short.tsv --short < $(B)/207.txt

$(B)/threepairs207: verifiers/threepairs207.cpp verifiers/paired_rows207.hpp | $(B)
	$(CXX) $(CXXFLAGS) -march=native $< -o $@

$(B)/checkthreepairs207: solvers/threepairs207.cpp solvers/paired_rows207.hpp | $(B)
	$(CXX) $(CXXFLAGS) -march=native $< -o $@

# Zarankiewicz z(18,18;4,4): two verifiers, solver self-test, 196 benchmark.
$(B)/check_z18_4: verifiers/z18_4.cpp | $(B)
	$(CXX) $(CXXFLAGS) -o $@ $<
$(B)/z18_4: solvers/z18_4.cpp | $(B)
	$(CXX) $(CXXFLAGS) -march=native -o $@ $<
z18: $(B)/check_z18_4 $(B)/z18_4
	$(B)/z18_4 --test
	python3 verifiers/z18_4.py --min-weight 196 problems/benchmarks/z18_4_196.txt
	$(B)/check_z18_4 --min-weight 196 problems/benchmarks/z18_4_196.txt

.PHONY: z18-anchor-check
$(B)/z18_anchor_mt: solvers/z18_anchor_mt.cpp | $(B)
	$(CXX) $(CXXFLAGS) -march=native -pthread $< -o $@

z18-anchor-check: $(B)/z18_anchor_mt
	$(B)/z18_anchor_mt 104 7 1 197 --tasks 73 74 --list-cores >$(B)/z18-anchor-prefix.tsv
	$(B)/z18_anchor_mt 104 7 1 197 --tasks 73 74 --min-column 8 --list-cores >$(B)/z18-anchor-filtered.tsv
	grep -Fxf experiments/z18/load104-first-core.txt $(B)/z18-anchor-prefix.tsv
	cmp $(B)/z18-anchor-prefix.tsv $(B)/z18-anchor-filtered.tsv

.PHONY: lean-z18-pack
lean-z18-pack: | $(LB)
	$(LEAN) --root=lean/z18 -o $(LB)/Pack.olean -c $(LB)/Pack.c lean/z18/Pack.lean
	LEAN_PATH=$(abspath $(LB)) $(LEAN) --root=lean/z18 -o $(LB)/PackSound.olean lean/z18/PackSound.lean
	$(LEANC) -DLEAN_EXPORTING -O3 -fPIC -shared -o $(LB)/libPack.so $(LB)/Pack.c
	LEAN_PATH=$(abspath $(LB)) $(LEAN) --plugin=$(LB)/libPack.so --root=lean/z18 -o $(LB)/Survivors.olean lean/z18/Survivors.lean
	LEAN_PATH=$(abspath $(LB)) $(LEAN) --plugin=$(LB)/libPack.so --root=lean/z18 -o $(LB)/Ten.olean lean/z18/Ten.lean
	LEAN_PATH=$(abspath $(LB)) $(LEAN) --root=lean/z18 -o $(LB)/Bridge.olean lean/z18/Bridge.lean
