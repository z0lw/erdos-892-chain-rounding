PYTHON ?= python3
.PHONY: verify examples paper formal upstream

verify:
	$(PYTHON) check/verify.py

examples:
	$(PYTHON) check/criteria.py ordinary growth 1 2 3 4 5 6 7 8 9 10
	$(PYTHON) check/criteria.py ordinary peaks 1 2 3 4 5
	$(PYTHON) check/criteria.py compressed peaks 4 8 12 17 20
	$(PYTHON) check/criteria.py ordinary growth 1 3 5 1000000 1000000000 --clip
	$(PYTHON) check/walks.py growth 1 2 3 4 5 6 7 8 9 10 --rows
	$(PYTHON) check/walks.py peaks 1 2 3 4 5
	$(PYTHON) check/grid.py growth 1 2 3 4 5 6 --enumerate --rows
	$(PYTHON) check/grid.py peaks 1 2 3 4 5 --source 16
	$(PYTHON) check/caps.py
	$(PYTHON) check/placement.py
	$(PYTHON) check/ranks.py
	$(PYTHON) check/scales.py 1 2 3 4 5 6 7 8 9 10 --exact
	$(PYTHON) check/scales.py 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 --exact
	$(PYTHON) check/scales.py 1 3 5 1000000 1000000000 --exact

paper:
	mkdir -p build
	tectonic --keep-logs --outdir build paper/main.tex
	tectonic --keep-logs --outdir build paper/quadratic.tex
	tectonic --keep-logs --outdir build paper/walks.tex
	tectonic --keep-logs --outdir build paper/placement.tex
	tectonic --keep-logs --outdir build paper/envelopes.tex
	tectonic --keep-logs --outdir build paper/scales.tex
	tectonic --keep-logs --outdir build paper/peaks.tex
	tectonic --keep-logs --outdir build paper/elementary.tex
	tectonic --keep-logs --outdir build paper/integers.tex
	tectonic --keep-logs --outdir build paper/caps.tex
	tectonic --keep-logs --outdir build paper/degrees.tex

formal:
	cd lean && lake build && lake env lean Check.lean

upstream:
	$(PYTHON) check/upstream.py
