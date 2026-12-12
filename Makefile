PYTHON ?= python3
.PHONY: verify examples paper

verify:
	$(PYTHON) check/verify.py

examples:
	$(PYTHON) check/criteria.py ordinary growth 1 2 3 4 5 6 7 8 9 10
	$(PYTHON) check/criteria.py ordinary peaks 1 2 3 4 5
	$(PYTHON) check/criteria.py compressed peaks 4 8 12 17 20

paper:
	mkdir -p build
	tectonic --keep-logs --outdir build paper/main.tex
