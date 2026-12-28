# Connected Proportional Cake Cutting with RAT-Degree at Least Two

[Zenodo DOI](https://doi.org/10.5281/zenodo.25707165)

**Independent AI-assisted preprint · 2026-12-28** · [Yuanhongde Wang](https://orcid.org/0009-0002-0915-1481) · [PDF](paper/main.pdf) · [LaTeX](paper/main.tex)

For every n at least three, a deterministic rule partitions the cake into proportional intervals with RAT-degree at least two. Its degree is exactly two for three agents. The construction allows arbitrarily many finite density pieces and does not determine the exact degree for larger groups.

**Problem source:** [Eden Hartman, Erel Segal-Halevi and Biaoshuai Tao, EC 2025, extended version v3, Open Question 6.1, page 17](https://arxiv.org/pdf/2502.18805v3). This is follow-up work, not a publication at the source venue.

## Verification

Lean checks eight key lemmas on the common target, half-value bound, split, residual race, block coverage, averaging and safety logic, with arithmetic in integer units. Python checks rational fallback profiles, paired plans for three to six agents, six shared completions and a full-information gain. Quantile geometry, the existence of the shared completion, and the general theorem rely on the written proof, not a full Lean formalization.

Not peer reviewed or formalized end to end. [Lean output](lean/axioms.log) · [Finite checks](verification/verify.log).

~~~sh
shasum -a 256 -c SHA256SUMS
./lean/verify.sh
python3 -I -B verification/verify.py
(cd paper && tectonic main.tex)
~~~

Copyright © 2026 Yuanhongde Wang (zianyan233). [All rights reserved; see terms](LICENSE).
