# Optimal Leading Exponents in the Positive-Fraction Erdos-Szekeres Theorem for Abstract 3-Signotopes

**Author:** Alexander J. D. Russell ([ORCID 0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460))  
**Date:** 30 December 2026  
**GitHub Release:** [v1.0.0](https://github.com/AlexxRussell/erdos-szekeres-posfrac-signotopes/releases/tag/v1.0.0)  
**Zenodo DOI:** [`10.5281/zenodo.25808332`](https://doi.org/10.5281/zenodo.25808332)

## Summary

We determine the optimal leading exponents in the positive-fraction Erdos-Szekeres theorem for uniform ordered 3-signotopes (and hence planar point sets in general position): N <= 2^29 t^4 s 2^(t + 1024 floor(t^(1/3))) for all t >= 3 and s >= 1 (172 for t >= 2^120), giving log2(1/alpha_t^*) <= t + 1024 floor(t^(1/3)) + 30 + 4 ceil(log2 t); a self-contained ordinary bound M(t) <= 2^(t + 1024 floor(t^(1/3))) + 1 (140 for t >= 2^120); a direct thick cup-or-cap bound 2^33 t^3 s binom(p+q-4, p-2); and constant-factor ceilings alpha_t^* <= 1/(5(M(t)-1)) (t >= 4), 1/(2(M(t)-1)) (t >= 3), 1/M(t), M_w(t) >= (2w-1)(M(t)-1)+1, and limsup g_t(N)/N <= 1/(2(M(t)-1)).

## Repository Layout

- `paper/posfrac-signotopes.tex` and `paper/posfrac-signotopes.pdf`: archival manuscript (30 December 2026).
- `CITATION.cff`, `ZENODO_METADATA.json`, `SHA256SUMS`, `LICENSE`: citation metadata and digests.
- `lean/`: Lean 4.37.1 formalization.
- `verify/`: deterministic verification scripts (when applicable).

## Acknowledgements and Use of Automated Tools

Automated reasoning tools and large language models were used to assist with proof search, computational verification, manuscript preparation, and formalization. All mathematical definitions, arguments, and statements remain the sole responsibility of the author. Every theorem reported as formally verified was independently checked by the unmodified stock Lean 4.37.1 kernel and `leanchecker` using only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Licensing

The manuscript and explanatory prose are licensed under CC-BY-4.0. Original verification code and companion data are licensed under the MIT License (see `LICENSE`).
