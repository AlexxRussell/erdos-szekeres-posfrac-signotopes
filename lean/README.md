# Positive-Fraction Erdos-Szekeres Bounds for Uniform 3-Signotopes

Author: Alexander J. D. Russell (ORCID: [0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460))
License: MIT

Self-contained, zero-Mathlib Lean `v4.37.1` (`module` mode, `Init` and `Std` only) formalization establishing positive-fraction Erdos-Szekeres upper bounds, ordinary convex-set threshold bounds, a direct thick cup/cap bound, and separated-part ceiling constructions for abstract uniform 3-signotopes.

## Main Theorems

All twelve theorems are stated in `PosFracSignotopesChallenge.lean` and proved without `sorry`, `admit`, `native_decide`, or extra axioms in `PosFracSignotopesSolution.lean` (listed in `comparator.json`):

| Declaration | Summary |
| :--- | :--- |
| `PosFracSignotopes.direct_cup_cap` | `2^33 * t^3 * s * C(p + q - 4, p - 2)` labels force a separated `p`-cup or `q`-cap of width `s` (`t >= 3`, `2 <= p, q <= t`, `s >= 1`). |
| `PosFracSignotopes.thick_all` | All-`t >= 3` thick bound: `N <= 2^29 * t^4 * s * 2^(t + 1024 * floor(t^(1/3)))`. |
| `PosFracSignotopes.thick_large` | Large-`t` thick bound with coefficient `172` (witnessed by `T0 = 2^120`). |
| `PosFracSignotopes.ord_all` | All-`t >= 3` ordinary threshold bound: `M(t) <= 2^(t + 1024 * floor(t^(1/3))) + 1`. |
| `PosFracSignotopes.ord_large` | Large-`t` ordinary threshold bound with coefficient `140` (witnessed by `T0 = 2^120`). |
| `PosFracSignotopes.alpha_uniform` | Uniform fraction bound for `t >= 3` and `N >= M(t)`: `N <= 2^(t + 1024 * floor(t^(1/3)) + 30 + 4 * ceilLog2 t) * s`. |
| `PosFracSignotopes.ceiling_5M` | For `t >= 4`, `5 * (M(t) - 1)` labels avoid width-2 common convex `t`-type. |
| `PosFracSignotopes.ceiling_2M_all` | For `t >= 3`, `2 * (M(t) - 1)` labels avoid width-2 common convex `t`-type. |
| `PosFracSignotopes.ceiling_hitting` | For `t >= 3`, `M(t)` labels avoid width-2 common convex `t`-type. |
| `PosFracSignotopes.ceiling_blowup` | For `t >= 4` and `w >= 1`, `(2w - 1) * (M(t) - 1)` labels avoid width-`w` common convex `t`-type. |
| `PosFracSignotopes.ceiling_blowup_freq` | Frequently holding asymptotic ceiling `q * s < p * N` for `q < 2 * (M(t) - 1) * p` (`t >= 4`). |
| `PosFracSignotopes.ceiling_blowup_limsup` | Eventual (`limsup`) asymptotic ceiling `q * s < p * N` for all `N >= N0` (`t >= 4`). |

## Repository Structure

- `PosFracSignotopesChallenge.lean`: standalone statement surface matching `comparator.json`.
- `PosFracSignotopesSolution.lean`: exports all twelve proved theorems.
- `Check.lean`: `#print axioms` audit across all twelve declarations.
- `PosFracSignotopes/`: proof modules (`Signotope`, `ThickDefs`, `Crossings`, `TwoOrders`, `OrdinaryAndLower`, `Params`, `BlockInduction`, `WeakRanksAndMarks`, `Targets`, `Ceilings`, `AdaptiveExits`, `Contraction`, `TrueLimsup`).
- `comparator.json`, `formalization.yaml`, `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `LICENSE`.

## Verification

Requires stock Lean `v4.37.1` (`leanprover/lean4:v4.37.1`):

```sh
lake build
lake env leanchecker --fresh Check
lake env leanchecker-paranoid PosFracSignotopesSolution
```

Every theorem depends only on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Acknowledgements and Use of Automated Tools

Automated reasoning tools and large language models were used to assist with proof search, computational verification, manuscript preparation, and Lean 4 formalization. All mathematical definitions, arguments, and statements remain the sole responsibility of the author. Every theorem in this package has been independently verified by the stock Lean `v4.37.1` kernel and fresh replay checkers using only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.
