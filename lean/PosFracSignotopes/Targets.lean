module

public import PosFracSignotopes.Signotope
public import PosFracSignotopes.ThickDefs
public import PosFracSignotopes.Params

public section

namespace PosFracSignotopes

open PosFracSignotopes.Base
open PosFracSignotopes.Thick
open PosFracSignotopes.Block

/-!
# Target Statements for Positive-Fraction Erdos-Szekeres Bounds on 3-Signotopes

Pure stock Lean `v4.37.1` `module` mode (`Init` + `Std` only, zero Mathlib).
States the upper bounds on thick convex types and ordinary convex sets, the uniform
fraction corollary, and the separated-part ceiling constructions.
-/

/-- All-`t ≥ 3` thick positive-fraction bound:
    `N ≤ 2^29 * t^4 * s * 2^(t + 1024 * floor(t^(1/3)))`. -/
def ThickAllStatement : Prop :=
  ∀ t s N : Nat, 3 ≤ t → 1 ≤ s →
    ∀ sg : Signotope3 N, ¬HasThickConvexType sg t s →
      N ≤ 2 ^ 29 * t ^ 4 * s * 2 ^ (t + 1024 * PosFracSignotopes.Block.cubeRootFloor t)

/-- Large-`t` thick positive-fraction bound:
    `172 * floor(t^(1/3))` for all sufficiently large `t` (ineffective `T0`). -/
def ThickLargeStatement : Prop :=
  ∃ T0 : Nat, ∀ t s N : Nat, T0 ≤ t → 1 ≤ s →
    ∀ sg : Signotope3 N, ¬HasThickConvexType sg t s →
      N ≤ 2 ^ 29 * t ^ 4 * s * 2 ^ (t + 172 * PosFracSignotopes.Block.cubeRootFloor t)

/-- All-`t ≥ 3` ordinary threshold bound:
    `M(t) ≤ 2^(t + 1024 * floor(t^(1/3))) + 1`. -/
def OrdAllStatement : Prop :=
  ∀ t : Nat, 3 ≤ t →
    ESThresholdExists t ∧ esM t ≤ 2 ^ (t + 1024 * PosFracSignotopes.Block.cubeRootFloor t) + 1

/-- Large-`t` ordinary threshold bound:
    `M(t) ≤ 2^(t + 140 * floor(t^(1/3))) + 1` for all sufficiently large `t` (ineffective `T0`). -/
def OrdLargeStatement : Prop :=
  ∃ T0 : Nat, ∀ t : Nat, T0 ≤ t →
    ESThresholdExists t ∧ esM t ≤ 2 ^ (t + 140 * PosFracSignotopes.Block.cubeRootFloor t) + 1

/-- Uniform fraction bound:
    `log2(1 / alpha_t^*) ≤ t + 1024 * floor(t^(1/3)) + 30 + 4 * ceilLog2 t` for all `N ≥ M(t)`. -/
def AlphaUniformStatement : Prop :=
  ∀ t N : Nat, 3 ≤ t → esM t ≤ N →
    ∀ sg : Signotope3 N, ∃ s : Nat, 1 ≤ s ∧ HasThickConvexType sg t s ∧
      N ≤ 2 ^ (t + 1024 * PosFracSignotopes.Block.cubeRootFloor t + 30 + 4 * ceilLog2 t) * s

/-- All-`N` ceiling for `t ≥ 4` (5-block construction):
    `5 * (M(t) - 1)` labels avoid even separated width-2 common convex `t`-type,
    hence `alpha_t^* ≤ 1 / (5 * (M(t) - 1))`. -/
def Ceiling5MStatement : Prop :=
  ∀ t : Nat, 4 ≤ t →
    ESThresholdExists t ∧ ∃ sg : Signotope3 (5 * (esM t - 1)), ¬HasThickConvexType sg t 2

/-- All-`N` ceiling for all `t ≥ 3` (2-block construction):
    `2 * (M(t) - 1)` labels avoid separated width-2 common convex `t`-type,
    hence `alpha_t^* ≤ 1 / (2 * (M(t) - 1))`. -/
def Ceiling2MAllStatement : Prop :=
  ∀ t : Nat, 3 ≤ t →
    ESThresholdExists t ∧ ∃ sg : Signotope3 (2 * (esM t - 1)), ¬HasThickConvexType sg t 2

/-- Hitting ceiling for all `t ≥ 3`:
    `M(t)` labels avoid separated width-2 common convex `t`-type, hence `alpha_t^* ≤ 1 / M(t)`. -/
def CeilingHittingStatement : Prop :=
  ∀ t : Nat, 3 ≤ t →
    ESThresholdExists t ∧ ∃ sg : Signotope3 (esM t), ¬HasThickConvexType sg t 2

/-- Width-`w` blow-up ceiling for `t ≥ 4, w ≥ 1`:
    `M_w(t) ≥ (2w - 1) * (M(t) - 1) + 1`, giving `alpha_t^* ≤ 1 / (3 * (M(t) - 1))` at `w = 2`. -/
def CeilingBlowupStatement : Prop :=
  ∀ t w : Nat, 4 ≤ t → 1 ≤ w →
    ESThresholdExists t ∧ ∃ sg : Signotope3 ((2 * w - 1) * (esM t - 1)), ¬HasThickConvexType sg t w

/-- Frequently holding asymptotic ceiling for `t ≥ 4`:
    for every rational `p / q > 1 / (2 * (M(t) - 1))`, arbitrarily large `N` admit a signotope
    where every separated common convex `t`-type has width `s` satisfying `q * s < p * N`. -/
def CeilingBlowupFreqStatement : Prop :=
  ∀ t p q : Nat, 4 ≤ t → 1 ≤ p → 1 ≤ q → q < 2 * (esM t - 1) * p →
    ∀ N0 : Nat, ∃ N : Nat, N0 ≤ N ∧
      ∃ sg : Signotope3 N, ∀ s : Nat, HasThickConvexType sg t s → q * s < p * N

end PosFracSignotopes
