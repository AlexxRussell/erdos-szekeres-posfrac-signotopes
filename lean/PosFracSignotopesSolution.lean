module

public import PosFracSignotopes.Signotope
public import PosFracSignotopes.ThickDefs
public import PosFracSignotopes.Crossings
public import PosFracSignotopes.TwoOrders
public import PosFracSignotopes.OrdinaryAndLower
public import PosFracSignotopes.Params
public import PosFracSignotopes.BlockInduction
public import PosFracSignotopes.WeakRanksAndMarks
public import PosFracSignotopes.Targets
public import PosFracSignotopes.Ceilings
public import PosFracSignotopes.AdaptiveExits
public import PosFracSignotopes.Contraction
public import PosFracSignotopes.TrueLimsup
import all PosFracSignotopes.Params
import all PosFracSignotopes.Targets
import all PosFracSignotopes.TrueLimsup

/-!
# Positive-Fraction Erdos-Szekeres Bounds for Uniform 3-Signotopes (Solution)

Unconditional zero-Mathlib Lean `v4.37.1` proofs of all twelve theorems declared in
`PosFracSignotopesChallenge`, using only standard axioms
`propext`, `Classical.choice`, and `Quot.sound`.
-/

public section

namespace PosFracSignotopes

open PosFracSignotopes.Base
open PosFracSignotopes.Thick
open PosFracSignotopes.Block

theorem direct_cup_cap :
    ∀ t p q s N : Nat, 3 ≤ t → 2 ≤ p → p ≤ t → 2 ≤ q → q ≤ t → 1 ≤ s →
      B_blk t * s * C_es p q ≤ N →
      ∀ sg : Signotope3 N, HasThickCup sg p s ∨ HasThickCap sg q s :=
  PosFracSignotopes.Block.direct_cup_cap_proof

theorem thick_all :
    ∀ t s N : Nat, 3 ≤ t → 1 ≤ s →
      ∀ sg : Signotope3 N, ¬HasThickConvexType sg t s →
        N ≤ 2 ^ 29 * t ^ 4 * s * 2 ^ (t + 1024 * PosFracSignotopes.Block.cubeRootFloor t) :=
  thick_all_proof

theorem thick_large :
    ∃ T0 : Nat, ∀ t s N : Nat, T0 ≤ t → 1 ≤ s →
      ∀ sg : Signotope3 N, ¬HasThickConvexType sg t s →
        N ≤ 2 ^ 29 * t ^ 4 * s * 2 ^ (t + 172 * PosFracSignotopes.Block.cubeRootFloor t) :=
  thick_large_proof

theorem ord_all :
    ∀ t : Nat, 3 ≤ t →
      ESThresholdExists t ∧ esM t ≤ 2 ^ (t + 1024 * PosFracSignotopes.Block.cubeRootFloor t) + 1 :=
  ord_all_proof

theorem ord_large :
    ∃ T0 : Nat, ∀ t : Nat, T0 ≤ t →
      ESThresholdExists t ∧ esM t ≤ 2 ^ (t + 140 * PosFracSignotopes.Block.cubeRootFloor t) + 1 :=
  ord_large_proof

theorem alpha_uniform :
    ∀ t N : Nat, 3 ≤ t → esM t ≤ N →
      ∀ sg : Signotope3 N, ∃ s : Nat, 1 ≤ s ∧ HasThickConvexType sg t s ∧
        N ≤ 2 ^ (t + 1024 * PosFracSignotopes.Block.cubeRootFloor t + 30 + 4 * ceilLog2 t) * s :=
  alpha_uniform_proof

theorem ceiling_5M :
    ∀ t : Nat, 4 ≤ t →
      ESThresholdExists t ∧ ∃ sg : Signotope3 (5 * (esM t - 1)), ¬HasThickConvexType sg t 2 :=
  ceiling_5M_proof

theorem ceiling_2M_all :
    ∀ t : Nat, 3 ≤ t →
      ESThresholdExists t ∧ ∃ sg : Signotope3 (2 * (esM t - 1)), ¬HasThickConvexType sg t 2 :=
  ceiling_2M_all_proof

theorem ceiling_hitting :
    ∀ t : Nat, 3 ≤ t →
      ESThresholdExists t ∧ ∃ sg : Signotope3 (esM t), ¬HasThickConvexType sg t 2 :=
  ceiling_hitting_proof

theorem ceiling_blowup :
    ∀ t w : Nat, 4 ≤ t → 1 ≤ w →
      ESThresholdExists t ∧ ∃ sg : Signotope3 ((2 * w - 1) * (esM t - 1)), ¬HasThickConvexType sg t w :=
  ceiling_blowup_proof

theorem ceiling_blowup_freq :
    ∀ t p q : Nat, 4 ≤ t → 1 ≤ p → 1 ≤ q → q < 2 * (esM t - 1) * p →
      ∀ N0 : Nat, ∃ N : Nat, N0 ≤ N ∧
        ∃ sg : Signotope3 N, ∀ s : Nat, HasThickConvexType sg t s → q * s < p * N :=
  ceiling_blowup_freq_proof

theorem ceiling_blowup_limsup :
    ∀ t p q : Nat, 4 ≤ t → 1 ≤ p → 1 ≤ q → q < 2 * (esM t - 1) * p →
      ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N →
        ∃ sg : Signotope3 N, ∀ s : Nat, HasThickConvexType sg t s → q * s < p * N :=
  ceiling_blowup_limsup_proof

end PosFracSignotopes
end
