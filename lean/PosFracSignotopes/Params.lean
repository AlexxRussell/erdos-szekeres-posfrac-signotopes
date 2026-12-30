module

public import PosFracSignotopes.Signotope
public import PosFracSignotopes.ThickDefs

public section

namespace PosFracSignotopes.Block

open PosFracSignotopes.Base
open PosFracSignotopes.Thick

/-!
# Integer Arithmetic Helpers and Block-Induction Parameters

Pure stock Lean `v4.37.1` `module` mode (`Init` + `Std` only, zero Mathlib).
Defines exact integer `cubeRootFloor`, `isqrt`, `ceilLog2`, their specifications,
the block-induction constants `B_blk`, `D_blk`, `L_blk`, `H_blk`, `F_blk`, `G0_blk`,
and `DirectCupCapStatement`.
-/

/-- Binary search helper for `cubeRootFloor`. -/
def cbrtSearch (n lo hi : Nat) : Nat :=
  if h : lo < hi then
    let m := (lo + hi + 1) / 2
    if m * m * m ≤ n then
      cbrtSearch n m hi
    else
      cbrtSearch n lo (m - 1)
  else
    lo
termination_by hi - lo

/-- Integer cube root floor: `⌊n^(1/3)⌋`. -/
def cubeRootFloor (n : Nat) : Nat :=
  cbrtSearch n 0 n

private theorem cbrtSearch_spec (n lo hi : Nat)
    (hlo : lo * lo * lo ≤ n) (hhi : n < (hi + 1) * (hi + 1) * (hi + 1)) (hle : lo ≤ hi) :
    let r := cbrtSearch n lo hi
    r * r * r ≤ n ∧ n < (r + 1) * (r + 1) * (r + 1) := by
  unfold cbrtSearch
  by_cases h : lo < hi
  · rw [dite_eq_left h]
    let m := (lo + hi + 1) / 2
    have hmlo : lo < m := by omega
    have hmhi : m ≤ hi := by omega
    by_cases hm : m * m * m ≤ n
    · rw [ite_eq_left hm]
      exact cbrtSearch_spec n m hi hm hhi hmhi
    · rw [ite_eq_right hm]
      have hlt : n < m * m * m := by omega
      have hsub : m - 1 + 1 = m := by omega
      have hhi' : n < (m - 1 + 1) * (m - 1 + 1) * (m - 1 + 1) := by rwa [hsub]
      exact cbrtSearch_spec n lo (m - 1) hlo hhi' (by omega)
  · rw [dite_eq_right h]
    have heq : lo = hi := by omega
    subst heq
    exact ⟨hlo, hhi⟩
termination_by hi - lo

/-- Exact specification of `cubeRootFloor`: `r^3 ≤ n < (r + 1)^3`. -/
theorem cubeRootFloor_spec (n : Nat) :
    cubeRootFloor n * cubeRootFloor n * cubeRootFloor n ≤ n ∧
    n < (cubeRootFloor n + 1) * (cubeRootFloor n + 1) * (cubeRootFloor n + 1) := by
  apply cbrtSearch_spec n 0 n (by simp) _ (Nat.zero_le n)
  have h1 : n + 1 ≤ (n + 1) * (n + 1) := Nat.le_mul_of_pos_right (n + 1) (by omega)
  have h2 : (n + 1) * (n + 1) ≤ (n + 1) * (n + 1) * (n + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- Binary search helper for `isqrt`. -/
def isqrtSearch (n lo hi : Nat) : Nat :=
  if h : lo < hi then
    let m := (lo + hi + 1) / 2
    if m * m ≤ n then
      isqrtSearch n m hi
    else
      isqrtSearch n lo (m - 1)
  else
    lo
termination_by hi - lo

/-- Integer square root floor: `⌊n^(1/2)⌋`. -/
def isqrt (n : Nat) : Nat :=
  isqrtSearch n 0 n

private theorem isqrtSearch_spec (n lo hi : Nat)
    (hlo : lo * lo ≤ n) (hhi : n < (hi + 1) * (hi + 1)) (hle : lo ≤ hi) :
    let r := isqrtSearch n lo hi
    r * r ≤ n ∧ n < (r + 1) * (r + 1) := by
  unfold isqrtSearch
  by_cases h : lo < hi
  · rw [dite_eq_left h]
    let m := (lo + hi + 1) / 2
    have hmlo : lo < m := by omega
    have hmhi : m ≤ hi := by omega
    by_cases hm : m * m ≤ n
    · rw [ite_eq_left hm]
      exact isqrtSearch_spec n m hi hm hhi hmhi
    · rw [ite_eq_right hm]
      have hlt : n < m * m := by omega
      have hsub : m - 1 + 1 = m := by omega
      have hhi' : n < (m - 1 + 1) * (m - 1 + 1) := by rwa [hsub]
      exact isqrtSearch_spec n lo (m - 1) hlo hhi' (by omega)
  · rw [dite_eq_right h]
    have heq : lo = hi := by omega
    subst heq
    exact ⟨hlo, hhi⟩
termination_by hi - lo

/-- Exact specification of `isqrt`: `r^2 ≤ n < (r + 1)^2`. -/
theorem isqrt_spec (n : Nat) :
    isqrt n * isqrt n ≤ n ∧ n < (isqrt n + 1) * (isqrt n + 1) := by
  apply isqrtSearch_spec n 0 n (by simp) _ (Nat.zero_le n)
  have h1 : n + 1 ≤ (n + 1) * (n + 1) := Nat.le_mul_of_pos_right (n + 1) (by omega)
  omega

/-- Auxiliary loop for `ceilLog2`: least `k` with `n ≤ 2 ^ k`. -/
def ceilLog2Aux (n k : Nat) : Nat :=
  if n ≤ 1 then k
  else ceilLog2Aux ((n + 1) / 2) (k + 1)
termination_by n

/-- Ceiling of binary logarithm: least `k` with `n ≤ 2 ^ k`. -/
def ceilLog2 (n : Nat) : Nat := ceilLog2Aux n 0

private theorem ceilLog2Aux_spec (n k : Nat) :
    n ≤ 2 ^ (ceilLog2Aux n k - k) ∧
    k ≤ ceilLog2Aux n k ∧
    (2 ≤ n → 2 ^ (ceilLog2Aux n k - k - 1) < n) := by
  unfold ceilLog2Aux
  split
  · rename_i h
    exact ⟨by simp; omega, Nat.le_refl k, fun h2 => by omega⟩
  · rename_i h
    have ⟨h1, h2, h3⟩ := ceilLog2Aux_spec ((n + 1) / 2) (k + 1)
    have hsub : ceilLog2Aux ((n + 1) / 2) (k + 1) - k =
        (ceilLog2Aux ((n + 1) / 2) (k + 1) - (k + 1)) + 1 := by omega
    refine ⟨?_, by omega, ?_⟩
    · rw [hsub, Nat.pow_succ]; omega
    · intro _
      by_cases hsmall : (n + 1) / 2 ≤ 1
      · have heq : ceilLog2Aux ((n + 1) / 2) (k + 1) = k + 1 := by
          unfold ceilLog2Aux; rw [ite_eq_left hsmall]
        rw [heq]
        have : k + 1 - k - 1 = 0 := by omega
        rw [this, Nat.pow_zero]; omega
      · have hprev := h3 (by omega)
        have hpos : 1 ≤ ceilLog2Aux ((n + 1) / 2) (k + 1) - (k + 1) := by
          rcases Nat.eq_zero_or_pos (ceilLog2Aux ((n + 1) / 2) (k + 1) - (k + 1)) with hz | hp
          · rw [hz, Nat.pow_zero] at h1; omega
          · exact hp
        have hsub2 : ceilLog2Aux ((n + 1) / 2) (k + 1) - k - 1 =
            (ceilLog2Aux ((n + 1) / 2) (k + 1) - (k + 1) - 1) + 1 := by omega
        rw [hsub2, Nat.pow_succ]; omega
termination_by n

/-- Exact specification of `ceilLog2`: `n ≤ 2 ^ ceilLog2 n` and `2 ^ (ceilLog2 n - 1) < n` for `n ≥ 2`. -/
theorem ceilLog2_spec (n : Nat) :
    n ≤ 2 ^ ceilLog2 n ∧ (2 ≤ n → 2 ^ (ceilLog2 n - 1) < n) := by
  have h := ceilLog2Aux_spec n 0
  simpa [ceilLog2] using And.intro h.1 h.2.2

/-- Direct cup/cap factor: `B_blk j = 2^33 * j^3`. -/
def B_blk (j : Nat) : Nat := 2 ^ 33 * j * j * j

/-- Depth constant: `D_blk t = 64 * t`. -/
def D_blk (t : Nat) : Nat := 64 * t

/-- Penultimate part width: `L_blk w = 32 * w`. -/
def L_blk (w : Nat) : Nat := 32 * w

/-- Intervening part width: `H_blk w = 8 * L_blk w = 256 * w`. -/
def H_blk (w : Nat) : Nat := 8 * L_blk w

/-- Boosted terminal part width: `F_blk t w = 2^18 * t * w`. -/
def F_blk (t w : Nat) : Nat := 2 ^ 18 * t * w

/-- Block-size constant: `G0_blk t w = 2^29 * t^3 * w`. -/
def G0_blk (t w : Nat) : Nat := 2 ^ 29 * t * t * t * w

/-- Direct thick cup/cap bound:
    `2^33 * t^3 * s * C(p + q - 4, p - 2)` labels force a separated `p`-cup or `q`-cap of width `s`. -/
def DirectCupCapStatement : Prop :=
  ∀ t p q s N : Nat, 3 ≤ t → 2 ≤ p → p ≤ t → 2 ≤ q → q ≤ t → 1 ≤ s →
    B_blk t * s * C_es p q ≤ N →
    ∀ sg : Signotope3 N, HasThickCup sg p s ∨ HasThickCap sg q s


end PosFracSignotopes.Block
