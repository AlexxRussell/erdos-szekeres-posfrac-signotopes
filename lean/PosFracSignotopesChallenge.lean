module

/-!
# Positive-Fraction Erdos-Szekeres Bounds for Uniform 3-Signotopes (Challenge)

Self-contained statement surface for the twelve main theorems proved without
`sorry` or additional axioms in `PosFracSignotopesSolution`.
Pure stock Lean `v4.37.1` `module` mode (`Init` only, zero Mathlib).
-/

public section

namespace PosFracSignotopes.Base

/-- Number of adjacent sign changes in a 4-tuple of signs. -/
def signChanges4 (s1 s2 s3 s4 : Bool) : Nat :=
  (s1 != s2).toNat + (s2 != s3).toNat + (s3 != s4).toNat

/-- At most one sign change in `(s1, s2, s3, s4)`. -/
def atMostOneChange (s1 s2 s3 s4 : Bool) : Prop :=
  signChanges4 s1 s2 s3 s4 ≤ 1

/-- A uniform 3-signotope on the linearly ordered vertex set `Fin N`.
Only values `chi a b c` with `a < b < c` are constrained or inspected. -/
structure Signotope3 (N : Nat) where
  chi : Fin N → Fin N → Fin N → Bool
  packet_rule : ∀ a b c d : Fin N, a < b → b < c → c < d →
    atMostOneChange (chi a b c) (chi a b d) (chi a c d) (chi b c d)

/-- Every consecutive triple in `L` has sign `val`. -/
def ConsecConst {N : Nat} (s : Signotope3 N) (val : Bool) : List (Fin N) → Prop
  | a :: b :: c :: rest => s.chi a b c = val ∧ ConsecConst s val (b :: c :: rest)
  | _ => True

/-- A strictly increasing list is a `val`-chain (cup for `true`, cap for `false`). -/
def IsConstChain {N : Nat} (s : Signotope3 N) (val : Bool) (L : List (Fin N)) : Prop :=
  L.Pairwise (· < ·) ∧ ConsecConst s val L

/-- Cup: strictly increasing list with all consecutive triples positive (`true`). -/
def IsCup {N : Nat} (s : Signotope3 N) (L : List (Fin N)) : Prop :=
  IsConstChain s true L

/-- Cap: strictly increasing list with all consecutive triples negative (`false`). -/
def IsCap {N : Nat} (s : Signotope3 N) (L : List (Fin N)) : Prop :=
  IsConstChain s false L

/-- Cup-cap decomposition of a strictly increasing list `S` into convex position. -/
def IsConvexCupCap {N : Nat} (s : Signotope3 N) (S : List (Fin N)) : Prop :=
  S.Pairwise (· < ·) ∧
  (S.length ≤ 1 ∨
    ∃ cup cap : List (Fin N),
      IsCup s cup ∧ IsCap s cap ∧
      cup.head? = S.head? ∧ cup.getLast? = S.getLast? ∧
      cap.head? = S.head? ∧ cap.getLast? = S.getLast? ∧
      (∀ x, x ∈ S ↔ x ∈ cup ∨ x ∈ cap))

/-- Existence of a convex subset of size `n` in `s`. -/
def HasConvexSet {N : Nat} (s : Signotope3 N) (n : Nat) : Prop :=
  ∃ S : List (Fin N), S.length = n ∧ IsConvexCupCap s S

end PosFracSignotopes.Base

namespace PosFracSignotopes.Thick

export PosFracSignotopes.Base (Signotope3 IsCup IsCap IsConstChain IsConvexCupCap HasConvexSet)

/-- Standard binomial coefficient `C(n, k)`. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- Erdos-Szekeres cup/cap binomial `C(a, b) = choose (a + b - 4) (a - 2)`. -/
def C_es (a b : Nat) : Nat :=
  choose (a + b - 4) (a - 2)

/-- Alternating extension of `sg.chi` to arbitrary triples of `Fin N`. -/
def chiAlt {N : Nat} (sg : Signotope3 N) (a b c : Fin N) : Bool :=
  if a < b then
    if b < c then sg.chi a b c
    else if a < c then !(sg.chi a c b)
    else sg.chi c a b
  else if a < c then !(sg.chi b a c)
  else if b < c then sg.chi b c a
  else !(sg.chi c b a)

/-- Cyclic positive convexity: `ord` has no duplicates and all index-ordered triples are positive. -/
def IsCyclicConvex {N : Nat} (sg : Signotope3 N) (ord : List (Fin N)) : Prop :=
  ord.Nodup ∧
  ∀ i j k : Nat, ∀ (_hi : i < j) (_hj : j < k) (hk : k < ord.length),
    chiAlt sg (ord[i]'(by omega)) (ord[j]'(by omega)) (ord[k]'hk) = true

/-- Separated list of parts in strictly increasing physical order, each of width `≥ s`. -/
def SeparatedParts {N : Nat} (parts : List (List (Fin N))) (s : Nat) : Prop :=
  (∀ P ∈ parts, P.Pairwise (· < ·) ∧ s ≤ P.length) ∧
  parts.Pairwise (fun P Q => ∀ x ∈ P, ∀ y ∈ Q, x < y)

/-- Pairwise order-interval-separated parts (listed in any cyclic order), each of width `≥ s`. -/
def DisjointSeparatedParts {N : Nat} (parts : List (List (Fin N))) (s : Nat) : Prop :=
  (∀ P ∈ parts, P.Pairwise (· < ·) ∧ s ≤ P.length) ∧
  parts.Pairwise (fun P Q => (∀ x ∈ P, ∀ y ∈ Q, x < y) ∨ (∀ x ∈ P, ∀ y ∈ Q, y < x))

/-- A transversal chooses one vertex from each part in order. -/
inductive IsTransversal {α : Type} : List (List α) → List α → Prop
  | nil : IsTransversal [] []
  | cons {P : List α} {ps : List (List α)} {x : α} {xs : List α} :
      x ∈ P → IsTransversal ps xs → IsTransversal (P :: ps) (x :: xs)

/-- `sg` contains a separated `a`-cup of width `s`. -/
def HasThickCup {N : Nat} (sg : Signotope3 N) (a s : Nat) : Prop :=
  ∃ parts : List (List (Fin N)),
    parts.length = a ∧
    SeparatedParts parts s ∧
    ∀ xs : List (Fin N), IsTransversal parts xs → IsCup sg xs

/-- `sg` contains a separated `b`-cap of width `s`. -/
def HasThickCap {N : Nat} (sg : Signotope3 N) (b s : Nat) : Prop :=
  ∃ parts : List (List (Fin N)),
    parts.length = b ∧
    SeparatedParts parts s ∧
    ∀ xs : List (Fin N), IsTransversal parts xs → IsCap sg xs

/-- `sg` contains `t` order-interval-separated parts of width `≥ s` in a common
positive cyclic convex order (every transversal realizes this same convex order type). -/
def HasThickConvexType {N : Nat} (sg : Signotope3 N) (t s : Nat) : Prop :=
  ∃ parts : List (List (Fin N)),
    parts.length = t ∧
    DisjointSeparatedParts parts s ∧
    ∀ xs : List (Fin N), IsTransversal parts xs → IsCyclicConvex sg xs

/-- Existence of a minimum natural number satisfying a predicate. -/
theorem exists_min_nat (P : Nat → Prop) (h : ∃ m, P m) :
    ∃ m, P m ∧ ∀ k < m, ¬P k := by
  obtain ⟨m, hm⟩ := h
  have hrec : ∀ n, P n → ∃ m, P m ∧ ∀ k < m, ¬P k := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        intro hn
        by_cases hex : ∃ k < n, P k
        · obtain ⟨k, hlt, hk⟩ := hex
          exact ih k hlt hk
        · exact ⟨n, hn, fun k hlt hk => hex ⟨k, hlt, hk⟩⟩
  exact hrec m hm

/-- Every `Signotope3 M` contains a convex `t`-set once `M` is large enough. -/
def ESThresholdExists (t : Nat) : Prop :=
  ∃ M : Nat, ∀ sg : Signotope3 M, HasConvexSet sg t

open Classical in
/-- Exact Erdos-Szekeres threshold `M(t)` for abstract 3-signotopes. -/
noncomputable def esM (t : Nat) : Nat :=
  if h : ESThresholdExists t then
    Classical.choose (exists_min_nat (fun M => ∀ sg : Signotope3 M, HasConvexSet sg t) h)
  else 0

end PosFracSignotopes.Thick

namespace PosFracSignotopes.Block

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

/-- Auxiliary loop for `ceilLog2`: least `k` with `n ≤ 2 ^ k`. -/
def ceilLog2Aux (n k : Nat) : Nat :=
  if n ≤ 1 then k
  else ceilLog2Aux ((n + 1) / 2) (k + 1)
termination_by n

/-- Ceiling of binary logarithm: least `k` with `n ≤ 2 ^ k`. -/
def ceilLog2 (n : Nat) : Nat := ceilLog2Aux n 0

/-- Direct cup/cap factor: `B_blk j = 2^33 * j^3`. -/
def B_blk (j : Nat) : Nat := 2 ^ 33 * j * j * j

end PosFracSignotopes.Block

namespace PosFracSignotopes

open PosFracSignotopes.Base
open PosFracSignotopes.Thick
open PosFracSignotopes.Block

/-- Direct thick cup/cap bound: `2^33 * t^3 * s * C(p + q - 4, p - 2)` labels force
a separated `p`-cup or `q`-cap of width `s`. -/
theorem direct_cup_cap :
    ∀ t p q s N : Nat, 3 ≤ t → 2 ≤ p → p ≤ t → 2 ≤ q → q ≤ t → 1 ≤ s →
      B_blk t * s * C_es p q ≤ N →
      ∀ sg : Signotope3 N, HasThickCup sg p s ∨ HasThickCap sg q s := by
  sorry

/-- All-`t ≥ 3` thick positive-fraction upper bound:
`N ≤ 2^29 * t^4 * s * 2^(t + 1024 * floor(t^(1/3)))`. -/
theorem thick_all :
    ∀ t s N : Nat, 3 ≤ t → 1 ≤ s →
      ∀ sg : Signotope3 N, ¬HasThickConvexType sg t s →
        N ≤ 2 ^ 29 * t ^ 4 * s * 2 ^ (t + 1024 * PosFracSignotopes.Block.cubeRootFloor t) := by
  sorry

/-- Large-`t` thick positive-fraction upper bound with coefficient `172`. -/
theorem thick_large :
    ∃ T0 : Nat, ∀ t s N : Nat, T0 ≤ t → 1 ≤ s →
      ∀ sg : Signotope3 N, ¬HasThickConvexType sg t s →
        N ≤ 2 ^ 29 * t ^ 4 * s * 2 ^ (t + 172 * PosFracSignotopes.Block.cubeRootFloor t) := by
  sorry

/-- All-`t ≥ 3` ordinary threshold upper bound:
`M(t) ≤ 2^(t + 1024 * floor(t^(1/3))) + 1`. -/
theorem ord_all :
    ∀ t : Nat, 3 ≤ t →
      ESThresholdExists t ∧ esM t ≤ 2 ^ (t + 1024 * PosFracSignotopes.Block.cubeRootFloor t) + 1 := by
  sorry

/-- Large-`t` ordinary threshold upper bound with coefficient `140`. -/
theorem ord_large :
    ∃ T0 : Nat, ∀ t : Nat, T0 ≤ t →
      ESThresholdExists t ∧ esM t ≤ 2 ^ (t + 140 * PosFracSignotopes.Block.cubeRootFloor t) + 1 := by
  sorry

/-- Uniform positive-fraction bound for all `t ≥ 3` and `N ≥ M(t)`. -/
theorem alpha_uniform :
    ∀ t N : Nat, 3 ≤ t → esM t ≤ N →
      ∀ sg : Signotope3 N, ∃ s : Nat, 1 ≤ s ∧ HasThickConvexType sg t s ∧
        N ≤ 2 ^ (t + 1024 * PosFracSignotopes.Block.cubeRootFloor t + 30 + 4 * ceilLog2 t) * s := by
  sorry

/-- All-`N` ceiling for `t ≥ 4`: `5 * (M(t) - 1)` labels avoid width-2 common convex `t`-type. -/
theorem ceiling_5M :
    ∀ t : Nat, 4 ≤ t →
      ESThresholdExists t ∧ ∃ sg : Signotope3 (5 * (esM t - 1)), ¬HasThickConvexType sg t 2 := by
  sorry

/-- All-`N` ceiling for all `t ≥ 3`: `2 * (M(t) - 1)` labels avoid width-2 common convex `t`-type. -/
theorem ceiling_2M_all :
    ∀ t : Nat, 3 ≤ t →
      ESThresholdExists t ∧ ∃ sg : Signotope3 (2 * (esM t - 1)), ¬HasThickConvexType sg t 2 := by
  sorry

/-- Hitting ceiling for all `t ≥ 3`: `M(t)` labels avoid width-2 common convex `t`-type. -/
theorem ceiling_hitting :
    ∀ t : Nat, 3 ≤ t →
      ESThresholdExists t ∧ ∃ sg : Signotope3 (esM t), ¬HasThickConvexType sg t 2 := by
  sorry

/-- Width-`w` blow-up ceiling for `t ≥ 4, w ≥ 1`:
`(2w - 1) * (M(t) - 1)` labels avoid width-`w` common convex `t`-type. -/
theorem ceiling_blowup :
    ∀ t w : Nat, 4 ≤ t → 1 ≤ w →
      ESThresholdExists t ∧ ∃ sg : Signotope3 ((2 * w - 1) * (esM t - 1)), ¬HasThickConvexType sg t w := by
  sorry

/-- Frequently holding asymptotic ceiling for `t ≥ 4`. -/
theorem ceiling_blowup_freq :
    ∀ t p q : Nat, 4 ≤ t → 1 ≤ p → 1 ≤ q → q < 2 * (esM t - 1) * p →
      ∀ N0 : Nat, ∃ N : Nat, N0 ≤ N ∧
        ∃ sg : Signotope3 N, ∀ s : Nat, HasThickConvexType sg t s → q * s < p * N := by
  sorry

/-- Eventual (`limsup`) asymptotic ceiling for `t ≥ 4`. -/
theorem ceiling_blowup_limsup :
    ∀ t p q : Nat, 4 ≤ t → 1 ≤ p → 1 ≤ q → q < 2 * (esM t - 1) * p →
      ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N →
        ∃ sg : Signotope3 N, ∀ s : Nat, HasThickConvexType sg t s → q * s < p * N := by
  sorry

end PosFracSignotopes
end
