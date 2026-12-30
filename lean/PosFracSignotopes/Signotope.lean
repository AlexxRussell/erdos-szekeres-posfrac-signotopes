module

/-!
# Uniform 3-Signotopes and Convex Position

This file defines uniform 3-signotopes on `Fin N`, cups, caps, convex subsets
(under three equivalent characterizations: cup-cap union, 4-tuple convex position,
and no interior point), basic symmetries (restriction, reversal, negation),
using pure stock Lean `v4.37.1` (no `Float`, no `Real`, zero Mathlib).
-/

public section

namespace PosFracSignotopes.Base

/-- Number of adjacent sign changes in a 4-tuple of signs. -/
def signChanges4 (s1 s2 s3 s4 : Bool) : Nat :=
  (s1 != s2).toNat + (s2 != s3).toNat + (s3 != s4).toNat

/-- At most one sign change in `(s1, s2, s3, s4)`. -/
def atMostOneChange (s1 s2 s3 s4 : Bool) : Prop :=
  signChanges4 s1 s2 s3 s4 ≤ 1

instance (s1 s2 s3 s4 : Bool) : Decidable (atMostOneChange s1 s2 s3 s4) :=
  inferInstanceAs (Decidable (signChanges4 s1 s2 s3 s4 ≤ 1))

/-- No alternating 3-subsequence (`true, false, true` or `false, true, false`) in `(s1, s2, s3, s4)`. -/
def noAlt3 (s1 s2 s3 s4 : Bool) : Prop :=
  ¬((s1 = true ∧ s2 = false ∧ s3 = true) ∨
    (s1 = false ∧ s2 = true ∧ s3 = false) ∨
    (s1 = true ∧ s2 = false ∧ s4 = true) ∨
    (s1 = false ∧ s2 = true ∧ s4 = false) ∨
    (s1 = true ∧ s3 = false ∧ s4 = true) ∨
    (s1 = false ∧ s3 = true ∧ s4 = false) ∨
    (s2 = true ∧ s3 = false ∧ s4 = true) ∨
    (s2 = false ∧ s3 = true ∧ s4 = false))

theorem atMostOneChange_iff_noAlt3 (s1 s2 s3 s4 : Bool) :
    atMostOneChange s1 s2 s3 s4 ↔ noAlt3 s1 s2 s3 s4 := by
  cases s1 <;> cases s2 <;> cases s3 <;> cases s4 <;>
    simp [atMostOneChange, signChanges4, noAlt3]

/-- A uniform 3-signotope on the linearly ordered vertex set `Fin N`.
Only values `chi a b c` with `a < b < c` are constrained or inspected. -/
structure Signotope3 (N : Nat) where
  chi : Fin N → Fin N → Fin N → Bool
  packet_rule : ∀ a b c d : Fin N, a < b → b < c → c < d →
    atMostOneChange (chi a b c) (chi a b d) (chi a c d) (chi b c d)

namespace Signotope3

/-- Packet monotonicity restated as absence of alternating 3-subsequences. -/
theorem packet_noAlt3 {N : Nat} (s : Signotope3 N) {a b c d : Fin N}
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    noAlt3 (s.chi a b c) (s.chi a b d) (s.chi a c d) (s.chi b c d) :=
  (atMostOneChange_iff_noAlt3 _ _ _ _).mp (s.packet_rule a b c d hab hbc hcd)

/-- First and last equal implies all four equal. -/
theorem packet_eq_outer {N : Nat} (s : Signotope3 N) {a b c d : Fin N}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h : s.chi a b c = s.chi b c d) :
    s.chi a b d = s.chi a b c ∧ s.chi a c d = s.chi a b c := by
  have hp := s.packet_rule a b c d hab hbc hcd
  revert hp h
  cases s.chi a b c <;> cases s.chi a b d <;> cases s.chi a c d <;> cases s.chi b c d <;> decide

/-- If `abc = bcd = b`, then `abd = acd = b`. -/
theorem packet_all_eq {N : Nat} (s : Signotope3 N) {a b c d : Fin N}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (val : Bool)
    (h1 : s.chi a b c = val) (h4 : s.chi b c d = val) :
    s.chi a b d = val ∧ s.chi a c d = val := by
  have ⟨h2, h3⟩ := s.packet_eq_outer hab hbc hcd (h1.trans h4.symm)
  exact ⟨h2.trans h1, h3.trans h1⟩

/-- Pullback of a 3-signotope along a strictly monotone map `f : Fin M → Fin N`. -/
def restrict {M N : Nat} (s : Signotope3 N) (f : Fin M → Fin N)
    (hf : ∀ {i j : Fin M}, i < j → f i < f j) : Signotope3 M where
  chi a b c := s.chi (f a) (f b) (f c)
  packet_rule a b c d hab hbc hcd :=
    s.packet_rule (f a) (f b) (f c) (f d) (hf hab) (hf hbc) (hf hcd)

/-- Negate all triple signs (swaps cups and caps). -/
def negate {N : Nat} (s : Signotope3 N) : Signotope3 N where
  chi a b c := !(s.chi a b c)
  packet_rule a b c d hab hbc hcd := by
    have hp := s.packet_rule a b c d hab hbc hcd
    revert hp
    cases s.chi a b c <;> cases s.chi a b d <;> cases s.chi a c d <;> cases s.chi b c d <;> decide

/-- Reverse vertex order (`i ↦ N - 1 - i`) while keeping the sign of the sorted triple. -/
def reverse {N : Nat} (s : Signotope3 N) : Signotope3 N where
  chi a b c := s.chi c.rev b.rev a.rev
  packet_rule a b c d hab hbc hcd := by
    have h1 : d.rev < c.rev := Fin.rev_lt_rev.mpr hcd
    have h2 : c.rev < b.rev := Fin.rev_lt_rev.mpr hbc
    have h3 : b.rev < a.rev := Fin.rev_lt_rev.mpr hab
    have hp := s.packet_rule d.rev c.rev b.rev a.rev h1 h2 h3
    revert hp
    cases s.chi d.rev c.rev b.rev <;> cases s.chi d.rev c.rev a.rev <;>
      cases s.chi d.rev b.rev a.rev <;> cases s.chi c.rev b.rev a.rev <;> decide

/-- Restriction to a strictly increasing list of vertices `L : List (Fin N)`. -/
def restrictList {N : Nat} (s : Signotope3 N) (L : List (Fin N))
    (hL : L.Pairwise (· < ·)) : Signotope3 L.length :=
  s.restrict (fun i => L.get i) (by
    intro i j hij
    exact List.pairwise_iff_getElem.mp hL i.val j.val i.isLt j.isLt hij)

end Signotope3

/-- Every consecutive triple in `L` has sign `val`. -/
def ConsecConst {N : Nat} (s : Signotope3 N) (val : Bool) : List (Fin N) → Prop
  | a :: b :: c :: rest => s.chi a b c = val ∧ ConsecConst s val (b :: c :: rest)
  | _ => True

/-- Every increasing triple in `L` has sign `val`. -/
def AllTriplesConst {N : Nat} (s : Signotope3 N) (val : Bool) (L : List (Fin N)) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, a < b → b < c → s.chi a b c = val

/-- A strictly increasing list is a `val`-chain (cup for `true`, cap for `false`). -/
def IsConstChain {N : Nat} (s : Signotope3 N) (val : Bool) (L : List (Fin N)) : Prop :=
  L.Pairwise (· < ·) ∧ ConsecConst s val L

/-- Cup: strictly increasing list with all consecutive triples positive (`true`). -/
def IsCup {N : Nat} (s : Signotope3 N) (L : List (Fin N)) : Prop :=
  IsConstChain s true L

/-- Cap: strictly increasing list with all consecutive triples negative (`false`). -/
def IsCap {N : Nat} (s : Signotope3 N) (L : List (Fin N)) : Prop :=
  IsConstChain s false L

private theorem pairwise_lt_head_lt {α : Type} [LT α] {x y : α} {xs : List α}
    (h : (x :: xs).Pairwise (· < ·)) (hy : y ∈ xs) : x < y :=
  (List.pairwise_cons.mp h).1 y hy

private theorem pairwise_lt_tail {α : Type} [LT α] {x : α} {xs : List α}
    (h : (x :: xs).Pairwise (· < ·)) : xs.Pairwise (· < ·) :=
  (List.pairwise_cons.mp h).2

private theorem allTriplesConst_of_consec {N : Nat} (s : Signotope3 N) (val : Bool) :
    ∀ (L : List (Fin N)), L.Pairwise (· < ·) → ConsecConst s val L → AllTriplesConst s val L
  | [], _, _ => by
      intro a ha; cases ha
  | [_], _, _ => by
      intro a ha b hb _ hab
      simp only [List.mem_singleton] at ha hb
      subst ha; subst hb; omega
  | [x, y], hpw, _ => by
      intro a ha b hb c hc hab hbc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb hc
      have hxy : x < y := pairwise_lt_head_lt hpw (by simp)
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
      all_goals omega
  | x :: y :: z :: rest, hpw, ⟨hxyz, htail⟩ => by
      have ih_tail : AllTriplesConst s val (y :: z :: rest) :=
        allTriplesConst_of_consec s val (y :: z :: rest) (pairwise_lt_tail hpw) htail
      have h_xyw : ∀ w ∈ z :: rest, s.chi x y w = val := by
        intro w hw
        have hxy : x < y := pairwise_lt_head_lt hpw (by simp)
        have hyz : y < z := pairwise_lt_head_lt (pairwise_lt_tail hpw) (by simp)
        rcases List.mem_cons.mp hw with rfl | hwr
        · exact hxyz
        · have hzw : z < w := pairwise_lt_head_lt (pairwise_lt_tail (pairwise_lt_tail hpw)) hwr
          have hyzw : s.chi y z w = val := ih_tail y (by simp) z (by simp) w (by simp [hwr]) hyz hzw
          exact (s.packet_all_eq hxy hyz hzw val hxyz hyzw).1
      have h_xuw : ∀ u ∈ y :: z :: rest, ∀ w ∈ y :: z :: rest, u < w → s.chi x u w = val := by
        intro u hu w hw huw
        have hxy : x < y := pairwise_lt_head_lt hpw (by simp)
        rcases List.mem_cons.mp hu with rfl | hur
        · rcases List.mem_cons.mp hw with rfl | hwr
          · omega
          · exact h_xyw w hwr
        · have hyu : y < u := pairwise_lt_head_lt (pairwise_lt_tail hpw) hur
          have hxu_pos : s.chi x y u = val := h_xyw u hur
          have hyuw : s.chi y u w = val :=
            ih_tail y (by simp) u hu w hw hyu huw
          exact (s.packet_all_eq hxy hyu huw val hxu_pos hyuw).2
      intro a ha b hb c hc hab hbc
      rcases List.mem_cons.mp ha with rfl | har
      · rcases List.mem_cons.mp hb with rfl | hbr
        · omega
        · rcases List.mem_cons.mp hc with rfl | hcr
          · omega
          · exact h_xuw b hbr c hcr hbc
      · rcases List.mem_cons.mp hb with rfl | hbr
        · have hxa : b < a := pairwise_lt_head_lt hpw har; omega
        · rcases List.mem_cons.mp hc with rfl | hcr
          · have hxa : c < a := pairwise_lt_head_lt hpw har; omega
          · exact ih_tail a har b hbr c hcr hab hbc

private theorem consec_of_allTriplesConst {N : Nat} (s : Signotope3 N) (val : Bool) :
    ∀ (L : List (Fin N)), L.Pairwise (· < ·) → AllTriplesConst s val L → ConsecConst s val L
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | [_, _], _, _ => trivial
  | a :: b :: c :: rest, hpw, hall => by
      have hab : a < b := pairwise_lt_head_lt hpw (by simp)
      have hbc : b < c := pairwise_lt_head_lt (pairwise_lt_tail hpw) (by simp)
      refine ⟨hall a (by simp) b (by simp) c (by simp) hab hbc, ?_⟩
      apply consec_of_allTriplesConst s val (b :: c :: rest) (pairwise_lt_tail hpw)
      intro x hx y hy z hz hxy hyz
      exact hall x (by simp [hx]) y (by simp [hy]) z (by simp [hz]) hxy hyz

/-- A strictly increasing list is a `val`-chain iff every increasing triple in it has sign `val`. -/
theorem isConstChain_iff_allTriplesConst {N : Nat} (s : Signotope3 N) (val : Bool)
    (L : List (Fin N)) :
    IsConstChain s val L ↔ L.Pairwise (· < ·) ∧ AllTriplesConst s val L := by
  constructor
  · intro ⟨hpw, hc⟩; exact ⟨hpw, allTriplesConst_of_consec s val L hpw hc⟩
  · intro ⟨hpw, ha⟩; exact ⟨hpw, consec_of_allTriplesConst s val L hpw ha⟩

theorem isCup_iff_all_pos {N : Nat} (s : Signotope3 N) (L : List (Fin N)) :
    IsCup s L ↔ L.Pairwise (· < ·) ∧ AllTriplesConst s true L :=
  isConstChain_iff_allTriplesConst s true L

theorem isCap_iff_all_neg {N : Nat} (s : Signotope3 N) (L : List (Fin N)) :
    IsCap s L ↔ L.Pairwise (· < ·) ∧ AllTriplesConst s false L :=
  isConstChain_iff_allTriplesConst s false L

/-- Cup-cap definition of convex position: `S` is strictly increasing, and if `|S| >= 2`
it is the union of a cup and a cap sharing the same first and last vertices. -/
def IsConvexCupCap {N : Nat} (s : Signotope3 N) (S : List (Fin N)) : Prop :=
  S.Pairwise (· < ·) ∧
  (S.length ≤ 1 ∨
    ∃ cup cap : List (Fin N),
      IsCup s cup ∧ IsCap s cap ∧
      cup.head? = S.head? ∧ cup.getLast? = S.getLast? ∧
      cap.head? = S.head? ∧ cap.getLast? = S.getLast? ∧
      (∀ x, x ∈ S ↔ x ∈ cup ∨ x ∈ cap))

/-- 4-tuple definition of convex position: every increasing 4-tuple in `S` has
convex sign pattern (`TTTT`, `FFFF`, `TTFF`, or `FFTT`), equivalently
`chi a b c = chi a b d` and `chi a c d = chi b c d`. -/
def IsConvexSet4 {N : Nat} (s : Signotope3 N) (S : List (Fin N)) : Prop :=
  S.Pairwise (· < ·) ∧
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d →
    s.chi a b c = s.chi a b d ∧ s.chi a c d = s.chi b c d

/-- No-interior-point definition of convex position: every vertex `p ∈ S` has a consistent
sign `val : Bool` across all bracketing pairs `a < p < b` in `S` (either always below all
chords, i.e., on the cup, or always above all chords, i.e., on the cap). -/
def HasNoInteriorPoint {N : Nat} (s : Signotope3 N) (S : List (Fin N)) : Prop :=
  S.Pairwise (· < ·) ∧
  ∀ p ∈ S, ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a < p → p < b → c < p → p < d → s.chi a p b = s.chi c p d

private theorem pairwise_head_le {N : Nat} {L : List (Fin N)} {h x : Fin N}
    (hpw : L.Pairwise (· < ·)) (hh : L.head? = some h) (hx : x ∈ L) : h ≤ x := by
  cases L with
  | nil => simp at hh
  | cons y ys =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      rcases List.mem_cons.mp hx with rfl | hys
      · exact Nat.le_refl _
      · have hlt : y < x := pairwise_lt_head_lt hpw hys
        omega

private theorem pairwise_le_last {N : Nat} {L : List (Fin N)} {l x : Fin N}
    (hpw : L.Pairwise (· < ·)) (hl : L.getLast? = some l) (hx : x ∈ L) : x ≤ l := by
  induction L generalizing x with
  | nil => simp at hl
  | cons y ys ih =>
      cases ys with
      | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hl
          subst hl
          simp only [List.mem_singleton] at hx
          subst hx; exact Nat.le_refl _
      | cons z zs =>
          have hlast : (z :: zs).getLast? = some l := by
            simpa [List.getLast?_cons_cons] using hl
          rcases List.mem_cons.mp hx with rfl | hmem
          · have hzl : z ≤ l := ih (pairwise_lt_tail hpw) hlast (List.mem_cons_self)
            have hyz : x < z := pairwise_lt_head_lt hpw List.mem_cons_self
            omega
          · exact ih (pairwise_lt_tail hpw) hlast hmem

private theorem head_mem {α : Type} {L : List α} {h : α} (hh : L.head? = some h) : h ∈ L := by
  cases L with
  | nil => simp at hh
  | cons x xs =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh; simp

private theorem last_mem {α : Type} {L : List α} {l : α} (hl : L.getLast? = some l) : l ∈ L := by
  induction L with
  | nil => simp at hl
  | cons x xs ih =>
      cases xs with
      | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hl
          subst hl; simp
      | cons y ys =>
          have hlast : (y :: ys).getLast? = some l := by
            simpa [List.getLast?_cons_cons] using hl
          exact List.mem_cons_of_mem x (ih hlast)

private theorem getLast_of_length_ge_two {α : Type} {L : List α} (h : L.length ≥ 2) :
    ∃ hd tl, L.head? = some hd ∧ L.getLast? = some tl := by
  cases L with
  | nil => simp at h
  | cons x xs =>
      refine ⟨x, (x :: xs).getLast (by simp), rfl, ?_⟩
      exact List.getLast?_eq_some_getLast (by simp)

private theorem head_lt_last_of_length_ge_two {N : Nat} {L : List (Fin N)}
    (hpw : L.Pairwise (· < ·)) (h : L.length ≥ 2) {hd tl : Fin N}
    (hhd : L.head? = some hd) (htl : L.getLast? = some tl) : hd < tl := by
  cases L with
  | nil => simp at h
  | cons x xs =>
      cases xs with
      | nil => simp at h
      | cons y ys =>
          simp only [List.head?_cons, Option.some.injEq] at hhd
          subst hhd
          have hy_mem : y ∈ y :: ys := by simp
          have hlast_y : (y :: ys).getLast? = some tl := by
            simpa [List.getLast?_cons_cons] using htl
          have hxy : x < y := pairwise_lt_head_lt hpw (by simp)
          have hyl : y ≤ tl := pairwise_le_last (pairwise_lt_tail hpw) hlast_y hy_mem
          omega

private theorem fin_lt_of_le_of_ne {N : Nat} {a b : Fin N} (hle : a ≤ b) (hne : a ≠ b) : a < b := by
  have : a.val ≠ b.val := fun h => hne (Fin.ext h)
  omega

/-- Cup and cap with shared endpoints have disjoint interiors. -/
theorem cup_cap_disjoint_interiors {N : Nat} (s : Signotope3 N)
    {cup cap : List (Fin N)} {hd tl : Fin N}
    (hcup : IsCup s cup) (hcap : IsCap s cap)
    (hch : cup.head? = some hd) (hct : cup.getLast? = some tl)
    (hah : cap.head? = some hd) (hat : cap.getLast? = some tl)
    {x : Fin N} (hx1 : x ∈ cup) (hx2 : x ∈ cap) :
    x = hd ∨ x = tl := by
  have h1 : hd ≤ x := pairwise_head_le hcup.1 hch hx1
  have h2 : x ≤ tl := pairwise_le_last hcup.1 hct hx1
  by_cases heq1 : x = hd
  · exact Or.inl heq1
  · by_cases heq2 : x = tl
    · exact Or.inr heq2
    · have hlt1 : hd < x := fin_lt_of_le_of_ne h1 (fun h => heq1 h.symm)
      have hlt2 : x < tl := fin_lt_of_le_of_ne h2 heq2
      have hpos : s.chi hd x tl = true :=
        ((isCup_iff_all_pos s cup).mp hcup).2 hd (head_mem hch) x hx1 tl (last_mem hct) hlt1 hlt2
      have hneg : s.chi hd x tl = false :=
        ((isCap_iff_all_neg s cap).mp hcap).2 hd (head_mem hah) x hx2 tl (last_mem hat) hlt1 hlt2
      rw [hpos] at hneg
      exact Bool.noConfusion hneg

/-- Equivalence: cup-cap convex position implies no interior point. -/
theorem isConvexCupCap_to_noInterior {N : Nat} (s : Signotope3 N) (S : List (Fin N)) :
    IsConvexCupCap s S → HasNoInteriorPoint s S := by
  intro ⟨hpw, hcases⟩
  refine ⟨hpw, ?_⟩
  rcases hcases with hle | ⟨cup, cap, hcup, hcap, hch, hct, hah, hat, hmem⟩
  · intro p hp a ha _ _ _ _ hap _ _ _
    cases S with
    | nil => cases hp
    | cons x xs =>
        cases xs with
        | nil =>
            simp only [List.mem_singleton] at ha hp
            subst ha; subst hp; omega
        | cons _ _ => simp at hle
  · intro p hp a ha b hb c hc d hd_pt hap hpb hcp hpd
    have hlen2 : S.length ≥ 2 := by
      have h1 : a ≠ p := Fin.ne_of_lt hap
      cases S with
      | nil => cases hp
      | cons x xs =>
          cases xs with
          | nil =>
              simp only [List.mem_singleton] at ha hp
              subst ha; subst hp; exact absurd rfl h1
          | cons _ _ => simp
    obtain ⟨hd, tl, hhd, htl⟩ := getLast_of_length_ge_two hlen2
    have hch' : cup.head? = some hd := hch.trans hhd
    have hct' : cup.getLast? = some tl := hct.trans htl
    have hah' : cap.head? = some hd := hah.trans hhd
    have hat' : cap.getLast? = some tl := hat.trans htl
    have hpd_ge : hd ≤ p := pairwise_head_le hpw hhd hp
    have hpd_le : p ≤ tl := pairwise_le_last hpw htl hp
    have ha_ge : hd ≤ a := pairwise_head_le hpw hhd ha
    have hb_le : b ≤ tl := pairwise_le_last hpw htl hb
    have hhp : hd < p := by omega
    have hpt : p < tl := by omega
    have eval_pt : ∀ (sc : Signotope3 N) (u v : List (Fin N)) (hd0 tl0 : Fin N) (val : Bool),
        hd0 < p → p < tl0 →
        IsConstChain sc val u → IsConstChain sc (!val) v →
        u.head? = some hd0 → u.getLast? = some tl0 →
        v.head? = some hd0 → v.getLast? = some tl0 →
        (∀ x, x ∈ S ↔ x ∈ u ∨ x ∈ v) →
        p ∈ u → ∀ x ∈ S, ∀ y ∈ S, x < p → p < y → sc.chi x p y = val := by
      intro sc u v hd0 tl0 val hhp0 hpt0 hu hv huh hut hvh hvt hmp hpu x hx y hy hxp hpy
      have hu_all := ((isConstChain_iff_allTriplesConst sc val u).mp hu).2
      have hv_all := ((isConstChain_iff_allTriplesConst sc (!val) v).mp hv).2
      have hhd_u : hd0 ∈ u := head_mem huh
      have htl_u : tl0 ∈ u := last_mem hut
      have hhd_v : hd0 ∈ v := head_mem hvh
      have htl_v : tl0 ∈ v := last_mem hvt
      have hx_ptl : sc.chi x p tl0 = val := by
        rcases (hmp x).mp hx with hxu | hxv
        · exact hu_all x hxu p hpu tl0 htl_u hxp hpt0
        · by_cases hxd : x = hd0
          · subst hxd; exact hu_all x hhd_u p hpu tl0 htl_u hhp0 hpt0
          · have hdx : hd0 < x := fin_lt_of_le_of_ne (pairwise_head_le hv.1 hvh hxv) (fun h => hxd h.symm)
            have h1 := hv_all hd0 hhd_v x hxv tl0 htl_v hdx (Nat.lt_trans hxp hpt0)
            have h2 := hu_all hd0 hhd_u p hpu tl0 htl_u hhp0 hpt0
            have hpkt := sc.packet_rule hd0 x p tl0 hdx hxp hpt0
            revert hpkt h1 h2
            cases val <;> cases sc.chi hd0 x p <;> cases sc.chi hd0 x tl0 <;>
              cases sc.chi hd0 p tl0 <;> cases sc.chi x p tl0 <;> decide
      have hhd_py : sc.chi hd0 p y = val := by
        rcases (hmp y).mp hy with hyu | hyv
        · exact hu_all hd0 hhd_u p hpu y hyu hhp0 hpy
        · by_cases hyt : y = tl0
          · subst hyt; exact hu_all hd0 hhd_u p hpu y htl_u hhp0 hpt0
          · have hytl : y < tl0 := fin_lt_of_le_of_ne (pairwise_le_last hv.1 hvt hyv) hyt
            have h1 := hv_all hd0 hhd_v y hyv tl0 htl_v (Nat.lt_trans hhp0 hpy) hytl
            have h2 := hu_all hd0 hhd_u p hpu tl0 htl_u hhp0 hpt0
            have hpkt := sc.packet_rule hd0 p y tl0 hhp0 hpy hytl
            revert hpkt h1 h2
            cases val <;> cases sc.chi hd0 p y <;> cases sc.chi hd0 p tl0 <;>
              cases sc.chi hd0 y tl0 <;> cases sc.chi p y tl0 <;> decide
      rcases (hmp x).mp hx with hxu | hxv
      · rcases (hmp y).mp hy with hyu | hyv
        · exact hu_all x hxu p hpu y hyu hxp hpy
        · by_cases hyt : y = tl0
          · subst hyt; exact hx_ptl
          · have hytl : y < tl0 := fin_lt_of_le_of_ne (pairwise_le_last hv.1 hvt hyv) hyt
            have h1 := hv_all hd0 hhd_v y hyv tl0 htl_v (Nat.lt_trans hhp0 hpy) hytl
            have h2 := hu_all hd0 hhd_u p hpu tl0 htl_u hhp0 hpt0
            have hpkt1 := sc.packet_rule hd0 p y tl0 hhp0 hpy hytl
            have hpytl : sc.chi p y tl0 = !val := by
              revert hpkt1 h1 h2
              cases val <;> cases sc.chi hd0 p y <;> cases sc.chi hd0 p tl0 <;>
                cases sc.chi hd0 y tl0 <;> cases sc.chi p y tl0 <;> decide
            have hpkt2 := sc.packet_rule x p y tl0 hxp hpy hytl
            revert hpkt2 hx_ptl hpytl
            cases val <;> cases sc.chi x p y <;> cases sc.chi x p tl0 <;>
              cases sc.chi x y tl0 <;> cases sc.chi p y tl0 <;> decide
      · by_cases hxd : x = hd0
        · subst hxd; exact hhd_py
        · have hdx : hd0 < x := fin_lt_of_le_of_ne (pairwise_head_le hv.1 hvh hxv) (fun h => hxd h.symm)
          have h1 := hv_all hd0 hhd_v x hxv tl0 htl_v hdx (Nat.lt_trans hxp hpt0)
          have h2 := hu_all hd0 hhd_u p hpu tl0 htl_u hhp0 hpt0
          have hpkt1 := sc.packet_rule hd0 x p tl0 hdx hxp hpt0
          have hdxp : sc.chi hd0 x p = !val := by
            revert hpkt1 h1 h2
            cases val <;> cases sc.chi hd0 x p <;> cases sc.chi hd0 x tl0 <;>
              cases sc.chi hd0 p tl0 <;> cases sc.chi x p tl0 <;> decide
          have hpkt2 := sc.packet_rule hd0 x p y hdx hxp hpy
          revert hpkt2 hdxp hhd_py
          cases val <;> cases sc.chi hd0 x p <;> cases sc.chi hd0 x y <;>
            cases sc.chi hd0 p y <;> cases sc.chi x p y <;> decide
    rcases (hmem p).mp hp with hpcup | hpcap
    · have ha1 := eval_pt s cup cap hd tl true hhp hpt hcup hcap hch' hct' hah' hat' hmem hpcup a ha b hb hap hpb
      have ha2 := eval_pt s cup cap hd tl true hhp hpt hcup hcap hch' hct' hah' hat' hmem hpcup c hc d hd_pt hcp hpd
      exact ha1.trans ha2.symm
    · have ha1 := eval_pt s cap cup hd tl false hhp hpt hcap hcup hah' hat' hch' hct' (fun x => (hmem x).trans Or.comm) hpcap a ha b hb hap hpb
      have ha2 := eval_pt s cap cup hd tl false hhp hpt hcap hcup hah' hat' hch' hct' (fun x => (hmem x).trans Or.comm) hpcap c hc d hd_pt hcp hpd
      exact ha1.trans ha2.symm

/-- Equivalence: no interior point implies 4-tuple convex position. -/
theorem noInterior_to_isConvexSet4 {N : Nat} (s : Signotope3 N) (S : List (Fin N)) :
    HasNoInteriorPoint s S → IsConvexSet4 s S := by
  intro ⟨hpw, hno⟩
  refine ⟨hpw, ?_⟩
  intro a ha b hb c hc d hd hab hbc hcd
  exact ⟨hno b hb a ha c hc a ha d hd hab hbc hab (Nat.lt_trans hbc hcd),
         hno c hc a ha d hd b hb d hd (Nat.lt_trans hab hbc) hcd hbc hcd⟩

/-- Equivalence: 4-tuple convex position implies cup-cap decomposition. -/
theorem isConvexSet4_to_isConvexCupCap {N : Nat} (s : Signotope3 N) (S : List (Fin N)) :
    IsConvexSet4 s S → IsConvexCupCap s S := by
  intro ⟨hpw, h4⟩
  refine ⟨hpw, ?_⟩
  by_cases hlen : S.length ≤ 1
  · exact Or.inl hlen
  · right
    have hge2 : S.length ≥ 2 := by omega
    obtain ⟨hd, tl, hhd, htl⟩ := getLast_of_length_ge_two hge2
    have hhd_mem : hd ∈ S := head_mem hhd
    have htl_mem : tl ∈ S := last_mem htl
    have hht : hd < tl := head_lt_last_of_length_ge_two hpw hge2 hhd htl
    let cup := S.filter (fun x => x == hd || x == tl || s.chi hd x tl)
    let cap := S.filter (fun x => x == hd || x == tl || !(s.chi hd x tl))
    have hcup_pw : cup.Pairwise (· < ·) := List.Pairwise.filter _ hpw
    have hcap_pw : cap.Pairwise (· < ·) := List.Pairwise.filter _ hpw
    -- Helper: for any interior x ∈ S with hd < x < tl, all bracketing triples match chi hd x tl
    have hmid : ∀ x ∈ S, ∀ a ∈ S, ∀ b ∈ S, a < x → x < b →
        s.chi a x b = s.chi hd x tl := by
      intro x hx a ha b hb hax hxb
      have hda : hd ≤ a := pairwise_head_le hpw hhd ha
      have hbt : b ≤ tl := pairwise_le_last hpw htl hb
      have hdx : hd < x := by omega
      have hxt : x < tl := by omega
      have h1 : s.chi a x b = s.chi a x tl := by
        by_cases hbt_eq : b = tl
        · subst hbt_eq; rfl
        · have hblt : b < tl := fin_lt_of_le_of_ne hbt hbt_eq
          exact (h4 a ha x hx b hb tl htl_mem hax hxb hblt).1
      have h2 : s.chi a x tl = s.chi hd x tl := by
        by_cases hda_eq : a = hd
        · subst hda_eq; rfl
        · have hdlt : hd < a := fin_lt_of_le_of_ne hda (fun h => hda_eq h.symm)
          exact ((h4 hd hhd_mem a ha x hx tl htl_mem hdlt hax hxt).2).symm
      exact h1.trans h2
    -- Helper: every triple on a filtered side has sign val
    have hside_all : ∀ (val : Bool),
        AllTriplesConst s val (S.filter (fun x => x == hd || x == tl || (s.chi hd x tl == val))) := by
      intro val a ha b hb c hc hab hbc
      have haS := (List.mem_filter.mp ha).1
      have hbS := (List.mem_filter.mp hb).1
      have hcS := (List.mem_filter.mp hc).1
      have hbP := (List.mem_filter.mp hb).2
      have hdb : hd < b := by
        have := pairwise_head_le hpw hhd haS; omega
      have hbt : b < tl := by
        have := pairwise_le_last hpw htl hcS; omega
      have hb_not_hd : (b == hd) = false := by
        exact beq_false_of_ne (by omega)
      have hb_not_tl : (b == tl) = false := by
        exact beq_false_of_ne (by omega)
      rw [hb_not_hd, hb_not_tl] at hbP
      simp only [Bool.false_or, beq_iff_eq] at hbP
      exact (hmid b hbS a haS c hcS hab hbc).trans hbP
    have hcup_all : AllTriplesConst s true cup := by
      have := hside_all true
      simpa only [cup, beq_true] using this
    have hcap_all : AllTriplesConst s false cap := by
      have := hside_all false
      have heq : cap = S.filter (fun x => x == hd || x == tl || (s.chi hd x tl == false)) := by
        simp [cap]
      rw [heq]; exact this
    have hhead_filter : ∀ (p : Fin N → Bool), p hd = true → (S.filter p).head? = some hd := by
      intro p hp
      cases S with
      | nil => simp at hhd
      | cons x xs =>
          simp only [List.head?_cons, Option.some.injEq] at hhd
          subst hhd
          simp [hp]
    have hlast_filter : ∀ (p : Fin N → Bool), p tl = true → (S.filter p).getLast? = some tl := by
      intro p hp
      have htl_f : tl ∈ S.filter p := List.mem_filter.mpr ⟨htl_mem, hp⟩
      have hfpw : (S.filter p).Pairwise (· < ·) := List.Pairwise.filter _ hpw
      have hne : S.filter p ≠ [] := List.ne_nil_of_mem htl_f
      have hlast_ex : ∃ l, (S.filter p).getLast? = some l := ⟨_, List.getLast?_eq_some_getLast hne⟩
      obtain ⟨l, hl⟩ := hlast_ex
      have hle1 : tl ≤ l := pairwise_le_last hfpw hl htl_f
      have hle2 : l ≤ tl := pairwise_le_last hpw htl (List.mem_filter.mp (last_mem hl)).1
      have heq : l = tl := Fin.ext (Nat.le_antisymm hle2 hle1)
      rw [hl, heq]
    refine ⟨cup, cap,
      (isCup_iff_all_pos s cup).mpr ⟨hcup_pw, hcup_all⟩,
      (isCap_iff_all_neg s cap).mpr ⟨hcap_pw, hcap_all⟩,
      (hhead_filter _ (by simp)).trans hhd.symm,
      (hlast_filter _ (by simp)).trans htl.symm,
      (hhead_filter _ (by simp)).trans hhd.symm,
      (hlast_filter _ (by simp)).trans htl.symm, ?_⟩
    intro x
    constructor
    · intro hx
      cases hval : s.chi hd x tl
      · right; exact List.mem_filter.mpr ⟨hx, by simp [hval]⟩
      · left; exact List.mem_filter.mpr ⟨hx, by simp [hval]⟩
    · intro hx
      rcases hx with h | h
      · exact (List.mem_filter.mp h).1
      · exact (List.mem_filter.mp h).1

/-- Full equivalence of the three definitions of convex position in a uniform 3-signotope. -/
theorem isConvexCupCap_iff_isConvexSet4 {N : Nat} (s : Signotope3 N) (S : List (Fin N)) :
    IsConvexCupCap s S ↔ IsConvexSet4 s S :=
  ⟨fun h => noInterior_to_isConvexSet4 s S (isConvexCupCap_to_noInterior s S h),
   isConvexSet4_to_isConvexCupCap s S⟩

theorem isConvexCupCap_iff_noInterior {N : Nat} (s : Signotope3 N) (S : List (Fin N)) :
    IsConvexCupCap s S ↔ HasNoInteriorPoint s S :=
  ⟨isConvexCupCap_to_noInterior s S,
   fun h => isConvexSet4_to_isConvexCupCap s S (noInterior_to_isConvexSet4 s S h)⟩

/-- Any cup gives a convex set of the same cardinality. -/
theorem isCup_isConvexCupCap {N : Nat} (s : Signotope3 N) {L : List (Fin N)}
    (hL : IsCup s L) : IsConvexCupCap s L := by
  apply isConvexSet4_to_isConvexCupCap
  refine ⟨hL.1, ?_⟩
  have hall := ((isCup_iff_all_pos s L).mp hL).2
  intro a ha b hb c hc d hd hab hbc hcd
  exact ⟨(hall a ha b hb c hc hab hbc).trans (hall a ha b hb d hd hab (Nat.lt_trans hbc hcd)).symm,
         (hall a ha c hc d hd (Nat.lt_trans hab hbc) hcd).trans (hall b hb c hc d hd hbc hcd).symm⟩

/-- Any cap gives a convex set of the same cardinality. -/
theorem isCap_isConvexCupCap {N : Nat} (s : Signotope3 N) {L : List (Fin N)}
    (hL : IsCap s L) : IsConvexCupCap s L := by
  apply isConvexSet4_to_isConvexCupCap
  refine ⟨hL.1, ?_⟩
  have hall := ((isCap_iff_all_neg s L).mp hL).2
  intro a ha b hb c hc d hd hab hbc hcd
  exact ⟨(hall a ha b hb c hc hab hbc).trans (hall a ha b hb d hd hab (Nat.lt_trans hbc hcd)).symm,
         (hall a ha c hc d hd (Nat.lt_trans hab hbc) hcd).trans (hall b hb c hc d hd hbc hcd).symm⟩

/-- Negating signs preserves convex position. -/
theorem isConvexSet4_negate {N : Nat} (s : Signotope3 N) (S : List (Fin N)) :
    IsConvexSet4 s.negate S ↔ IsConvexSet4 s S := by
  constructor
  · intro ⟨hpw, h4⟩
    refine ⟨hpw, fun a ha b hb c hc d hd hab hbc hcd => ?_⟩
    obtain ⟨h1, h2⟩ := h4 a ha b hb c hc d hd hab hbc hcd
    exact ⟨Bool.not_inj h1, Bool.not_inj h2⟩
  · intro ⟨hpw, h4⟩
    refine ⟨hpw, fun a ha b hb c hc d hd hab hbc hcd => ?_⟩
    obtain ⟨h1, h2⟩ := h4 a ha b hb c hc d hd hab hbc hcd
    exact ⟨congrArg Bool.not h1, congrArg Bool.not h2⟩

/-- Pulling back along a strictly monotone map preserves convex sets. -/
theorem isConvexSet4_map_restrict {M N : Nat} (s : Signotope3 N)
    (f : Fin M → Fin N) (hf : ∀ {i j : Fin M}, i < j → f i < f j)
    (S : List (Fin M)) (hS : IsConvexSet4 (s.restrict f hf) S) :
    IsConvexSet4 s (S.map f) := by
  refine ⟨List.pairwise_map.mpr (hS.1.imp (fun h => hf h)), ?_⟩
  intro a ha b hb c hc d hd hab hbc hcd
  obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
  obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
  obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
  obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
  have hlt : ∀ {x y : Fin M}, f x < f y → x < y := by
    intro x y hxy
    rcases Nat.lt_or_ge x.val y.val with h | h
    · exact h
    · rcases Nat.eq_or_lt_of_le h with heq | hlt'
      · have : x = y := Fin.ext heq.symm
        subst this; omega
      · have := hf hlt'; omega
  exact hS.2 a' ha' b' hb' c' hc' d' hd' (hlt hab) (hlt hbc) (hlt hcd)

/-- A signotope `s` contains a convex `n`-subset. -/
def HasConvexSet {N : Nat} (s : Signotope3 N) (n : Nat) : Prop :=
  ∃ S : List (Fin N), S.length = n ∧ IsConvexCupCap s S

/-- A signotope `s` avoids convex `n`-subsets. -/
def HasNoConvexSet {N : Nat} (s : Signotope3 N) (n : Nat) : Prop :=
  ¬HasConvexSet s n

/-- Equivalent formulation using a strictly monotone embedding `Fin n → Fin N`. -/
theorem hasConvexSet_iff_embedding {N : Nat} (s : Signotope3 N) (n : Nat) :
    HasConvexSet s n ↔
      ∃ f : Fin n → Fin N,
        (∀ {i j : Fin n}, i < j → f i < f j) ∧
        ∀ i j k l : Fin n, i < j → j < k → k < l →
          s.chi (f i) (f j) (f k) = s.chi (f i) (f j) (f l) ∧
          s.chi (f i) (f k) (f l) = s.chi (f j) (f k) (f l) := by
  constructor
  · intro ⟨S, hlen, hconv⟩
    have h4 := (isConvexCupCap_iff_isConvexSet4 s S).mp hconv
    subst hlen
    refine ⟨fun i => S.get i, ?_, ?_⟩
    · intro i j hij; exact List.pairwise_iff_getElem.mp h4.1 i.val j.val i.isLt j.isLt hij
    · intro i j k l hij hjk hkl
      have hm : ∀ x : Fin S.length, S.get x ∈ S := fun x => List.get_mem S x
      have hf : ∀ {x y : Fin S.length}, x < y → S.get x < S.get y :=
        fun h => List.pairwise_iff_getElem.mp h4.1 _ _ _ _ h
      exact h4.2 (S.get i) (hm i) (S.get j) (hm j) (S.get k) (hm k) (S.get l) (hm l)
        (hf hij) (hf hjk) (hf hkl)
  · intro ⟨f, hf, h4⟩
    let S : List (Fin N) := (List.finRange n).map f
    refine ⟨S, by simp [S], (isConvexCupCap_iff_isConvexSet4 s S).mpr ⟨?_, ?_⟩⟩
    · exact List.pairwise_map.mpr (by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        simp only [List.getElem_finRange]
        exact hf hij)
    · intro a ha b hb c hc d hd hab hbc hcd
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hd
      have hlt : ∀ {x y : Fin n}, f x < f y → x < y := by
        intro x y hxy
        rcases Nat.lt_or_ge x.val y.val with h | h
        · exact h
        · rcases Nat.eq_or_lt_of_le h with heq | hlt'
          · have : x = y := Fin.ext heq.symm
            subst this; omega
          · have := hf hlt'; omega
      exact h4 i j k l (hlt hab) (hlt hbc) (hlt hcd)

/-- Exact integer floor of the cube root: `cubeRootFloor n` is the unique `c : Nat`
satisfying `c^3 ≤ n < (c + 1)^3`. -/
def cubeRootFloorAux (n : Nat) : Nat → Nat → Nat
  | 0, c => c
  | fuel + 1, c => if (c + 1) ^ 3 ≤ n then cubeRootFloorAux n fuel (c + 1) else c

def cubeRootFloor (n : Nat) : Nat :=
  cubeRootFloorAux n n 0

private theorem cubeRootFloorAux_spec (n fuel c : Nat)
    (hlo : c ^ 3 ≤ n) (hhi : n < (c + fuel + 1) ^ 3) :
    (cubeRootFloorAux n fuel c) ^ 3 ≤ n ∧ n < (cubeRootFloorAux n fuel c + 1) ^ 3 := by
  induction fuel generalizing c with
  | zero =>
      simp only [cubeRootFloorAux]
      exact ⟨hlo, by simpa using hhi⟩
  | succ fuel ih =>
      simp only [cubeRootFloorAux]
      split
      · rename_i hstep
        exact ih (c + 1) hstep (by
          have : c + 1 + fuel + 1 = c + (fuel + 1) + 1 := by omega
          rw [this]; exact hhi)
      · rename_i hnot
        exact ⟨hlo, Nat.lt_of_not_ge hnot⟩

theorem cubeRootFloor_spec (n : Nat) :
    (cubeRootFloor n) ^ 3 ≤ n ∧ n < (cubeRootFloor n + 1) ^ 3 := by
  apply cubeRootFloorAux_spec n n 0 (by simp)
  have hpos : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
  have hsq : 1 ≤ (n + 1) * (n + 1) := Nat.mul_le_mul hpos hpos
  have hcu : n + 1 ≤ (n + 1) * ((n + 1) * (n + 1)) := by
    simpa using Nat.mul_le_mul_left (n + 1) hsq
  have hpow : (n + 1) ^ 3 = (n + 1) * ((n + 1) * (n + 1)) := by
    simp [Nat.pow_succ, Nat.pow_zero, Nat.mul_assoc]
  have : 0 + n + 1 = n + 1 := by omega
  rw [this, hpow]; omega

theorem cubeRootFloor_pos {n : Nat} (hn : 1 ≤ n) : 1 ≤ cubeRootFloor n := by
  have ⟨_, hhi⟩ := cubeRootFloor_spec n
  rcases Nat.eq_zero_or_pos (cubeRootFloor n) with hz | hpos
  · rw [hz] at hhi; omega
  · exact hpos


end PosFracSignotopes.Base
