module

public import PosFracSignotopes.Signotope
import all PosFracSignotopes.Signotope

/-!
# Thick Convex Types, Binomial Parameters, and Erdos-Szekeres Thresholds

Pure stock Lean `v4.37.1` `module` mode (zero Mathlib, zero `Real`, zero `Float`).
Defines binomial coefficients `choose`, `C_es a b = choose (a + b - 4) (a - 2)`,
separated parts, transversals, thick `a`-cups and `b`-caps, alternating sign
extension `chiAlt`, cyclic convexity `IsCyclicConvex`, thick common convex type
`HasThickConvexType`, and the exact Erdos-Szekeres threshold `esM t = M(t)`.
-/

public section

namespace PosFracSignotopes.Thick

export PosFracSignotopes.Base (Signotope3 IsCup IsCap IsConstChain IsConvexCupCap IsConvexSet4
  HasConvexSet HasNoConvexSet isCup_iff_all_pos isCap_iff_all_neg
  isConvexCupCap_iff_isConvexSet4 isCup_isConvexCupCap isCap_isConvexCupCap
  cup_cap_disjoint_interiors)

/-- Standard binomial coefficient `C(n, k)`. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_eq_zero_of_lt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
      cases k with
      | zero => omega
      | succ k => rfl
  | succ n ih =>
      cases k with
      | zero => omega
      | succ k =>
          simp only [choose]
          rw [ih (by omega), ih (by omega)]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [choose, ih, choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.add_zero]

theorem choose_one_right (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [choose, choose_zero_right, ih]
      omega

theorem choose_symm {n k : Nat} (h : k ≤ n) : choose n k = choose n (n - k) := by
  induction n generalizing k with
  | zero =>
      have : k = 0 := by omega
      subst this; rfl
  | succ n ih =>
      cases k with
      | zero =>
          simp only [choose_zero_right, Nat.sub_zero, choose_self]
      | succ k =>
          by_cases he : k = n
          · subst he
            simp only [Nat.sub_self, choose_self, choose_zero_right]
          · simp only [choose]
            have h1 : n + 1 - (k + 1) = n - k := by omega
            have h2 : n - k = (n - (k + 1)) + 1 := by omega
            rw [h1, h2, choose, ih (k := k) (by omega), ih (k := k + 1) (by omega), Nat.add_comm]
            rw [show n - k = n - (k + 1) + 1 by omega]

/-- Erdos-Szekeres cup/cap binomial `C(a, b) = choose (a + b - 4) (a - 2)`. -/
def C_es (a b : Nat) : Nat :=
  choose (a + b - 4) (a - 2)

theorem C_es_pascal {a b : Nat} (ha : 3 ≤ a) (hb : 3 ≤ b) :
    C_es a b = C_es (a - 1) b + C_es a (b - 1) := by
  unfold C_es
  have e1 : a + b - 4 = (a + b - 5) + 1 := by omega
  have e2 : a - 2 = (a - 3) + 1 := by omega
  have e3 : a - 1 + b - 4 = a + b - 5 := by omega
  have e4 : a - 1 - 2 = a - 3 := by omega
  have e5 : a + (b - 1) - 4 = a + b - 5 := by omega
  rw [e1, e2, e3, e4, e5, choose]

/-- Auxiliary cup/cap factor `B_pf t = 2^35 * t^6`. -/
def B_pf (t : Nat) : Nat :=
  2 ^ 35 * t ^ 6

/-- Alternating extension of `sg.chi` to arbitrary triples of `Fin N`. -/
def chiAlt {N : Nat} (sg : Signotope3 N) (a b c : Fin N) : Bool :=
  if a < b then
    if b < c then sg.chi a b c
    else if a < c then !(sg.chi a c b)
    else sg.chi c a b
  else if a < c then !(sg.chi b a c)
  else if b < c then sg.chi b c a
  else !(sg.chi c b a)

theorem chiAlt_of_lt {N : Nat} (sg : Signotope3 N) {a b c : Fin N}
    (hab : a < b) (hbc : b < c) : chiAlt sg a b c = sg.chi a b c := by
  simp [chiAlt, hab, hbc]

theorem chiAlt_swap12 {N : Nat} (sg : Signotope3 N) {a b c : Fin N}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    chiAlt sg b a c = !(chiAlt sg a b c) := by
  have h1 : a < b ∨ b < a := by
    have : a.val ≠ b.val := fun h => hab (Fin.ext h); omega
  have h2 : a < c ∨ c < a := by
    have : a.val ≠ c.val := fun h => hac (Fin.ext h); omega
  have h3 : b < c ∨ c < b := by
    have : b.val ≠ c.val := fun h => hbc (Fin.ext h); omega
  unfold chiAlt
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
  · rw [ite_eq_right (show ¬b < a by omega), ite_eq_left h3, ite_eq_left h1, ite_eq_left h3]
  · rw [ite_eq_right (show ¬b < a by omega), ite_eq_right (show ¬b < c by omega), ite_eq_left h2,
        ite_eq_left h1, ite_eq_right (show ¬b < c by omega), ite_eq_left h2]
    cases sg.chi a c b <;> rfl
  · exfalso; omega
  · rw [ite_eq_right (show ¬b < a by omega), ite_eq_right (show ¬b < c by omega), ite_eq_right (show ¬a < c by omega),
        ite_eq_left h1, ite_eq_right (show ¬b < c by omega), ite_eq_right (show ¬a < c by omega)]
  · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right (show ¬a < b by omega), ite_eq_left h2]
    cases sg.chi b a c <;> rfl
  · exfalso; omega
  · rw [ite_eq_left h1, ite_eq_right (show ¬a < c by omega), ite_eq_left h3,
        ite_eq_right (show ¬a < b by omega), ite_eq_right (show ¬a < c by omega), ite_eq_left h3]
  · rw [ite_eq_left h1, ite_eq_right (show ¬a < c by omega), ite_eq_right (show ¬b < c by omega),
        ite_eq_right (show ¬a < b by omega), ite_eq_right (show ¬a < c by omega), ite_eq_right (show ¬b < c by omega)]
    cases sg.chi c b a <;> rfl

theorem chiAlt_swap23 {N : Nat} (sg : Signotope3 N) {a b c : Fin N}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    chiAlt sg a c b = !(chiAlt sg a b c) := by
  have h1 : a < b ∨ b < a := by
    have : a.val ≠ b.val := fun h => hab (Fin.ext h); omega
  have h2 : a < c ∨ c < a := by
    have : a.val ≠ c.val := fun h => hac (Fin.ext h); omega
  have h3 : b < c ∨ c < b := by
    have : b.val ≠ c.val := fun h => hbc (Fin.ext h); omega
  unfold chiAlt
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
  · rw [ite_eq_left h2, ite_eq_right (show ¬c < b by omega), ite_eq_left h1,
        ite_eq_left h1, ite_eq_left h3]
  · rw [ite_eq_left h2, ite_eq_left h3, ite_eq_left h1, ite_eq_right (show ¬b < c by omega), ite_eq_left h2]
    cases sg.chi a c b <;> rfl
  · exfalso; omega
  · rw [ite_eq_right (show ¬a < c by omega), ite_eq_left h1, ite_eq_right (show ¬b < c by omega),
        ite_eq_left h1, ite_eq_right (show ¬a < c by omega)]
  · rw [ite_eq_left h2, ite_eq_right (show ¬c < b by omega), ite_eq_right (show ¬a < b by omega),
        ite_eq_right (show ¬a < b by omega), ite_eq_left h2]
    cases sg.chi b a c <;> rfl
  · exfalso; omega
  · rw [ite_eq_right (show ¬a < c by omega), ite_eq_right (show ¬a < b by omega), ite_eq_right (show ¬c < b by omega),
        ite_eq_right (show ¬a < b by omega), ite_eq_right (show ¬a < c by omega), ite_eq_left h3]
  · rw [ite_eq_right (show ¬a < c by omega), ite_eq_right (show ¬a < b by omega), ite_eq_left h3,
        ite_eq_right (show ¬a < b by omega), ite_eq_right (show ¬a < c by omega), ite_eq_right (show ¬b < c by omega)]
    cases sg.chi c b a <;> rfl

theorem chiAlt_cyclic {N : Nat} (sg : Signotope3 N) {a b c : Fin N}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    chiAlt sg b c a = chiAlt sg a b c := by
  rw [chiAlt_swap23 sg hab.symm hbc hac, chiAlt_swap12 sg hab hac hbc]
  cases chiAlt sg a b c <;> rfl

/-- A list of distinct vertices is in positive cyclic convex order if every
increasing triple of list indices has `chiAlt sg = true`. -/
def IsCyclicConvex {N : Nat} (sg : Signotope3 N) (ord : List (Fin N)) : Prop :=
  ord.Nodup ∧
  ∀ i j k : Nat, ∀ (_hi : i < j) (_hj : j < k) (hk : k < ord.length),
    chiAlt sg (ord[i]'(by omega)) (ord[j]'(by omega)) (ord[k]'hk) = true

/-- Helper: sort a `Nodup` list of `Fin N` into strictly increasing order. -/
def insFin {N : Nat} (a : Fin N) : List (Fin N) → List (Fin N)
  | [] => [a]
  | b :: bs => if a < b then a :: b :: bs else b :: insFin a bs

def sortFin {N : Nat} : List (Fin N) → List (Fin N)
  | [] => []
  | a :: as => insFin a (sortFin as)

private theorem mem_insFin {N : Nat} (a z : Fin N) (xs : List (Fin N)) :
    z ∈ insFin a xs ↔ z = a ∨ z ∈ xs := by
  induction xs with
  | nil => simp [insFin]
  | cons b bs ih =>
      simp only [insFin]
      split
      · simp
      · simp only [List.mem_cons, ih]
        constructor
        · rintro (rfl | rfl | h); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr h)
        · rintro (rfl | rfl | h); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr h)

private theorem length_insFin {N : Nat} (a : Fin N) (xs : List (Fin N)) :
    (insFin a xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
      simp only [insFin]
      split <;> simp [ih]

private theorem pairwise_insFin {N : Nat} (a : Fin N) (xs : List (Fin N))
    (ha : a ∉ xs) (hp : xs.Pairwise (· < ·)) : (insFin a xs).Pairwise (· < ·) := by
  induction xs with
  | nil => exact List.pairwise_singleton _ _
  | cons b bs ih =>
      have hne : a ≠ b := fun h => ha (h ▸ List.mem_cons_self)
      have hbs : a ∉ bs := fun h => ha (List.mem_cons_of_mem b h)
      have hpb := (List.pairwise_cons.mp hp).1
      have hpbs := (List.pairwise_cons.mp hp).2
      simp only [insFin]
      split
      · rename_i hlt
        rw [List.pairwise_cons]
        refine ⟨fun z hz => ?_, hp⟩
        rcases List.mem_cons.mp hz with rfl | hzs
        · exact hlt
        · have := hpb z hzs; omega
      · rename_i hnot
        have hba : b < a := by
          have : a.val ≠ b.val := fun h => hne (Fin.ext h); omega
        rw [List.pairwise_cons]
        refine ⟨fun z hz => ?_, ih hbs hpbs⟩
        rw [mem_insFin] at hz
        rcases hz with rfl | hzs
        · exact hba
        · exact hpb z hzs

theorem sortFin_spec {N : Nat} (L : List (Fin N)) (hnd : L.Nodup) :
    (sortFin L).Pairwise (· < ·) ∧
    (sortFin L).length = L.length ∧
    ∀ z, z ∈ sortFin L ↔ z ∈ L := by
  induction L with
  | nil => exact ⟨List.Pairwise.nil, rfl, fun _ => Iff.rfl⟩
  | cons a as ih =>
      obtain ⟨hp, hl, hm⟩ := ih (List.nodup_cons.mp hnd).2
      have ha : a ∉ sortFin as := fun h => (List.nodup_cons.mp hnd).1 ((hm a).mp h)
      exact ⟨pairwise_insFin a _ ha hp,
        by simp [sortFin, length_insFin, hl],
        fun z => by simp [sortFin, mem_insFin, hm]⟩

/-- A `4`-subset is convex iff it admits a positive cyclic ordering under `chiAlt`. -/
private theorem convex4_iff_exists_cyclic4 {N : Nat} (sg : Signotope3 N) {a b c d : Fin N}
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    (sg.chi a b c = sg.chi a b d ∧ sg.chi a c d = sg.chi b c d) ↔
      ∃ perm : List (Fin N), perm.Nodup ∧ (∀ z, z ∈ perm ↔ z = a ∨ z = b ∨ z = c ∨ z = d) ∧
        IsCyclicConvex sg perm := by
  have hac : a < c := by omega
  have had : a < d := by omega
  have hbd : b < d := by omega
  have hne_ab : a ≠ b := Fin.ne_of_lt hab
  have hne_ac : a ≠ c := Fin.ne_of_lt hac
  have hne_ad : a ≠ d := Fin.ne_of_lt had
  have hne_bc : b ≠ c := Fin.ne_of_lt hbc
  have hne_bd : b ≠ d := Fin.ne_of_lt hbd
  have hne_cd : c ≠ d := Fin.ne_of_lt hcd
  constructor
  · intro ⟨h12, h34⟩
    have hpkt := sg.packet_noAlt3 hab hbc hcd
    have h4cases :
        (sg.chi a b c = true ∧ sg.chi a b d = true ∧ sg.chi a c d = true ∧ sg.chi b c d = true) ∨
        (sg.chi a b c = false ∧ sg.chi a b d = false ∧ sg.chi a c d = false ∧ sg.chi b c d = false) ∨
        (sg.chi a b c = true ∧ sg.chi a b d = true ∧ sg.chi a c d = false ∧ sg.chi b c d = false) ∨
        (sg.chi a b c = false ∧ sg.chi a b d = false ∧ sg.chi a c d = true ∧ sg.chi b c d = true) := by
      revert h12 h34 hpkt
      cases sg.chi a b c <;> cases sg.chi a b d <;> cases sg.chi a c d <;> cases sg.chi b c d <;> simp
    rcases h4cases with ⟨s1, s2, s3, s4⟩ | ⟨s1, s2, s3, s4⟩ | ⟨s1, s2, s3, s4⟩ | ⟨s1, s2, s3, s4⟩
    · refine ⟨[a, b, c, d], by simp [hne_ab, hne_ac, hne_ad, hne_bc, hne_bd, hne_cd],
        fun z => by simp, by simp [hne_ab, hne_ac, hne_ad, hne_bc, hne_bd, hne_cd], ?_⟩
      intro i j k hi hj hk
      have : (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 1 ∧ k = 3) ∨
             (i = 0 ∧ j = 2 ∧ k = 3) ∨ (i = 1 ∧ j = 2 ∧ k = 3) := by simp at hk; omega
      rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · simpa [chiAlt_of_lt sg hab hbc] using s1
      · simpa [chiAlt_of_lt sg hab hbd] using s2
      · simpa [chiAlt_of_lt sg hac hcd] using s3
      · simpa [chiAlt_of_lt sg hbc hcd] using s4
    · refine ⟨[a, d, c, b], by simp [hne_ab, hne_ac, hne_ad, hne_bd.symm, hne_bc.symm, hne_cd.symm],
        fun z => by simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp),
        by simp [hne_ab, hne_ac, hne_ad, hne_bd.symm, hne_bc.symm, hne_cd.symm], ?_⟩
      intro i j k hi hj hk
      have : (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 1 ∧ k = 3) ∨
             (i = 0 ∧ j = 2 ∧ k = 3) ∨ (i = 1 ∧ j = 2 ∧ k = 3) := by simp at hk; omega
      rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · show chiAlt sg a d c = true; rw [chiAlt_swap23 sg hne_ac hne_ad hne_cd, chiAlt_of_lt sg hac hcd, s3]; rfl
      · show chiAlt sg a d b = true; rw [chiAlt_swap23 sg hne_ab hne_ad hne_bd, chiAlt_of_lt sg hab hbd, s2]; rfl
      · show chiAlt sg a c b = true; rw [chiAlt_swap23 sg hne_ab hne_ac hne_bc, chiAlt_of_lt sg hab hbc, s1]; rfl
      · show chiAlt sg d c b = true
        rw [chiAlt_swap12 sg hne_cd hne_bc.symm hne_bd.symm,
            chiAlt_cyclic sg hne_bc hne_bd hne_cd, chiAlt_of_lt sg hbc hcd, s4]; rfl
    · refine ⟨[a, b, d, c], by simp [hne_ab, hne_ac, hne_ad, hne_bc, hne_bd, hne_cd.symm],
        fun z => by simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp),
        by simp [hne_ab, hne_ac, hne_ad, hne_bc, hne_bd, hne_cd.symm], ?_⟩
      intro i j k hi hj hk
      have : (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 1 ∧ k = 3) ∨
             (i = 0 ∧ j = 2 ∧ k = 3) ∨ (i = 1 ∧ j = 2 ∧ k = 3) := by simp at hk; omega
      rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · simpa [chiAlt_of_lt sg hab hbd] using s2
      · simpa [chiAlt_of_lt sg hab hbc] using s1
      · show chiAlt sg a d c = true; rw [chiAlt_swap23 sg hne_ac hne_ad hne_cd, chiAlt_of_lt sg hac hcd, s3]; rfl
      · show chiAlt sg b d c = true; rw [chiAlt_swap23 sg hne_bc hne_bd hne_cd, chiAlt_of_lt sg hbc hcd, s4]; rfl
    · refine ⟨[a, c, d, b], by simp [hne_ab, hne_ac, hne_ad, hne_cd, hne_bc.symm, hne_bd.symm],
        fun z => by simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp),
        by simp [hne_ab, hne_ac, hne_ad, hne_cd, hne_bc.symm, hne_bd.symm], ?_⟩
      intro i j k hi hj hk
      have : (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 1 ∧ k = 3) ∨
             (i = 0 ∧ j = 2 ∧ k = 3) ∨ (i = 1 ∧ j = 2 ∧ k = 3) := by simp at hk; omega
      rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · simpa [chiAlt_of_lt sg hac hcd] using s3
      · show chiAlt sg a c b = true; rw [chiAlt_swap23 sg hne_ab hne_ac hne_bc, chiAlt_of_lt sg hab hbc, s1]; rfl
      · show chiAlt sg a d b = true; rw [chiAlt_swap23 sg hne_ab hne_ad hne_bd, chiAlt_of_lt sg hab hbd, s2]; rfl
      · show chiAlt sg c d b = true
        rw [chiAlt_cyclic sg hne_bc hne_bd hne_cd, chiAlt_of_lt sg hbc hcd, s4]
  · rintro ⟨perm, _, hmem, hnd, hcyc⟩
    have hlen : perm.length = 4 := by
      have hsub1 : perm ⊆ [a, b, c, d] := fun z hz => by
        have := (hmem z).mp hz; simp; exact this
      have hsub2 : [a, b, c, d] ⊆ perm := fun z hz => by
        simp at hz; exact (hmem z).mpr hz
      have hnd4 : [a, b, c, d].Nodup := by
        simp [hne_ab, hne_ac, hne_ad, hne_bc, hne_bd, hne_cd]
      exact Nat.le_antisymm (hnd.length_le_of_subset hsub1) (hnd4.length_le_of_subset hsub2)
    have hcyc_rot : ∀ (p0 p1 p2 p3 : Fin N),
        IsCyclicConvex sg [p0, p1, p2, p3] → IsCyclicConvex sg [p1, p2, p3, p0] := by
      intro p0 p1 p2 p3 ⟨hndp, hc⟩
      have ⟨⟨h01, h02, h03⟩, ⟨h12', h13'⟩, h23'⟩ :
          (p0 ≠ p1 ∧ p0 ≠ p2 ∧ p0 ≠ p3) ∧ (p1 ≠ p2 ∧ p1 ≠ p3) ∧ p2 ≠ p3 := by simpa using hndp
      refine ⟨by simp [h12', h13', h23', h01.symm, h02.symm, h03.symm], ?_⟩
      intro i j k hi hj hk
      have : (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 1 ∧ k = 3) ∨
             (i = 0 ∧ j = 2 ∧ k = 3) ∨ (i = 1 ∧ j = 2 ∧ k = 3) := by simp at hk; omega
      rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact hc 1 2 3 (by omega) (by omega) (by simp)
      · show chiAlt sg p1 p2 p0 = true
        rw [chiAlt_cyclic sg h01 h02 h12']
        exact hc 0 1 2 (by omega) (by omega) (by simp)
      · show chiAlt sg p1 p3 p0 = true
        rw [chiAlt_cyclic sg h01 h03 h13']
        exact hc 0 1 3 (by omega) (by omega) (by simp)
      · show chiAlt sg p2 p3 p0 = true
        rw [chiAlt_cyclic sg h02 h03 h23']
        exact hc 0 2 3 (by omega) (by omega) (by simp)
    have hex_a : ∃ p1 p2 p3 : Fin N, IsCyclicConvex sg [a, p1, p2, p3] ∧
        (∀ z, z = a ∨ z = p1 ∨ z = p2 ∨ z = p3 ↔ z = a ∨ z = b ∨ z = c ∨ z = d) := by
      match perm, hlen, hnd, hcyc, hmem with
      | [q0, q1, q2, q3], _, hndq, hcycq, hmemq =>
          have ha_in : a = q0 ∨ a = q1 ∨ a = q2 ∨ a = q3 := by
            simpa using (hmemq a).mpr (Or.inl rfl)
          rcases ha_in with rfl | rfl | rfl | rfl
          · exact ⟨q1, q2, q3, ⟨hndq, hcycq⟩, fun z => by simpa using hmemq z⟩
          · exact ⟨q2, q3, q0, hcyc_rot _ _ _ _ ⟨hndq, hcycq⟩,
              fun z => by
                have hm := hmemq z
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                constructor <;> intro hz
                · apply hm.mp; rcases hz with h | h | h | h
                  · exact Or.inr (Or.inl h)
                  · exact Or.inr (Or.inr (Or.inl h))
                  · exact Or.inr (Or.inr (Or.inr h))
                  · exact Or.inl h
                · rcases hm.mpr hz with h | h | h | h
                  · exact Or.inr (Or.inr (Or.inr h))
                  · exact Or.inl h
                  · exact Or.inr (Or.inl h)
                  · exact Or.inr (Or.inr (Or.inl h))⟩
          · exact ⟨q3, q0, q1, hcyc_rot _ _ _ _ (hcyc_rot _ _ _ _ ⟨hndq, hcycq⟩),
              fun z => by
                have hm := hmemq z
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                constructor <;> intro hz
                · apply hm.mp; rcases hz with h | h | h | h
                  · exact Or.inr (Or.inr (Or.inl h))
                  · exact Or.inr (Or.inr (Or.inr h))
                  · exact Or.inl h
                  · exact Or.inr (Or.inl h)
                · rcases hm.mpr hz with h | h | h | h
                  · exact Or.inr (Or.inr (Or.inl h))
                  · exact Or.inr (Or.inr (Or.inr h))
                  · exact Or.inl h
                  · exact Or.inr (Or.inl h)⟩
          · exact ⟨q0, q1, q2, hcyc_rot _ _ _ _ (hcyc_rot _ _ _ _ (hcyc_rot _ _ _ _ ⟨hndq, hcycq⟩)),
              fun z => by
                have hm := hmemq z
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                constructor <;> intro hz
                · apply hm.mp; rcases hz with h | h | h | h
                  · exact Or.inr (Or.inr (Or.inr h))
                  · exact Or.inl h
                  · exact Or.inr (Or.inl h)
                  · exact Or.inr (Or.inr (Or.inl h))
                · rcases hm.mpr hz with h | h | h | h
                  · exact Or.inr (Or.inl h)
                  · exact Or.inr (Or.inr (Or.inl h))
                  · exact Or.inr (Or.inr (Or.inr h))
                  · exact Or.inl h⟩
    obtain ⟨p1, p2, p3, ⟨hndp, hcp⟩, hmp⟩ := hex_a
    have hcases : (p1 = b ∧ p2 = c ∧ p3 = d) ∨ (p1 = b ∧ p2 = d ∧ p3 = c) ∨
                  (p1 = c ∧ p2 = b ∧ p3 = d) ∨ (p1 = c ∧ p2 = d ∧ p3 = b) ∨
                  (p1 = d ∧ p2 = b ∧ p3 = c) ∨ (p1 = d ∧ p2 = c ∧ p3 = b) := by
      have hp1 := (hmp p1).mp (Or.inr (Or.inl rfl))
      have hp2 := (hmp p2).mp (Or.inr (Or.inr (Or.inl rfl)))
      have hp3 := (hmp p3).mp (Or.inr (Or.inr (Or.inr rfl)))
      have ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6⟩ :
          (a ≠ p1 ∧ a ≠ p2 ∧ a ≠ p3) ∧ (p1 ≠ p2 ∧ p1 ≠ p3) ∧ p2 ≠ p3 := by simpa using hndp
      rcases hp1 with e1 | e1 | e1 | e1 <;> rcases hp2 with e2 | e2 | e2 | e2 <;>
        rcases hp3 with e3 | e3 | e3 | e3 <;> simp_all
    rcases hcases with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ |
                       ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ <;> rw [e1, e2, e3] at hcp
    · have s1 : sg.chi a b c = true := by simpa [chiAlt_of_lt sg hab hbc] using hcp 0 1 2 (by omega) (by omega) (by simp)
      have s2 : sg.chi a b d = true := by simpa [chiAlt_of_lt sg hab hbd] using hcp 0 1 3 (by omega) (by omega) (by simp)
      have s3 : sg.chi a c d = true := by simpa [chiAlt_of_lt sg hac hcd] using hcp 0 2 3 (by omega) (by omega) (by simp)
      have s4 : sg.chi b c d = true := by simpa [chiAlt_of_lt sg hbc hcd] using hcp 1 2 3 (by omega) (by omega) (by simp)
      simp [s1, s2, s3, s4]
    · have s2 : sg.chi a b d = true := by simpa [chiAlt_of_lt sg hab hbd] using hcp 0 1 2 (by omega) (by omega) (by simp)
      have s1 : sg.chi a b c = true := by simpa [chiAlt_of_lt sg hab hbc] using hcp 0 1 3 (by omega) (by omega) (by simp)
      have s3 : sg.chi a c d = false := by
        have := hcp 0 2 3 (by omega) (by omega) (by simp)
        change chiAlt sg a d c = true at this
        rw [chiAlt_swap23 sg hne_ac hne_ad hne_cd, chiAlt_of_lt sg hac hcd] at this
        cases hv : sg.chi a c d <;> simp [hv] at this ⊢
      have s4 : sg.chi b c d = false := by
        have := hcp 1 2 3 (by omega) (by omega) (by simp)
        change chiAlt sg b d c = true at this
        rw [chiAlt_swap23 sg hne_bc hne_bd hne_cd, chiAlt_of_lt sg hbc hcd] at this
        cases hv : sg.chi b c d <;> simp [hv] at this ⊢
      simp [s1, s2, s3, s4]
    · have h0 := hcp 0 1 2 (by omega) (by omega) (by simp)
      have h1 := hcp 0 1 3 (by omega) (by omega) (by simp)
      have h2 := hcp 0 2 3 (by omega) (by omega) (by simp)
      have h3 := hcp 1 2 3 (by omega) (by omega) (by simp)
      change chiAlt sg a c b = true at h0
      change chiAlt sg a c d = true at h1
      change chiAlt sg a b d = true at h2
      change chiAlt sg c b d = true at h3
      rw [chiAlt_swap23 sg hne_ab hne_ac hne_bc, chiAlt_of_lt sg hab hbc] at h0
      rw [chiAlt_of_lt sg hac hcd] at h1
      rw [chiAlt_of_lt sg hab hbd] at h2
      rw [chiAlt_swap12 sg hne_bc hne_bd hne_cd, chiAlt_of_lt sg hbc hcd] at h3
      have hpkt := sg.packet_noAlt3 hab hbc hcd
      exfalso; revert h0 h1 h2 h3 hpkt
      cases sg.chi a b c <;> cases sg.chi a b d <;> cases sg.chi a c d <;> cases sg.chi b c d <;>
        simp [PosFracSignotopes.Base.noAlt3]
    · have s3 : sg.chi a c d = true := by simpa [chiAlt_of_lt sg hac hcd] using hcp 0 1 2 (by omega) (by omega) (by simp)
      have s1 : sg.chi a b c = false := by
        have := hcp 0 1 3 (by omega) (by omega) (by simp)
        change chiAlt sg a c b = true at this
        rw [chiAlt_swap23 sg hne_ab hne_ac hne_bc, chiAlt_of_lt sg hab hbc] at this
        cases hv : sg.chi a b c <;> simp [hv] at this ⊢
      have s2 : sg.chi a b d = false := by
        have := hcp 0 2 3 (by omega) (by omega) (by simp)
        change chiAlt sg a d b = true at this
        rw [chiAlt_swap23 sg hne_ab hne_ad hne_bd, chiAlt_of_lt sg hab hbd] at this
        cases hv : sg.chi a b d <;> simp [hv] at this ⊢
      have s4 : sg.chi b c d = true := by
        have := hcp 1 2 3 (by omega) (by omega) (by simp)
        change chiAlt sg c d b = true at this
        rw [chiAlt_cyclic sg hne_bc hne_bd hne_cd, chiAlt_of_lt sg hbc hcd] at this
        exact this
      simp [s1, s2, s3, s4]
    · have h0 := hcp 0 1 2 (by omega) (by omega) (by simp)
      have h1 := hcp 0 1 3 (by omega) (by omega) (by simp)
      have h2 := hcp 0 2 3 (by omega) (by omega) (by simp)
      have h3 := hcp 1 2 3 (by omega) (by omega) (by simp)
      change chiAlt sg a d b = true at h0
      change chiAlt sg a d c = true at h1
      change chiAlt sg a b c = true at h2
      change chiAlt sg d b c = true at h3
      rw [chiAlt_swap23 sg hne_ab hne_ad hne_bd, chiAlt_of_lt sg hab hbd] at h0
      rw [chiAlt_swap23 sg hne_ac hne_ad hne_cd, chiAlt_of_lt sg hac hcd] at h1
      rw [chiAlt_of_lt sg hab hbc] at h2
      rw [chiAlt_cyclic sg hne_cd hne_bc.symm hne_bd.symm,
          chiAlt_cyclic sg hne_bc hne_bd hne_cd, chiAlt_of_lt sg hbc hcd] at h3
      have hpkt := sg.packet_noAlt3 hab hbc hcd
      exfalso; revert h0 h1 h2 h3 hpkt
      cases sg.chi a b c <;> cases sg.chi a b d <;> cases sg.chi a c d <;> cases sg.chi b c d <;>
        simp [PosFracSignotopes.Base.noAlt3]
    · have s3 : sg.chi a c d = false := by
        have := hcp 0 1 2 (by omega) (by omega) (by simp)
        change chiAlt sg a d c = true at this
        rw [chiAlt_swap23 sg hne_ac hne_ad hne_cd, chiAlt_of_lt sg hac hcd] at this
        cases hv : sg.chi a c d <;> simp [hv] at this ⊢
      have s2 : sg.chi a b d = false := by
        have := hcp 0 1 3 (by omega) (by omega) (by simp)
        change chiAlt sg a d b = true at this
        rw [chiAlt_swap23 sg hne_ab hne_ad hne_bd, chiAlt_of_lt sg hab hbd] at this
        cases hv : sg.chi a b d <;> simp [hv] at this ⊢
      have s1 : sg.chi a b c = false := by
        have := hcp 0 2 3 (by omega) (by omega) (by simp)
        change chiAlt sg a c b = true at this
        rw [chiAlt_swap23 sg hne_ab hne_ac hne_bc, chiAlt_of_lt sg hab hbc] at this
        cases hv : sg.chi a b c <;> simp [hv] at this ⊢
      have s4 : sg.chi b c d = false := by
        have := hcp 1 2 3 (by omega) (by omega) (by simp)
        change chiAlt sg d c b = true at this
        rw [chiAlt_swap12 sg hne_cd hne_bc.symm hne_bd.symm,
            chiAlt_cyclic sg hne_bc hne_bd hne_cd, chiAlt_of_lt sg hbc hcd] at this
        cases hv : sg.chi b c d <;> simp [hv] at this ⊢
      simp [s1, s2, s3, s4]

/-- Helper: sublist preserves `IsCyclicConvex` (clean, zero-sorry version). -/
theorem isCyclicConvex_sublist {N : Nat} (sg : Signotope3 N) {xs ys : List (Fin N)}
    (hsl : xs.Sublist ys) (hc : IsCyclicConvex sg ys) : IsCyclicConvex sg xs := by
  have h2 : ∀ {u v : List (Fin N)}, u.Sublist v → ∀ (a : Fin N),
      (∀ j k, ∀ (hj : j < k) (hk : k < v.length), chiAlt sg a (v[j]'(by omega)) (v[k]'hk) = true) →
      ∀ j k, ∀ (hj : j < k) (hk : k < u.length), chiAlt sg a (u[j]'(by omega)) (u[k]'hk) = true := by
    intro u v hs a
    induction hs with
    | slnil => intro _ _ _ _ hk; simp at hk
    | cons w hs ih =>
        intro h j k hj hk
        exact ih (fun j' k' hj' hk' => h (j' + 1) (k' + 1) (by omega) (by simp; omega)) j k hj hk
    | cons_cons w hs ih =>
        intro h j k hj hk
        cases j with
        | zero =>
            cases k with
            | zero => omega
            | succ k =>
                have hm : _ ∈ _ := List.getElem_mem (l := _) (n := k) (by simp at hk; omega)
                have hq := hs.subset hm
                obtain ⟨k', hk', heq⟩ := List.getElem_of_mem hq
                simp only [List.getElem_cons_zero, List.getElem_cons_succ]
                rw [← heq]
                exact h 0 (k' + 1) (by omega) (by simp; omega)
        | succ j =>
            cases k with
            | zero => omega
            | succ k =>
                exact ih (fun j' k' hj' hk' => h (j' + 1) (k' + 1) (by omega) (by simp; omega))
                  j k (by omega) (by simp at hk; omega)
  have hmain : ∀ {u v : List (Fin N)}, u.Sublist v →
      (∀ i j k, ∀ (hi : i < j) (hj : j < k) (hk : k < v.length),
        chiAlt sg (v[i]'(by omega)) (v[j]'(by omega)) (v[k]'hk) = true) →
      ∀ i j k, ∀ (hi : i < j) (hj : j < k) (hk : k < u.length),
        chiAlt sg (u[i]'(by omega)) (u[j]'(by omega)) (u[k]'hk) = true := by
    intro u v hs
    induction hs with
    | slnil => intro _ _ _ _ _ _ hk; simp at hk
    | cons w hs ih =>
        intro h i j k hi hj hk
        exact ih (fun i' j' k' hi' hj' hk' => h (i' + 1) (j' + 1) (k' + 1) (by omega) (by omega) (by simp; omega))
          i j k hi hj hk
    | cons_cons w hs ih =>
        intro h i j k hi hj hk
        cases i with
        | zero =>
            cases j with
            | zero => omega
            | succ j =>
                cases k with
                | zero => omega
                | succ k =>
                    exact h2 hs w (fun j' k' hj' hk' => h 0 (j' + 1) (k' + 1) (by omega) (by omega) (by simp; omega))
                      j k (by omega) (by simp at hk; omega)
        | succ i =>
            cases j with
            | zero => omega
            | succ j =>
                cases k with
                | zero => omega
                | succ k =>
                    exact ih (fun i' j' k' hi' hj' hk' => h (i' + 1) (j' + 1) (k' + 1) (by omega) (by omega) (by simp; omega))
                      i j k (by omega) (by omega) (by simp at hk; omega)
  exact ⟨hc.1.sublist hsl, hmain hsl hc.2⟩

/-- Any positive cyclic convex ordering yields a convex cup-cap set after sorting. -/
theorem isCyclicConvex_sort_isConvexCupCap {N : Nat} (sg : Signotope3 N) (ord : List (Fin N))
    (hc : IsCyclicConvex sg ord) : IsConvexCupCap sg (sortFin ord) := by
  obtain ⟨hpw, _, hmem⟩ := sortFin_spec ord hc.1
  rw [isConvexCupCap_iff_isConvexSet4]
  refine ⟨hpw, ?_⟩
  intro a ha b hb c hc' d hd hab hbc hcd
  have ha' := (hmem a).mp ha
  have hb' := (hmem b).mp hb
  have hc'' := (hmem c).mp hc'
  have hd' := (hmem d).mp hd
  let sub := ord.filter (fun z => z == a || z == b || z == c || z == d)
  have hmem_sub : ∀ z, z ∈ sub ↔ z = a ∨ z = b ∨ z = c ∨ z = d := by
    intro z; simp only [sub, List.mem_filter, Bool.or_eq_true, beq_iff_eq]
    constructor
    · intro h; rcases h.2 with ((rfl | rfl) | rfl) | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨by assumption, by simp⟩
  have hcyc_sub : IsCyclicConvex sg sub := isCyclicConvex_sublist sg List.filter_sublist hc
  exact (convex4_iff_exists_cyclic4 sg hab hbc hcd).mpr ⟨sub, hcyc_sub.1, hmem_sub, hcyc_sub⟩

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

theorem isTransversal_length {α : Type} {parts : List (List α)} {xs : List α}
    (ht : IsTransversal parts xs) : xs.length = parts.length := by
  induction ht with
  | nil => rfl
  | cons _ _ ih => simp [ih]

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

/-- Equivalence with the increasing-order parts + fixed cyclic permutation formulation. -/
theorem hasThickConvexType_implies_convex_set {N : Nat} (sg : Signotope3 N) {t s : Nat}
    (hs : 1 ≤ s) (h : HasThickConvexType sg t s) : HasConvexSet sg t := by
  obtain ⟨parts, hlen, ⟨hwidth, _⟩, hcyc⟩ := h
  have hex : ∀ (ps : List (List (Fin N))), (∀ P ∈ ps, 1 ≤ P.length) →
      ∃ xs, IsTransversal ps xs := by
    intro ps hp
    induction ps with
    | nil => exact ⟨[], IsTransversal.nil⟩
    | cons P ps ih =>
        obtain ⟨xs, hxs⟩ := ih (fun Q hQ => hp Q (List.mem_cons_of_mem P hQ))
        have hP : 1 ≤ P.length := hp P List.mem_cons_self
        cases P with
        | nil => simp at hP
        | cons x _ => exact ⟨x :: xs, IsTransversal.cons List.mem_cons_self hxs⟩
  obtain ⟨xs, hxs⟩ := hex parts (fun P hP => Nat.le_trans hs (hwidth P hP).2)
  have hcx := hcyc xs hxs
  have hsrt := sortFin_spec xs hcx.1
  have hconv := isCyclicConvex_sort_isConvexCupCap sg xs hcx
  exact ⟨sortFin xs, by rw [hsrt.2.1, isTransversal_length hxs, hlen], hconv⟩

/-- Existence of a minimum natural number satisfying a predicate (pure `Init` + `Classical`). -/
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

/-- Every `Signotope3 M` contains a convex `t`-set once `M` is large enough
(elementary bound proved in `OrdinaryAndLower.lean` via `C(t, t) + 1`). -/
def ESThresholdExists (t : Nat) : Prop :=
  ∃ M : Nat, ∀ sg : Signotope3 M, HasConvexSet sg t

open Classical in
/-- Exact Erdos-Szekeres threshold `M(t)` for abstract 3-signotopes (defined as the least `M`
forcing a convex `t`-set when `ESThresholdExists t` holds). -/
noncomputable def esM (t : Nat) : Nat :=
  if h : ESThresholdExists t then
    Classical.choose (exists_min_nat (fun M => ∀ sg : Signotope3 M, HasConvexSet sg t) h)
  else 0

open Classical in
theorem esM_spec {t : Nat} (h : ESThresholdExists t) :
    ∀ sg : Signotope3 (esM t), HasConvexSet sg t := by
  unfold esM
  rw [dite_eq_left h]
  exact (Classical.choose_spec (exists_min_nat _ h)).1

open Classical in
theorem esM_min {t : Nat} (h : ESThresholdExists t) {k : Nat} (hk : k < esM t) :
    ∃ sg : Signotope3 k, HasNoConvexSet sg t := by
  unfold esM at hk
  rw [dite_eq_left h] at hk
  have hnot := (Classical.choose_spec (exists_min_nat _ h)).2 k hk
  by_cases hex : ∃ sg : Signotope3 k, HasNoConvexSet sg t
  · exact hex
  · exfalso; apply hnot
    intro sg
    by_cases hc : HasConvexSet sg t
    · exact hc
    · exact absurd ⟨sg, hc⟩ hex

/-- Auxiliary thick cup/cap statement: `2^35 * t^6 * s * C(a, b)` labels force a
separated `a`-cup or `b`-cap of width `s`. -/
def Theorem1Statement : Prop :=
  ∀ (t a b s N : Nat),
    3 ≤ t → 2 ≤ a → a ≤ t → 2 ≤ b → b ≤ t → 1 ≤ s →
    B_pf t * s * C_es a b ≤ N →
    ∀ (sg : Signotope3 N), HasThickCup sg a s ∨ HasThickCap sg b s


/-- Classical lower bound `M(t) >= 2^(t - 2) + 1`. -/
def LowerBoundMStatement : Prop :=
  ∀ (t : Nat), 3 ≤ t → ESThresholdExists t ∧ 2 ^ (t - 2) + 1 ≤ esM t


end PosFracSignotopes.Thick
