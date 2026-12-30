module
public import PosFracSignotopes.Signotope
public import PosFracSignotopes.ThickDefs
import all PosFracSignotopes.Signotope
import all PosFracSignotopes.ThickDefs
public section
namespace PosFracSignotopes.Thick

/-!
Crossing orders, shallow labels and replacement tests for a 3-signotope.

The shallow estimate works for every natural time assignment. For the
split and replacement lemmas, choose a spaced order at the outset with
`exists_spaced_crossingOrder`. Generic cuts then see every stage of the
sweep. The final examples establish why the distinction matters.
-/

structure CrossingOrder {N : Nat} (sg : Signotope3 N) where
  time : Fin N → Fin N → Nat
  symm : ∀ i j, time i j = time j i
  inj : ∀ i j u v, i < j → u < v → time i j = time u v → i = u ∧ j = v
  pos_order : ∀ {i j k}, i < j → j < k → sg.chi i j k = true →
    time i j < time i k ∧ time i k < time j k
  neg_order : ∀ {i j k}, i < j → j < k → sg.chi i j k = false →
    time j k < time i k ∧ time i k < time i j

/-- Strict comparison. Wire y is above wire x. Both comparisons are false
at the crossing of x and y, and also when x and y coincide. -/
def wireAbove {N : Nat} {sg : Signotope3 N} (T : CrossingOrder sg) (c : Nat) (x y : Fin N) : Bool :=
  decide ((y < x ∧ c < T.time y x) ∨ (x < y ∧ T.time x y < c))

def anchorLt {N : Nat} {sg : Signotope3 N} (T : CrossingOrder sg) (x p q : Fin N) : Bool :=
  decide (T.time x p < T.time x q)

def isGenericCut {N : Nat} {sg : Signotope3 N} (T : CrossingOrder sg) (c : Nat) : Prop :=
  ∀ i j : Fin N, i < j → T.time i j ≠ c

def wiresAboveList {N : Nat} {sg : Signotope3 N} (T : CrossingOrder sg) (c : Nat)
    (W : List (Fin N)) (y : Fin N) : List (Fin N) :=
  W.filter (fun z => z != y && wireAbove T c y z)

def wiresBelowList {N : Nat} {sg : Signotope3 N} (T : CrossingOrder sg) (c : Nat)
    (W : List (Fin N)) (y : Fin N) : List (Fin N) :=
  W.filter (fun z => z != y && !wireAbove T c y z)

def IsDeep {N : Nat} {sg : Signotope3 N} (T : CrossingOrder sg) (W : List (Fin N))
    (d : Nat) (y : Fin N) : Prop :=
  ∀ c : Nat, isGenericCut T c →
    d ≤ (wiresAboveList T c W y).length ∧ d ≤ (wiresBelowList T c W y).length

section
variable {N : Nat} {sg : Signotope3 N} (T : CrossingOrder sg)

/-- Times are odd, so the even cuts visit every stage of the sweep. -/
def CrossingOrder.Spaced : Prop :=
  ∀ i j, i < j → ∃ n : Nat, T.time i j = 2 * n + 1

/-- Reindex any sweep without changing its order of exchanges. -/
def CrossingOrder.space : CrossingOrder sg where
  time i j := 2 * T.time i j + 1
  symm i j := by rw [T.symm i j]
  inj i j u v hij huv he := T.inj i j u v hij huv (by omega)
  pos_order hij hjk h := by
    obtain ⟨_, _⟩ := T.pos_order hij hjk h
    omega
  neg_order hij hjk h := by
    obtain ⟨_, _⟩ := T.neg_order hij hjk h
    omega

theorem CrossingOrder.space_spaced : T.space.Spaced :=
  fun i j _ => ⟨T.time i j, rfl⟩

theorem CrossingOrder.Spaced.even_generic {T : CrossingOrder sg} (hs : T.Spaced) (n : Nat) :
    isGenericCut T (2 * n) := by
  intro i j hij
  obtain ⟨k, hk⟩ := hs i j hij
  omega

private theorem orders3 {x y z : Fin N} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (x < y ∧ y < z) ∨ (x < z ∧ z < y) ∨ (y < x ∧ x < z) ∨
    (y < z ∧ z < x) ∨ (z < x ∧ x < y) ∨ (z < y ∧ y < x) := by omega

private theorem sweep_order {i j k : Fin N} (hij : i < j) (hjk : j < k) :
    (sg.chi i j k = true ∧ T.time i j < T.time i k ∧ T.time i k < T.time j k) ∨
    (sg.chi i j k = false ∧ T.time j k < T.time i k ∧ T.time i k < T.time i j) := by
  cases e : sg.chi i j k with
  | true => exact .inl ⟨rfl, T.pos_order hij hjk e⟩
  | false => exact .inr ⟨rfl, T.neg_order hij hjk e⟩

theorem wireAbove_trans {c : Nat} {x y z : Fin N} (hxy : wireAbove T c x y = true)
    (hyz : wireAbove T c y z = true) : wireAbove T c x z = true := by
  simp only [wireAbove, decide_eq_true_eq] at *
  have ne₁ : x ≠ y := by omega
  have ne₂ : x ≠ z := by rintro rfl; omega
  have ne₃ : y ≠ z := by omega
  rcases orders3 ne₁ ne₂ ne₃ with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  all_goals
    rcases sweep_order T a b with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega

theorem wireAbove_flip {c : Nat} {x y : Fin N} (hc : isGenericCut T c) (h : x ≠ y) :
    wireAbove T c y x = !wireAbove T c x y := by
  rw [Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, wireAbove, decide_eq_true_eq]
  rcases Fin.lt_or_lt_of_ne h with a | a
  · have := hc _ _ a; omega
  · have := hc _ _ a; omega

theorem chi_true_iff_k_below_ij {i j k : Fin N} (hij : i < j) (hjk : j < k) :
    sg.chi i j k = true ↔ wireAbove T (T.time i j) k i = true := by
  simp only [wireAbove, decide_eq_true_eq]
  rcases sweep_order T hij hjk with ⟨e, _, _⟩ | ⟨e, _, _⟩ <;> rw [e] <;> simp <;> omega

theorem chi_true_iff_i_below_jk {i j k : Fin N} (hij : i < j) (hjk : j < k) :
    sg.chi i j k = true ↔ wireAbove T (T.time j k) i j = true := by
  simp only [wireAbove, decide_eq_true_eq]
  rcases sweep_order T hij hjk with ⟨e, _, _⟩ | ⟨e, _, _⟩ <;> rw [e] <;> simp <;> omega

theorem chi_true_iff_j_above_ik {i j k : Fin N} (hij : i < j) (hjk : j < k) :
    sg.chi i j k = true ↔ wireAbove T (T.time i k) i j = true := by
  simp only [wireAbove, decide_eq_true_eq]
  rcases sweep_order T hij hjk with ⟨e, _, _⟩ | ⟨e, _, _⟩ <;> rw [e] <;> simp <;> omega

/-- The alternating sign flips just when the labels straddle the anchor. -/
theorem anchorLt_iff_chiAlt {x p q : Fin N} (hxp : x ≠ p) (hxq : x ≠ q) (hpq : p ≠ q) :
    anchorLt T x p q = true ↔
      chiAlt sg x p q = decide ((x < p) ↔ (x < q)) := by
  unfold anchorLt chiAlt
  have hs₁ := T.symm x p
  have hs₂ := T.symm x q
  rw [decide_eq_true_eq]
  rcases orders3 hxp hxq hpq with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  all_goals
    rcases sweep_order T a b with ⟨e, _, _⟩ | ⟨e, _, _⟩ <;>
      simp [a, b, Fin.lt_trans a b, Fin.not_lt.mpr (Fin.le_of_lt a),
        Fin.not_lt.mpr (Fin.le_of_lt b), Fin.not_lt.mpr (Fin.le_of_lt (Fin.lt_trans a b)), e] <;>
      omega

theorem anchorLt_of_lt {x p q : Fin N} (hxp : x < p) (hxq : x < q) (hpq : p ≠ q) :
    anchorLt T x p q = true ↔ chiAlt sg x p q = true := by
  simpa [hxp, hxq] using anchorLt_iff_chiAlt T (Fin.ne_of_lt hxp) (Fin.ne_of_lt hxq) hpq

theorem cup_of_consec_pos {xs : List (Fin N)} (hs : xs.Pairwise (· < ·))
    (h : PosFracSignotopes.Base.ConsecConst sg true xs) : IsCup sg xs := ⟨hs, h⟩

theorem isCup_of_all_triples {xs : List (Fin N)} (hs : xs.Pairwise (· < ·))
    (h : PosFracSignotopes.Base.AllTriplesConst sg true xs) : IsCup sg xs :=
  (isCup_iff_all_pos sg xs).mpr ⟨hs, h⟩

theorem isCap_of_all_triples {xs : List (Fin N)} (hs : xs.Pairwise (· < ·))
    (h : PosFracSignotopes.Base.AllTriplesConst sg false xs) : IsCap sg xs :=
  (isCap_iff_all_neg sg xs).mpr ⟨hs, h⟩

/-- Signs on three successive parts, with no requirements on shorter lists. -/
def ConsecParts (sg : Signotope3 N) (v : Bool) : List (List (Fin N)) → Prop
  | A :: B :: C :: ps =>
    (∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, sg.chi a b c = v) ∧ ConsecParts sg v (B :: C :: ps)
  | _ => True

private theorem transversal_sorted {ps : List (List (Fin N))} {xs : List (Fin N)}
    (ht : IsTransversal ps xs)
    (h : ps.Pairwise (fun P Q => ∀ x ∈ P, ∀ y ∈ Q, x < y)) :
    xs.Pairwise (· < ·) ∧ ∀ x ∈ xs, ∃ P ∈ ps, x ∈ P := by
  induction ht with
  | nil => simp
  | @cons A as x ys hx _ ih =>
    obtain ⟨hA, hrest⟩ := List.pairwise_cons.mp h
    obtain ⟨hy, hm⟩ := ih hrest
    constructor
    · refine List.pairwise_cons.mpr ⟨?_, hy⟩
      intro y hmem
      obtain ⟨P, hp, hpy⟩ := hm y hmem
      exact hA P hp x hx y hpy
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨A, by simp, hx⟩
      · obtain ⟨P, hp, hpu⟩ := hm u hu
        exact ⟨P, List.mem_cons_of_mem _ hp, hpu⟩

private theorem transversal_consec {v : Bool} {ps : List (List (Fin N))} {xs : List (Fin N)}
    (ht : IsTransversal ps xs) (h : ConsecParts sg v ps) : PosFracSignotopes.Base.ConsecConst sg v xs := by
  induction ht with
  | nil => trivial
  | cons ha ht ih =>
    cases ht with
    | nil => trivial
    | cons hb ht =>
      cases ht with
      | nil => trivial
      | cons hc _ =>
        exact ⟨h.1 _ ha _ hb _ hc, ih h.2⟩

theorem cup_transversal_of_consec {parts : List (List (Fin N))} {s : Nat}
    (hs : SeparatedParts parts s) (h : ConsecParts sg true parts) :
    HasThickCup sg parts.length s :=
  ⟨parts, rfl, hs, fun _ ht => ⟨(transversal_sorted ht hs.2).1, transversal_consec ht h⟩⟩

theorem cap_transversal_of_consec {parts : List (List (Fin N))} {s : Nat}
    (hs : SeparatedParts parts s) (h : ConsecParts sg false parts) :
    HasThickCap sg parts.length s :=
  ⟨parts, rfl, hs, fun _ ht => ⟨(transversal_sorted ht hs.2).1, transversal_consec ht h⟩⟩
end

namespace CrossingOrder

/-- Maximum time, with zero included to cover empty ground sets. -/
def maxT {N : Nat} {sg : Signotope3 N} (T : CrossingOrder sg) : Nat :=
  (0 :: (List.finRange N).flatMap fun i => (List.finRange N).map (T.time i)).max (by simp)

theorem time_le_maxT {N : Nat} {sg : Signotope3 N} (T : CrossingOrder sg) (i j : Fin N) :
    T.time i j ≤ T.maxT := by
  apply List.le_max_of_mem
  exact List.mem_cons_of_mem 0 (List.mem_flatMap.mpr
    ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩)

/-- Reverse time to negate all signs. -/
def negate {N : Nat} {sg : Signotope3 N} (T : CrossingOrder sg) : CrossingOrder sg.negate where
  time i j := T.maxT - T.time i j
  symm i j := by rw [T.symm i j]
  inj i j u v hij huv h := by
    have := T.time_le_maxT i j
    have := T.time_le_maxT u v
    exact T.inj i j u v hij huv (by omega)
  pos_order {i j k} hij hjk h := by
    have ⟨_, _⟩ := T.neg_order hij hjk (by simpa [PosFracSignotopes.Base.Signotope3.negate] using h)
    have := T.time_le_maxT i j
    omega
  neg_order {i j k} hij hjk h := by
    have ⟨_, _⟩ := T.pos_order hij hjk (by simpa [PosFracSignotopes.Base.Signotope3.negate] using h)
    have := T.time_le_maxT j k
    omega

/-- Reverse both labels and time, keeping the sign of the increasing triple. -/
def reverse {N : Nat} {sg : Signotope3 N} (T : CrossingOrder sg) : CrossingOrder sg.reverse where
  time i j := T.maxT - T.time j.rev i.rev
  symm i j := by rw [T.symm j.rev i.rev]
  inj i j u v hij huv h := by
    have := T.time_le_maxT j.rev i.rev
    have := T.time_le_maxT v.rev u.rev
    have h' := T.inj j.rev i.rev v.rev u.rev (Fin.rev_lt_rev.mpr hij)
      (Fin.rev_lt_rev.mpr huv) (by omega)
    exact ⟨by simpa using congrArg Fin.rev h'.2, by simpa using congrArg Fin.rev h'.1⟩
  pos_order {i j k} hij hjk h := by
    have ⟨_, _⟩ := T.pos_order (Fin.rev_lt_rev.mpr hjk) (Fin.rev_lt_rev.mpr hij) h
    have := T.time_le_maxT j.rev i.rev
    omega
  neg_order {i j k} hij hjk h := by
    have ⟨_, _⟩ := T.neg_order (Fin.rev_lt_rev.mpr hjk) (Fin.rev_lt_rev.mpr hij) h
    have := T.time_le_maxT k.rev j.rev
    omega

end CrossingOrder

namespace CrossingConstruction

private theorem strict_count {n : Nat} (p q : Fin n → Bool)
    (hin : ∀ i, p i = true → q i = true) (x : Fin n) (hp : p x = false) (hq : q x = true) :
    ((List.finRange n).filter p).length < ((List.finRange n).filter q).length := by
  have e : ((List.finRange n).filter q).filter p = (List.finRange n).filter p := by
    rw [List.filter_filter]
    apply congrArg (fun r => (List.finRange n).filter r)
    funext i
    cases h : p i with
    | false => simp
    | true => simp [hin i h]
  have hsub : ((List.finRange n).filter p).Sublist ((List.finRange n).filter q) := by
    rw [← e]
    exact List.filter_sublist
  apply Nat.lt_of_not_ge
  intro h
  have hx : x ∈ (List.finRange n).filter q := List.mem_filter.mpr ⟨List.mem_finRange x, hq⟩
  rw [← hsub.eq_of_length_le h] at hx
  exact Bool.false_ne_true (hp.symm.trans (List.mem_filter.mp hx).2)

variable {n : Nat} (sg : Signotope3 (n + 1))

private def early (i j : Fin n) : Bool :=
  sg.chi i.castSucc j.castSucc (Fin.last n)

private def before (i j : Fin n) : Bool :=
  if i < j then early sg i j else decide (j < i) && !early sg j i

private theorem before_lt {i j : Fin n} (h : i < j) :
    before sg i j = early sg i j := by simp [before, h]

private theorem before_gt {i j : Fin n} (h : i < j) :
    before sg j i = (!early sg i j) := by simp [before, h, Fin.lt_asymm h]

private theorem before_self (i : Fin n) : before sg i i = false := by simp [before]

private theorem early_chain {i j k : Fin n} (h : i < j) (g : j < k)
    (e : early sg i j = early sg j k) : early sg i k = early sg i j := by
  have hp := sg.packet_rule _ _ _ _ (Fin.castSucc_lt_castSucc_iff.mpr h)
    (Fin.castSucc_lt_castSucc_iff.mpr g) (Fin.castSucc_lt_last k)
  unfold early at *
  revert hp e
  cases sg.chi i.castSucc j.castSucc k.castSucc <;>
    cases sg.chi i.castSucc j.castSucc (Fin.last n) <;>
    cases sg.chi i.castSucc k.castSucc (Fin.last n) <;>
    cases sg.chi j.castSucc k.castSucc (Fin.last n) <;> decide

private theorem before_trans {i j k : Fin n} (h : before sg i j = true)
    (g : before sg j k = true) : before sg i k = true := by
  have hij : i ≠ j := by intro he; subst j; simp [before_self] at h
  have hjk : j ≠ k := by intro he; subst k; simp [before_self] at g
  have hik : i ≠ k := by
    intro he
    subst k
    rcases (show i < j ∨ j < i by omega) with hlt | hlt
    · rw [before_lt sg hlt] at h
      simp [before_gt sg hlt, h] at g
    · rw [before_lt sg hlt] at g
      simp [before_gt sg hlt, g] at h
  rcases (show (i < j ∧ j < k) ∨ (i < k ∧ k < j) ∨ (j < i ∧ i < k) ∨
    (j < k ∧ k < i) ∨ (k < i ∧ i < j) ∨ (k < j ∧ j < i) by omega) with
    ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  all_goals
    have hp := early_chain sg a b
    have c := Fin.lt_trans a b
    simp only [before_lt sg a, before_lt sg b, before_lt sg c, before_gt sg a,
      before_gt sg b, before_gt sg c, Bool.not_eq_eq_eq_not, Bool.not_true] at h g ⊢
    grind

/-- The new crossings are ordered by their numbers of predecessors. -/
private def rank (j : Fin n) := ((List.finRange n).filter (fun i => before sg i j)).length

private theorem rank_le (i : Fin n) : rank sg i ≤ n := by
  unfold rank
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_finRange)

private theorem rank_lt {i j : Fin n} (h : before sg i j = true) :
    rank sg i < rank sg j :=
  strict_count (fun k => before sg k i) (fun k => before sg k j)
    (fun _ g => before_trans sg g h) i (before_self sg i) h

private theorem rank_inj {i j : Fin n} (h : rank sg i = rank sg j) : i = j := by
  have aux : ∀ a b : Fin n, a < b → rank sg a ≠ rank sg b := by
    intro a b hab
    cases hs : early sg a b with
    | true => exact Nat.ne_of_lt (rank_lt sg ((before_lt sg hab).trans hs))
    | false => exact Ne.symm (Nat.ne_of_lt (rank_lt sg (by rw [before_gt sg hab, hs]; rfl)))
  rcases (show i < j ∨ i = j ∨ j < i by omega) with g | g | g
  · exact False.elim (aux i j g h)
  · exact g
  · exact False.elim (aux j i g h.symm)

variable (T : CrossingOrder (sg.restrict Fin.castSucc
    (fun h => Fin.castSucc_lt_castSucc_iff.mpr h)))

private def move (i j : Fin n) : Nat :=
  if early sg i j then T.time i j else T.time i j + T.maxT + n + 2

private def insertTime (i : Fin n) : Nat := T.maxT + 1 + rank sg i

private theorem move_ne_insert (i j u : Fin n) : move sg T i j ≠ insertTime sg T u := by
  have := T.time_le_maxT i j
  have := rank_le sg u
  unfold move insertTime
  split <;> omega

private theorem move_mono {i j u v : Fin n} (h : T.time i j < T.time u v)
    (g : early sg u v = true → early sg i j = true) : move sg T i j < move sg T u v := by
  unfold move
  split <;> split <;> first | omega | contradiction | exact False.elim (by grind)

private theorem move_inj {i j u v : Fin n} (hij : i < j) (huv : u < v)
    (h : move sg T i j = move sg T u v) : i = u ∧ j = v := by
  have := T.time_le_maxT i j
  have := T.time_le_maxT u v
  apply T.inj _ _ _ _ hij huv
  unfold move at h
  split at h <;> split at h <;> omega

private theorem monotone_packet (a b c d : Bool) (h : PosFracSignotopes.Base.atMostOneChange a b c d) :
    (a = true → (c = true → b = true) ∧ (d = true → c = true)) ∧
    (a = false → (c = true → d = true) ∧ (b = true → c = true)) := by
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private def orderedTime (i j : Fin (n + 1)) : Nat :=
  Fin.lastCases 0 (fun u => Fin.lastCases (insertTime sg T u) (move sg T u) j) i

private theorem stamp_old (i j : Fin n) :
    orderedTime sg T i.castSucc j.castSucc = move sg T i j := by
  simp [orderedTime]

private theorem stamp_last (i : Fin n) :
    orderedTime sg T i.castSucc (Fin.last n) = insertTime sg T i := by
  simp [orderedTime]

private theorem cast_left {i j : Fin (n + 1)} (h : i < j) :
    ∃ i' : Fin n, i = i'.castSucc := ⟨⟨i.val, by omega⟩, rfl⟩

private theorem stamp_inj (i j u v : Fin (n + 1)) (hij : i < j) (huv : u < v)
    (h : orderedTime sg T i j = orderedTime sg T u v) : i = u ∧ j = v := by
  obtain ⟨a, rfl⟩ := cast_left hij
  obtain ⟨b, rfl⟩ := cast_left huv
  cases j using Fin.lastCases <;> cases v using Fin.lastCases <;>
    simp only [stamp_old, stamp_last] at h
  · unfold insertTime at h
    have : a = b := rank_inj sg (by omega)
    exact ⟨congrArg Fin.castSucc this, rfl⟩
  · exact False.elim (move_ne_insert sg T _ _ _ h.symm)
  · exact False.elim (move_ne_insert sg T _ _ _ h)
  · have e := move_inj sg T (Fin.castSucc_lt_castSucc_iff.mp hij)
      (Fin.castSucc_lt_castSucc_iff.mp huv) h
    exact ⟨congrArg Fin.castSucc e.1, congrArg Fin.castSucc e.2⟩

private theorem stamp_order {i j k : Fin (n + 1)} (hij : i < j) (hjk : j < k) :
    (sg.chi i j k = true → orderedTime sg T i j < orderedTime sg T i k ∧
      orderedTime sg T i k < orderedTime sg T j k) ∧
    (sg.chi i j k = false → orderedTime sg T j k < orderedTime sg T i k ∧
      orderedTime sg T i k < orderedTime sg T i j) := by
  obtain ⟨a, rfl⟩ := cast_left hij
  obtain ⟨b, rfl⟩ := cast_left hjk
  have hab := Fin.castSucc_lt_castSucc_iff.mp hij
  cases k using Fin.lastCases with
  | last =>
    simp only [stamp_old, stamp_last]
    constructor
    · intro h
      change early sg a b = true at h
      have := rank_lt sg ((before_lt sg hab).trans h)
      have := T.time_le_maxT a b
      simp only [move, h, ite_true, insertTime]
      omega
    · intro h
      change early sg a b = false at h
      have he : before sg b a = true := by rw [before_gt sg hab, h]; rfl
      have := rank_lt sg he
      have := rank_le sg a
      simp only [move, h, Bool.false_eq_true, ite_false, insertTime]
      omega
  | cast c =>
    simp only [stamp_old]
    have hbc := Fin.castSucc_lt_castSucc_iff.mp hjk
    have hp := monotone_packet _ _ _ _
      (sg.packet_rule _ _ _ _ hij hjk (Fin.castSucc_lt_last c))
    constructor
    · intro h
      have ho := T.pos_order hab hbc h
      exact ⟨move_mono sg T ho.1 (hp.1 h).1, move_mono sg T ho.2 (hp.1 h).2⟩
    · intro h
      have ho := T.neg_order hab hbc h
      exact ⟨move_mono sg T ho.1 (hp.2 h).1, move_mono sg T ho.2 (hp.2 h).2⟩

private def stamp (i j : Fin (n + 1)) : Nat :=
  if i < j then orderedTime sg T i j else orderedTime sg T j i

private theorem stamp_eq {i j : Fin (n + 1)} (h : i < j) :
    stamp sg T i j = orderedTime sg T i j := ite_eq_left h

private def extend : CrossingOrder sg where
  time := stamp sg T
  symm i j := by
    rcases (show i < j ∨ i = j ∨ j < i by omega) with h | h | h
    · simp [stamp, h, Fin.lt_asymm h]
    · rw [h]
    · simp [stamp, h, Fin.lt_asymm h]
  inj i j u v hij huv h := by
    rw [stamp_eq sg T hij, stamp_eq sg T huv] at h
    exact stamp_inj sg T i j u v hij huv h
  pos_order {_ _ _} hij hjk h := by
    rw [stamp_eq sg T hij, stamp_eq sg T hjk, stamp_eq sg T (Fin.lt_trans hij hjk)]
    exact (stamp_order sg T hij hjk).1 h
  neg_order {_ _ _} hij hjk h := by
    rw [stamp_eq sg T hij, stamp_eq sg T hjk, stamp_eq sg T (Fin.lt_trans hij hjk)]
    exact (stamp_order sg T hij hjk).2 h

end CrossingConstruction

/-- Keep the inductive order within each of the early and late classes and
insert the new label's crossings between the two classes. -/
theorem exists_crossingOrder {N : Nat} (sg : Signotope3 N) : Nonempty (CrossingOrder sg) := by
  induction N with
  | zero =>
    exact ⟨{
      time := fun _ _ => 0
      symm := fun i => Fin.elim0 i
      inj := fun i => Fin.elim0 i
      pos_order := fun {i} => Fin.elim0 i
      neg_order := fun {i} => Fin.elim0 i }⟩
  | succ n ih =>
    obtain ⟨T⟩ := ih (sg.restrict Fin.castSucc (fun h => Fin.castSucc_lt_castSucc_iff.mpr h))
    exact ⟨CrossingConstruction.extend sg T⟩


section
variable {N : Nat} {sg : Signotope3 N} (T : CrossingOrder sg)

/-- A sweep with a generic cut before, between and after its crossings. -/
theorem exists_spaced_crossingOrder (sg : Signotope3 N) :
    ∃ T : CrossingOrder sg, T.Spaced := by
  obtain ⟨U⟩ := exists_crossingOrder sg
  exact ⟨U.space, U.space_spaced⟩

theorem wireAbove_space_at_time (a b x y : Fin N) :
    wireAbove T.space (T.space.time a b) x y = wireAbove T (T.time a b) x y := by
  rw [Bool.eq_iff_iff]
  simp only [wireAbove, decide_eq_true_eq]
  simp only [CrossingOrder.space]
  omega

/-- The two exchanging wires have identical strict comparisons with a third
wire. At this time the third wire is strictly on one of the two sides. -/
theorem wireAbove_at_crossing {i j k : Fin N} (hij : i < j) (hi : i ≠ k) (hj : j ≠ k) :
    wireAbove T (T.time i j) i k = wireAbove T (T.time i j) j k ∧
    wireAbove T (T.time i j) k i = wireAbove T (T.time i j) k j ∧
    wireAbove T (T.time i j) k i = !wireAbove T (T.time i j) i k := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [Bool.eq_iff_iff]
  all_goals
    simp only [wireAbove, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    rcases (show (k < i ∧ i < j) ∨ (i < k ∧ k < j) ∨ (i < j ∧ j < k) by omega)
      with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    all_goals rcases sweep_order T a b with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega

/-- The test at a crossing can equivalently use a negative comparison in
the other direction, since the third wire never participates in this pair. -/
theorem chi_true_iff_k_not_above_ij {i j k : Fin N} (hij : i < j) (hjk : j < k) :
    sg.chi i j k = true ↔ wireAbove T (T.time i j) i k = false := by
  rw [chi_true_iff_k_below_ij T hij hjk,
    (wireAbove_at_crossing T hij (by omega : i ≠ k) (by omega)).2.2, Bool.not_eq_true']

theorem chi_true_iff_i_not_above_jk {i j k : Fin N} (hij : i < j) (hjk : j < k) :
    sg.chi i j k = true ↔ wireAbove T (T.time j k) j i = false := by
  rw [chi_true_iff_i_below_jk T hij hjk,
    (wireAbove_at_crossing T hjk (by omega : j ≠ i) (by omega)).2.2, Bool.not_eq_true']

/-- A generic cut at zero or immediately after an exchange suffices to
represent every possible state visible at a generic natural cut. -/
theorem isDeep_iff_event_cuts (W : List (Fin N)) (d : Nat) (x : Fin N) :
    IsDeep T W d x ↔ ∀ c, (c = 0 ∨ ∃ i j, i < j ∧ c = T.time i j + 1) →
      isGenericCut T c →
      d ≤ (wiresAboveList T c W x).length ∧ d ≤ (wiresBelowList T c W x).length := by
  refine ⟨fun h c _ => h c, ?_⟩
  intro h c
  induction c with
  | zero => exact h 0 (.inl rfl)
  | succ c ih =>
    intro hc
    by_cases hg : isGenericCut T c
    · have he : wireAbove T (c+1) x = wireAbove T c x := by
        funext u
        rw [Bool.eq_iff_iff]
        simp only [wireAbove, decide_eq_true_eq]
        rcases (show x < u ∨ x = u ∨ u < x by omega) with a | a | a
        · have := hg x u a; omega
        · omega
        · have := hc u x a; omega
      unfold wiresAboveList wiresBelowList
      rw [he]
      exact ih hg
    · apply h _ _ hc
      right
      apply Classical.byContradiction
      intro hn
      exact hg (fun i j hij e => hn ⟨i, j, hij, by rw [e]⟩)

/-- A direct finite check for the normalized sweep, using only zero and
the first even cut following each odd timestamp. -/
theorem isDeep_space_iff (W : List (Fin N)) (d : Nat) (x : Fin N) :
    IsDeep T.space W d x ↔ ∀ c, (c = 0 ∨ ∃ i j, i < j ∧ c = 2 * T.time i j + 2) →
      d ≤ (wiresAboveList T.space c W x).length ∧
      d ≤ (wiresBelowList T.space c W x).length := by
  rw [isDeep_iff_event_cuts]
  constructor
  · intro h c hc
    apply h c hc
    rcases hc with rfl | ⟨i, j, _, rfl⟩
    · exact T.space_spaced.even_generic 0
    · rw [show 2 * T.time i j + 2 = 2 * (T.time i j + 1) by omega]
      exact T.space_spaced.even_generic _
  · exact fun h c hc _ => h c hc

end

section
variable {N : Nat} {sg : Signotope3 N} (T : CrossingOrder sg)

/-- Even cuts of the normalized sweep include all the original generic
states. The converse can fail when the old sweep has consecutive times. -/
theorem wireAbove_space_even {c : Nat} (hc : isGenericCut T c) (x y : Fin N) :
    wireAbove T.space (2*c) x y = wireAbove T c x y := by
  rw [Bool.eq_iff_iff]
  simp only [wireAbove, decide_eq_true_eq]
  simp only [CrossingOrder.space]
  by_cases hy : y < x
  · have := hc y x hy; omega
  · omega

theorem isDeep_of_space {W : List (Fin N)} {d : Nat} {x : Fin N}
    (hd : IsDeep T.space W d x) : IsDeep T W d x := by
  intro c hc
  have h := hd (2*c) (T.space_spaced.even_generic c)
  simpa only [wiresAboveList, wiresBelowList, wireAbove_space_even T hc] using h

/-- On an already spaced order the normalization preserves depth exactly. -/
theorem isDeep_space_iff_of_spaced (hs : T.Spaced) (W : List (Fin N)) (d : Nat) (x : Fin N) :
    IsDeep T.space W d x ↔ IsDeep T W d x := by
  refine ⟨isDeep_of_space T, ?_⟩
  intro hd
  rw [isDeep_space_iff]
  intro c hc
  obtain ⟨n, rfl, hg⟩ : ∃ n, c = 2*n ∧ isGenericCut T n := by
    rcases hc with rfl | ⟨i, j, hij, rfl⟩
    · exact ⟨0, rfl, hs.even_generic 0⟩
    · obtain ⟨n, hn⟩ := hs _ _ hij
      exact ⟨2*(n+1), by omega, hs.even_generic _⟩
  simpa only [wiresAboveList, wiresBelowList, wireAbove_space_even T hg] using hd n hg

end

section
variable {N : Nat} {sg : Signotope3 N} (T : CrossingOrder sg)

/-- Beyond the last crossing, all cuts give the same answers. -/
theorem isDeep_iff_finite (W : List (Fin N)) (d : Nat) (x : Fin N) :
    IsDeep T W d x ↔ ∀ c : Nat, c < T.maxT + 2 → isGenericCut T c →
      d ≤ (wiresAboveList T c W x).length ∧ d ≤ (wiresBelowList T c W x).length := by
  refine ⟨fun h c _ => h c, ?_⟩
  intro h c hc
  by_cases hsmall : c < T.maxT + 2
  · exact h c hsmall hc
  have hg : isGenericCut T (T.maxT + 1) := by
    intro i j _
    have := T.time_le_maxT i j
    omega
  have he : wireAbove T c x = wireAbove T (T.maxT + 1) x := by
    funext y
    have := T.time_le_maxT x y
    have := T.time_le_maxT y x
    rw [Bool.eq_iff_iff]
    simp only [wireAbove, decide_eq_true_eq]
    omega
  unfold wiresAboveList wiresBelowList
  rw [he]
  exact h (T.maxT + 1) (by omega) hg

instance genericCutDecidable (c : Nat) : Decidable (isGenericCut T c) :=
  inferInstanceAs (Decidable (∀ i j : Fin N, i < j → T.time i j ≠ c))

/-- Check at most one candidate per pair and the initial cut, independently
of the largest numerical timestamp. -/
instance deepDecidable (W : List (Fin N)) (d : Nat) (x : Fin N) : Decidable (IsDeep T W d x) :=
  let ok := fun c => isGenericCut T c →
    d ≤ (wiresAboveList T c W x).length ∧ d ≤ (wiresBelowList T c W x).length
  decidable_of_iff (ok 0 ∧ ∀ i j, i < j → ok (T.time i j + 1)) (by
    rw [isDeep_iff_event_cuts]
    constructor
    · intro h c hc
      rcases hc with rfl | ⟨i, j, hij, rfl⟩
      · exact h.1
      · exact h.2 i j hij
    · intro h
      exact ⟨h 0 (Or.inl rfl), fun i j hij => h _ (Or.inr ⟨i, j, hij, rfl⟩)⟩)

private theorem hit_count (g : Nat → Nat) {h : Nat} (h0 : g 0 = 0)
    (step : ∀ n, g (n+1) ≤ g n + 1) (n : Nat) (hen : h ≤ g n) :
    ∃ m, g m = h := by
  induction n with
  | zero => exact ⟨0, by omega⟩
  | succ n ih =>
    by_cases he : h ≤ g n
    · exact ih he
    · have := step n
      exact ⟨n+1, by omega⟩

private theorem gain_one {W : List (Fin N)} (hw : W.Pairwise (· < ·)) (p q : Fin N → Bool)
    (h : ∀ a b, p a = false → q a = true → p b = false → q b = true → a = b) :
    (W.filter q).length ≤ (W.filter p).length + 1 := by
  have hd : (W.filter q).Nodup := (hw.filter q).imp (fun h => Fin.ne_of_lt h)
  by_cases hx : ∃ x, p x = false ∧ q x = true
  · obtain ⟨x, hxp, hxq⟩ := hx
    suffices W.filter q ⊆ x :: W.filter p from hd.length_le_of_subset this
    intro a ha
    obtain ⟨haw, haq⟩ := List.mem_filter.mp ha
    cases hp : p a with
    | true => exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨haw, hp⟩)
    | false => exact List.mem_cons.mpr (.inl (h a x hp haq hxp hxq))
  · apply Nat.le_trans _ (Nat.le_succ _)
    apply hd.length_le_of_subset
    intro a ha
    obtain ⟨haw, haq⟩ := List.mem_filter.mp ha
    refine List.mem_filter.mpr ⟨haw, ?_⟩
    cases hp : p a with
    | false => exact False.elim (hx ⟨a, hp, haq⟩)
    | true => rfl

private def pickWire (x : Fin N) (side left : Bool) (c : Nat) (u : Fin N) : Bool :=
  decide ((if left then u < x else x < u) ∧ wireAbove T c x u = side)

private theorem pick_total {W : List (Fin N)} {x : Fin N} {d : Nat}
    (hd : IsDeep T W d x) (side : Bool) (c : Nat) (hc : isGenericCut T c) :
    d ≤ (W.filter (pickWire T x side true c)).length +
        (W.filter (pickWire T x side false c)).length := by
  let p := fun u => u != x && (wireAbove T c x u == side)
  have h : d ≤ (W.filter p).length := by
    cases side
    · simpa [p, wiresBelowList] using (hd c hc).2
    · simpa [p, wiresAboveList] using (hd c hc).1
  apply Nat.le_trans h
  clear h hd
  induction W with
  | nil => exact Nat.le_refl _
  | cons a W ih =>
    simp only [List.filter_cons, p, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, pickWire,
      decide_eq_true_eq, ite_true, Bool.false_eq_true, ite_false] at *
    by_cases hv : wireAbove T c x a = side
    · simp only [hv, and_true]
      split <;> split <;> split <;> (try simp only [List.length_cons]) <;> omega
    · simp only [hv, and_false, ite_false]
      exact ih

private theorem pick_change (hs : T.Spaced) {x u : Fin N} {side : Bool} {n : Nat}
    (hp : pickWire T x side (!side) (2*n) u = false)
    (hq : pickWire T x side (!side) (2*(n+1)) u = true) :
    (if side then x < u else u < x) ∧ T.time x u = 2*n+1 := by
  have he := T.symm x u
  have hg := hs.even_generic n
  have hg' := hs.even_generic (n+1)
  cases side <;> simp [pickWire, wireAbove] at hp hq ⊢
  · have := hg' u x hq.1
    omega
  · have := hg x u hq.1
    omega

/- Count the wires that have crossed x and lie on the requested side.
These are the larger labels above, or the smaller labels below. Between
two successive even cuts the count can increase by at most one. -/
private theorem balanced_cut (hs : T.Spaced) {W : List (Fin N)} {x : Fin N} {h : Nat}
    (hw : W.Pairwise (· < ·)) (hd : IsDeep T W (2 * h) x) (side : Bool) :
    ∃ f, isGenericCut T f ∧ h ≤ (W.filter (pickWire T x side true f)).length ∧
      h ≤ (W.filter (pickWire T x side false f)).length := by
  let g := fun n => (W.filter (pickWire T x side (!side) (2*n))).length
  have h0 : g 0 = 0 := by
    apply List.length_eq_zero_iff.mpr
    apply List.filter_eq_nil_iff.mpr
    intro u _
    cases side <;> simp [pickWire, wireAbove]
    · intro hu
      have := hs.even_generic 0 u x hu
      omega
    · omega
  have step : ∀ n, g (n+1) ≤ g n + 1 := by
    intro n
    apply gain_one hw
    intro a b ap aq bp bq
    obtain ⟨ha, ea⟩ := pick_change T hs ap aq
    obtain ⟨hb, eb⟩ := pick_change T hs bp bq
    cases side
    · exact (T.inj a x b x ha hb (by rw [T.symm a x, T.symm b x, ea, eb])).1
    · exact (T.inj x a x b ha hb (ea.trans eb.symm)).2
  let m := T.maxT + 1
  have hempty : (W.filter (pickWire T x side side (2*m))).length = 0 := by
    apply List.length_eq_zero_iff.mpr
    apply List.filter_eq_nil_iff.mpr
    intro u _
    have := T.time_le_maxT x u
    have := T.time_le_maxT u x
    unfold m
    cases side <;> simp [pickWire, wireAbove] <;> omega
  have hend : h ≤ g m := by
    have he := pick_total T hd side (2*m) (hs.even_generic m)
    unfold g
    cases side <;> simp only [Bool.not_true, Bool.not_false] <;> omega
  obtain ⟨n, hn⟩ := hit_count g h0 step m hend
  have he := pick_total T hd side (2*n) (hs.even_generic n)
  refine ⟨2*n, hs.even_generic n, ?_⟩
  unfold g at hn
  cases side <;> simp only [Bool.not_true, Bool.not_false] at hn <;> omega

/-- Smaller wires persist toward the past above x and toward the future
below x. Larger wires have the opposite persistence. The inequalities
remain strict even at crossings between other wires. -/
theorem deep_split_cut (hspace : T.Spaced) {W : List (Fin N)} {x : Fin N} {h : Nat}
    (hw : W.Pairwise (· < ·)) (_hx : x ∈ W) (hd : IsDeep T W (2 * h) x) (_hh : 1 ≤ h)
    (side : Bool) :
    ∃ (f : Nat) (L R : List (Fin N)), isGenericCut T f ∧
      L.Pairwise (· < ·) ∧ R.Pairwise (· < ·) ∧ h ≤ L.length ∧ h ≤ R.length ∧
      (∀ u ∈ L, u ∈ W ∧ u < x ∧ wireAbove T f x u = side) ∧
      (∀ u ∈ R, u ∈ W ∧ x < u ∧ wireAbove T f x u = side) ∧
      (∀ u ∈ L, ∀ c, (if side then c ≤ f else f ≤ c) →
        (if side then wireAbove T c x u else wireAbove T c u x) = true) ∧
      (∀ u ∈ R, ∀ c, (if side then f ≤ c else c ≤ f) →
        (if side then wireAbove T c x u else wireAbove T c u x) = true) := by
  obtain ⟨f, hf, hl, hr⟩ := balanced_cut T hspace hw hd side
  refine ⟨f, _, _, hf, hw.filter _, hw.filter _, hl, hr, ?_, ?_, ?_, ?_⟩
  · intro u hu
    simpa [pickWire] using List.mem_filter.mp hu
  · intro u hu
    simpa [pickWire] using List.mem_filter.mp hu
  · intro u hu c hc
    obtain ⟨_, hu⟩ := List.mem_filter.mp hu
    have lt : u < x := (of_decide_eq_true hu).1
    have := hf _ _ lt
    cases side <;> simp [pickWire, wireAbove] at hu hc ⊢ <;> omega
  · intro u hu c hc
    obtain ⟨_, hu⟩ := List.mem_filter.mp hu
    have lt : x < u := (of_decide_eq_true hu).1
    have := hf _ _ lt
    cases side <;> simp [pickWire, wireAbove] at hu hc ⊢ <;> omega
end

namespace Shallow

/- Sum over a gap by columns. Each label in the two adjacent groups
contributes its own exceptional gap entries exactly once. -/
private def total {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + total f xs

private theorem total_add {α : Type} (xs : List α) (f g : α → Nat) :
    total (fun x => f x + g x) xs = total f xs + total g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total, ih]; omega

private theorem total_lt {α : Type} (xs : List α) (f : α → Nat) (b : Nat)
    (h : ∀ x ∈ xs, b < f x) : xs.length * (b + 1) ≤ total f xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have := ih fun y hy => h y (List.mem_cons_of_mem x hy)
    have := h x List.mem_cons_self
    simp only [List.length_cons, Nat.succ_mul, total]
    omega

private theorem column_bound {α β : Type} (xs : List α) (gap : List β) (E : α → β → Bool) (d : Nat)
    (h : ∀ x ∈ xs, gap.countP (E x) ≤ d) :
    total (fun p => xs.countP (fun x => E x p)) gap ≤ xs.length * d := by
  induction xs with
  | nil =>
    simp only [List.countP_nil, List.length_nil, Nat.zero_mul]
    clear h
    induction gap with
    | nil => exact Nat.le_refl _
    | cons p ps ih => simpa [total] using ih
  | cons x xs ih =>
    have hxs := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    have eq : total (fun p => if E x p then 1 else 0) gap = gap.countP (E x) := by
      clear h hx hxs ih
      induction gap with
      | nil => rfl
      | cons p ps ih => simp only [total, List.countP_cons, ih, Nat.add_comm]
    simp only [List.countP_cons, total_add, eq, List.length_cons, Nat.succ_mul]
    exact Nat.add_le_add hxs hx

private theorem good_anchor {α : Type} (A B G : List α) (E : α → α → Bool) (d : Nat)
    (hG : 0 < G.length) (hsz : A.length + B.length ≤ 2 * G.length)
    (hA : ∀ a ∈ A, G.countP (E a) ≤ d) (hB : ∀ b ∈ B, G.countP (E b) ≤ d) :
    ∃ p ∈ G, A.countP (fun a => E a p) + B.countP (fun b => E b p) ≤ 2 * d := by
  apply Classical.byContradiction
  intro h
  have hl := total_lt G
    (fun p => A.countP (fun a => E a p) + B.countP (fun b => E b p)) (2 * d)
    (fun p hp => Nat.lt_of_not_ge (fun hn => h ⟨p, hp, hn⟩))
  rw [total_add, Nat.mul_succ] at hl
  have hu := Nat.add_le_add (column_bound A G E d hA) (column_bound B G E d hB)
  rw [← Nat.add_mul] at hu
  have hh := Nat.le_trans hu (Nat.mul_le_mul_right d hsz)
  rw [Nat.mul_comm 2 G.length, Nat.mul_assoc] at hh
  omega

private theorem filter_loss {α : Type} (xs : List α) (f g : α → Bool) :
    xs.length ≤ (xs.filter (fun x => !f x && !g x)).length + xs.countP f + xs.countP g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    cases h : f x <;> cases k : g x <;>
      simp only [List.filter_cons, List.countP_cons, h, k, Bool.not_false, Bool.not_true,
        Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_true, ite_false, List.length_cons] <;>
      omega

private theorem count_split {α : Type} (xs : List α) (f : α → Bool) :
    xs.length = (xs.filter f).length + (xs.filter (fun x => !f x)).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x <;> simp only [List.filter_cons, h, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ite_true, ite_false, List.length_cons] <;> omega

variable {N : Nat} {sg : Signotope3 N}

private def bad (T : CrossingOrder sg) (side : Bool) (τ : Fin N → Nat)
    (x y : Fin N) : Bool :=
  y != x && (wireAbove T (τ x) x y == side)

private def linked (T : CrossingOrder sg) (side : Bool) (τ : Fin N → Nat)
    (x y : Fin N) : Prop :=
  x < y ∧ if side then τ x < T.time x y ∧ T.time x y < τ y
          else τ y < T.time x y ∧ T.time x y < τ x

private theorem link_of_good (T : CrossingOrder sg) (side : Bool) (τ : Fin N → Nat)
    {x y : Fin N} (hxy : x < y)
    (gx : isGenericCut T (τ x)) (gy : isGenericCut T (τ y))
    (hx : bad T side τ x y = false) (hy : bad T side τ y x = false) :
    linked T side τ x y := by
  have hx' := gx x y hxy
  have hy' := gy x y hxy
  have hyx : ¬ y < x := by omega
  have hne : x ≠ y := by omega
  cases side <;> simp [bad, linked, wireAbove, hxy, hyx, hne, Ne.symm hne] at hx hy ⊢ <;> omega

/- For x < y < z the relative order of the two crossings with y forces
the triple sign and puts the xz crossing between them. Iteration along
the alternating group and anchor sequence gives the non-adjacent case. -/
private theorem linked_step (T : CrossingOrder sg) (side : Bool) (τ : Fin N → Nat)
    {x y z : Fin N} (hx : linked T side τ x y) (hy : linked T side τ y z) :
    linked T side τ x z ∧ sg.chi x y z = side := by
  have hxy := hx.1
  have hyz := hy.1
  have hxz : x < z := by omega
  cases hs : sg.chi x y z with
  | false =>
    have ht := T.neg_order hxy hyz hs
    cases side <;> simp [linked, hxy, hyz, hxz] at hx hy ⊢ <;> omega
  | true =>
    have ht := T.pos_order hxy hyz hs
    cases side <;> simp [linked, hxy, hyz, hxz] at hx hy ⊢ <;> omega

private def rowsLinked (T : CrossingOrder sg) (side : Bool) (τ : Fin N → Nat)
    (A B : List (Fin N)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, linked T side τ x y

private theorem count_bad_le {W F : List (Fin N)} (E : Fin N → Bool)
    (hf : F.Pairwise (· < ·)) (hsub : F ⊆ W) (d : Nat) (hb : (W.filter E).length < d) :
    F.countP E ≤ d := by
  rw [List.countP_eq_length_filter]
  have hnd : (F.filter E).Nodup :=
    List.Pairwise.imp (fun h => Fin.ne_of_lt h) (hf.filter _)
  exact Nat.le_trans (hnd.length_le_of_subset (List.filter_subset _ hsub)) (Nat.le_of_lt hb)

/- A gap of 8d labels contains an anchor which is exceptional for at most
2d members of the neighboring groups in total. Its own exceptional set
costs fewer than d more. Each group borders at most two gaps. -/
private theorem trim_pair (T : CrossingOrder sg) (side : Bool) (τ : Fin N → Nat)
    (W : List (Fin N)) (d : Nat) (hd : 0 < d) (A G B : List (Fin N))
    (hszA : A.length = 8 * d) (hszG : G.length = 8 * d) (hszB : B.length ≤ 8 * d)
    (hA : A.Pairwise (· < ·)) (hG : G.Pairwise (· < ·)) (hB : B.Pairwise (· < ·))
    (hAG : ∀ a ∈ A, ∀ p ∈ G, a < p) (hGB : ∀ p ∈ G, ∀ b ∈ B, p < b)
    (hsub : A ++ G ++ B ⊆ W)
    (hbad : ∀ x ∈ A ++ G ++ B, isGenericCut T (τ x) ∧
      (W.filter (bad T side τ x)).length < d) :
    ∃ A' B' : List (Fin N), A' ⊆ A ∧ B' ⊆ B ∧
      A'.Pairwise (· < ·) ∧ B'.Pairwise (· < ·) ∧
      5 * d ≤ A'.length ∧ A'.length ≤ 8 * d ∧ B.length ≤ B'.length + 3 * d ∧
      rowsLinked T side τ A' B' := by
  let E := bad T side τ
  have ma : A ⊆ A ++ G ++ B := fun _ h => by simp [h]
  have mg : G ⊆ A ++ G ++ B := fun _ h => by simp [h]
  have mb : B ⊆ A ++ G ++ B := fun _ h => by simp [h]
  have cg : ∀ x ∈ A ++ G ++ B, G.countP (E x) ≤ d := fun x hx =>
    count_bad_le _ hG (List.Subset.trans mg hsub) _ (hbad x hx).2
  obtain ⟨p, hp, hcost⟩ := good_anchor A B G E d (by omega) (by omega)
    (fun x hx => cg x (ma hx)) (fun x hx => cg x (mb hx))
  have hbp := hbad p (mg hp)
  have ca := count_bad_le (E p) hA (List.Subset.trans ma hsub) _ hbp.2
  have cb := count_bad_le (E p) hB (List.Subset.trans mb hsub) _ hbp.2
  let keep := fun x => !E x p && !E p x
  have la := filter_loss A (fun x => E x p) (E p)
  have lb := filter_loss B (fun x => E x p) (E p)
  have ua := List.length_filter_le keep A
  refine ⟨A.filter keep, B.filter keep, List.filter_sublist.subset,
    List.filter_sublist.subset, hA.filter _, hB.filter _, ?_, ?_, ?_, ?_⟩
  · unfold keep; omega
  · omega
  · unfold keep; omega
  · intro x hx y hy
    simp only [List.mem_filter, keep, Bool.and_eq_true, Bool.not_eq_true'] at hx hy
    have hxp := link_of_good T side τ (hAG x hx.1 p hp) (hbad x (ma hx.1)).1
      hbp.1 hx.2.1 hx.2.2
    have hpy := link_of_good T side τ (hGB p hp y hy.1) hbp.1 (hbad y (mb hy.1)).1
      hy.2.2 hy.2.1
    exact (linked_step T side τ hxp hpy).1

private theorem cut_block {α : Type} (X : List α) (n : Nat) (hn : n ≤ X.length) :
    ∃ A R : List α, X = A ++ R ∧ A.length = n := by
  exact ⟨X.take n, X.drop n, (List.take_append_drop _ _).symm, by simp [Nat.min_eq_left hn]⟩

/- Build the chain from right to left. The first group retains a reserve
for the next gap. Interlacing propagates to every later group by linked_step. -/
private theorem build (T : CrossingOrder sg) (side : Bool) (τ : Fin N → Nat)
    (W : List (Fin N)) (d : Nat) (hd : 0 < d) (k : Nat) (X : List (Fin N))
    (hX : X.Pairwise (· < ·)) (hsub : X ⊆ W)
    (hbad : ∀ x ∈ X, isGenericCut T (τ x) ∧ (W.filter (bad T side τ x)).length < d)
    (hsize : (k * 16 + 8) * d ≤ X.length) :
    ∃ A : List (Fin N), ∃ Ps : List (List (Fin N)),
      Ps.length = k ∧ A ⊆ X ∧ 5 * d ≤ A.length ∧ A.length ≤ 8 * d ∧
      (∀ P ∈ A :: Ps, P.Pairwise (· < ·) ∧ d ≤ P.length) ∧
      (A :: Ps).Pairwise (rowsLinked T side τ) := by
  induction k generalizing X with
  | zero =>
    obtain ⟨A, R, rfl, hA⟩ := cut_block X (8 * d) hsize
    refine ⟨A, [], rfl, fun _ h => by simp [h], by omega, by omega, ?_,
      List.pairwise_singleton _ _⟩
    intro P hp
    obtain rfl := List.mem_singleton.mp hp
    exact ⟨(List.pairwise_append.mp hX).1, by omega⟩
  | succ k ih =>
    have hsize' : 8 * d + 8 * d + (k * 16 + 8) * d ≤ X.length := by
      rw [Nat.succ_mul k 16, Nat.add_mul, Nat.add_mul] at hsize
      rw [Nat.add_mul]
      omega
    obtain ⟨A, R, rfl, hA⟩ := cut_block X (8 * d) (by omega)
    rw [List.length_append] at hsize'
    obtain ⟨G, Y, rfl, hG⟩ := cut_block R (8 * d) (by omega)
    rw [List.length_append] at hsize'
    obtain ⟨pa, pgy, hagy⟩ := List.pairwise_append.mp hX
    obtain ⟨pg, py, hgy⟩ := List.pairwise_append.mp pgy
    have my : Y ⊆ A ++ (G ++ Y) := fun _ h => by simp [h]
    obtain ⟨B, Ps, hp, mb, lb, ub, hw, hl⟩ :=
      ih Y py (List.Subset.trans my hsub) (fun x hx => hbad x (my hx)) (by omega)
    have mall : A ++ G ++ B ⊆ A ++ (G ++ Y) := by
      intro x hx
      simp only [List.mem_append] at hx ⊢
      rcases hx with (ha | hg) | hb
      · exact Or.inl ha
      · exact Or.inr (Or.inl hg)
      · exact Or.inr (Or.inr (mb hb))
    obtain ⟨A', B', ma', mb', pa', pb', la', ua', lb', hab'⟩ :=
      trim_pair T side τ W d hd A G B hA hG ub pa pg (hw B List.mem_cons_self).1
        (fun a ha p hpg => hagy a ha p (List.mem_append_left _ hpg))
        (fun p hpg b hb => hgy p hpg b (mb hb))
        (List.Subset.trans mall hsub) (fun x hx => hbad x (mall hx))
    refine ⟨A', B' :: Ps, by simp [hp], fun _ h => List.mem_append_left _ (ma' h),
      la', ua', ?_, ?_⟩
    · intro P h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨pa', by omega⟩
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨pb', by omega⟩
      · exact hw P (List.mem_cons_of_mem _ h)
    · obtain ⟨hb, hps⟩ := List.pairwise_cons.mp hl
      rw [List.pairwise_cons, List.pairwise_cons]
      refine ⟨?_, fun P h b hb' => hb P h b (mb' hb'), hps⟩
      intro P h
      rcases List.mem_cons.mp h with rfl | h
      · exact hab'
      obtain ⟨b, hb'⟩ := List.length_pos_iff_exists_mem.mp (show 0 < B'.length by omega)
      intro a ha z hz
      exact (linked_step T side τ (hab' a ha b hb') (hb P h b (mb' hb') z hz)).1

private theorem transversal_mem {α : Type} {Ps : List (List α)} {xs : List α}
    (h : IsTransversal Ps xs) (x : α) (hx : x ∈ xs) : ∃ P ∈ Ps, x ∈ P := by
  induction h with
  | nil => cases hx
  | @cons P Qs z zs hz _ ih =>
    rcases List.mem_cons.mp hx with rfl | ht
    · exact ⟨P, List.mem_cons_self, hz⟩
    obtain ⟨Q, hQ, hq⟩ := ih ht
    exact ⟨Q, List.mem_cons_of_mem _ hQ, hq⟩

private theorem transversal_linked (T : CrossingOrder sg) (side : Bool) (τ : Fin N → Nat)
    {Ps : List (List (Fin N))} {xs : List (Fin N)} (h : IsTransversal Ps xs)
    (hp : Ps.Pairwise (rowsLinked T side τ)) : xs.Pairwise (linked T side τ) := by
  induction h with
  | nil => exact .nil
  | cons hx ht ih =>
    obtain ⟨hh, hs⟩ := List.pairwise_cons.mp hp
    rw [List.pairwise_cons]
    refine ⟨?_, ih hs⟩
    intro y hy
    obtain ⟨P, hm, hmem⟩ := transversal_mem ht y hy
    exact hh P hm _ hx y hmem

private theorem consecutive (T : CrossingOrder sg) (side : Bool) (τ : Fin N → Nat) :
    ∀ (xs : List (Fin N)), xs.Pairwise (linked T side τ) → PosFracSignotopes.Base.ConsecConst sg side xs
  | [], _ => trivial
  | [_], _ => trivial
  | [_, _], _ => trivial
  | x :: y :: z :: xs, h => by
    obtain ⟨hx, ht⟩ := List.pairwise_cons.mp h
    have hxy := hx y List.mem_cons_self
    have hyz := (List.pairwise_cons.mp ht).1 z List.mem_cons_self
    exact ⟨(linked_step T side τ hxy hyz).2, consecutive T side τ (y :: z :: xs) ht⟩

private def sparse (T : CrossingOrder sg) (side : Bool) (W : List (Fin N)) (d : Nat)
    (x : Fin N) : Prop :=
  ∃ c, isGenericCut T c ∧
    (W.filter (fun y => y != x && (wireAbove T c x y == side))).length < d

private theorem one_side (T : CrossingOrder sg) (side : Bool) {t s d : Nat}
    (ht : 3 ≤ t) (hs : 1 ≤ s) (hsd : s ≤ d)
    (hc : ¬HasThickCup sg t s) (hn : ¬HasThickCap sg t s)
    (W X : List (Fin N)) (hX : X.Pairwise (· < ·)) (hsub : X ⊆ W)
    (hbad : ∀ x ∈ X, sparse T side W d x) : X.length < 16 * t * d := by
  apply Nat.lt_of_not_ge
  intro hsize
  have hex : ∀ x, ∃ c : Nat, x ∈ X → isGenericCut T c ∧
      (W.filter (fun y => y != x && (wireAbove T c x y == side))).length < d := by
    intro x
    by_cases hx : x ∈ X
    · obtain ⟨c, h⟩ := hbad x hx
      exact ⟨c, fun _ => h⟩
    · exact ⟨0, fun hm => False.elim (hx hm)⟩
  obtain ⟨τ, hτ⟩ := Classical.skolem.mp hex
  have small : (t - 1) * 16 + 8 ≤ 16 * t := by omega
  obtain ⟨A, Ps, hp, _, _, _, hw, hl⟩ :=
    build T side τ W d (by omega) (t - 1) X hX hsub hτ
      (Nat.le_trans (Nat.mul_le_mul_right d small) hsize)
  have hlen : (A :: Ps).length = t := by rw [List.length_cons, hp]; omega
  have hsep : SeparatedParts (A :: Ps) s :=
    ⟨fun P hP => ⟨(hw P hP).1, Nat.le_trans hsd (hw P hP).2⟩,
      List.Pairwise.imp (fun h x hx y hy => (h x hx y hy).1) hl⟩
  have hchain : ∀ xs, IsTransversal (A :: Ps) xs → IsConstChain sg side xs := by
    intro xs hxs
    have hh := transversal_linked T side τ hxs hl
    exact ⟨List.Pairwise.imp (fun h => h.1) hh, consecutive T side τ xs hh⟩
  cases side
  · exact hn ⟨A :: Ps, hlen, hsep, hchain⟩
  · exact hc ⟨A :: Ps, hlen, hsep, hchain⟩

private theorem deep_of_not_sparse (T : CrossingOrder sg) (W : List (Fin N)) (d : Nat)
    (x : Fin N) (ha : ¬sparse T true W d x) (hb : ¬sparse T false W d x) :
    IsDeep T W d x := by
  intro c hg
  constructor
  · apply Nat.le_of_not_lt
    intro hlt
    exact ha ⟨c, hg, by simpa [wiresAboveList] using hlt⟩
  · apply Nat.le_of_not_lt
    intro hlt
    exact hb ⟨c, hg, by simpa [wiresBelowList] using hlt⟩

end Shallow

open Shallow in
/-- A gap anchor only needs to pass the tests of its two neighboring
groups. This yields a bound linear in the number of groups. -/
theorem shallow_bound_linear {N t s d : Nat} {sg : Signotope3 N} (T : CrossingOrder sg)
    (ht : 3 ≤ t) (hs : 1 ≤ s) (hsd : s ≤ d)
    (hc : ¬HasThickCup sg t s) (hn : ¬HasThickCap sg t s)
    (W : List (Fin N)) (hW : W.Pairwise (· < ·)) :
    ∃ S : List (Fin N), S.Pairwise (· < ·) ∧ (∀ y ∈ S, y ∈ W) ∧
      (∀ y ∈ S, IsDeep T W d y) ∧ W.length < S.length + 32 * t * d := by
  classical
  let f := fun x => decide (sparse T true W d x)
  let g := fun x => decide (sparse T false W d x)
  let V := W.filter (fun x => !f x)
  let S := V.filter (fun x => !g x)
  have hv : V ⊆ W := List.filter_sublist.subset
  have pv : V.Pairwise (· < ·) := hW.filter _
  have ha := one_side T true ht hs hsd hc hn W (W.filter f) (hW.filter _)
    List.filter_sublist.subset (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
  have hb := one_side T false ht hs hsd hc hn W (V.filter g) (pv.filter _)
    (List.Subset.trans List.filter_sublist.subset hv)
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
  refine ⟨S, pv.filter _, fun _ h => hv (List.mem_filter.mp h).1, ?_, ?_⟩
  · intro x hx
    simp only [S, V, g, f, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hx
    exact deep_of_not_sparse T W d x hx.1.2 hx.2
  · have lW : W.length = (W.filter f).length + V.length := count_split W f
    have lV : V.length = (V.filter g).length + S.length := count_split V g
    rw [Nat.mul_assoc] at ha hb ⊢
    omega

/-- Fewer than 32 t² d labels must be discarded to obtain d-deep labels. -/
theorem shallow_bound {N t s d : Nat} {sg : Signotope3 N} (T : CrossingOrder sg)
    (ht : 3 ≤ t) (hs : 1 ≤ s) (hsd : s ≤ d)
    (hc : ¬HasThickCup sg t s) (hn : ¬HasThickCap sg t s)
    (W : List (Fin N)) (hW : W.Pairwise (· < ·)) :
    ∃ S : List (Fin N), S.Pairwise (· < ·) ∧ (∀ y ∈ S, y ∈ W) ∧
      (∀ y ∈ S, IsDeep T W d y) ∧ W.length < S.length + 32 * t * t * d := by
  obtain ⟨S, hp, hm, hd, hl⟩ := shallow_bound_linear T ht hs hsd hc hn W hW
  have hmul : 32 * t ≤ 32 * t * t := Nat.le_mul_of_pos_right _ (by omega)
  exact ⟨S, hp, hm, hd, Nat.lt_of_lt_of_le hl
    (Nat.add_le_add_left (Nat.mul_le_mul_right d hmul) _)⟩


/-- Count group labels deleted by at least one anchor in either direction. -/
def gapDeletionCount {N : Nat} (E : Fin N → Fin N → Bool) (G ps : List (Fin N)) : Nat :=
  G.countP (fun y => ps.any (E y) || ps.any (fun p => E p y))

namespace Shallow

private theorem total_mono {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : total f xs ≤ total g xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (h x List.mem_cons_self) (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

private theorem union_count {α : Type} (xs : List α) (p q : α → Bool) :
    xs.countP (fun x => p x || q x) ≤ xs.countP p + xs.countP q := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    cases h : p x <;> cases k : q x <;> simp only [List.countP_cons, h, k,
      Bool.false_or, Bool.true_or, Bool.false_eq_true, ite_true, ite_false] <;> omega

private theorem cover_bound {α β : Type} (as : List α) (bs : List β)
    (p : β → Bool) (R : α → β → Bool) (d : Nat)
    (h : ∀ a ∈ as, bs.countP (R a) ≤ d)
    (hp : ∀ b ∈ bs, p b = true → ∃ a ∈ as, R a b = true) :
    bs.countP p ≤ as.length * d := by
  apply Nat.le_trans _ (column_bound as bs R d h)
  clear h
  induction bs with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    have he := ih (fun y hy => hp y (List.mem_cons_of_mem _ hy))
    have hh : (if p b then 1 else 0) ≤ as.countP (fun a => R a b) := by
      split
      · exact List.countP_pos_iff.mpr (hp b List.mem_cons_self ‹p b = true›)
      · exact Nat.zero_le _
    rw [List.countP_cons, Nat.add_comm, total]
    exact Nat.add_le_add hh he

private theorem total_const {α : Type} (xs : List α) (n : Nat) :
    total (fun _ => n) xs = xs.length * n := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [total, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem sum_total {α : Type} (xs : List α) (f : α → Nat) :
    (xs.map f).sum = total f xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, List.sum_cons, ih, total]

end Shallow

open Shallow in
/-- Integer double count over a list of anchor tuples. For gap size m
and m*r tuples, each possible anchor occurs in at most r of them.
The application has m = 8*t*d and t groups of size m. -/
theorem gap_tuple_deletion_bound {N t d m r : Nat}
    (E : Fin N → Fin N → Bool) (W G : List (Fin N)) (Ω : List (List (Fin N)))
    (ht : 1 ≤ t) (hd : 1 ≤ d) (hG : G.length ≤ t*m)
    (hsize : Ω.length = m*r) (hne : 0 < Ω.length)
    (hp : ∀ ps ∈ Ω, ps ⊆ W ∧ ps.length ≤ t-1)
    (hfreq : ∀ p ∈ W, Ω.countP (fun ps => ps.contains p) ≤ r)
    (hrow : ∀ y ∈ G, W.countP (E y) ≤ d)
    (hcol : ∀ p ∈ W, G.countP (E p) ≤ d) :
    (Ω.map (gapDeletionCount E G)).sum < 2*t*d*Ω.length ∧
    ∃ ps ∈ Ω, gapDeletionCount E G ps < 2*t*d := by
  let hit := fun y (ps : List (Fin N)) => ps.any (E y)
  have row : ∀ y ∈ G, Ω.countP (hit y) ≤ d*r := by
    intro y hy
    have hl := hrow y hy
    rw [List.countP_eq_length_filter] at hl
    apply Nat.le_trans _ (Nat.mul_le_mul_right r hl)
    apply cover_bound _ _ _ (fun p ps => ps.contains p) _
      (fun p h => hfreq p (List.mem_filter.mp h).1)
    intro ps hm he
    obtain ⟨p, hpp, he'⟩ := List.any_eq_true.mp he
    exact ⟨p, List.mem_filter.mpr ⟨(hp ps hm).1 hpp, he'⟩, List.contains_iff_mem.mpr hpp⟩
  let f := fun ps => G.countP (fun y => hit y ps)
  have bound₁ : total f Ω ≤ t*d*Ω.length := by
    have h := Nat.le_trans (column_bound G Ω hit (d*r) row) (Nat.mul_le_mul_right (d*r) hG)
    rw [hsize]
    exact Nat.le_trans h (Nat.le_of_eq (by ac_rfl))
  have bound₂ : total (gapDeletionCount E G) Ω ≤ total (fun ps => f ps + (t-1)*d) Ω := by
    apply total_mono
    intro ps hps
    apply Nat.le_trans (union_count G (fun y => hit y ps) (fun y => ps.any (fun p => E p y)))
    apply Nat.add_le_add_left
    apply Nat.le_trans _ (Nat.mul_le_mul_right d (hp ps hps).2)
    exact cover_bound ps G _ E d (fun p h => hcol p ((hp ps hps).1 h))
      (fun _ _ he => List.any_eq_true.mp he)
  rw [total_add, total_const, Nat.mul_comm Ω.length] at bound₂
  have hs : total (gapDeletionCount E G) Ω < 2*t*d*Ω.length := by
    have strict := Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_right (show t-1 < t by omega) hd) hne
    rw [Nat.mul_assoc 2 t d, Nat.mul_assoc 2 (t*d) Ω.length]
    omega
  refine ⟨by rw [sum_total]; exact hs, ?_⟩
  apply Classical.byContradiction
  intro hn
  have hpos : 1 ≤ 2*t*d := Nat.mul_pos (Nat.mul_pos (by decide) ht) hd
  have hlo := total_lt Ω (gapDeletionCount E G) (2*t*d-1) (by
    intro ps hps
    have h := Nat.le_of_not_lt (fun hh => hn ⟨ps, hps, hh⟩)
    omega)
  rw [Nat.sub_add_cancel hpos, Nat.mul_comm] at hlo
  omega

/-- Filter form of the shallow bound, using the finite depth test. -/
theorem shallow_bound_filter {N t s d : Nat} {sg : Signotope3 N} (T : CrossingOrder sg)
    (ht : 3 ≤ t) (hs : 1 ≤ s) (hsd : s ≤ d)
    (hc : ¬HasThickCup sg t s) (hn : ¬HasThickCap sg t s)
    (W : List (Fin N)) (hW : W.Pairwise (· < ·)) :
    (W.filter (fun y => decide (¬IsDeep T W d y))).length < 32 * t * t * d := by
  obtain ⟨S, hp, hm, hd, hl⟩ := shallow_bound T ht hs hsd hc hn W hW
  let p := fun y => decide (¬IsDeep T W d y)
  have hs' : S ⊆ W.filter (fun y => !p y) := by
    intro y hy
    exact List.mem_filter.mpr ⟨hm y hy, by simp [p, hd y hy]⟩
  have hnd : S.Nodup := hp.imp (fun h => Fin.ne_of_lt h)
  have := hnd.length_le_of_subset hs'
  have := Shallow.count_split W p
  change (W.filter p).length < _
  omega
section
variable {N : Nat} {sg : Signotope3 N} (T : CrossingOrder sg)

private def testSide {N : Nat} {sg : Signotope3 N} (T : CrossingOrder sg)
    (c : Nat) (b : Bool) (x y : Fin N) : Prop :=
  (if b then wireAbove T c x y else wireAbove T c y x) = true

private theorem testSide_trans {c : Nat} {b : Bool} {x y z : Fin N}
    (hxy : testSide T c b x y) (hyz : testSide T c b y z) :
    testSide T c b x z := by
  cases b
  · exact wireAbove_trans T hyz hxy
  · exact wireAbove_trans T hxy hyz

private theorem chiAlt_iff_testSide {a b u : Fin N} (hab : a < b) (hua : u ≠ a) (hub : u ≠ b)
    (val : Bool) : chiAlt sg a b u = val ↔ testSide T (T.time a b) val u a := by
  rcases (show u < a ∨ (a < u ∧ u < b) ∨ b < u by omega) with h | ⟨h1,h2⟩ | h
  · have h1 : ¬ b < u := by omega
    have h2 : ¬ a < u := by omega
    cases e : sg.chi u a b
    · have ⟨_, h3⟩ := T.neg_order h hab e
      have h4 := (T.neg_order h hab e).1
      cases val <;> simp [chiAlt, hab, h, h1, h2, e, testSide, wireAbove] <;> omega
    · have ⟨h3, h4⟩ := T.pos_order h hab e
      cases val <;> simp [chiAlt, hab, h, h1, h2, e, testSide, wireAbove] <;> omega
  · have h3 : ¬ b < u := by omega
    have h4 : ¬ u < a := by omega
    cases e : sg.chi a u b
    · have ⟨_, h5⟩ := T.neg_order h1 h2 e
      cases val <;> simp [chiAlt, hab, h1, h3, h4, e, testSide, wireAbove] <;> omega
    · have ⟨h5, _⟩ := T.pos_order h1 h2 e
      cases val <;> simp [chiAlt, hab, h1, h3, h4, e, testSide, wireAbove] <;> omega
  · have h1 : a < u := by omega
    have h2 : ¬ u < a := by omega
    cases e : sg.chi a b u
    · have ⟨_, h3⟩ := T.neg_order hab h e
      cases val <;> simp [chiAlt, hab, h, h1, h2, e, testSide, wireAbove] <;> omega
    · have ⟨h3, _⟩ := T.pos_order hab h e
      cases val <;> simp [chiAlt, hab, h, h1, h2, e, testSide, wireAbove] <;> omega

private theorem halfChoice {α : Type} (xs : List α) (p : α → Bool) :
    ∃ b : Bool, xs.length ≤ 2 * (xs.filter fun x => p x == b).length := by
  have eq := Shallow.count_split xs p
  by_cases h : xs.length ≤ 2 * (xs.filter p).length
  · exact ⟨true, by simpa using h⟩
  · exact ⟨false, by simp; omega⟩

private theorem extremalInList {α : Type} (r : α → α → Prop)
    (tot : ∀ a b, r a b ∨ r b a) (tr : ∀ a b c, r a b → r b c → r a c)
    (xs : List α) (hne : xs ≠ []) : ∃ m ∈ xs, ∀ a ∈ xs, r a m := by
  induction xs with
  | nil => exact False.elim (hne rfl)
  | cons x xs ih =>
    have rflx : r x x := (tot x x).elim id id
    by_cases hnil : xs = []
    · subst xs
      exact ⟨x, by simp, by simpa using rflx⟩
    obtain ⟨m, hm, hall⟩ := ih hnil
    rcases tot x m with h | h
    · refine ⟨m, List.mem_cons_of_mem _ hm, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact h
      · exact hall a ha
    · refine ⟨x, List.mem_cons_self, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact rflx
      · exact tr a m x (hall a ha) h

private theorem testSide_total {f : Nat} (hf : isGenericCut T f)
    (b : Bool) (x y : Fin N) :
    x = y ∨ testSide T f b x y ∨ testSide T f b y x := by
  by_cases hxy : x < y
  · have hne := hf x y hxy
    cases b <;> simp only [testSide, wireAbove, decide_eq_true_eq, ite_true, Bool.false_eq_true,
      ite_false] <;> omega
  by_cases hyx : y < x
  · have hne := hf y x hyx
    cases b <;> simp only [testSide, wireAbove, decide_eq_true_eq, ite_true, Bool.false_eq_true,
      ite_false] <;> omega
  exact Or.inl (by omega)

/- Keep half of A agreeing on which side of each member contains half
of B. The extremal retained member gives one common half of B. -/
private theorem separate_halves {f : Nat} (hf : isGenericCut T f) (A B : List (Fin N))
    (hab : ∀ a ∈ A, ∀ b ∈ B, a < b) :
    ∃ A' B' : List (Fin N), A'.Sublist A ∧ B'.Sublist B ∧
      A.length ≤ 2 * A'.length ∧ B.length ≤ 2 * B'.length ∧
      ((∀ a ∈ A', ∀ b ∈ B', T.time a b ≤ f) ∨ (∀ a ∈ A', ∀ b ∈ B', f ≤ T.time a b)) := by
  by_cases hnil : A = []
  · subst A
    exact ⟨[], B, .refl _, .refl _, by simp, by omega, Or.inl (by simp)⟩
  let p := fun a => wireAbove T f a
  let g := fun a => decide (B.length ≤ 2 * (B.filter (p a)).length)
  obtain ⟨v, hav⟩ := halfChoice A g
  let A' := A.filter (fun a => g a == v)
  have ha' : A' ≠ [] := List.length_pos_iff.mp (by
    have := List.length_pos_iff.mpr hnil
    change A.length ≤ 2 * A'.length at hav
    omega)
  let r := fun x y => x = y ∨ testSide T f v x y
  have htot : ∀ x y, r x y ∨ r y x := by
    intro x y
    rcases testSide_total T hf v x y with h | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · exact .inr (.inr h)
  have htr : ∀ x y z, r x y → r y z → r x z := by
    rintro x y z (rfl | h) (rfl | k)
    · exact Or.inl rfl
    · exact Or.inr k
    · exact Or.inr h
    · exact Or.inr (testSide_trans T h k)
  obtain ⟨m, hm, hma⟩ := extremalInList r htot htr A' ha'
  obtain ⟨hmA, hmv⟩ := List.mem_filter.mp hm
  have hg : g m = v := beq_iff_eq.mp hmv
  let B' := B.filter (fun b => p m b == v)
  have hb' : B.length ≤ 2 * B'.length := by
    have he := Shallow.count_split B (p m)
    cases v
    · simp [g] at hg
      simp [B']
      omega
    · simpa [B'] using (of_decide_eq_true hg)
  have hside : ∀ a ∈ A', ∀ b ∈ B', testSide T f v a b := by
    intro a ha b hb
    obtain ⟨hbB, hbv⟩ := List.mem_filter.mp hb
    have hp : wireAbove T f m b = v := beq_iff_eq.mp hbv
    have hmb : testSide T f v m b := by
      have hlt := hab m hmA b hbB
      have hne := hf m b hlt
      cases v
      · simp only [wireAbove, decide_eq_false_iff_not] at hp
        change wireAbove T f b m = true
        simp only [wireAbove, decide_eq_true_eq]
        omega
      · exact hp
    rcases hma a ha with rfl | h
    · exact hmb
    · exact testSide_trans T h hmb
  refine ⟨A', B', List.filter_sublist, List.filter_sublist, hav, hb', ?_⟩
  cases v
  · right
    intro a ha b hb
    have hlt := hab a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1
    have h := hside a ha b hb
    change wireAbove T f b a = true at h
    simp only [wireAbove, decide_eq_true_eq] at h
    omega
  · left
    intro a ha b hb
    have hlt := hab a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1
    have h := hside a ha b hb
    change wireAbove T f a b = true at h
    simp only [wireAbove, decide_eq_true_eq] at h
    omega

private theorem persistent_sets (hspace : T.Spaced) {W : List (Fin N)} {x : Fin N} {h : Nat}
    (hw : W.Pairwise (· < ·)) (hx : x ∈ W) (hd : IsDeep T W (2 * h) x)
    (hh : 1 ≤ h) (val : Bool) :
    ∃ (f : Nat) (E L : List (Fin N)), isGenericCut T f ∧
      E ⊆ W ∧ E.Pairwise (· < ·) ∧ h ≤ E.length ∧
      L ⊆ W ∧ L.Pairwise (· < ·) ∧ h ≤ L.length ∧
      ((∀ u ∈ E, u < x) ∨ (∀ u ∈ E, x < u)) ∧
      ((∀ u ∈ L, u < x) ∨ (∀ u ∈ L, x < u)) ∧
      (∀ u ∈ E, ∀ c ≤ f, testSide T c val u x) ∧
      (∀ u ∈ L, ∀ c ≥ f, testSide T c val u x) := by
  obtain ⟨f, A, B, hf, hA, hB, ha, hb, ham, hbm, hap, hbp⟩ :=
    deep_split_cut T hspace hw hx hd hh (!val)
  have sa : A ⊆ W := fun {a} h => (ham a h).1
  have sb : B ⊆ W := fun {b} h => (hbm b h).1
  have ha' : ∀ u ∈ A, u < x := fun u h => (ham u h).2.1
  have hb' : ∀ u ∈ B, x < u := fun u h => (hbm u h).2.1
  cases val
  · exact ⟨f, A, B, hf, sa, hA, ha, sb, hB, hb, Or.inl ha', Or.inr hb', hap, hbp⟩
  · exact ⟨f, B, A, hf, sb, hB, hb, sa, hA, ha, Or.inr hb', Or.inl ha', hbp, hap⟩

private theorem chiAlt_of_testSide {a b u : Fin N} {val : Bool} (hab : a < b)
    (hs : testSide T (T.time a b) val u a) :
    u ≠ a ∧ u ≠ b ∧ chiAlt sg a b u = val := by
  have hua : u ≠ a := by
    intro e
    subst u
    cases val <;> simp [testSide, wireAbove] at hs
  have hub : u ≠ b := by
    intro e
    subst u
    have hba : ¬ b < a := by omega
    cases val <;> simp [testSide, wireAbove, hba] at hs
  exact ⟨hua, hub, (chiAlt_iff_testSide T hab hua hub val).mpr hs⟩

private theorem replace_ordered (hspace : T.Spaced)
    {W A B : List (Fin N)} {x : Fin N} {h : Nat} {val : Bool}
    (hw : W.Pairwise (· < ·)) (hx : x ∈ W) (hd : IsDeep T W (2 * h) x)
    (hh : 1 ≤ h) (hab : ∀ a ∈ A, ∀ b ∈ B, a < b)
    (hxa : ∀ a ∈ A, x ≠ a) (hxb : ∀ b ∈ B, x ≠ b)
    (hs : ∀ a ∈ A, ∀ b ∈ B, chiAlt sg a b x = val) :
    ∃ A' B' U : List (Fin N), A'.Sublist A ∧ B'.Sublist B ∧ U ⊆ W ∧
      U.Pairwise (· < ·) ∧ A.length ≤ 2 * A'.length ∧ B.length ≤ 2 * B'.length ∧
      h ≤ U.length ∧ ((∀ u ∈ U, u < x) ∨ (∀ u ∈ U, x < u)) ∧
      ∀ u ∈ U, ∀ a ∈ A', ∀ b ∈ B',
        u ≠ a ∧ u ≠ b ∧ chiAlt sg a b u = val := by
  obtain ⟨f, E, L, hf, se, pe, he, sl, pl, hl, es, ls, ep, lp⟩ :=
    persistent_sets T hspace hw hx hd hh val
  obtain ⟨A', B', sa, sb, ha, hb, hp⟩ := separate_halves T hf A B hab
  have pass : ∀ u, ∀ a ∈ A', ∀ b ∈ B',
      testSide T (T.time a b) val u x → u ≠ a ∧ u ≠ b ∧ chiAlt sg a b u = val := by
    intro u a ha' b hb' hux
    have ma := sa.subset ha'
    have mb := sb.subset hb'
    have hlt := hab a ma b mb
    exact chiAlt_of_testSide T hlt (testSide_trans T hux
      ((chiAlt_iff_testSide T hlt (hxa a ma) (hxb b mb) val).mp (hs a ma b mb)))
  rcases hp with hle | hge
  · exact ⟨A', B', E, sa, sb, se, pe, ha, hb, he, es,
      fun u hu a ha' b hb' => pass u a ha' b hb' (ep u hu _ (hle a ha' b hb'))⟩
  · exact ⟨A', B', L, sa, sb, sl, pl, ha, hb, hl, ls,
      fun u hu a ha' b hb' => pass u a ha' b hb' (lp u hu _ (hge a ha' b hb'))⟩

/-- A uniform sign against two separated parts survives replacing the deep point.
The ambient list may overlap either part, provided the original point is distinct. -/
theorem replace_deep_point_one_side (hspace : T.Spaced)
    {W A B : List (Fin N)} {x : Fin N} {h : Nat} {val : Bool}
    (hw : W.Pairwise (· < ·)) (ha : A.Pairwise (· < ·)) (hb : B.Pairwise (· < ·))
    (hx : x ∈ W) (hd : IsDeep T W (2 * h) x) (hh : 1 ≤ h)
    (hab : (∀ a ∈ A, ∀ b ∈ B, a < b) ∨ (∀ a ∈ A, ∀ b ∈ B, b < a))
    (hxa : ∀ a ∈ A, x ≠ a) (hxb : ∀ b ∈ B, x ≠ b)
    (hs : ∀ a ∈ A, ∀ b ∈ B, chiAlt sg a b x = val) :
    ∃ A' B' U : List (Fin N), A' ⊆ A ∧ B' ⊆ B ∧ U ⊆ W ∧
      A'.Pairwise (· < ·) ∧ B'.Pairwise (· < ·) ∧ U.Pairwise (· < ·) ∧
      A.length ≤ 2 * A'.length ∧ B.length ≤ 2 * B'.length ∧ h ≤ U.length ∧
      ((∀ u ∈ U, u < x) ∨ (∀ u ∈ U, x < u)) ∧
      ∀ u ∈ U, ∀ a ∈ A', ∀ b ∈ B', chiAlt sg a b u = val := by
  rcases hab with hlt | hgt
  · obtain ⟨A', B', U, sa, sb, su, pu, la, lb, lu, hside, hu⟩ :=
      replace_ordered T hspace hw hx hd hh hlt hxa hxb hs
    exact ⟨A', B', U, sa.subset, sb.subset, su, ha.sublist sa, hb.sublist sb, pu,
      la, lb, lu, hside, fun u mu a ma b mb => (hu u mu a ma b mb).2.2⟩
  · have hneg : ∀ b ∈ B, ∀ a ∈ A, chiAlt sg b a x = !val := by
      intro b mb a ma
      rw [chiAlt_swap12 sg (Fin.ne_of_lt (hgt a ma b mb)).symm
        (hxa a ma).symm (hxb b mb).symm, hs a ma b mb]
    obtain ⟨B', A', U, sb, sa, su, pu, lb, la, lu, hside, hu⟩ :=
      replace_ordered T hspace hw hx hd hh (fun b mb a ma => hgt a ma b mb) hxb hxa hneg
    refine ⟨A', B', U, sa.subset, sb.subset, su, ha.sublist sa, hb.sublist sb, pu,
      la, lb, lu, hside, ?_⟩
    intro u mu a ma b mb
    have hlt := hgt a (sa.subset ma) b (sb.subset mb)
    obtain ⟨hub, hua, hsg⟩ := hu u mu b mb a ma
    rw [chiAlt_swap12 sg (Fin.ne_of_lt hlt) hub.symm hua.symm, hsg, Bool.not_not]

/-- Replace x by a subset of W while retaining at least half of each
of the two test parts. -/
theorem replace_deep_point (hspace : T.Spaced)
    {W A B : List (Fin N)} {x : Fin N} {h : Nat} {val : Bool}
    (hw : W.Pairwise (· < ·)) (ha : A.Pairwise (· < ·)) (hb : B.Pairwise (· < ·))
    (hx : x ∈ W) (hd : IsDeep T W (2 * h) x) (hh : 1 ≤ h)
    (hab : (∀ a ∈ A, ∀ b ∈ B, a < b) ∨ (∀ a ∈ A, ∀ b ∈ B, b < a))
    (hxa : ∀ a ∈ A, x ≠ a) (hxb : ∀ b ∈ B, x ≠ b)
    (hs : ∀ a ∈ A, ∀ b ∈ B, chiAlt sg a b x = val) :
    ∃ A' B' U : List (Fin N), A' ⊆ A ∧ B' ⊆ B ∧ U ⊆ W ∧
      A'.Pairwise (· < ·) ∧ B'.Pairwise (· < ·) ∧ U.Pairwise (· < ·) ∧
      A.length ≤ 2 * A'.length ∧ B.length ≤ 2 * B'.length ∧ h ≤ U.length ∧
      ∀ u ∈ U, ∀ a ∈ A', ∀ b ∈ B', chiAlt sg a b u = val := by
  obtain ⟨A', B', U, sa, sb, su, pa, pb, pu, la, lb, lu, _, hu⟩ :=
    replace_deep_point_one_side T hspace hw ha hb hx hd hh hab hxa hxb hs
  exact ⟨A', B', U, sa, sb, su, pa, pb, pu, la, lb, lu, hu⟩

private theorem retain_half_tests (hspace : T.Spaced)
    {W P : List (Fin N)} {x : Fin N} {h : Nat}
    (hw : W.Pairwise (· < ·)) (hp : P.Pairwise (· < ·)) (hx : x ∈ W)
    (hd : IsDeep T W (2 * h) x) (hh : 1 ≤ h) (val : Bool) (e : Fin N → Nat) :
    ∃ P' U : List (Fin N), P' ⊆ P ∧ U ⊆ W ∧
      P'.Pairwise (· < ·) ∧ U.Pairwise (· < ·) ∧
      P.length ≤ 2 * P'.length ∧ h ≤ U.length ∧
      ∀ u ∈ U, ∀ p ∈ P', testSide T (e p) val u x := by
  obtain ⟨f, E, L, _, se, pe, he, sl, pl, hl, _, _, ep, lp⟩ :=
    persistent_sets T hspace hw hx hd hh val
  let g := fun p => decide (e p ≤ f)
  obtain ⟨b,hb⟩ := halfChoice P g
  let P' := P.filter fun p => g p == b
  have sp : P' ⊆ P := List.filter_sublist.subset
  have pp : P'.Pairwise (· < ·) := hp.filter _
  cases b
  · refine ⟨P', L, sp, sl, pp, pl, hb, hl, ?_⟩
    intro u hu p hp'
    have hle := (List.mem_filter.mp hp').2
    simp [g] at hle
    exact lp u hu _ (Nat.le_of_lt hle)
  · refine ⟨P', E, sp, se, pp, pe, hb, he, ?_⟩
    intro u hu p hp'
    have hle := (List.mem_filter.mp hp').2
    simp [g] at hle
    exact ep u hu _ hle

private theorem maximum_test_times {S : List (Fin N)} (hne : S ≠ []) :
    ∃ e : Fin N → Nat, ∀ q,
      (∃ z ∈ S, e q = T.time q z) ∧ (∀ z ∈ S, T.time q z ≤ e q) := by
  let mx := fun q : Fin N => extremalInList (fun a b => T.time q a ≤ T.time q b)
    (fun a b => Nat.le_total _ _) (fun _ _ _ => Nat.le_trans) S hne
  exact ⟨fun q => T.time q (Classical.choose (mx q)), fun q =>
    ⟨⟨_, (Classical.choose_spec (mx q)).1, rfl⟩, (Classical.choose_spec (mx q)).2⟩⟩

/-- Keeping the whole left part uses the latest crossing against each middle label. -/
theorem extreme_test_left (hspace : T.Spaced)
    {R P W : List (Fin N)} {x : Fin N} {h : Nat}
    (_hr : R.Pairwise (· < ·)) (hp : P.Pairwise (· < ·)) (hw : W.Pairwise (· < ·))
    (hrp : ∀ r ∈ R, ∀ p ∈ P, r < p) (hpw : ∀ p ∈ P, ∀ w ∈ W, p < w)
    (hx : x ∈ W) (hd : IsDeep T W (2 * h) x) (hh : 1 ≤ h)
    (hne : R ≠ []) (hs : ∀ r ∈ R, ∀ p ∈ P, sg.chi r p x = true) :
    ∃ P' U : List (Fin N), P' ⊆ P ∧ U ⊆ W ∧
      P'.Pairwise (· < ·) ∧ U.Pairwise (· < ·) ∧
      P.length ≤ 2 * P'.length ∧ h ≤ U.length ∧
      ∀ r ∈ R, ∀ p ∈ P', ∀ u ∈ U, sg.chi r p u = true := by
  obtain ⟨e, he⟩ := maximum_test_times T hne
  obtain ⟨P', U, sp, su, pp, pu, lp, lu, hu⟩ :=
    retain_half_tests T hspace hw hp hx hd hh true e
  refine ⟨P', U, sp, su, pp, pu, lp, lu, ?_⟩
  intro r mr p mp u mu
  have mp' := sp mp
  have hpx := hpw p mp' x hx
  have hpu := hpw p mp' u (su mu)
  obtain ⟨m, mm, hm⟩ := (he p).1
  rw [T.symm p m] at hm
  have hxe : wireAbove T (e p) x p = true := by
    have ⟨h1,h2⟩ := T.pos_order (hrp m mm p mp') hpx (hs m mm p mp')
    simp only [wireAbove, decide_eq_true_eq]
    omega
  have hue := wireAbove_trans T (hu u mu p mp) hxe
  have hle := (he p).2 r mr
  rw [T.symm p r] at hle
  cases hsg : sg.chi r p u
  · have ⟨h1,h2⟩ := T.neg_order (hrp r mr p mp') hpu hsg
    simp only [wireAbove, decide_eq_true_eq] at hue
    omega
  · rfl

/-- The latest right test is attained on S. Its strict side conclusion holds
even if W extends into or past the two tested parts. -/
theorem extreme_test_right (hspace : T.Spaced)
    {Q S W : List (Fin N)} {x : Fin N} {h : Nat}
    (hq : Q.Pairwise (· < ·)) (_hs : S.Pairwise (· < ·)) (hw : W.Pairwise (· < ·))
    (hxq : ∀ q ∈ Q, x < q) (hqs : ∀ q ∈ Q, ∀ z ∈ S, q < z)
    (hx : x ∈ W) (hd : IsDeep T W (2 * h) x) (hh : 1 ≤ h)
    (hne : S ≠ []) (hsg : ∀ q ∈ Q, ∀ z ∈ S, sg.chi x q z = false) :
    ∃ (e : Fin N → Nat) (Q' U : List (Fin N)),
      (∀ q, (∃ z ∈ S, e q = T.time q z) ∧ (∀ z ∈ S, T.time q z ≤ e q)) ∧
      Q' ⊆ Q ∧ U ⊆ W ∧ Q'.Pairwise (· < ·) ∧ U.Pairwise (· < ·) ∧
      Q.length ≤ 2 * Q'.length ∧ h ≤ U.length ∧
      (∀ u ∈ U, ∀ q ∈ Q', wireAbove T (e q) q u = true) ∧
      (∀ u ∈ U, ∀ q ∈ Q', u < q → ∀ z ∈ S, sg.chi u q z = false) := by
  obtain ⟨e, he⟩ := maximum_test_times T hne
  obtain ⟨Q', U, sq, su, pq, pu, lq, lu, hu⟩ :=
    retain_half_tests T hspace hw hq hx hd hh false e
  have hside : ∀ u ∈ U, ∀ q ∈ Q', wireAbove T (e q) q u = true := by
    intro u mu q mq
    have mq' := sq mq
    obtain ⟨m, mm, hm⟩ := (he q).1
    have hxe : wireAbove T (e q) q x = true := by
      have ⟨h1,h2⟩ := T.neg_order (hxq q mq') (hqs q mq' m mm) (hsg q mq' m mm)
      exact decide_eq_true (.inl ⟨hxq q mq', by omega⟩)
    exact wireAbove_trans T hxe (hu u mu q mq)
  refine ⟨e, Q', U, he, sq, su, pq, pu, lq, lu, hside, ?_⟩
  intro u mu q mq huq z mz
  have hzu := hside u mu q mq
  have hle := (he q).2 z mz
  cases hh' : sg.chi u q z
  · rfl
  · have ⟨h1,h2⟩ := T.pos_order huq (hqs q (sq mq) z mz) hh'
    simp only [wireAbove, decide_eq_true_eq] at hzu
    omega

/-- If the entire deep set precedes Q, all retained wires precede every
member of Q and satisfy the negative tests without an extra inequality. -/
theorem extreme_test_right_ordered (hspace : T.Spaced)
    {Q S W : List (Fin N)} {x : Fin N} {h : Nat}
    (hq : Q.Pairwise (· < ·)) (hs : S.Pairwise (· < ·)) (hw : W.Pairwise (· < ·))
    (hwq : ∀ u ∈ W, ∀ q ∈ Q, u < q) (hqs : ∀ q ∈ Q, ∀ z ∈ S, q < z)
    (hx : x ∈ W) (hd : IsDeep T W (2 * h) x) (hh : 1 ≤ h)
    (hne : S ≠ []) (hsg : ∀ q ∈ Q, ∀ z ∈ S, sg.chi x q z = false) :
    ∃ (e : Fin N → Nat) (Q' U : List (Fin N)),
      (∀ q, (∃ z ∈ S, e q = T.time q z) ∧ (∀ z ∈ S, T.time q z ≤ e q)) ∧
      Q' ⊆ Q ∧ U ⊆ W ∧ Q'.Pairwise (· < ·) ∧ U.Pairwise (· < ·) ∧
      Q.length ≤ 2 * Q'.length ∧ h ≤ U.length ∧
      (∀ u ∈ U, ∀ q ∈ Q, u < q) ∧
      (∀ u ∈ U, ∀ q ∈ Q', wireAbove T (e q) q u = true) ∧
      (∀ u ∈ U, ∀ q ∈ Q', ∀ z ∈ S, sg.chi u q z = false) := by
  obtain ⟨e, Q', U, he, sq, su, pq, pu, lq, lu, hside, hsign⟩ :=
    extreme_test_right T hspace hq hs hw (hwq x hx) hqs hx hd hh hne hsg
  exact ⟨e, Q', U, he, sq, su, pq, pu, lq, lu, fun u hu => hwq u (su hu), hside,
    fun u hu q hq' => hsign u hu q hq' (hwq u (su hu) q (sq hq'))⟩

end

/-! ## Counterexamples for the unrestricted natural-cut statements -/

namespace DenseExample

/- Insert every new label before the old pairs in decreasing order of
its partner, except for label 6, which is inserted last in increasing
order. The 55 exchanges occupy 1 through 55 with no gaps. -/
private def offset (j : Fin 11) : Nat :=
  match j.val with
  | 10 => 0
  | 9 => 10
  | 8 => 19
  | 7 => 27
  | 6 => 49
  | 5 => 34
  | 4 => 39
  | 3 => 43
  | 2 => 46
  | 1 => 48
  | _ => 49

private def stamp (i j : Fin 11) : Nat :=
  offset j + if j = 6 then i.val else j.val - 1 - i.val

private def s : Signotope3 11 where
  chi _ _ k := decide (k = 6)
  packet_rule := by
    intro a b c d _ _ _
    cases decide (c = 6) <;> cases decide (d = 6) <;> decide

private theorem bound (i j : Fin 11) (h : i < j) :
    offset j ≤ stamp i j ∧ stamp i j < offset j + j.val := by
  unfold stamp
  split <;> omega

private theorem blocks : ∀ j k : Fin 11, j < k →
    if k = 6 then offset j + j.val ≤ offset k else offset k + k.val ≤ offset j := by
  decide +kernel

private theorem cmp {i j k : Fin 11} (a : i < j) (b : j < k) :
    (k = 6 → stamp i j < stamp i k ∧ stamp i k < stamp j k) ∧
    (k ≠ 6 → stamp j k < stamp i k ∧ stamp i k < stamp i j) := by
  have hij := bound i j a
  have hik := bound i k (Fin.lt_trans a b)
  have hjk := bound j k b
  have h := blocks j k b
  by_cases hk : k = 6
  · rw [ite_eq_left hk] at h
    exact ⟨fun _ => ⟨by omega, by simp [stamp, hk]; omega⟩, fun hn => False.elim (hn hk)⟩
  · rw [ite_eq_right hk] at h
    exact ⟨fun he => False.elim (hk he), fun _ => ⟨by simp [stamp, hk]; omega, by omega⟩⟩

private theorem unique (i j u v : Fin 11) (a : i < j) (b : u < v)
    (h : stamp i j = stamp u v) : i = u ∧ j = v := by
  have h1 := bound i j a
  have h2 := bound u v b
  rcases (show j < v ∨ j = v ∨ v < j by omega) with lt | rfl | gt
  · have := blocks j v lt
    split at this <;> omega
  · unfold stamp at h
    split at h <;> omega
  · have := blocks v j gt
    split at this <;> omega

private def sweep : CrossingOrder s where
  time i j := (if i < j then stamp i j else stamp j i) + 1
  symm i j := by
    rcases (show i < j ∨ i = j ∨ j < i by omega) with h | rfl | h
    · simp [h, Fin.lt_asymm h]
    · rfl
    · simp [h, Fin.lt_asymm h]
  inj i j u v a b he := by
    simp only [a, b, ite_true] at he
    exact unique i j u v a b (by omega)
  pos_order {i j k} a b hc := by
    simp only [a, b, Fin.lt_trans a b, ite_true, Nat.add_lt_add_iff_right]
    exact (cmp a b).1 (of_decide_eq_true hc)
  neg_order {i j k} a b hc := by
    simp only [a, b, Fin.lt_trans a b, ite_true, Nat.add_lt_add_iff_right]
    exact (cmp a b).2 (of_decide_eq_false hc)

private theorem late {c : Nat} (hc : isGenericCut sweep c) (hn : c ≠ 0) : 56 ≤ c := by
  have full : ∀ t : Fin 55, ∃ i j, i < j ∧ sweep.time i j = t.val + 1 := by decide +kernel
  apply Nat.le_of_not_lt
  intro ht
  obtain ⟨i, j, h, he⟩ := full ⟨c-1, by omega⟩
  change sweep.time i j = c - 1 + 1 at he
  exact hc i j h (by omega)

private theorem lastPair : ∀ i j, i < j → sweep.time i j < 56 := by decide +kernel

private def mirror : CrossingOrder s.reverse.negate where
  time i j := sweep.time j.rev i.rev
  symm i j := sweep.symm _ _
  inj i j u v a b he := by
    have hh := sweep.inj _ _ _ _ (Fin.rev_lt_rev.mpr a) (Fin.rev_lt_rev.mpr b) he
    exact ⟨by simpa using congrArg Fin.rev hh.2, by simpa using congrArg Fin.rev hh.1⟩
  pos_order {i j k} a b hc :=
    sweep.neg_order (Fin.rev_lt_rev.mpr b) (Fin.rev_lt_rev.mpr a)
      (by simpa [PosFracSignotopes.Base.Signotope3.reverse, PosFracSignotopes.Base.Signotope3.negate] using hc)
  neg_order {i j k} a b hc :=
    sweep.pos_order (Fin.rev_lt_rev.mpr b) (Fin.rev_lt_rev.mpr a)
      (by simpa [PosFracSignotopes.Base.Signotope3.reverse, PosFracSignotopes.Base.Signotope3.negate] using hc)

private theorem finalSide {sg : Signotope3 11} (T : CrossingOrder sg)
    (hall : ∀ i j, i < j → T.time i j < 56) {c : Nat} (hc : 56 ≤ c)
    (x : Fin 11) : wireAbove T c x = (fun u => decide (x < u)) := by
  funext u
  rw [Bool.eq_iff_iff]
  simp only [wireAbove, decide_eq_true_eq]
  by_cases hx : x < u
  · have := hall x u hx; omega
  by_cases hu : u < x
  · have := hall u x hu; omega
  · omega

private def ws : List (Fin 11) := [2,3,4,5,6,7,8,9,10]
private def ws' : List (Fin 11) := [0,1,2,3,4,5,6,7,8]

private theorem depth : IsDeep sweep ws 4 6 := by
  intro c hc
  by_cases hn : c = 0
  · subst c; decide +kernel
  unfold wiresAboveList wiresBelowList
  rw [finalSide sweep lastPair (late hc hn)]
  decide +kernel

private theorem depth' : IsDeep mirror ws' 4 4 := by
  intro c hc
  have hs : isGenericCut sweep c := by
    intro i j h
    simpa [mirror] using hc j.rev i.rev (Fin.rev_lt_rev.mpr h)
  by_cases hn : c = 0
  · subst c; decide +kernel
  unfold wiresAboveList wiresBelowList
  rw [finalSide mirror (fun _ _ h => lastPair _ _ (Fin.rev_lt_rev.mpr h)) (late hs hn)]
  decide +kernel

private theorem size_one {X : List (Fin 11)} {x : Fin 11} (hp : X.Pairwise (· < ·))
    (hu : ∀ u ∈ X, u = x) : X.length ≤ 1 := by
  have hnd : X.Nodup := hp.imp (fun h => Fin.ne_of_lt h)
  have hsub : X ⊆ [x] := fun _ h => List.mem_singleton.mpr (hu _ h)
  exact hnd.length_le_of_subset hsub

end DenseExample

open DenseExample in
/-- The two end cuts certify depth, although no mixed split exists.
The tests against the two singletons [0] and [1] can only keep x itself. -/
theorem dense_time_counterexample :
    ∃ (sg : Signotope3 11) (T : CrossingOrder sg) (W : List (Fin 11)),
      isGenericCut T 0 ∧ W.Pairwise (· < ·) ∧ 6 ∈ W ∧ (∀ w ∈ W, 1 < w) ∧
      IsDeep T W (2 * 2) 6 ∧ sg.chi 0 1 6 = true ∧ chiAlt sg 0 1 6 = true ∧
      (¬ ∃ f, isGenericCut T f ∧ (∃ u ∈ W, u < 6 ∧ wireAbove T f 6 u = true) ∧
        (∃ v ∈ W, 6 < v ∧ wireAbove T f 6 v = true)) ∧
      (∀ U : List (Fin 11), U ⊆ W → U.Pairwise (· < ·) →
        (∀ u ∈ U, sg.chi 0 1 u = true ∨ chiAlt sg 0 1 u = true) → U.length ≤ 1) := by
  have hw : ∀ w ∈ ws, 1 < w := by decide +kernel
  refine ⟨s, sweep, ws, ?_, by decide, by decide, hw, depth, by decide, by decide, ?_, ?_⟩
  · intro i j _
    exact Nat.succ_ne_zero _
  · rintro ⟨f, hf, ⟨u, _, hu, hsu⟩, ⟨v, _, hv, hsv⟩⟩
    by_cases hn : f = 0
    · subst f
      simp only [wireAbove, decide_eq_true_eq] at hsv
      omega
    · rw [finalSide sweep lastPair (late hf hn)] at hsu
      have := of_decide_eq_true hsu
      omega
  · intro U hsub hp he
    apply size_one (x := 6) hp
    intro u hu
    have h := he u hu
    rw [chiAlt_of_lt s (by decide : (0 : Fin 11) < 1) (hw u (hsub hu))] at h
    exact of_decide_eq_true (Or.elim h id id)

open DenseExample in
/-- The reflected example rules out even the maximum-time test when
generic cuts can miss entire stages of the sweep. -/
theorem dense_right_counterexample :
    ∃ (sg : Signotope3 11) (T : CrossingOrder sg) (W : List (Fin 11)),
      isGenericCut T 0 ∧ W.Pairwise (· < ·) ∧ 4 ∈ W ∧ (∀ w ∈ W, w < 9) ∧
      IsDeep T W (2 * 2) 4 ∧ sg.chi 4 9 10 = false ∧
      (∀ U : List (Fin 11), U ⊆ W → U.Pairwise (· < ·) →
        (∀ u ∈ U, wireAbove T (T.time 9 10) 9 u = true ∨ sg.chi u 9 10 = false) →
        U.length ≤ 1) := by
  refine ⟨s.reverse.negate, mirror, ws', ?_, by decide, by decide, by decide,
    depth', by decide, ?_⟩
  · intro i j _
    exact Nat.succ_ne_zero _
  · intro U hsub hp he
    apply size_one (x := 4) hp
    have only : ∀ u ∈ ws', wireAbove mirror (mirror.time 9 10) 9 u = true ∨
        s.reverse.negate.chi u 9 10 = false → u = 4 := by decide +kernel
    exact fun u hu => only u (hsub hu) (he u hu)

namespace PersistenceExample

/- The third wire meets labels 3, 1, 4, 0, 5 in that order.
The number above it alternates between two and three. -/
private def number (a b : Fin 6) : Nat :=
  match min a.val b.val, max a.val b.val with
  | 2, 3 => 0
  | 1, 3 => 1
  | 1, 2 => 2
  | 1, 4 => 3
  | 2, 4 => 4
  | 0, 3 => 5
  | 0, 4 => 6
  | 0, 2 => 7
  | 1, 5 => 8
  | 0, 5 => 9
  | 2, 5 => 10
  | 3, 4 => 11
  | 3, 5 => 12
  | 4, 5 => 13
  | 0, 1 => 14
  | _, _ => 15

private def sg : Signotope3 6 where
  chi a b c := decide (number a b < number b c)
  packet_rule := by decide +kernel

private def sweep : CrossingOrder sg where
  time := number
  symm := by decide +kernel
  inj := by decide +kernel
  pos_order := by decide +kernel
  neg_order := by decide +kernel

private def labels : List (Fin 6) := [0, 1, 2, 3, 4, 5]

private theorem depth : IsDeep sweep.space labels 2 2 := by
  intro c _
  by_cases h : c < 22
  · have hb : ∀ n : Fin 22, 2 ≤ (wiresAboveList sweep.space n.val labels 2).length ∧
        2 ≤ (wiresBelowList sweep.space n.val labels 2).length := by decide +kernel
    exact hb ⟨c, h⟩
  · have eq : ∀ y : Fin 6, wireAbove sweep.space c 2 y = wireAbove sweep.space 22 2 y := by
      have ht : ∀ y : Fin 6, y ≠ 2 → sweep.space.time 2 y < 22 := by decide +kernel
      intro y
      rw [Bool.eq_iff_iff]
      simp only [wireAbove, decide_eq_true_eq, sweep.space.symm y 2]
      by_cases e : y = 2
      · omega
      · have := ht y e; omega
    simp only [wiresAboveList, wiresBelowList, eq]
    decide +kernel

end PersistenceExample

open PersistenceExample in
/-- The earlier-cut persistence condition for smaller labels below x fails
even with space between consecutive crossings. -/
theorem spaced_below_persistence_counterexample :
    ∃ (s : Signotope3 6) (T : CrossingOrder s) (W : List (Fin 6)) (x : Fin 6),
      T.Spaced ∧ W.Pairwise (· < ·) ∧ x ∈ W ∧ IsDeep T W 2 x ∧
      ¬ ∃ (f : Nat) (L : List (Fin 6)), 1 ≤ L.length ∧ (∀ u ∈ L, u < x) ∧
        ∀ u ∈ L, ∀ c ≤ f, isGenericCut T c → wireAbove T c x u = false := by
  refine ⟨sg, sweep.space, labels, 2, sweep.space_spaced, by decide, by decide, depth, ?_⟩
  rintro ⟨f, L, hl, hlt, hp⟩
  obtain ⟨u, hu⟩ := List.length_pos_iff_exists_mem.mp hl
  have hc : isGenericCut sweep.space 0 := sweep.space_spaced.even_generic 0
  have hb := hp u hu 0 (Nat.zero_le _) hc
  have hs := hlt u hu
  have ha : wireAbove sweep.space 0 2 u = true := by
    rw [wireAbove, decide_eq_true_eq]
    exact Or.inl ⟨hs, Nat.zero_lt_succ _⟩
  exact Bool.false_ne_true (hb.symm.trans ha)


namespace RightWitness

private def times : List (List Nat) :=
  [[0, 109, 107, 103, 63, 71, 79, 55, 57, 59, 61],
   [109, 0, 105, 101, 41, 69, 77, 35, 37, 39, 51],
   [107, 105, 0, 99, 23, 67, 75, 19, 21, 31, 49],
   [103, 101, 99, 0, 9, 65, 73, 7, 15, 29, 47],
   [63, 41, 23, 9, 0, 97, 95, 5, 17, 33, 53],
   [71, 69, 67, 65, 97, 0, 81, 3, 13, 27, 45],
   [79, 77, 75, 73, 95, 81, 0, 1, 11, 25, 43],
   [55, 35, 19, 7, 5, 3, 1, 0, 93, 91, 87],
   [57, 37, 21, 15, 17, 13, 11, 93, 0, 89, 85],
   [59, 39, 31, 29, 33, 27, 25, 91, 89, 0, 83],
   [61, 51, 49, 47, 53, 45, 43, 87, 85, 83, 0]]

private def tm (i j : Fin 11) : Nat := (times.getD i.val []).getD j.val 0

private def sign (i j k : Fin 11) : Bool := decide (tm i j < tm j k)

set_option maxHeartbeats 4000000 in
private def sg : Signotope3 11 where
  chi := sign
  packet_rule := by decide +kernel

set_option maxHeartbeats 4000000 in
private def T : CrossingOrder sg where
  time := tm
  symm := by decide +kernel
  inj := by decide +kernel
  pos_order := by decide +kernel
  neg_order := by decide +kernel

private def W : List (Fin 11) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]

private theorem spaced : T.Spaced := by
  have h : ∀ i j, i < j → T.time i j = 2 * (T.time i j / 2) + 1 := by decide +kernel
  exact fun i j hij => ⟨_, h i j hij⟩

private theorem deep : IsDeep T W (2 * 2) 4 := by
  have h : ∀ k : Fin 111, 4 ≤ (wiresAboveList T k.val W 4).length ∧
      4 ≤ (wiresBelowList T k.val W 4).length := by decide +kernel
  intro c _
  by_cases hc : c < 111
  · exact h ⟨c, hc⟩
  have hb : ∀ a b, T.time a b < 110 := by decide +kernel
  have he : wireAbove T c 4 = wireAbove T 110 4 := by
    funext z
    have h1 := hb z 4
    have h2 := hb 4 z
    rw [Bool.eq_iff_iff]
    simp only [wireAbove, decide_eq_true_eq]
    omega
  unfold wiresAboveList wiresBelowList
  rw [he]
  exact h ⟨110, by decide⟩

end RightWitness

/-- Even on odd timestamps the extra unconditional order conclusion is false.
For Q = [5], S = [6], x = 4 and h = 2, only x precedes 5 and passes
the test. This rules out either version of the test with the extra order. -/
theorem extreme_test_right_order_counterexample :
    ∃ (sg : Signotope3 11) (T : CrossingOrder sg) (W : List (Fin 11)),
      T.Spaced ∧ W.Pairwise (· < ·) ∧ 4 ∈ W ∧ IsDeep T W (2 * 2) 4 ∧
      sg.chi 4 5 6 = false ∧
      ¬ ∃ Q' U : List (Fin 11), Q' ⊆ [5] ∧ U ⊆ W ∧ U.Pairwise (· < ·) ∧
        1 ≤ 2 * Q'.length ∧ 2 ≤ U.length ∧
        ∀ u ∈ U, ∀ q ∈ Q', u < q ∧
          (wireAbove T (T.time q 6) q u = true ∨ sg.chi u q 6 = false) := by
  open RightWitness in
    refine ⟨sg, T, W, spaced, by decide +kernel, by decide +kernel, deep, by decide +kernel, ?_⟩
    have only : ∀ u : Fin 11, u < 5 ∧
        (wireAbove T (T.time 5 6) 5 u = true ∨ sg.chi u 5 6 = false) → u = 4 := by
      decide +kernel
    rintro ⟨Q', U, sq, _, hu, lq, lu, pass⟩
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil Q' (List.length_pos_iff.mp (by omega))
    have eq : q = 5 := List.mem_singleton.mp (sq hq)
    subst q
    match U with
    | [] => simp at lu
    | [_] => simp at lu
    | a :: b :: _ =>
      have hab : a < b := (List.pairwise_cons.mp hu).1 b List.mem_cons_self
      have ha := only a (pass a List.mem_cons_self 5 hq)
      have hb := only b (pass b (List.mem_cons_of_mem _ List.mem_cons_self) 5 hq)
      omega

end PosFracSignotopes.Thick
