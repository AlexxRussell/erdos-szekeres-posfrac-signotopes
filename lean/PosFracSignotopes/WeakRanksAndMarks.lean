module
public import PosFracSignotopes.Signotope
public import PosFracSignotopes.ThickDefs
public import PosFracSignotopes.Crossings
public import PosFracSignotopes.TwoOrders
public import PosFracSignotopes.Params
import all PosFracSignotopes.Signotope
import all PosFracSignotopes.ThickDefs
import all PosFracSignotopes.Crossings
import all PosFracSignotopes.TwoOrders
import all PosFracSignotopes.Params
public section
namespace PosFracSignotopes.Block
open PosFracSignotopes.Base PosFracSignotopes.Thick

section WeakRanks
open scoped Classical

variable {N : Nat} {sg : Signotope3 N} (T : CrossingOrder sg)
    {amb : List (Fin N)} {w : Nat} {x y z : Fin N} {θ φ : Nat} {v : Bool}

/-- Incoming time relative to the cut, oriented by the sign of the chain. -/
private def rankTimeLE (v : Bool) (t u : Nat) : Prop :=
  if v then t ≤ u else u ≤ t

private theorem rankTimeLE_refl (v : Bool) (t : Nat) : rankTimeLE v t t := by
  cases v <;> simp [rankTimeLE]

private theorem rankTimeLE_trans {t u r : Nat}
    (h : rankTimeLE v t u) (k : rankTimeLE v u r) : rankTimeLE v t r := by
  cases v <;> simp [rankTimeLE] at * <;> omega

/-- The earlier parts are stored last first. The cut on each recursive call
is the time of the outgoing edge. Thus the next incoming edge must give
the prescribed turn, for every choice of the three labels. -/
private def rankStem (v : Bool) (amb : List (Fin N)) (w : Nat) :
    List (List (Fin N)) → Fin N → Nat → Prop
  | [], x, _ => x ∈ amb
  | A :: ps, x, θ =>
    x ∈ amb ∧ A.Pairwise (· < ·) ∧ w ≤ A.length ∧
    ∀ p ∈ A, p < x ∧ rankTimeLE v (T.time p x) θ ∧ rankStem v amb w ps p (T.time p x)

variable {ps : List (List (Fin N))}

private theorem rankStem_length (hw : 1 ≤ w) (h : rankStem T v amb w ps x θ) :
    ps.length ≤ x.val := by
  induction ps generalizing x θ with
  | nil => simp
  | cons A ps ih =>
    obtain ⟨_, _, hA, hm⟩ := h
    obtain ⟨p, hp⟩ := A.exists_mem_of_ne_nil (List.ne_nil_of_length_pos (by omega))
    obtain ⟨hpx, _, hrest⟩ := hm p hp
    have := ih hrest
    simp only [List.length_cons]
    omega

private noncomputable def rankLengths (v : Bool) (amb : List (Fin N)) (w : Nat)
    (x : Fin N) (θ : Nat) : List Nat := by
  classical
  exact (List.range (N + 1)).filter fun n => decide
    (∃ ps, rankStem T v amb w ps x θ ∧ ps.length = n)

private noncomputable def weakRank (v : Bool) (amb : List (Fin N)) (w : Nat)
    (x : Fin N) (θ : Nat) : Nat :=
  (0 :: rankLengths T v amb w x θ).max (by simp)

/-- Number of edges in a longest cup with earlier parts of width at
least w and last singleton x, with incoming times at most θ. -/
noncomputable def cupRank (amb : List (Fin N)) (w : Nat) (x : Fin N) (θ : Nat) : Nat :=
  weakRank T true amb w x θ

/-- Number of edges in a longest cap with earlier parts of width at
least w and last singleton x, with incoming times at least θ. -/
noncomputable def capRank (amb : List (Fin N)) (w : Nat) (x : Fin N) (θ : Nat) : Nat :=
  weakRank T false amb w x θ

private theorem rankStem_le (hw : 1 ≤ w) (h : rankStem T v amb w ps x θ) :
    ps.length ≤ weakRank T v amb w x θ := by
  apply List.le_max_of_mem
  refine List.mem_cons_of_mem 0 (List.mem_filter.mpr ⟨List.mem_range.mpr ?_,
    decide_eq_true ⟨ps, h, rfl⟩⟩)
  have := rankStem_length T hw h
  omega

private theorem weakRank_attained (hx : x ∈ amb) :
    ∃ ps, rankStem T v amb w ps x θ ∧ ps.length = weakRank T v amb w x θ := by
  have h : weakRank T v amb w x θ ∈ 0 :: rankLengths T v amb w x θ :=
    List.max_mem (by simp)
  rcases List.mem_cons.mp h with h | h
  · exact ⟨[], hx, h.symm⟩
  · exact of_decide_eq_true (List.mem_filter.mp h).2

private theorem rankStem_mono (h : rankStem T v amb w ps x θ)
    (hle : rankTimeLE v θ φ) : rankStem T v amb w ps x φ := by
  cases ps with
  | nil => exact h
  | cons A ps =>
    obtain ⟨hm, hA, hw, ha⟩ := h
    refine ⟨hm, hA, hw, fun p hp => ?_⟩
    obtain ⟨hpx, ht, hr⟩ := ha p hp
    exact ⟨hpx, rankTimeLE_trans ht hle, hr⟩

private theorem weakRank_lift (hl : ∀ ps, rankStem T v amb w ps x θ → rankStem T v amb w ps x φ) :
    weakRank T v amb w x θ ≤ weakRank T v amb w x φ := by
  apply List.le_max_of_mem
  have k : weakRank T v amb w x θ ∈ 0 :: rankLengths T v amb w x θ :=
    List.max_mem (by simp)
  rcases List.mem_cons.mp k with he | hm
  · exact List.mem_cons.mpr (.inl he)
  obtain ⟨hr, hd⟩ := List.mem_filter.mp hm
  obtain ⟨ps, hp, he⟩ := of_decide_eq_true hd
  exact List.mem_cons_of_mem 0 (List.mem_filter.mpr
    ⟨hr, decide_eq_true ⟨ps, hl ps hp, he⟩⟩)

theorem cupRank_mono_time (h : θ ≤ φ) : cupRank T amb w x θ ≤ cupRank T amb w x φ :=
  weakRank_lift T (v := true) fun _ hp => rankStem_mono T hp h

theorem capRank_anti_time (h : θ ≤ φ) : capRank T amb w x φ ≤ capRank T amb w x θ :=
  weakRank_lift T (v := false) fun _ hp => rankStem_mono T hp h

private theorem weakRank_after (hθ : T.maxT < θ) (hφ : T.maxT < φ) :
    weakRank T v amb w x θ ≤ weakRank T v amb w x φ := by
  apply weakRank_lift T
  intro ps hp
  cases ps with
  | nil => exact hp
  | cons A ps =>
    obtain ⟨hm, hA, hw, ha⟩ := hp
    refine ⟨hm, hA, hw, fun p hp => ?_⟩
    obtain ⟨hpx, ht, hr⟩ := ha p hp
    refine ⟨hpx, ?_, hr⟩
    have := T.time_le_maxT p x
    cases v <;> simp [rankTimeLE] at ht ⊢ <;> omega

theorem cupRank_maxT (hθ : T.maxT < θ) :
    cupRank T amb w x θ = cupRank T amb w x (T.maxT + 1) :=
  Nat.le_antisymm (weakRank_after T hθ (Nat.lt_succ_self _))
    (weakRank_after T (Nat.lt_succ_self _) hθ)

theorem capRank_maxT (hθ : T.maxT < θ) :
    capRank T amb w x θ = capRank T amb w x (T.maxT + 1) :=
  Nat.le_antisymm (weakRank_after T hθ (Nat.lt_succ_self _))
    (weakRank_after T (Nat.lt_succ_self _) hθ)

private theorem rank_turn_iff (hxy : x < y) (hyz : y < z) :
    sg.chi x y z = v ↔ rankTimeLE v (T.time x y) (T.time y z) := by
  cases hc : sg.chi x y z with
  | true =>
    obtain ⟨_, _⟩ := T.pos_order hxy hyz hc
    cases v <;> simp [rankTimeLE] <;> omega
  | false =>
    obtain ⟨_, _⟩ := T.neg_order hxy hyz hc
    cases v <;> simp [rankTimeLE] <;> omega

/-- At the crossing one may replace the last singleton. Its new incident
times stay on the required side, and the old stem still fits the new cuts. -/
private theorem rankStem_replace (hz : z ∈ amb) (hyz : y < z)
    (h : rankStem T v amb w ps y (T.time y z)) :
    rankStem T v amb w ps z (T.time y z) := by
  cases ps with
  | nil => exact hz
  | cons A ps =>
    obtain ⟨_, hA, hw, ha⟩ := h
    refine ⟨hz, hA, hw, fun p hp => ?_⟩
    obtain ⟨hpy, ht, hr⟩ := ha p hp
    have hc := (rank_turn_iff T hpy hyz).mpr ht
    have hmid : rankTimeLE v (T.time p y) (T.time p z) ∧
        rankTimeLE v (T.time p z) (T.time y z) := by
      cases v with
      | false =>
        obtain ⟨a, b⟩ := T.neg_order hpy hyz hc
        exact ⟨Nat.le_of_lt b, Nat.le_of_lt a⟩
      | true =>
        obtain ⟨a, b⟩ := T.pos_order hpy hyz hc
        exact ⟨Nat.le_of_lt a, Nat.le_of_lt b⟩
    exact ⟨Fin.lt_trans hpy hyz, hmid.2, rankStem_mono T hr hmid.1⟩

private theorem weakRank_cross (v : Bool) (hw : 1 ≤ w)
    (hx : x ∈ amb) (hy : y ∈ amb) (hxy : x < y) :
    weakRank T v amb w x (T.time x y) ≤ weakRank T v amb w y (T.time x y) := by
  obtain ⟨ps, hps, he⟩ := weakRank_attained T (v := v) (w := w) (θ := T.time x y) hx
  rw [← he]
  exact rankStem_le T hw (rankStem_replace T hy hxy hps)

theorem weak_ranks_eq5 (hw : 1 ≤ w) (hx : x ∈ amb) (hy : y ∈ amb) (hxy : x < y) :
    cupRank T amb w x (T.time x y) ≤ cupRank T amb w y (T.time x y) ∧
    capRank T amb w x (T.time x y) ≤ capRank T amb w y (T.time x y) :=
  ⟨weakRank_cross T true hw hx hy hxy, weakRank_cross T false hw hx hy hxy⟩

private theorem weakRank_strict (v : Bool) (hx : x ∈ amb) (hy : y ∈ amb) (hxy : x < y) :
    weakRank T v amb 1 x (T.time x y) < weakRank T v amb 1 y (T.time x y) := by
  obtain ⟨ps, hps, he⟩ := weakRank_attained T (v := v) (w := 1) (θ := T.time x y) hx
  have hnew : rankStem T v amb 1 ([x] :: ps) y (T.time x y) := by
    refine ⟨hy, by simp, by simp, fun p hp => ?_⟩
    obtain rfl := List.mem_singleton.mp hp
    exact ⟨hxy, rankTimeLE_refl _ _, hps⟩
  have ht := rankStem_le T (by decide) hnew
  simp only [List.length_cons, he] at ht; omega

theorem cupRank_strict_w1 (hx : x ∈ amb) (hy : y ∈ amb) (hxy : x < y) :
    cupRank T amb 1 x (T.time x y) < cupRank T amb 1 y (T.time x y) :=
  weakRank_strict T true hx hy hxy

theorem capRank_strict_w1 (hx : x ∈ amb) (hy : y ∈ amb) (hxy : x < y) :
    capRank T amb 1 x (T.time x y) < capRank T amb 1 y (T.time x y) :=
  weakRank_strict T false hx hy hxy

private theorem rankPart_nonempty {A : List (Fin N)} (hw : 1 ≤ w)
    (hs : SeparatedParts ps w) (hA : A ∈ ps) : ∃ x, x ∈ A :=
  A.exists_mem_of_ne_nil (List.ne_nil_of_length_pos (Nat.le_trans hw (hs.1 _ hA).2))

private theorem rankSep_tail {A : List (Fin N)}
    (hs : SeparatedParts (A :: ps) w) : SeparatedParts ps w :=
  ⟨fun _ hm => hs.1 _ (List.mem_cons_of_mem _ hm), (List.pairwise_cons.mp hs.2).2⟩

private theorem rankSep_head {A B : List (Fin N)} (hs : SeparatedParts (A :: B :: ps) w)
    (hx : x ∈ A) (hy : y ∈ B) : x < y :=
  (List.pairwise_cons.mp hs.2).1 B List.mem_cons_self _ hx _ hy

/-- Each step can now insert a whole part before the terminal singleton.
The same stem works at every point of the current part, at every outgoing cut. -/
private theorem rankStem_continue {A B : List (Fin N)} {rs : List (List (Fin N))} {k : Nat}
    (hw : 1 ≤ w) (hs : SeparatedParts (A :: B :: rs) w)
    (hc : ConsecParts sg v (A :: B :: rs)) (hsub : ∀ P ∈ A :: B :: rs, P ⊆ amb)
    (hin : ∀ x ∈ A, ∀ y ∈ B, rankStem T v amb w ps x (T.time x y))
    (hlast : ∀ qs U V, A :: B :: rs = qs ++ [U,V] → ∀ x ∈ U, ∀ y ∈ V,
      weakRank T v amb w x (T.time x y) ≤ k) :
    ps.length + rs.length ≤ k := by
  induction rs generalizing A B ps with
  | nil =>
    obtain ⟨x, hx⟩ := rankPart_nonempty hw hs List.mem_cons_self
    obtain ⟨y, hy⟩ := rankPart_nonempty hw (rankSep_tail hs) List.mem_cons_self
    exact Nat.le_trans (rankStem_le T hw (hin _ hx _ hy)) (hlast [] A B rfl _ hx _ hy)
  | cons C rs ih =>
    have hs' := rankSep_tail hs
    have hn : ∀ y ∈ B, ∀ z ∈ C, rankStem T v amb w (A :: ps) y (T.time y z) := by
      intro y hy z hz
      obtain ⟨ha, hwa⟩ := hs.1 A List.mem_cons_self
      refine ⟨hsub _ (List.mem_cons_of_mem _ List.mem_cons_self) hy,
        ha, hwa, fun x hx => ?_⟩
      have hxy := rankSep_head hs hx hy
      have hyz := rankSep_head hs' hy hz
      exact ⟨hxy, (rank_turn_iff T hxy hyz).mp (hc.1 _ hx _ hy _ hz), hin _ hx _ hy⟩
    have h := ih hs' hc.2 (fun P hp => hsub P (List.mem_cons_of_mem _ hp)) hn
      (fun qs U V he => hlast (A :: qs) U V (congrArg (A :: ·) he))
    simp only [List.length_cons] at h ⊢
    omega

/-- Choose the first two labels. Replace the second by any member of the
third part. From here all interior parts can be appended at full width. -/
private theorem weakRank_interval {i k l : Nat} {parts : List (List (Fin N))}
    (hw : 1 ≤ w) (hlen : parts.length = l + 1)
    (hs : SeparatedParts parts w) (hc : ConsecParts sg v parts)
    (hsub : ∀ P ∈ parts, P ⊆ amb)
    (hfirst : ∀ A B rs, parts = A :: B :: rs → ∀ x ∈ A, ∀ y ∈ B,
      i ≤ weakRank T v amb w y (T.time x y))
    (hlast : ∀ rs A B, parts = rs ++ [A,B] → ∀ x ∈ A, ∀ y ∈ B,
      weakRank T v amb w x (T.time x y) ≤ k) :
    l ≤ k - i + 3 := by
  match parts with
  | [] | [_] | [_,_] | [_,_,_] => simp only [List.length_cons, List.length_nil] at hlen; omega
  | A :: B :: C :: D :: rs =>
    have hs' := rankSep_tail hs
    have hs'' := rankSep_tail hs'
    obtain ⟨x, hx⟩ := rankPart_nonempty hw hs List.mem_cons_self
    obtain ⟨y, hy⟩ := rankPart_nonempty hw hs' List.mem_cons_self
    have hym := hsub B (List.mem_cons_of_mem _ List.mem_cons_self) hy
    obtain ⟨ps, hps, he⟩ := weakRank_attained T (v := v) (w := w) (θ := T.time x y) hym
    have hhi := hfirst A B _ rfl _ hx _ hy
    have hin : ∀ z ∈ C, ∀ u ∈ D, rankStem T v amb w ps z (T.time z u) := by
      intro z hz u hu
      have hzm := hsub C (by simp) hz
      have hyz := rankSep_head hs' hy hz
      have hxy := rankSep_head hs hx hy
      have hzu := rankSep_head hs'' hz hu
      have hy' := rankStem_mono T hps ((rank_turn_iff T hxy hyz).mp (hc.1 _ hx _ hy _ hz))
      have hz' := rankStem_replace T hzm hyz hy'
      exact rankStem_mono T hz' ((rank_turn_iff T hyz hzu).mp (hc.2.1 _ hy _ hz _ hu))
    have hm := rankStem_continue T (k := k) hw hs'' hc.2.2
      (fun P hp => hsub P (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))) hin
      (fun qs U V hq => hlast (A :: B :: qs) U V (congrArg (A :: B :: ·) hq))
    simp only [List.length_cons] at hlen
    omega

/-- Only the two rank inequalities supplied by the marks are needed. -/
theorem cup_len_between_marks {i d l : Nat} {parts : List (List (Fin N))}
    (hw : 1 ≤ w) (hlen : parts.length = l + 1)
    (hs : SeparatedParts parts w) (hc : ConsecParts sg true parts)
    (hsub : ∀ P ∈ parts, P ⊆ amb)
    (hfirst : ∀ A B rs, parts = A :: B :: rs → ∀ x ∈ A, ∀ y ∈ B,
      i ≤ cupRank T amb w y (T.time x y))
    (hlast : ∀ rs A B, parts = rs ++ [A,B] → ∀ x ∈ A, ∀ y ∈ B,
      cupRank T amb w x (T.time x y) ≤ i + d) :
    l ≤ d + 3 := by
  have h := weakRank_interval T (i := i) (k := i + d) hw hlen hs hc hsub hfirst hlast
  omega

theorem cap_len_between_marks {j e l : Nat} {parts : List (List (Fin N))}
    (hw : 1 ≤ w) (hlen : parts.length = l + 1)
    (hs : SeparatedParts parts w) (hc : ConsecParts sg false parts)
    (hsub : ∀ P ∈ parts, P ⊆ amb)
    (hfirst : ∀ A B rs, parts = A :: B :: rs → ∀ x ∈ A, ∀ y ∈ B,
      j - e ≤ capRank T amb w y (T.time x y))
    (hlast : ∀ rs A B, parts = rs ++ [A,B] → ∀ x ∈ A, ∀ y ∈ B,
      capRank T amb w x (T.time x y) ≤ j) :
    l ≤ e + 3 := by
  have h := weakRank_interval T (i := j - e) (k := j) hw hlen hs hc hsub hfirst hlast
  omega

private theorem rankStem_separated (hw : 1 ≤ w) (h : rankStem T v amb w ps x θ) :
    SeparatedParts ps.reverse w ∧ ∀ A ∈ ps, ∀ p ∈ A, p < x := by
  induction ps generalizing x θ with
  | nil => simp [SeparatedParts]
  | cons A ps ih =>
    obtain ⟨_, ha, hwa, hm⟩ := h
    obtain ⟨a, hA⟩ := A.exists_mem_of_ne_nil (List.ne_nil_of_length_pos (by omega))
    obtain ⟨hax, _, hrest⟩ := hm _ hA
    obtain ⟨hs, hlt⟩ := ih hrest
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro P hP
      rcases List.mem_cons.mp (List.mem_reverse.mp hP) with rfl | hp
      · exact ⟨ha, hwa⟩
      · exact hs.1 _ (List.mem_reverse.mpr hp)
    · apply List.pairwise_reverse.mpr
      exact List.pairwise_cons.mpr ⟨fun P hP p hp b hb =>
        (ih (hm _ hb).2.2).2 P hP p hp, List.pairwise_reverse.mp hs.2⟩
    · intro P hP p hp
      rcases List.mem_cons.mp hP with rfl | hP
      · exact (hm _ hp).1
      · exact Fin.lt_trans (hlt _ hP _ hp) hax

private theorem rankConsec_push {A B C : List (Fin N)}
    (h : ConsecParts sg v (ps ++ [A,B]))
    (ht : ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ C, sg.chi x y z = v) :
    ConsecParts sg v (ps ++ [A,B,C]) := by
  induction ps with
  | nil => exact ⟨ht, trivial⟩
  | cons P ps ih =>
    cases ps with
    | nil => exact ⟨h.1, ih h.2⟩
    | cons Q ps =>
      cases ps with
      | nil => exact ⟨h.1, ih h.2⟩
      | cons U ps => exact ⟨h.1, ih h.2⟩

private theorem rankStem_consec (hw : 1 ≤ w) (h : rankStem T v amb w ps x θ) :
    ConsecParts sg v ps.reverse := by
  induction ps generalizing x θ with
  | nil => trivial
  | cons A ps ih =>
    match ps with
    | [] | [_] => trivial
    | B :: C :: rs =>
      obtain ⟨_, _, ha, hm⟩ := h
      obtain ⟨a, hA⟩ := A.exists_mem_of_ne_nil (List.ne_nil_of_length_pos (by omega))
      have hn := ih (hm _ hA).2.2
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] at hn ⊢
      apply rankConsec_push hn
      intro c hc b hb u hu
      have hB := (hm _ hu).2.2
      obtain ⟨hbu, _, hC⟩ := hB.2.2.2 b hb
      obtain ⟨hcb, ht, _⟩ := hC.2.2.2 c hc
      exact (rank_turn_iff T hcb hbu).mpr ht

private theorem rankStem_take (h : rankStem T v amb w ps x θ) (n : Nat) :
    rankStem T v amb w (ps.take n) x θ := by
  induction ps generalizing x θ n with
  | nil => simpa using h
  | cons A ps ih =>
    obtain ⟨hx, ha, hwa, hm⟩ := h
    cases n with
    | zero => exact hx
    | succ n =>
      refine ⟨hx, ha, hwa, fun p hp => ?_⟩
      obtain ⟨hpx, ht, hr⟩ := hm _ hp
      exact ⟨hpx, ht, ih hr n⟩

private theorem weakRank_le {t : Nat} (hw : 1 ≤ w)
    (h : ∀ qs, SeparatedParts qs w → ConsecParts sg v qs → qs.length = t → False) :
    weakRank T v amb w x θ ≤ t - 1 := by
  have k : weakRank T v amb w x θ ∈ 0 :: rankLengths T v amb w x θ :=
    List.max_mem (by simp)
  rcases List.mem_cons.mp k with he | hm
  · omega
  obtain ⟨ps, hps, he⟩ := of_decide_eq_true (List.mem_filter.mp hm).2
  by_cases hs : ps.length < t
  · omega
  have ht := rankStem_take T hps t
  exact False.elim (h _ (rankStem_separated T hw ht).1 (rankStem_consec T hw ht)
    (by simp [Nat.min_eq_left (Nat.le_of_not_lt hs)]))

/-- Deleting the terminal singleton leaves a full-width cup. -/
theorem cupRank_le {t : Nat} (hw : 1 ≤ w) (h : ¬HasThickCup sg t w) :
    cupRank T amb w x θ ≤ t - 1 := by
  apply weakRank_le T hw
  intro qs hs hc he
  exact h (he ▸ cup_transversal_of_consec hs hc)

/-- Deleting the terminal singleton leaves a full-width cap. -/
theorem capRank_le {t : Nat} (hw : 1 ≤ w) (h : ¬HasThickCap sg t w) :
    capRank T amb w x θ ≤ t - 1 := by
  apply weakRank_le T hw
  intro qs hs hc he
  exact h (he ▸ cap_transversal_of_consec hs hc)

end WeakRanks

section RankSpecifications
variable {N : Nat} {sg : Signotope3 N} (T : CrossingOrder sg)
    {amb : List (Fin N)} {w θ l : Nat} {x : Fin N} {v : Bool}
    {ps : List (List (Fin N))}

/-- A rank witness in physical order. The last singleton is separate,
    so the width constraint applies exactly to the earlier parts. -/
def RankWitness (v : Bool) (amb : List (Fin N)) (w : Nat)
    (x : Fin N) (θ : Nat) (earlier : List (List (Fin N))) : Prop :=
  x ∈ amb ∧ SeparatedParts earlier w ∧ (∀ A ∈ earlier, A ⊆ amb) ∧
  (∀ A ∈ earlier, ∀ p ∈ A, p < x) ∧ ConsecParts sg v (earlier ++ [[x]]) ∧
  ∀ rs A, earlier = rs ++ [A] → ∀ p ∈ A,
    if v then T.time p x ≤ θ else θ ≤ T.time p x

private theorem rankStem_subsets (hw : 1 ≤ w) (h : rankStem T v amb w ps x θ) :
    ∀ A ∈ ps, A ⊆ amb := by
  induction ps generalizing x θ with
  | nil => simp
  | cons B ps ih =>
    obtain ⟨_, _, hb, hm⟩ := h
    intro A hA
    rcases List.mem_cons.mp hA with rfl | hA
    · intro p hp
      have hk := (hm p hp).2.2
      cases ps with
      | nil => exact hk
      | cons => exact hk.1
    · obtain ⟨p, hp⟩ := B.exists_mem_of_ne_nil (List.ne_nil_of_length_pos (by omega))
      exact ih (hm _ hp).2.2 A hA

private theorem rankStem_witness (hw : 1 ≤ w) (h : rankStem T v amb w ps x θ) :
    RankWitness T v amb w x θ ps.reverse := by
  obtain ⟨hs, hlt⟩ := rankStem_separated T hw h
  refine ⟨?_, hs, fun A hA => rankStem_subsets T hw h A (List.mem_reverse.mp hA),
    fun A hA => hlt A (List.mem_reverse.mp hA), ?_, ?_⟩
  · cases ps with
    | nil => exact h
    | cons => exact h.1
  · have hc := rankStem_consec T hw h
    match ps with
    | [] | [_] => trivial
    | A :: B :: rs =>
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] at hc ⊢
      apply rankConsec_push hc
      intro p hp q hq z hz
      obtain rfl := List.mem_singleton.mp hz
      obtain ⟨hqx, _, hr⟩ := h.2.2.2 q hq
      obtain ⟨hpq, ht, _⟩ := hr.2.2.2 p hp
      exact (rank_turn_iff T hpq hqx).mpr ht
  · intro rs A he p hp
    have hr := congrArg List.reverse he
    simp at hr
    subst ps
    exact (h.2.2.2 p hp).2.1

private theorem rankConsec_shrink {A : List (Fin N)} {p : Fin N}
    (h : ConsecParts sg v (ps ++ [A,[x]])) (hp : p ∈ A) :
    ConsecParts sg v (ps ++ [[p]]) := by
  induction ps with
  | nil => trivial
  | cons P ps ih =>
    cases ps with
    | nil => trivial
    | cons Q qs =>
      cases qs with
      | nil =>
        refine ⟨?_, ih h.2⟩
        intro u hu v hv z hz
        obtain rfl := List.mem_singleton.mp hz
        exact h.1 u hu v hv _ hp
      | cons => exact ⟨h.1, ih h.2⟩

private theorem rankConsec_last {A B : List (Fin N)}
    (h : ConsecParts sg v (ps ++ [B,A,[x]])) :
    ∀ p ∈ B, ∀ q ∈ A, sg.chi p q x = v := by
  induction ps with
  | nil => exact fun p hp q hq => h.1 p hp q hq x (by simp)
  | cons P ps ih =>
    match ps with
    | [] | [_] | _ :: _ :: _ => exact ih h.2

private theorem witness_rankStem (h : RankWitness T v amb w x θ ps.reverse) :
    rankStem T v amb w ps x θ := by
  induction ps generalizing x θ with
  | nil => exact h.1
  | cons A ps ih =>
    rw [List.reverse_cons] at h
    obtain ⟨hx,hs,hsub,hlt,hc,ht⟩ := h
    obtain ⟨ha,hw⟩ := hs.1 A (by simp)
    obtain ⟨hpw,_,hcross⟩ := List.pairwise_append.mp hs.2
    rw [List.append_assoc] at hc
    refine ⟨hx,ha,hw,fun p hp => ?_⟩
    have hpx := hlt A (by simp) p hp
    refine ⟨hpx,ht _ _ rfl p hp,ih ?_⟩
    refine ⟨hsub A (by simp) hp, ⟨fun B hB => hs.1 B (List.mem_append_left _ hB), hpw⟩,
      fun B hB => hsub B (List.mem_append_left _ hB),
      fun B hB q hq => hcross B hB A (by simp) q hq p hp,
      rankConsec_shrink hc hp, ?_⟩
    intro rs B he q hq
    have hqp := hcross B (by simp [he]) A (by simp) q hq p hp
    rw [he, List.append_assoc] at hc
    exact (rank_turn_iff T hqp hpx).mp (rankConsec_last (ps := rs) hc q hq p hp)

private theorem weakRank_iff (hw : 1 ≤ w) (hx : x ∈ amb) :
    l ≤ weakRank T v amb w x θ ↔
      ∃ parts, parts.length = l ∧ RankWitness T v amb w x θ parts := by
  constructor
  · intro hl
    obtain ⟨rs,hrs,he⟩ := weakRank_attained T (v := v) (w := w) (θ := θ) hx
    exact ⟨(rs.take l).reverse, by simp [he, Nat.min_eq_left hl],
      rankStem_witness T hw (rankStem_take T hrs l)⟩
  · rintro ⟨rs,rfl,h⟩
    have h' := witness_rankStem T (ps := rs.reverse) (v := v) (amb := amb) (w := w)
      (x := x) (θ := θ) (by rwa [List.reverse_reverse])
    simpa only [List.length_reverse] using rankStem_le T hw h'

theorem le_cupRank_iff (hw : 1 ≤ w) (hx : x ∈ amb) :
    l ≤ cupRank T amb w x θ ↔
      ∃ parts, parts.length = l ∧ RankWitness T true amb w x θ parts :=
  weakRank_iff T hw hx

theorem le_capRank_iff (hw : 1 ≤ w) (hx : x ∈ amb) :
    l ≤ capRank T amb w x θ ↔
      ∃ parts, parts.length = l ∧ RankWitness T false amb w x θ parts :=
  weakRank_iff T hw hx

end RankSpecifications

section MarkOrder

variable {n : Nat} {A : Fin n → Fin n → Prop}

/-- Reachability by one or more physically increasing arrows. -/
private inductive MarkPath (E : Fin n → Fin n → Prop) : Fin n → Fin n → Prop
  | edge {x y} : x < y → E x y → MarkPath E x y
  | join {x y z} : MarkPath E x y → MarkPath E y z → MarkPath E x z

private theorem MarkPath.lt {x y : Fin n} (h : MarkPath A x y) : x < y := by
  induction h with
  | edge hxy _ => exact hxy
  | join _ _ hxy hyz => exact Fin.lt_trans hxy hyz

/-- A path spanning z inverts at least one of the two shorter pairs. -/
private theorem MarkPath.split
    (hs : ∀ x z y, x < z → z < y → A x y → A x z ∨ A z y)
    {x y z : Fin n} (h : MarkPath A x y) (hx : x < z) (hy : z < y) :
    MarkPath A x z ∨ MarkPath A z y := by
  induction h with
  | edge _ ha =>
    exact (hs _ _ _ hx hy ha).imp (.edge hx) (.edge hy)
  | @join x w y h₁ h₂ ih₁ ih₂ =>
    rcases (show z < w ∨ z = w ∨ w < z by omega) with hw | rfl | hw
    · exact (ih₁ hx hw).imp id (fun h' => .join h' h₂)
    · exact .inl h₁
    · exact (ih₂ hw hy).imp (fun h' => .join h₁ h') id

/-- A path crossing from the region P to the region Q uses an arrow
with its tail in P and its head in Q. The regions may overlap. -/
private theorem MarkPath.bridge (P Q : Fin n → Prop) (cover : ∀ z, P z ∨ Q z)
    {x y : Fin n} (h : MarkPath A x y) (hx : P x) (hy : Q y) :
    ∃ u v, x ≤ u ∧ u < v ∧ v ≤ y ∧ A u v ∧ P u ∧ Q v := by
  induction h with
  | edge hxy ha => exact ⟨_, _, Fin.le_refl _, hxy, Fin.le_refl _, ha, hx, hy⟩
  | @join x w y h₁ h₂ ih₁ ih₂ =>
    rcases cover w with hp | hq
    · obtain ⟨u,v,hw,huv,rest⟩ := ih₂ hp hy
      exact ⟨u,v,Fin.le_trans (Fin.le_of_lt h₁.lt) hw,huv,rest⟩
    · obtain ⟨u,v,hx',huv,hw,rest⟩ := ih₁ hx hq
      exact ⟨u,v,hx',huv,Fin.le_trans hw (Fin.le_of_lt h₂.lt),rest⟩

private def markBefore (A : Fin n → Fin n → Prop) (x y : Fin n) : Prop :=
  (x < y ∧ ¬MarkPath A x y) ∨ MarkPath A y x

private theorem markBefore_trans
    (hs : ∀ x z y, x < z → z < y → A x y → A x z ∨ A z y)
    {x y z : Fin n} (h : markBefore A x y) (k : markBefore A y z) :
    markBefore A x z := by
  rcases h with ⟨hxy, h₁⟩ | h₂ <;> rcases k with ⟨hyz, k₁⟩ | k₂
  · exact .inl ⟨Fin.lt_trans hxy hyz, fun p => (p.split hs hxy hyz).elim h₁ k₁⟩
  · rcases (show x < z ∨ x = z ∨ z < x by omega) with hx | rfl | hz
    · exact .inl ⟨hx, fun p => h₁ (.join p k₂)⟩
    · exact False.elim (h₁ k₂)
    · exact .inr ((k₂.split hs hz hxy).resolve_right h₁)
  · rcases (show x < z ∨ x = z ∨ z < x by omega) with hx | rfl | hz
    · exact .inl ⟨hx, fun p => k₁ (.join h₂ p)⟩
    · exact False.elim (k₁ h₂)
    · exact .inr ((h₂.split hs hyz hz).resolve_left k₁)
  · exact .inr (.join k₂ h₂)

private theorem markBefore_irrefl (A : Fin n → Fin n → Prop) (x : Fin n) :
    ¬markBefore A x x := by
  rintro (⟨h,_⟩ | h)
  · exact Fin.lt_irrefl _ h
  · exact Fin.lt_irrefl _ h.lt

private theorem markBefore_order (A : Fin n → Fin n → Prop)
    (hs : ∀ x z y, x < z → z < y → A x y → A x z ∨ A z y) :
    ∃ ord : StrictLinOrder n, ∀ x y : Fin n, x < y →
      (ord.lt y x = true → MarkPath A x y) ∧
      (ord.lt x y = true → ¬MarkPath A x y) := by
  classical
  have total : ∀ x y : Fin n, x < y → markBefore A x y ∨ markBefore A y x := by
    intro x y h
    by_cases p : MarkPath A x y
    · exact .inr (.inr p)
    · exact .inl (.inl ⟨h,p⟩)
  let ord : StrictLinOrder n := {
    lt := fun x y => decide (markBefore A x y)
    irrefl := fun x => decide_eq_false (markBefore_irrefl _ x)
    asymm := by
      simp only [decide_eq_true_eq, decide_eq_false_iff_not]
      intro x y h k
      exact markBefore_irrefl _ x (markBefore_trans hs h k)
    total := by
      simp only [decide_eq_true_eq]
      intro x y h
      rcases Fin.lt_or_lt_of_ne h with h' | h'
      · exact total _ _ h'
      · exact (total _ _ h').symm
    trans := by
      simp only [decide_eq_true_eq]
      exact fun h k => markBefore_trans hs h k
  }
  refine ⟨ord, ?_⟩
  intro x y h
  simp only [ord, decide_eq_true_eq]
  unfold markBefore
  constructor
  · rintro (⟨h',_⟩ | p)
    · omega
    · exact p
  · rintro (⟨_,h'⟩ | p)
    · exact h'
    · have := p.lt
      omega

variable {N : Nat} {sg : Signotope3 N} (T : CrossingOrder sg)

/-- The inclusive vertical comparison, allowing both wires at an exchange. -/
private def markAbove (c : Nat) (x y : Fin N) : Prop :=
  wireAbove T c x y = false

private theorem markAbove_total (c : Nat) (x y : Fin N) :
    markAbove T c x y ∨ markAbove T c y x := by
  simp only [markAbove, wireAbove, decide_eq_false_iff_not]
  omega

private theorem markAbove_left {x y : Fin N} {c : Nat} (h : x < y) :
    markAbove T c x y ↔ c ≤ T.time x y := by
  simp only [markAbove, wireAbove, decide_eq_false_iff_not]
  omega

private theorem markAbove_right {x y : Fin N} {c : Nat} (h : x < y) :
    markAbove T c y x ↔ T.time x y ≤ c := by
  simp only [markAbove, wireAbove, decide_eq_false_iff_not]
  omega

private theorem markAbove_earlier {x y : Fin N} {d e : Nat} (hxy : x ≤ y)
    (hde : d ≤ e) (h : markAbove T e x y) : markAbove T d x y := by
  simp only [markAbove, wireAbove, decide_eq_false_iff_not] at *
  omega

private theorem markAbove_later {x y : Fin N} {d e : Nat} (hxy : x ≤ y)
    (hde : d ≤ e) (h : markAbove T d y x) : markAbove T e y x := by
  simp only [markAbove, wireAbove, decide_eq_false_iff_not] at *
  omega

private theorem markAbove_trans {c : Nat} {x y z : Fin N}
    (h : markAbove T c x y) (k : markAbove T c y z) : markAbove T c x z := by
  have packet : ∀ {a b f : Fin N}, a < b → b < f →
      (T.time a b < T.time a f ∧ T.time a f < T.time b f) ∨
      (T.time b f < T.time a f ∧ T.time a f < T.time a b) := by
    intro a b f hab hbf
    cases hh : sg.chi a b f with
    | true => exact .inl (T.pos_order hab hbf hh)
    | false => exact .inr (T.neg_order hab hbf hh)
  by_cases h₁ : x = y
  · exact h₁.symm ▸ k
  by_cases h₂ : y = z
  · exact h₂ ▸ h
  by_cases h₃ : x = z
  · subst z
    simp [markAbove, wireAbove]
  simp only [markAbove, wireAbove, decide_eq_false_iff_not] at h k ⊢
  rcases (show (x < y ∧ y < z) ∨ (x < z ∧ z < y) ∨ (y < x ∧ x < z) ∨
      (y < z ∧ z < x) ∨ (z < x ∧ x < y) ∨ (z < y ∧ y < x) by omega)
      with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  all_goals rcases packet a b with ⟨_,_⟩ | ⟨_,_⟩ <;> omega

/-- An arrow is generated by a forced pair spanning its endpoints. -/
private def markArrow (F : Fin N → Fin N → Prop) (u v : Fin N) : Prop :=
  ∃ p q, p ≤ u ∧ v ≤ q ∧ F p q ∧
    markAbove T (T.time p q) u p ∧ markAbove T (T.time p q) p v

private theorem markArrow_direct {F : Fin N → Fin N → Prop} {p q : Fin N}
    (hpq : p < q) (hf : F p q) : markArrow T F p q := by
  exact ⟨p,q,Fin.le_refl _,Fin.le_refl _,hf,by simp [markAbove,wireAbove],
    (markAbove_left T hpq).mpr (Nat.le_refl _)⟩

private theorem markArrow_split {F : Fin N → Fin N → Prop} {u z v : Fin N}
    (huz : u < z) (hzv : z < v) (h : markArrow T F u v) :
    markArrow T F u z ∨ markArrow T F z v := by
  obtain ⟨p,q,hp,hq,hf,hu,hv⟩ := h
  rcases markAbove_total T (T.time p q) p z with hl | hr
  · exact .inl ⟨p,q,hp,by omega,hf,hu,hl⟩
  · exact .inr ⟨p,q,by omega,hq,hf,hr,hv⟩

/-- An arrow bridging the xy crossing traps the two intermediate secant
times between its generating time and the time of xy. -/
private theorem markArrow_times {F : Fin N → Fin N → Prop} {x y u v : Fin N}
    (hxu : x ≤ u) (huv : u < v) (hvy : v ≤ y) (h : markArrow T F u v)
    (hx : markAbove T (T.time x y) x u) (hy : markAbove T (T.time x y) v x) :
    ∃ p q, p < y ∧ x < q ∧ F p q ∧
      T.time p q ≤ T.time p y ∧ T.time p y ≤ T.time x y ∧
      T.time p q ≤ T.time x q ∧ T.time x q ≤ T.time x y := by
  obtain ⟨p,q,hp,hq,hf,hu,hv⟩ := h
  have hpq : p < q := by omega
  have hxy : x < y := by omega
  have hpy : p < y := by omega
  have hxq : x < q := by omega
  have hde : T.time p q ≤ T.time x y :=
    Nat.le_trans ((markAbove_left T huv).mp (markAbove_trans T hu hv))
      ((markAbove_right T huv).mp (markAbove_trans T hy hx))
  have vy := markAbove_trans T hy ((markAbove_left T hxy).mpr (Nat.le_refl _))
  have qv := markAbove_trans T ((markAbove_right T hpq).mpr (Nat.le_refl _)) hv
  refine ⟨p,q,hpy,hxq,hf,?_,?_,?_,?_⟩
  · exact (markAbove_left T hpy).mp
      (markAbove_trans T hv (markAbove_earlier T hvy hde vy))
  · exact (markAbove_right T hpy).mp
      (markAbove_trans T ((markAbove_right T hxy).mpr (Nat.le_refl _))
        (markAbove_trans T hx (markAbove_later T hp hde hu)))
  · exact (markAbove_left T hxq).mp
      (markAbove_trans T (markAbove_earlier T hxu hde hx)
        (markAbove_trans T hu ((markAbove_left T hpq).mpr (Nat.le_refl _))))
  · exact (markAbove_right T hxq).mp
      (markAbove_trans T (markAbove_later T hq hde qv) hy)

/-- Choose a second order by reversing precisely the pairs linked by
increasing paths of forced arrows. Ranks always refer to the ambient set. -/
private theorem mark_order_core (C D : Fin N → Nat → Nat) (Z : List (Fin N)) (i j : Nat)
    (hz : Z.Pairwise (· < ·))
    (hc : ∀ x s t, s ≤ t → C x s ≤ C x t)
    (hd : ∀ x s t, s ≤ t → D x t ≤ D x s)
    (heq : ∀ x ∈ Z, ∀ y ∈ Z, x < y →
      C x (T.time x y) ≤ C y (T.time x y) ∧ D x (T.time x y) ≤ D y (T.time x y))
    (hv : ∀ x ∈ Z, ∀ s, (i < C x s → D x s ≤ j) ∧ (D x s < j → i ≤ C x s)) :
    ∃ ord : StrictLinOrder Z.length, ∀ x y : Fin Z.length, x < y →
      let e := T.time (Z.get x) (Z.get y)
      (ord.lt y x = true → i ≤ C (Z.get y) e ∧ D (Z.get x) e ≤ j) ∧
      (ord.lt x y = true → C (Z.get x) e ≤ i ∧ j ≤ D (Z.get y) e) := by
  let F := fun p q => p ∈ Z ∧ q ∈ Z ∧ (i < C p (T.time p q) ∨ D q (T.time p q) < j)
  let E := fun u v => markArrow T F (Z.get u) (Z.get v)
  have lt : ∀ {x y : Fin Z.length}, x < y → Z.get x < Z.get y :=
    fun {x y} h => List.pairwise_iff_getElem.mp hz _ _ x.isLt y.isLt h
  have le : ∀ {x y : Fin Z.length}, x ≤ y → Z.get x ≤ Z.get y := by
    intro x y h
    by_cases h' : x = y
    · subst y
      exact Fin.le_refl _
    · exact Fin.le_of_lt (lt (show x < y by omega))
  have mem : ∀ x, Z.get x ∈ Z := fun x => List.get_mem _ x
  obtain ⟨ord,hord⟩ := markBefore_order E
    (fun _ _ _ h k a => markArrow_split T (lt h) (lt k) a)
  refine ⟨ord, ?_⟩
  intro x y hxy
  let e := T.time (Z.get x) (Z.get y)
  have xy := lt hxy
  obtain ⟨hcxy,hdxy⟩ := heq _ (mem x) _ (mem y) xy
  constructor
  · intro hyx
    have path := (hord x y hxy).1 hyx
    obtain ⟨u,v,hxu,huv,hvy,ha,hu,hv'⟩ := path.bridge
      (fun u => markAbove T e (Z.get x) (Z.get u))
      (fun v => markAbove T e (Z.get v) (Z.get x))
      (fun z => markAbove_total T e _ (Z.get z))
      (by simp [markAbove,wireAbove])
      ((markAbove_right T xy).mpr (Nat.le_refl _))
    obtain ⟨p,q,hpy,hxq,⟨hp,hq,hforced⟩,hdpy,hpye,hdxq,hxqe⟩ :=
      markArrow_times T (le hxu) (lt huv) (le hvy) ha hu hv'
    rcases hforced with hc' | hd'
    · have hy : i < C (Z.get y) e :=
        Nat.lt_of_lt_of_le hc' (Nat.le_trans (hc p _ _ hdpy)
          (Nat.le_trans (heq _ hp _ (mem y) hpy).1 (hc _ _ _ hpye)))
      exact ⟨Nat.le_of_lt hy, Nat.le_trans hdxy ((hv _ (mem y) e).1 hy)⟩
    · have hx : D (Z.get x) e < j :=
        Nat.lt_of_le_of_lt (Nat.le_trans (hd _ _ _ hxqe)
          (Nat.le_trans (heq _ (mem x) _ hq hxq).2 (hd q _ _ hdxq))) hd'
      exact ⟨Nat.le_trans ((hv _ (mem x) e).2 hx) hcxy, Nat.le_of_lt hx⟩
  · intro h
    have nf : ¬F (Z.get x) (Z.get y) := fun hf =>
      (hord x y hxy).2 h (.edge hxy (markArrow_direct T xy hf))
    exact ⟨Nat.le_of_not_lt (fun h' => nf ⟨mem x,mem y,.inl h'⟩),
      Nat.le_of_not_lt (fun h' => nf ⟨mem x,mem y,.inr h'⟩)⟩


end MarkOrder

/- The interleaved walk. At time u, a sample (c,d) requires at least
   min c (u - (b - d)) east steps. Taking exactly the maximum of these
   requirements postpones each east run until after the preceding south run. -/
section Sweep

private def eastAt (L : List (Nat × Nat)) (b u : Nat) : Nat :=
  (0 :: L.map (fun v => min v.1 (u - (b - v.2)))).max (by simp)

private theorem eastAt_ge {L : List (Nat × Nat)} {c d : Nat} (b u : Nat)
    (hv : (c,d) ∈ L) : min c (u - (b - d)) ≤ eastAt L b u := by
  apply List.le_max_of_mem
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(c,d), hv, rfl⟩)

private theorem eastAt_le {L : List (Nat × Nat)} {b u k : Nat}
    (h : ∀ c d, (c,d) ∈ L → min c (u - (b - d)) ≤ k) :
    eastAt L b u ≤ k := by
  have hm : eastAt L b u ∈ 0 :: L.map (fun v => min v.1 (u - (b - v.2))) :=
    List.max_mem _
  rcases List.mem_cons.mp hm with hm | hm
  · exact hm ▸ Nat.zero_le _
  obtain ⟨⟨c,d⟩, hcd, he⟩ := List.mem_map.mp hm
  exact he ▸ h c d hcd

private def sweep (L : List (Nat × Nat)) (b u : Nat) : Nat × Nat :=
  let c := eastAt L b u
  (c, b - (u - c))

private theorem sweep_coordinate_order (L : List (Nat × Nat)) (b : Nat) {u v : Nat} (huv : u ≤ v) :
    (sweep L b u).1 ≤ (sweep L b v).1 ∧ (sweep L b v).2 ≤ (sweep L b u).2 := by
  have h : eastAt L b v ≤ eastAt L b u + (v - u) := by
    apply eastAt_le
    intro c d hcd
    have := eastAt_ge b u hcd
    omega
  simp only [sweep]
  refine ⟨eastAt_le ?_, by omega⟩
  intro c d hcd
  have := eastAt_ge b v hcd
  omega

private theorem sweep_unit {L : List (Nat × Nat)} {a b u : Nat}
    (hf : (a,0) ∈ L) (hu : u < a + b) :
    sweep L b (u+1) = ((sweep L b u).1+1, (sweep L b u).2) ∨
    (0 < (sweep L b u).2 ∧ sweep L b (u+1) = ((sweep L b u).1, (sweep L b u).2-1)) := by
  have h1 : eastAt L b u ≤ u := eastAt_le (by intros; omega)
  have h2 : eastAt L b (u+1) ≤ eastAt L b u + 1 := by
    apply eastAt_le
    intro c d hcd
    have := eastAt_ge b u hcd
    omega
  have h3 : eastAt L b u ≤ eastAt L b (u+1) := (sweep_coordinate_order L b (Nat.le_succ u)).1
  have := eastAt_ge b (u+1) hf
  simp only [sweep, Prod.mk.injEq]
  omega

private theorem sweep_sample {L : List (Nat × Nat)} {b i j : Nat} (hj : j ≤ b)
    (hm : (i,j) ∈ L) (h : ∀ c d, (c,d) ∈ L → c ≤ i ∨ d ≤ j) :
    sweep L b (i + (b-j)) = (i,j) := by
  have he : eastAt L b (i + (b-j)) = i := by
    apply Nat.le_antisymm
    · apply eastAt_le
      intro c d hcd
      have := h c d hcd
      omega
    · have := eastAt_ge b (i + (b-j)) hm
      omega
  simp only [sweep, he, Prod.mk.injEq, true_and]
  omega

private theorem sweep_comparable {L : List (Nat × Nat)} {b u v i j c d : Nat}
    (hu : sweep L b u = (i,j)) (hv : sweep L b v = (c,d)) :
    (i ≤ c ∧ d ≤ j) ∨ (c ≤ i ∧ j ≤ d) := by
  rcases Nat.le_total u v with huv | hvu
  · exact .inl (by simpa only [hu, hv] using sweep_coordinate_order L b huv)
  · exact .inr (by simpa only [hu, hv] using sweep_coordinate_order L b hvu)

end Sweep

section Walk
variable {N : Nat} {sg : Signotope3 N} (T : CrossingOrder sg)
  {amb : List (Fin N)} {w a b : Nat} {x y : Fin N} {i j : Nat}

/-- The rectangle can use the global maxima or any larger bounds. -/
def RankBox (amb : List (Fin N)) (w a b : Nat) : Prop :=
  ∀ x ∈ amb, ∀ θ, cupRank T amb w x θ ≤ a ∧ capRank T amb w x θ ≤ b

/-- Include every integer time through one past the last event. Repeated
    samples require no steps. The two extra samples complete the axes. -/
noncomputable def eventVertices (amb : List (Fin N)) (w a b : Nat) (x : Fin N) :
    List (Nat × Nat) :=
  (0,b) :: (((List.range (T.maxT+2)).map fun θ =>
    (cupRank T amb w x θ, capRank T amb w x θ)) ++ [(a,0)])

/-- The first a+b steps form the walk. -/
noncomputable def walkPath (amb : List (Fin N)) (w a b : Nat) (x : Fin N) :
    Nat → Nat × Nat :=
  sweep (eventVertices T amb w a b x) b

def visitsVertex (amb : List (Fin N)) (w a b : Nat) (x : Fin N) (i j : Nat) : Prop :=
  ∃ u, u ≤ a+b ∧ walkPath T amb w a b x u = (i,j)

theorem walkPath_start : walkPath T amb w a b x 0 = (0,b) := by
  have h : eastAt (eventVertices T amb w a b x) b 0 ≤ 0 := eastAt_le (by intros; omega)
  simp [walkPath, sweep, Nat.eq_zero_of_le_zero h]

theorem walkPath_end (hb : RankBox T amb w a b) (hx : x ∈ amb) :
    walkPath T amb w a b x (a+b) = (a,0) := by
  change sweep (eventVertices T amb w a b x) b (a+(b-0)) = _
  apply sweep_sample (Nat.zero_le b) (by simp [eventVertices])
  intro c d h
  simp only [eventVertices, List.mem_cons, List.mem_append, List.mem_map,
    List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with h | ⟨s, _, hs, _⟩ | h
  · omega
  · have := (hb x hx s).1
    omega
  · omega

theorem walkPath_step {u : Nat} (hu : u < a+b) :
    walkPath T amb w a b x (u+1) =
      ((walkPath T amb w a b x u).1+1, (walkPath T amb w a b x u).2) ∨
    (0 < (walkPath T amb w a b x u).2 ∧ walkPath T amb w a b x (u+1) =
      ((walkPath T amb w a b x u).1, (walkPath T amb w a b x u).2-1)) :=
  sweep_unit (by simp [eventVertices]) hu

theorem walkPath_mono {u v : Nat} (h : u ≤ v) :
    (walkPath T amb w a b x u).1 ≤ (walkPath T amb w a b x v).1 ∧
    (walkPath T amb w a b x v).2 ≤ (walkPath T amb w a b x u).2 :=
  sweep_coordinate_order _ _ h

theorem walkPath_time {u : Nat} (hu : u ≤ a+b) :
    (walkPath T amb w a b x u).1 + b = u + (walkPath T amb w a b x u).2 := by
  induction u with
  | zero => simp [walkPath_start]
  | succ u ih =>
    specialize ih (by omega)
    rcases walkPath_step T (amb := amb) (w := w) (x := x) (a := a) (b := b) hu with h | ⟨hp,h⟩
    · rw [h]; simp only; omega
    · rw [h]; simp only; omega

theorem visitsVertex_iff (hi : i ≤ a) (hj : j ≤ b) :
    visitsVertex T amb w a b x i j ↔ walkPath T amb w a b x (i+(b-j)) = (i,j) := by
  constructor
  · rintro ⟨u,hu,h⟩
    have ht := walkPath_time T (amb := amb) (w := w) (x := x) hu
    rw [h] at ht
    simp only at ht
    rwa [show i+(b-j) = u by omega]
  · exact fun h => ⟨_, by omega, h⟩

theorem visitsVertex_rank (hb : RankBox T amb w a b) (hx : x ∈ amb) (θ : Nat) :
    visitsVertex T amb w a b x (cupRank T amb w x θ) (capRank T amb w x θ) := by
  have hmem : (cupRank T amb w x θ, capRank T amb w x θ) ∈ eventVertices T amb w a b x := by
    simp only [eventVertices, List.mem_cons, List.mem_append, List.mem_map]
    right; left
    by_cases hθ : T.maxT < θ
    · exact ⟨T.maxT+1, List.mem_range.mpr (by omega),
        by rw [cupRank_maxT T hθ, capRank_maxT T hθ]⟩
    · exact ⟨θ, List.mem_range.mpr (by omega), rfl⟩
  obtain ⟨hi,hj⟩ := hb x hx θ
  apply (visitsVertex_iff T hi hj).mpr
  apply sweep_sample hj hmem
  intro c d h
  simp only [eventVertices, List.mem_cons, List.mem_append, List.mem_map,
    List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with h | ⟨s, _, hs, ht⟩ | h
  · omega
  · rcases Nat.le_total s θ with hle | hle
    · exact .inl (hs ▸ cupRank_mono_time T hle)
    · exact .inr (ht ▸ capRank_anti_time T hle)
  · omega

theorem visitsVertex_rank_bounds (hb : RankBox T amb w a b) (hx : x ∈ amb)
    (hv : visitsVertex T amb w a b x i j) (θ : Nat) :
    (i < cupRank T amb w x θ → capRank T amb w x θ ≤ j) ∧
    (capRank T amb w x θ < j → i ≤ cupRank T amb w x θ) := by
  obtain ⟨u,_,hu⟩ := hv
  obtain ⟨v,_,hv⟩ := visitsVertex_rank T hb hx θ
  have := sweep_comparable hu hv
  omega

/-- Strictness rules out identical walks. They do share both endpoints. -/
theorem walkPath_ne_w1 (hb : RankBox T amb 1 a b) (hx : x ∈ amb) (hy : y ∈ amb)
    (hxy : x < y) :
    walkPath T amb 1 a b x ≠ walkPath T amb 1 a b y := by
  intro he
  obtain ⟨u,hu,hs⟩ := visitsVertex_rank T hb hy (T.time x y)
  rw [← he] at hs
  have h := (visitsVertex_rank_bounds T hb hx ⟨u,hu,hs⟩ (T.time x y)).2
  exact Nat.not_le_of_lt (cupRank_strict_w1 T hx hy hxy) (h (capRank_strict_w1 T hx hy hxy))

end Walk

theorem rankBox_of_avoid {N t w : Nat} {sg : Signotope3 N} (T : CrossingOrder sg)
    {amb : List (Fin N)} (hw : 1 ≤ w)
    (hc : ¬HasThickCup sg t w) (hd : ¬HasThickCap sg t w) :
    RankBox T amb w (t-1) (t-1) :=
  fun _ _ _ => ⟨cupRank_le T hw hc, capRank_le T hw hd⟩

/-- Late means an inversion of the physical order. -/
def isLate {n : Nat} (ord : StrictLinOrder n) (x y : Fin n) : Prop :=
  x < y ∧ ord.lt y x = true

def isEarly {n : Nat} (ord : StrictLinOrder n) (x y : Fin n) : Prop :=
  x < y ∧ ord.lt x y = true

/-- Equation (6). All ranks are measured in the original ambient list. -/
theorem mark_order_eq6 {N : Nat} {sg : Signotope3 N} (T : CrossingOrder sg)
    {amb Z : List (Fin N)} {w a b i j : Nat} (hw : 1 ≤ w) (hb : RankBox T amb w a b)
    (hz : Z.Pairwise (· < ·)) (hsub : Z ⊆ amb)
    (hv : ∀ x ∈ Z, visitsVertex T amb w a b x i j) :
    ∃ ord : StrictLinOrder Z.length, ∀ x y : Fin Z.length, x < y →
      let e := T.time (Z.get x) (Z.get y)
      (ord.lt y x = true →
        i ≤ cupRank T amb w (Z.get y) e ∧ capRank T amb w (Z.get x) e ≤ j) ∧
      (ord.lt x y = true →
        cupRank T amb w (Z.get x) e ≤ i ∧ j ≤ capRank T amb w (Z.get y) e) :=
  mark_order_core T (cupRank T amb w) (capRank T amb w) Z i j hz
    (fun _ _ _ h => cupRank_mono_time T h) (fun _ _ _ h => capRank_anti_time T h)
    (fun _ hx _ hy h => weak_ranks_eq5 T hw (hsub hx) (hsub hy) h)
    (fun x hx => visitsVertex_rank_bounds T hb (hsub hx) (hv x hx))

section WalkProperties
variable {N : Nat} {sg : Signotope3 N} (T : CrossingOrder sg)
  {amb : List (Fin N)} {w a b u : Nat} {x y : Fin N}

/-- The cup maximum occurs at the end of the sweep. -/
noncomputable def maxCupRank (amb : List (Fin N)) (w : Nat) : Nat :=
  (0 :: amb.map (fun x => cupRank T amb w x (T.maxT+1))).max (by simp)

/-- The cap maximum occurs at the start of the sweep. -/
noncomputable def maxCapRank (amb : List (Fin N)) (w : Nat) : Nat :=
  (0 :: amb.map (fun x => capRank T amb w x 0)).max (by simp)

theorem rankBox_iff : RankBox T amb w a b ↔
    maxCupRank T amb w ≤ a ∧ maxCapRank T amb w ≤ b := by
  constructor
  · intro hb
    constructor
    · have h : maxCupRank T amb w ∈ 0 :: amb.map (fun x => cupRank T amb w x (T.maxT+1)) :=
        List.max_mem _
      rcases List.mem_cons.mp h with h | h
      · exact h ▸ Nat.zero_le _
      obtain ⟨x,hx,he⟩ := List.mem_map.mp h
      exact he ▸ (hb x hx (T.maxT+1)).1
    · have h : maxCapRank T amb w ∈ 0 :: amb.map (fun x => capRank T amb w x 0) :=
        List.max_mem _
      rcases List.mem_cons.mp h with h | h
      · exact h ▸ Nat.zero_le _
      obtain ⟨x,hx,he⟩ := List.mem_map.mp h
      exact he ▸ (hb x hx 0).2
  · rintro ⟨ha,hb⟩ x hx θ
    have hcup : cupRank T amb w x (T.maxT+1) ≤ maxCupRank T amb w := by
      apply List.le_max_of_mem
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
    have hcap : capRank T amb w x 0 ≤ maxCapRank T amb w := by
      apply List.le_max_of_mem
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
    refine ⟨Nat.le_trans ?_ (Nat.le_trans hcup ha),
      Nat.le_trans (capRank_anti_time T (Nat.zero_le _)) (Nat.le_trans hcap hb)⟩
    by_cases hθ : T.maxT < θ
    · exact Nat.le_of_eq (cupRank_maxT T hθ)
    · exact cupRank_mono_time T (by omega)

theorem rankBox_max : RankBox T amb w (maxCupRank T amb w) (maxCapRank T amb w) :=
  (rankBox_iff T).mpr ⟨Nat.le_refl _, Nat.le_refl _⟩

/-- Beyond its last step the walk is already padded with the endpoint. -/
theorem walkPath_padded (hb : RankBox T amb w a b) (hx : x ∈ amb) (hu : a+b ≤ u) :
    walkPath T amb w a b x u = (a,0) := by
  have h := walkPath_mono T (amb := amb) (w := w) (a := a) (b := b) (x := x) hu
  rw [walkPath_end T hb hx] at h
  refine Prod.ext (Nat.le_antisymm ?_ h.1) (Nat.eq_zero_of_le_zero h.2)
  apply eastAt_le
  intro c d hm
  simp only [eventVertices, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil,
    or_false, Prod.mk.injEq] at hm
  rcases hm with h | ⟨s, _, hs, _⟩ | h
  · omega
  · have := (hb x hx s).1
    omega
  · omega

/-- Integer height at step u. -/
noncomputable def walkHeight (amb : List (Fin N)) (w a b : Nat) (x : Fin N) (u : Nat) : Int :=
  let v := walkPath T amb w a b x u
  (v.1 : Int) + v.2 - b

theorem walkHeight_start : walkHeight T amb w a b x 0 = 0 := by
  simp [walkHeight, walkPath_start]

theorem walkHeight_step (hu : u < a+b) :
    walkHeight T amb w a b x (u+1) = walkHeight T amb w a b x u + 1 ∨
    walkHeight T amb w a b x (u+1) = walkHeight T amb w a b x u - 1 := by
  unfold walkHeight
  rcases walkPath_step T (amb := amb) (w := w) (x := x) hu with h | ⟨hp,h⟩
  · left; rw [h]; simp only; omega
  · right; rw [h]; simp only; omega

/-- The difference is witnessed in the finite, unpadded part of the walk. -/
theorem walkHeight_ne_w1 (hb : RankBox T amb 1 a b) (hx : x ∈ amb) (hy : y ∈ amb)
    (hxy : x < y) : ∃ u, u ≤ a+b ∧ walkHeight T amb 1 a b x u ≠ walkHeight T amb 1 a b y u := by
  apply Classical.byContradiction
  intro h
  apply walkPath_ne_w1 T hb hx hy hxy
  funext u
  by_cases hu : u ≤ a+b
  · have he : walkHeight T amb 1 a b x u = walkHeight T amb 1 a b y u :=
      Classical.byContradiction fun hn => h ⟨u,hu,hn⟩
    have h₁ := walkPath_time T (amb := amb) (w := 1) (x := x) hu
    have h₂ := walkPath_time T (amb := amb) (w := 1) (x := y) hu
    simp only [walkHeight] at he
    exact Prod.ext (by omega) (by omega)
  · rw [walkPath_padded T hb hx (by omega), walkPath_padded T hb hy (by omega)]

end WalkProperties

section Interpolation
variable {N : Nat} {sg : Signotope3 N} (T : CrossingOrder sg)
    {amb : List (Fin N)} {w a b : Nat} {x : Fin N}

theorem visitsVertex_endpoints (hb : RankBox T amb w a b) (hx : x ∈ amb) :
    visitsVertex T amb w a b x 0 b ∧ visitsVertex T amb w a b x a 0 :=
  ⟨⟨0, Nat.zero_le _, walkPath_start T⟩, ⟨a+b, Nat.le_refl _, walkPath_end T hb hx⟩⟩

/-- Between successive sample times, the first coordinate stays fixed
    until the south run ends at the next sample's second coordinate.
    The east run then finishes at that sample. -/
theorem walkPath_between (hb : RankBox T amb w a b) (hx : x ∈ amb)
    {θ u : Nat} (ht : θ ≤ T.maxT)
    (hl : cupRank T amb w x θ + (b - capRank T amb w x θ) ≤ u)
    (hr : u ≤ cupRank T amb w x (θ+1) + (b - capRank T amb w x (θ+1))) :
    let c := cupRank T amb w x θ
    let d := capRank T amb w x (θ+1)
    walkPath T amb w a b x u = (max c (u - (b-d)), max d (b - (u-c))) := by
  let L := eventVertices T amb w a b x
  have hm (s : Nat) (hs : s < T.maxT+2) : (cupRank T amb w x s, capRank T amb w x s) ∈ L :=
    List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_map.mpr ⟨s,List.mem_range.mpr hs,rfl⟩))
  let c := cupRank T amb w x θ
  let d := capRank T amb w x (θ+1)
  have he : eastAt L b u = max c (u - (b-d)) := by
    apply Nat.le_antisymm
    · apply eastAt_le
      intro k l h
      simp only [L, eventVertices, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil,
        or_false, Prod.mk.injEq] at h
      rcases h with h | ⟨s, _, hs, hs'⟩ | h
      · omega
      · rcases Nat.le_total s θ with hle | hle
        · have : cupRank T amb w x s ≤ c := cupRank_mono_time T hle
          omega
        · by_cases h : θ = s
          · subst s; unfold c; omega
          · have : capRank T amb w x s ≤ d := capRank_anti_time T (by omega)
            omega
      · omega
    · have h₁ := eastAt_ge b u (hm θ (by omega))
      have h₂ := eastAt_ge b u (hm (θ+1) (by omega))
      unfold c d
      omega
  have hd : d ≤ b := (hb x hx (θ+1)).2
  change (eastAt L b u, b - (u - eastAt L b u)) = (max c (u - (b-d)), max d (b - (u-c)))
  rw [he]
  refine Prod.ext rfl ?_
  simp only
  omega

end Interpolation

section UnequalGroups

variable {N : Nat} {sg : Signotope3 N}

/-- A directed weak comparison. -/
private def tgLe (down : Bool) (a b : Nat) : Prop :=
  if down then a ≤ b else b ≤ a

private theorem tgTrans {b : Bool} {x y z : Nat} (h : tgLe b x y) (k : tgLe b y z) :
    tgLe b x z := by
  cases b <;> simp [tgLe] at * <;> omega

private theorem tgFilter {α : Type} {xs ys : List α} (h : ys.Sublist xs)
    (p : α → Bool) (hp : ∀ x ∈ ys, p x = true) : ys.length ≤ (xs.filter p).length := by
  have hl := (h.filter p).length_le
  rwa [List.filter_eq_self.mpr hp] at hl

private theorem tgMedian {α : Type} (xs : List α) (f : α → Nat) (hn : 0 < xs.length) :
    ∃ y ∈ xs, ∀ b : Bool, ∃ zs : List α, zs.Sublist xs ∧ xs.length ≤ 2 * zs.length ∧
      ∀ z ∈ zs, tgLe b (f z) (f y) := by
  let le := fun x y => decide (f x ≤ f y)
  let ys := xs.mergeSort le
  have hperm : ys.Perm xs := List.mergeSort_perm xs le
  have hlen := hperm.length_eq
  have hs : ys.Pairwise (fun a b => f a ≤ f b) := by
    have hp := List.pairwise_mergeSort (le := le)
      (by simp [le]; intros; omega) (by simp [le]; intros; omega) xs
    simpa [ys, le] using hp
  let k := xs.length / 2
  have hk : k < ys.length := by unfold k; omega
  have hle : ∀ i j (hi : i < ys.length) (hj : j < ys.length), i ≤ j → f ys[i] ≤ f ys[j] := by
    intro i j hi hj hij
    rcases Nat.eq_or_lt_of_le hij with rfl | lt
    · exact Nat.le_refl _
    · exact hs.rel_getElem_of_lt hi hj lt
  refine ⟨ys[k], hperm.mem_iff.mp (List.getElem_mem hk), ?_⟩
  intro b
  classical
  let q := fun z => decide (tgLe b (f z) (f ys[k]))
  refine ⟨xs.filter q, List.filter_sublist, ?_, fun z hz =>
    of_decide_eq_true (List.mem_filter.mp hz).2⟩
  rw [← (hperm.filter q).length_eq]
  cases b
  · have h := tgFilter (List.drop_sublist k ys) q (by
      intro z hz
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
      rw [List.getElem_drop]
      apply decide_eq_true
      exact hle k (k + i) hk _ (by omega))
    rw [List.length_drop] at h
    unfold k at h
    omega
  · have h := tgFilter (List.take_sublist (k + 1) ys) q (by
      intro z hz
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
      rw [List.getElem_take]
      simp only [List.length_take] at hi
      apply decide_eq_true
      exact hle i k _ hk (by omega))
    rw [List.length_take] at h
    unfold k at h
    omega

private theorem tgHalf {α : Type} (X : List α) (P : Bool → α → Prop)
    (h : ∀ x ∈ X, ∃ b, P b x) :
    ∃ b, ∃ Y : List α, Y.Sublist X ∧ X.length ≤ 2 * Y.length ∧ ∀ y ∈ Y, P b y := by
  classical
  let p := fun x => decide (P true x)
  obtain ⟨b, hb⟩ := halfChoice X p
  refine ⟨b, _, List.filter_sublist, hb, ?_⟩
  intro x hx
  obtain ⟨hX, he⟩ := List.mem_filter.mp hx
  have hp : p x = b := beq_iff_eq.mp he
  cases b
  · have hn : ¬ P true x := of_decide_eq_false hp
    obtain ⟨b, hb⟩ := h x hX
    cases b
    · exact hb
    · exact (hn hb).elim
  · exact of_decide_eq_true hp

/- A quarter of the columns in each row gives a column incident
with a quarter of the rows. -/
private theorem tgColumn {α : Type} (A B : List α) (hA : 0 < A.length) (hB : 0 < B.length)
    (P : α → α → Prop)
    (h : ∀ x ∈ A, ∃ Y : List α, Y.Sublist B ∧ B.length ≤ 4 * Y.length ∧ ∀ y ∈ Y, P x y) :
    ∃ y ∈ B, ∃ X : List α, X.Sublist A ∧ A.length ≤ 4 * X.length ∧ ∀ x ∈ X, P x y := by
  classical
  let f := fun y x => decide (P x y)
  apply Classical.byContradiction
  intro hn
  have hu := Shallow.column_bound B A f ((A.length - 1) / 4) (by
    intro y hy
    rw [List.countP_eq_length_filter]
    have hlt : ¬ A.length ≤ 4 * (A.filter (f y)).length := fun hle =>
      hn ⟨y, hy, _, List.filter_sublist, hle, fun x hx =>
        of_decide_eq_true (List.mem_filter.mp hx).2⟩
    omega)
  have hl := Shallow.total_lt A (fun x => B.countP (fun y => f y x)) ((B.length - 1) / 4) (by
    intro x hx
    obtain ⟨Y, hY, hlen, hp⟩ := h x hx
    have := tgFilter hY (fun y => f y x) (fun y hy => decide_eq_true (hp y hy))
    rw [List.countP_eq_length_filter]
    omega)
  have h₁ := Nat.mul_le_mul_left A.length
    (show B.length ≤ ((B.length - 1) / 4 + 1) * 4 by omega)
  have h₂ := Nat.mul_lt_mul_of_pos_left
    (show (A.length - 1) / 4 * 4 < A.length by omega) hB
  rw [← Nat.mul_assoc] at h₁ h₂
  rw [Nat.mul_comm B.length A.length] at h₂
  omega

/- At a fixed anchor y, keeping just one physical side of y turns
the comparison with z into a single monotone test in the row time. -/
private theorem tgPersist (T : CrossingOrder sg) {x x₀ y z : Fin N} {b s : Bool}
    (hy : x < y) (hz : x < z) (hy₀ : x₀ < y) (hz₀ : x₀ < z)
    (hside : decide (z < y) = s)
    (h : tgLe b (T.time x₀ z) (T.time x₀ y))
    (ht : tgLe (b == s) (T.time x y) (T.time x₀ y)) :
    tgLe b (T.time x z) (T.time x y) := by
  subst s
  by_cases eq : z = y
  · subst z; simp [tgLe]
  rcases Fin.lt_or_lt_of_ne eq with hzy | hyz
  · cases b <;> simp [tgLe, hzy] at h ht ⊢ <;>
      rcases sweep_order T hz hzy with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
      rcases sweep_order T hz₀ hzy with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
  · have hzy : ¬ z < y := by omega
    cases b <;> simp [tgLe, hzy] at h ht ⊢ <;>
      rcases sweep_order T hy hyz with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
      rcases sweep_order T hy₀ hyz with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega

/- If each row has half the columns on a prescribed side of its own
cut, extract a rectangle by taking two medians around a fixed anchor. -/
private theorem tgRectangle (T : CrossingOrder sg) (A B : List (Fin N))
    (hA : 0 < A.length) (hB : 0 < B.length)
    (hab : ∀ x ∈ A, ∀ y ∈ B, x < y)
    (b : Bool) (f : Fin N → Nat)
    (h : ∀ x ∈ A, ∃ W : List (Fin N), W.Sublist B ∧ B.length ≤ 2 * W.length ∧
      ∀ y ∈ W, tgLe b (T.time x y) (f x)) :
    ∃ X Y : List (Fin N), X.Sublist A ∧ Y.Sublist B ∧ A.length ≤ 8 * X.length ∧
      B.length ≤ 8 * Y.length ∧ ∀ x ∈ X, ∀ y ∈ Y, tgLe b (T.time x y) (f x) := by
  let P := fun x y => tgLe b (T.time x y) (f x) ∧
    ∃ Z : List (Fin N), Z.Sublist B ∧ B.length ≤ 4 * Z.length ∧
      ∀ z ∈ Z, tgLe b (T.time x z) (T.time x y)
  have plenty : ∀ x ∈ A, ∃ Y : List (Fin N), Y.Sublist B ∧ B.length ≤ 4 * Y.length ∧
      ∀ y ∈ Y, P x y := by
    intro x hx
    obtain ⟨W, hw, hlen, hside⟩ := h x hx
    obtain ⟨m, _, hm⟩ := tgMedian W (T.time x) (by omega)
    obtain ⟨Z, hz, hlz, hh⟩ := hm b
    obtain ⟨Y, hy, hly, hk⟩ := hm (!b)
    refine ⟨Y, hy.trans hw, by omega, ?_⟩
    intro y hY
    refine ⟨hside y (hy.subset hY), Z, hz.trans hw, by omega, ?_⟩
    intro z hZ
    have hv := hk y hY
    exact tgTrans (hh z hZ) (by cases b <;> exact hv)
  obtain ⟨y, hy, V, hv, hlv, hvp⟩ := tgColumn A B hA hB P plenty
  obtain ⟨x₀, hx₀, hm⟩ := tgMedian V (fun x => T.time x y) (by omega)
  obtain ⟨Z, hz, hlz, hz₀⟩ := (hvp x₀ hx₀).2
  obtain ⟨s, Y, hyz, hly, hside⟩ := tgHalf Z
    (fun s z => decide (z < y) = s) (fun z _ => ⟨_, rfl⟩)
  obtain ⟨X, hxv, hlx, htime⟩ := hm (b == s)
  refine ⟨X, Y, hxv.trans hv, hyz.trans hz, by omega, by omega, ?_⟩
  intro x hx z hZ
  have hxA := hv.subset (hxv.subset hx)
  have hx₀A := hv.subset hx₀
  have hzB := hz.subset (hyz.subset hZ)
  exact tgTrans (tgPersist T (hab _ hxA _ hy) (hab _ hxA _ hzB)
    (hab _ hx₀A _ hy) (hab _ hx₀A _ hzB) (hside _ hZ) (hz₀ _ (hyz.subset hZ)) (htime _ hx))
    (hvp _ (hxv.subset hx)).1

/-- Unequal successive sets contain a monochromatic triple of sublists.
A median at each anchor gives a factor 128 in the first coordinate. -/
theorem three_groups_unequal (sg : Signotope3 N) (A B C : List (Fin N))
    (ha : A.Pairwise (· < ·)) (hb : B.Pairwise (· < ·)) (hc : C.Pairwise (· < ·))
    (hab : ∀ x ∈ A, ∀ y ∈ B, x < y) (hbc : ∀ y ∈ B, ∀ z ∈ C, y < z)
    (hA : 16 ≤ A.length) (hB : 16 ≤ B.length) (hC : 16 ≤ C.length) :
    ∃ X Y Z : List (Fin N), ∃ v : Bool,
      X ⊆ A ∧ Y ⊆ B ∧ Z ⊆ C ∧
      X.Pairwise (· < ·) ∧ Y.Pairwise (· < ·) ∧ Z.Pairwise (· < ·) ∧
      A.length ≤ 128 * X.length ∧ A.length ≤ 9248 * X.length ∧
      A.length ≤ 2 ^ 14 * X.length ∧ B.length ≤ 8 * Y.length ∧ C.length ≤ 8 * Z.length ∧
      ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, sg.chi x y z = v := by
  obtain ⟨T⟩ := exists_crossingOrder sg
  have med := fun x => tgMedian C (T.time x) (by omega)
  let f := fun x => T.time x (Classical.choose (med x))
  let P := fun b x => ∃ W : List (Fin N), W.Sublist B ∧ B.length ≤ 2 * W.length ∧
      ∀ y ∈ W, tgLe b (T.time x y) (f x)
  have hp : ∀ x ∈ A, ∃ b, P b x := by
    intro x _
    exact tgHalf B (fun b y => tgLe b (T.time x y) (f x)) (by
      intro y _
      rcases Nat.le_total (T.time x y) (f x) with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩)
  obtain ⟨v, D, hd, hld, hpd⟩ := tgHalf A P hp
  obtain ⟨E, Y, he, hy, hle, hly, hey⟩ := tgRectangle T D B (by omega) (by omega)
    (fun _ hx => hab _ (hd.subset hx)) v f hpd
  obtain ⟨y₀, hy₀⟩ := List.exists_mem_of_ne_nil B (show B ≠ [] from
    List.length_pos_iff.mp (by omega))
  have hec : ∀ x ∈ E, ∀ z ∈ C, x < z := fun _ hx _ hz =>
    Fin.lt_trans (hab _ (hd.subset (he.subset hx)) _ hy₀) (hbc _ hy₀ _ hz)
  obtain ⟨X, Z, hx, hz, hlx, hlz, hxz⟩ := tgRectangle T E C (by omega) (by omega)
    hec (!v) f (fun x _ => (Classical.choose_spec (med x)).2 (!v))
  have hxa := (hx.trans he).trans hd
  refine ⟨X, Y, Z, v, hxa.subset, hy.subset, hz.subset,
    ha.sublist hxa, hb.sublist hy, hc.sublist hz, by omega, by omega, by omega, hly, hlz, ?_⟩
  intro x hX y hY z hZ
  have h₁ := hey _ (hx.subset hX) _ hY
  have h₂ := hxz _ hX _ hZ
  have hxy := hab _ (hxa.subset hX) _ (hy.subset hY)
  have hyz := hbc _ (hy.subset hY) _ (hz.subset hZ)
  rcases sweep_order T hxy hyz with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;>
    cases v <;> simp [tgLe] at h₁ h₂ <;> first | exact h | omega

/- Ordered thinning of a list of parts. It may discard whole parts.
Every surviving part is a sorted subset of its original part. -/
private inductive TgSub : List (List (Fin N)) → List (List (Fin N)) → Prop where
  | nil {ps} : TgSub [] ps
  | cons {A X ps qs} : X ⊆ A → X.Pairwise (· < ·) → TgSub qs ps →
      TgSub (X :: qs) (A :: ps)
  | skip {A ps qs} : TgSub qs ps → TgSub qs (A :: ps)

variable {ps qs rs : List (List (Fin N))} {A : List (Fin N)}

private theorem TgSub.refl (h : ∀ P ∈ ps, P.Pairwise (· < ·)) : TgSub ps ps := by
  induction ps with
  | nil => exact .nil
  | cons A ps ih =>
    exact .cons (fun _ h => h) (h _ List.mem_cons_self)
      (ih fun _ hp => h _ (List.mem_cons_of_mem _ hp))

private theorem TgSub.trans (h : TgSub rs qs) (k : TgSub qs ps) : TgSub rs ps := by
  induction k generalizing rs with
  | nil => cases h; exact .nil
  | skip _ ih => exact .skip (ih h)
  | cons ha _ _ ih =>
    cases h with
    | nil => exact .nil
    | skip hs => exact .skip (ih hs)
    | cons hx hs hk => exact .cons (fun _ h => ha (hx h)) hs (ih hk)

private theorem TgSub.len (h : TgSub qs ps) : qs.length ≤ ps.length := by
  induction h with
  | nil => exact Nat.zero_le _
  | cons _ _ _ ih => exact Nat.succ_le_succ ih
  | skip _ ih => exact Nat.le.step ih

private theorem TgSub.head (h : TgSub qs (A :: ps)) (hl : qs.length = (A :: ps).length) :
    ∃ X xs, qs = X :: xs ∧ X ⊆ A ∧ TgSub xs ps ∧ xs.length = ps.length := by
  cases h with
  | nil => simp at hl
  | skip hs => have := hs.len; simp at hl; omega
  | cons hx _ hs => exact ⟨_, _, rfl, hx, hs, by simpa using hl⟩

private theorem TgSub.mem (h : TgSub qs ps) :
    ∀ X ∈ qs, X.Pairwise (· < ·) ∧ ∃ P ∈ ps, X ⊆ P := by
  induction h with
  | nil => simp
  | cons hx hs _ ih =>
    intro X hX
    rcases List.mem_cons.mp hX with rfl | hX
    · exact ⟨hs, _, List.mem_cons_self, hx⟩
    · obtain ⟨he, Q, hQ, hsub⟩ := ih _ hX
      exact ⟨he, Q, List.mem_cons_of_mem _ hQ, hsub⟩
  | skip _ ih =>
    intro X hX
    obtain ⟨he, Q, hQ, hsub⟩ := ih _ hX
    exact ⟨he, Q, List.mem_cons_of_mem _ hQ, hsub⟩

private theorem TgSub.pairs (h : TgSub qs ps) {E : Fin N → Fin N → Prop}
    (hE : ps.Pairwise (fun P Q => ∀ x ∈ P, ∀ y ∈ Q, E x y)) :
    qs.Pairwise (fun P Q => ∀ x ∈ P, ∀ y ∈ Q, E x y) := by
  induction h with
  | nil => exact .nil
  | cons hx _ hq ih =>
    obtain ⟨hu, hr⟩ := List.pairwise_cons.mp hE
    refine List.pairwise_cons.mpr ⟨?_, ih hr⟩
    intro Y hY x hX y hy
    obtain ⟨_, P, hP, hs⟩ := hq.mem Y hY
    exact hu P hP x (hx hX) y (hs hy)
  | skip _ ih => exact ih (List.pairwise_cons.mp hE).2

private theorem TgSub.sep (h : TgSub qs ps) {w R : Nat} (hs : SeparatedParts ps w)
    (hw : ∀ P ∈ qs, R ≤ P.length) : SeparatedParts qs R :=
  ⟨fun P hp => ⟨(h.mem P hp).1, hw _ hp⟩, h.pairs hs.2⟩

private def TgChain (sg : Signotope3 N) (parts : List (List (Fin N))) (R l : Nat) (v : Bool) :=
  ∃ ss : List (List (Fin N)), TgSub ss parts ∧ ss.length = l ∧
    (∀ P ∈ ss, R ≤ P.length) ∧ ConsecParts sg v ss

/- With each shift of the three-part window the required width drops
by a factor 8. A part entering the first position still has 2^14 R. -/
private theorem tgWindow (sg : Signotope3 N) (v : Bool) {R : Nat} (hR : 1 ≤ R)
    (ps : List (List (Fin N))) (A B : List (Fin N))
    (hs : SeparatedParts (A :: B :: ps) 0)
    (ha : 2 ^ 14 * R ≤ A.length) (hb : 2 ^ 17 * R ≤ B.length)
    (hw : ∀ P ∈ ps, 2 ^ 20 * R ≤ P.length) :
    TgChain sg (A :: B :: ps) R 3 (!v) ∨
    TgChain sg (A :: B :: ps) R (A :: B :: ps).length v := by
  induction ps generalizing A B with
  | nil =>
    right
    refine ⟨_, TgSub.refl (fun _ hp => (hs.1 _ hp).1), rfl, ?_, trivial⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro P (rfl | rfl) <;> omega
  | cons C ps ih =>
    have hc := hw C List.mem_cons_self
    have h₁ := List.pairwise_cons.mp hs.2
    have h₂ := List.pairwise_cons.mp h₁.2
    obtain ⟨X, Y, Z, u, hx, hy, hz, sx, sy, sz, _, _, lx, ly, lz, hsign⟩ :=
      three_groups_unequal sg A B C (hs.1 A (by simp)).1 (hs.1 B (by simp)).1
        (hs.1 C (by simp)).1 (h₁.1 _ List.mem_cons_self) (h₂.1 _ List.mem_cons_self)
        (by omega) (by omega) (by omega)
    by_cases e : u = v
    · subst u
      have hid : TgSub ps ps := TgSub.refl (fun P hp => (hs.1 P (by simp [hp])).1)
      have hYZ : TgSub (Y :: Z :: ps) (B :: C :: ps) :=
        .cons hy sy (.cons hz sz hid)
      have htail : TgSub (Y :: Z :: ps) (A :: B :: C :: ps) := .skip hYZ
      have hwin := ih Y Z (htail.sep hs (fun _ _ => Nat.zero_le _))
        (by omega) (by omega) (fun _ hp => hw _ (List.mem_cons_of_mem _ hp))
      rcases hwin with ⟨ss, hsub, hl, hw', hh⟩ | ⟨ss, hsub, hl, hw', hh⟩
      · exact .inl ⟨ss, hsub.trans htail, hl, hw', hh⟩
      · right
        obtain ⟨Y', qs, rfl, sy', ht, htlen⟩ := hsub.head hl
        obtain ⟨Z', rs, rfl, sz', _, _⟩ := ht.head htlen
        refine ⟨_, .cons hx sx (hsub.trans hYZ), congrArg Nat.succ hl, ?_, ?_⟩
        · intro P hp
          rcases List.mem_cons.mp hp with rfl | hp
          · omega
          · exact hw' P hp
        · exact ⟨fun x hX y hY z hZ => hsign x hX y (sy' hY) z (sz' hZ), hh⟩
    · have he : u = !v := by cases u <;> cases v <;> simp at e ⊢
      rw [he] at hsign
      left
      have hsub : TgSub [X, Y, Z] (A :: B :: C :: ps) :=
        .cons hx sx (.cons hy sy (.cons hz sz .nil))
      refine ⟨_, hsub, rfl, ?_, ⟨hsign, trivial⟩⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro P (rfl | rfl | rfl) <;> omega

/-- At a tested leaf, thin successive large parts to the target chain
while retaining every inherited cross-pair relation. -/
theorem three_groups_chain {N p q R : Nat} (sg : Signotope3 N)
    (E : Fin N → Fin N → Prop) (U : List (Fin N)) (ps : List (List (Fin N)))
    (hR : 1 ≤ R) (hmin : min p q = 3) (hlen : ps.length = max p q)
    (hs : SeparatedParts ps (2 ^ 64 * R))
    (hsub : ∀ P ∈ ps, P ⊆ U)
    (hE : ps.Pairwise (fun P Q => ∀ x ∈ P, ∀ y ∈ Q, E x y)) :
    ∃ qs : List (List (Fin N)), SeparatedParts qs R ∧ (∀ P ∈ qs, P ⊆ U) ∧
      qs.Pairwise (fun P Q => ∀ x ∈ P, ∀ y ∈ Q, E x y) ∧
      ((qs.length = p ∧ ConsecParts sg true qs) ∨ (qs.length = q ∧ ConsecParts sg false qs)) := by
  have window (v : Bool) :
      TgChain sg ps R 3 (!v) ∨ TgChain sg ps R (max p q) v := by
    rw [← hlen]
    match ps with
    | [] => simp at hlen; omega
    | [A] => simp at hlen; omega
    | A :: B :: rest =>
      have h₁ := (hs.1 A (by simp)).2
      have h₂ := (hs.1 B (by simp)).2
      apply tgWindow sg v hR rest A B
        ⟨fun P hp => ⟨(hs.1 P hp).1, Nat.zero_le _⟩, hs.2⟩ (by omega) (by omega)
      intro P hp
      have := (hs.1 P (by simp [hp])).2
      omega
  have alt : TgChain sg ps R p true ∨ TgChain sg ps R q false := by
    rcases Nat.le_total p q with h | h
    · have hp : p = 3 := by omega
      rw [hp]
      simpa only [Nat.max_eq_right h, Bool.not_false] using window false
    · have hq : q = 3 := by omega
      rw [hq]
      simpa only [Nat.max_eq_left h, Bool.not_true] using (window true).symm
  have subpart : ∀ {qs}, TgSub qs ps → ∀ P ∈ qs, P ⊆ U := by
    intro qs ht P hp
    obtain ⟨_, Q, hQ, hpq⟩ := ht.mem _ hp
    exact fun _ hx => hsub _ hQ (hpq hx)
  rcases alt with ⟨qs, ht, hl, hw, hc⟩ | ⟨qs, ht, hl, hw, hc⟩
  · exact ⟨qs, ht.sep hs hw, subpart ht, ht.pairs hE, .inl ⟨hl, hc⟩⟩
  · exact ⟨qs, ht.sep hs hw, subpart ht, ht.pairs hE, .inr ⟨hl, hc⟩⟩

end UnequalGroups

section MarkChunks

private def markReverse {n : Nat} (ord : StrictLinOrder n) : StrictLinOrder n where
  lt x y := ord.lt y x
  irrefl := ord.irrefl
  asymm h := ord.asymm h
  total h := (ord.total h).symm
  trans h k := ord.trans k h

/-- Sort within each block and recover the corresponding physical labels.
The cross-block relation and all block sizes are preserved. -/
private theorem lift_mark_blocks {N u : Nat} {U : List (Fin N)}
    (hU : U.Pairwise (· < ·)) (R : Fin N → Fin N → Prop)
    {ps : List (List (Fin U.length))}
    (hs : ∀ P ∈ ps, P.Nodup ∧ u ≤ P.length)
    (hr : ps.Pairwise (fun P Q => ∀ x ∈ P, ∀ y ∈ Q,
      x < y ∧ R (U.get x) (U.get y))) :
    ∃ cs : List (List (Fin N)), SeparatedParts cs u ∧
      (∀ P ∈ cs, P ⊆ U) ∧
      cs.Pairwise (fun P Q => ∀ x ∈ P, ∀ y ∈ Q, R x y) ∧
      cs.map List.length = ps.map List.length := by
  let f := fun P : List (Fin U.length) => (sortFin P).map U.get
  have lt : ∀ {x y : Fin U.length}, x < y → U.get x < U.get y :=
    fun {x y} h => List.pairwise_iff_getElem.mp hU _ _ x.isLt y.isLt h
  have size : ∀ P ∈ ps, (f P).length = P.length := by
    intro P hp
    exact (List.length_map (f := U.get)).trans (sortFin_spec P (hs P hp).1).2.1
  have cross : (ps.map f).Pairwise (fun P Q => ∀ x ∈ P, ∀ y ∈ Q, x < y ∧ R x y) := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ hr
    intro P Q hp hq hpq x hx y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
    have h := hpq i (((sortFin_spec P (hs P hp).1).2.2 i).mp hi)
      j (((sortFin_spec Q (hs Q hq).1).2.2 j).mp hj)
    exact ⟨lt h.1,h.2⟩
  refine ⟨ps.map f, ⟨?_,cross.imp (fun h x hx y hy => (h x hx y hy).1)⟩, ?_,
    cross.imp (fun h x hx y hy => (h x hx y hy).2), ?_⟩
  · intro P hp
    obtain ⟨B,hb,rfl⟩ := List.mem_map.mp hp
    exact ⟨List.pairwise_map.mpr ((sortFin_spec B (hs B hb).1).1.imp (fun h => lt h)),
      (size B hb).symm ▸ (hs B hb).2⟩
  · intro P hp x hx
    obtain ⟨B,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact List.get_mem _ _
  · rw [List.map_map]
    exact List.map_congr_left size

/-- Apply the two-order lemma to the reversed mark order. Increasing
blocks would be late, so the returned chunks have early cross-pairs. -/
private theorem orders_chunks {N u J : Nat} {U : List (Fin N)}
    (hU : U.Pairwise (· < ·)) (hu : 1 ≤ u) (hJ : 1 ≤ J)
    (ord : StrictLinOrder U.length) (L E : Fin N → Fin N → Prop)
    (hspec : ∀ x y : Fin U.length, x < y →
      (ord.lt y x = true → L (U.get x) (U.get y)) ∧
      (ord.lt x y = true → E (U.get x) (U.get y)))
    (hno : ∀ ps : List (List (Fin N)), ps.length = J → SeparatedParts ps u →
      (∀ P ∈ ps, P ⊆ U) →
      ps.Pairwise (fun P Q => ∀ x ∈ P, ∀ y ∈ Q, L x y) → False) :
    ∃ cs : List (List (Fin N)), SeparatedParts cs 1 ∧
      (∀ P ∈ cs, P ⊆ U ∧ P.length ≤ 4*u) ∧
      cs.Pairwise (fun P Q => ∀ x ∈ P, ∀ y ∈ Q, E x y) ∧
      U.length ≤ 200*J*cs.flatten.length := by
  have impossible : ¬ ∃ bs, bs.length = J ∧
      IsBlockSeq stdOrder (markReverse ord) u true bs := by
    rintro ⟨bs,hl,hw,hp⟩
    obtain ⟨cs,hsep,hsub,hpair,hsize⟩ := lift_mark_blocks hU L hw
      (hp.imp (by
        intro B C h x hx y hy
        obtain ⟨hxy,hord⟩ := h x hx y hy
        have lt : x < y := of_decide_eq_true hxy
        exact ⟨lt,(hspec x y lt).1 hord⟩))
    apply hno cs _ hsep hsub hpair
    simpa only [List.length_map,hl] using congrArg List.length hsize
  obtain ⟨bs,⟨hw,hp⟩,hlen⟩ := two_orders_lemma stdOrder (markReverse ord) hu hJ impossible
  obtain ⟨cs,hsep,hsub,hpair,hsize⟩ := lift_mark_blocks (u := 1) (ps := bs) hU E
    (fun B hb => ⟨(hw B hb).2.1,List.length_pos_iff.mpr (hw B hb).1⟩)
    (hp.imp (by
      intro B C h x hx y hy
      obtain ⟨hxy,hord⟩ := h x hx y hy
      have lt : x < y := of_decide_eq_true hxy
      exact ⟨lt,(hspec x y lt).2 hord⟩))
  refine ⟨cs,hsep,?_,hpair,?_⟩
  · intro P hp'
    have hm : P.length ∈ bs.map List.length :=
      hsize ▸ List.mem_map.mpr ⟨P,hp',rfl⟩
    obtain ⟨B,hb,he⟩ := List.mem_map.mp hm
    exact ⟨hsub P hp',he ▸ (hw B hb).2.2⟩
  · rw [List.length_flatten,hsize]
    exact hlen

end MarkChunks

/-- Select J successive slices, discarding any unused suffix. -/
private theorem slice_sets {N J u : Nat} {U : List (Fin N)}
    (hU : U.Pairwise (· < ·)) (h : J * u ≤ U.length) :
    ∃ ps : List (List (Fin N)), ps.length = J ∧ SeparatedParts ps u ∧ (∀ P ∈ ps, P ⊆ U) := by
  induction J generalizing U with
  | zero => exact ⟨[], by simp [SeparatedParts]⟩
  | succ J ih =>
    rw [Nat.succ_mul] at h
    obtain ⟨ps, hlen, hs, hsub⟩ := ih (U := U.drop u) hU.drop (by rw [List.length_drop]; omega)
    refine ⟨U.take u :: ps, by simp [hlen], ⟨?_, ?_⟩, ?_⟩
    · intro P hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨hU.take, by rw [List.length_take]; omega⟩
      · exact hs.1 _ hp
    · exact List.pairwise_cons.mpr ⟨fun Q hq _ hx _ hy =>
        hU.rel_of_mem_take_of_mem_drop hx (hsub Q hq hy), hs.2⟩
    · intro P hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact List.take_subset _ _
      · exact (hsub P hp).trans (List.drop_subset _ _)

/-- A block of a sorted flattening contains every intervening label. -/
private theorem trim_mem_block {N : Nat} {U B : List (Fin N)} {bs : List (List (Fin N))}
    {x z y : Fin N} (hU : U.Pairwise (· < ·)) (hbs : bs.flatten = U) (hb : B ∈ bs)
    (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ U) (hxz : x < z) (hzy : z < y) :
    z ∈ B := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hb
  rw [List.flatten_append, List.flatten_cons] at hbs
  rw [← hbs] at hz hU
  rcases List.mem_append.mp hz with hp | h
  · have := hU.rel_of_mem_append hp (List.mem_append_left _ hx)
    omega
  rcases List.mem_append.mp h with h | hp
  · exact h
  · have := (List.pairwise_append.mp hU).2.1.rel_of_mem_append hy hp
    omega

/-- Keeping the first u labels leaves at least R discarded labels in
each set. A block spanning the gap would contain more than R labels. -/
private theorem trim_sets {N R u : Nat} {U : List (Fin N)} {bs ps : List (List (Fin N))}
    (hU : U.Pairwise (· < ·)) (hbs : bs.flatten = U) (hs : ∀ B ∈ bs, B.length ≤ R)
    (hp : SeparatedParts ps (u + R)) (hsub : ∀ P ∈ ps, P ⊆ U) (L : Fin N → Fin N → Prop)
    (hl : ps.Pairwise (fun P Q => ∀ x ∈ P, ∀ y ∈ Q, L x y)) :
    ∃ qs : List (List (Fin N)), qs.length = ps.length ∧ SeparatedParts qs u ∧
      (∀ Q ∈ qs, Q ⊆ U) ∧
      qs.Pairwise (fun P Q => ∀ x ∈ P, ∀ y ∈ Q, L x y ∧ ∀ B ∈ bs, x ∈ B → y ∉ B) := by
  refine ⟨ps.map (List.take u), List.length_map _, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro Q hq
    obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hq
    obtain ⟨ho, hw⟩ := hp.1 P hP
    exact ⟨ho.take, by rw [List.length_take]; omega⟩
  · apply List.pairwise_map.mpr
    exact hp.2.imp fun h x hx y hy =>
      h x (List.mem_of_mem_take hx) y (List.mem_of_mem_take hy)
  · intro Q hq
    obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hq
    exact (List.take_subset _ _).trans (hsub P hP)
  · apply List.pairwise_map.mpr
    refine (hp.2.and hl).imp_of_mem ?_
    intro P Q hP _ ho x hx y hy
    have hyQ := List.mem_of_mem_take hy
    refine ⟨ho.2 _ (List.mem_of_mem_take hx) _ hyQ, ?_⟩
    intro B hB hxB hyB
    obtain ⟨hpw, hlen⟩ := hp.1 P hP
    have hnd : (x :: P.drop u).Nodup := List.nodup_cons.mpr
      ⟨fun hz => (Fin.lt_irrefl _) (hpw.rel_of_mem_take_of_mem_drop hx hz),
        hpw.drop.imp fun h => Fin.ne_of_lt h⟩
    have hinc : x :: P.drop u ⊆ B := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxB
      have hzP := List.mem_of_mem_drop hz
      exact trim_mem_block hU hbs hB hxB hyB (hsub _ hP hzP)
        (hpw.rel_of_mem_take_of_mem_drop hx hz) (ho.1 _ hzP _ hyQ)
    have hsize := Nat.le_trans (hnd.length_le_of_subset hinc) (hs B hB)
    rw [List.length_cons, List.length_drop] at hsize
    omega

section MarkPascal

private theorem blk_choose_pos {a b : Nat} (h : b ≤ a) : 1 ≤ choose a b := by
  induction a generalizing b with
  | zero =>
    have : b = 0 := by omega
    rw [this, choose_zero_right]
    exact Nat.le_refl _
  | succ a ih =>
    cases b with
    | zero =>
      rw [choose_zero_right]
      exact Nat.le_refl _
    | succ b =>
      rw [choose]
      exact Nat.le_trans (ih (b := b) (by omega)) (Nat.le_add_right _ _)

private theorem mark_leaf_factor {p q : Nat} (h : min p q = 3) :
    max p q ≤ 3 * C_es p q := by
  unfold C_es
  by_cases hp : p = 3
  · rw [hp, show 3 - 2 = 1 by rfl, choose_one_right]
    omega
  · have hq : q = 3 := by omega
    rw [hq, choose_symm (show p - 2 ≤ p + 3 - 4 by omega),
      show p + 3 - 4 - (p - 2) = 1 by omega, choose_one_right]
    omega

/-- Multiply by the next depth weight to absorb a single step of loss. -/
private theorem mark_weight_step {B D n s : Nat} (hD : D + 1 ≤ B)
    (h : (B - 1) * n ≤ B * s) : D * n ≤ (D + 1) * s := by
  have hmul : B * D ≤ (D + 1) * (B - 1) := by
    rw [Nat.mul_comm (D + 1), Nat.sub_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  apply Nat.le_of_mul_le_mul_left (c := B) _ (by omega)
  calc
    B * (D * n) = B * D * n := (Nat.mul_assoc _ _ _).symm
    _ ≤ (D + 1) * (B - 1) * n := Nat.mul_le_mul_right _ hmul
    _ = (D + 1) * ((B - 1) * n) := Nat.mul_assoc _ _ _
    _ ≤ (D + 1) * (B * s) := Nat.mul_le_mul_left _ h
    _ = B * ((D + 1) * s) := by ac_rfl

/-- The linear weight is the Bernoulli lower bound on the accumulated
retention. It increases by one from each parent to either child. -/
private theorem stage_pascal {t K : Nat} (ht : 3 ≤ t) (P : Nat → Nat → Nat → Prop)
    (hleaf : ∀ p q n, min p q = 3 → P p q n → n ≤ max p q * K)
    (hnext : ∀ p q n, 4 ≤ p → 4 ≤ q → P p q n →
      ∃ l r, P (p-1) q l ∧ P p (q-1) r ∧ (16*t-1)*n ≤ 16*t*(l+r))
    {p q n : Nat} (hp : 3 ≤ p) (hq : 3 ≤ q) (hd : p+q ≤ 2*t+10) (hn : P p q n) :
    n ≤ 6 * C_es p q * K := by
  have weighted : ∀ m p q n, p + q = m → 3 ≤ p → 3 ≤ q → m ≤ 8*t → P p q n →
      (16*t - m) * n ≤ 16*t * (3 * C_es p q * K) := by
    intro m
    induction m with
    | zero => intros; omega
    | succ m ih =>
      intro i j z hij hi hj hm hz
      by_cases hmin : min i j = 3
      · exact Nat.mul_le_mul (Nat.sub_le _ _)
          (Nat.le_trans (hleaf i j z hmin hz) (Nat.mul_le_mul_right K (mark_leaf_factor hmin)))
      obtain ⟨l,r,hl,hr,hs⟩ := hnext i j z (by omega) (by omega) hz
      have left := ih (i-1) j l (by omega) (by omega) hj (by omega) hl
      have right := ih i (j-1) r (by omega) hi (by omega) (by omega) hr
      apply Nat.le_trans (mark_weight_step (D := 16*t - (m+1)) (by omega) hs)
      rw [show 16*t - (m+1) + 1 = 16*t - m by omega, C_es_pascal hi hj,
        Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.mul_add]
      exact Nat.add_le_add left right
  have h := weighted (p+q) p q n rfl hp hq (by omega) hn
  apply Nat.le_of_mul_le_mul_left (c := 8*t) _ (by omega)
  calc
    8*t*n ≤ (16*t - (p+q)) * n := Nat.mul_le_mul_right _ (by omega)
    _ ≤ 16*t * (3 * C_es p q * K) := h
    _ = 8*t * (6 * C_es p q * K) := by
      rw [show (16 : Nat) = 8 * 2 by decide, show (6 : Nat) = 2 * 3 by decide]
      ac_rfl

end MarkPascal

/- Only the tested step of Section 3 is used below. Keep its predicates
   in a dedicated namespace so this file can be imported independently. -/
namespace MarkBlocks

variable {N : Nat}

/-- A partition into consecutive nonempty blocks, in physical order. -/
def IsBlockPartition (U : List (Fin N)) (bs : List (List (Fin N))) (R : Nat) : Prop :=
  bs.flatten = U ∧ ∀ B ∈ bs, B ≠ [] ∧ B.length ≤ R

/-- For separated parts, excluding shared blocks also gives strict block order. -/
def PartsInDistinctBlocks (bs ps : List (List (Fin N))) : Prop :=
  ps.Pairwise fun P Q => ∀ x ∈ P, ∀ y ∈ Q, ∀ B ∈ bs, x ∈ B → y ∉ B

def HasBoostedCup (sg : Signotope3 N) (t w p : Nat) (U : List (Fin N))
    (bs : List (List (Fin N))) (edgeTest : Fin N → Fin N → Prop) : Prop :=
  ∃ ps : List (List (Fin N)), ps.length = p ∧ SeparatedParts ps w ∧
    (∀ P ∈ ps, P ⊆ U) ∧ PartsInDistinctBlocks bs ps ∧ ConsecParts sg true ps ∧
    (∀ rs A B, ps = rs ++ [A,B] → L_blk w ≤ A.length ∧ F_blk t w ≤ B.length) ∧
    (∀ A B rs, ps = A :: B :: rs → ∀ x ∈ A, ∀ y ∈ B, edgeTest x y)

def HasBoostedCap (sg : Signotope3 N) (t w q : Nat) (U : List (Fin N))
    (bs : List (List (Fin N))) (edgeTest : Fin N → Fin N → Prop) : Prop :=
  ∃ ps : List (List (Fin N)), ps.length = q ∧ SeparatedParts ps w ∧
    (∀ P ∈ ps, P ⊆ U) ∧ PartsInDistinctBlocks bs ps ∧ ConsecParts sg false ps ∧
    (∀ A B rs, ps = A :: B :: rs → F_blk t w ≤ A.length ∧ L_blk w ≤ B.length) ∧
    (∀ rs A B, ps = rs ++ [A,B] → ∀ x ∈ A, ∀ y ∈ B, edgeTest x y)

end MarkBlocks

open MarkBlocks in
/-- The tested block step (3), with the same edge relation in both children. -/
structure BlockStepOracle {N : Nat} (sg : Signotope3 N) (t w : Nat) : Prop where
  block_step_eq3 : ∀ {p q R : Nat} {U : List (Fin N)} {bs : List (List (Fin N))}
    (edgeTest : Fin N → Fin N → Prop),
    3 ≤ t → 1 ≤ w → ¬HasThickCup sg t w → ¬HasThickCap sg t w →
    4 ≤ p → 4 ≤ q → 2 * G0_blk t w ≤ R →
    U.Pairwise (· < ·) → IsBlockPartition U bs R →
    ¬HasBoostedCup sg t w p U bs edgeTest → ¬HasBoostedCap sg t w q U bs edgeTest →
    ∃ U₁ U₂ : List (Fin N), ∃ bs₁ bs₂ : List (List (Fin N)),
      U₁ ⊆ U ∧ U₂ ⊆ U ∧ U₁.Pairwise (· < ·) ∧ U₂.Pairwise (· < ·) ∧
      IsBlockPartition U₁ bs₁ R ∧ IsBlockPartition U₂ bs₂ R ∧
      ¬HasBoostedCup sg t w (p-1) U₁ bs₁ edgeTest ∧
      ¬HasBoostedCap sg t w q U₁ bs₁ edgeTest ∧
      ¬HasBoostedCup sg t w p U₂ bs₂ edgeTest ∧
      ¬HasBoostedCap sg t w (q-1) U₂ bs₂ edgeTest ∧
      (16*t-1) * (U.length + 2*G0_blk t w) ≤
        16*t * ((U₁.length + 2*G0_blk t w) + (U₂.length + 2*G0_blk t w))

/- Section 5. The lower mark furnishes the fixed edge test. The induction
   hypothesis only needs early cross-pairs in the *current* partition. -/
section CommonMarks
open MarkBlocks

variable {N t w a b R p q i j d e : Nat} {sg : Signotope3 N}
    {T : CrossingOrder sg} {amb U Z : List (Fin N)} {bs : List (List (Fin N))}

private def lateAt (T : CrossingOrder sg) (amb : List (Fin N)) (w i j : Nat) (x y : Fin N) :=
  i ≤ cupRank T amb w y (T.time x y) ∧ capRank T amb w x (T.time x y) ≤ j

private def earlyAt (T : CrossingOrder sg) (amb : List (Fin N)) (w i j : Nat) (x y : Fin N) :=
  cupRank T amb w x (T.time x y) ≤ i ∧ j ≤ capRank T amb w y (T.time x y)

private theorem cross_first {ps : List (List (Fin N))} {E : Fin N → Fin N → Prop}
    (h : ps.Pairwise fun P Q => ∀ x ∈ P, ∀ y ∈ Q, E x y)
    {A B rs} (he : ps = A :: B :: rs) :
    ∀ x ∈ A, ∀ y ∈ B, E x y := by
  subst ps
  exact (List.pairwise_cons.mp h).1 B (by simp)

private theorem cross_last {ps : List (List (Fin N))} {E : Fin N → Fin N → Prop}
    (h : ps.Pairwise fun P Q => ∀ x ∈ P, ∀ y ∈ Q, E x y)
    {rs A B} (he : ps = rs ++ [A,B]) :
    ∀ x ∈ A, ∀ y ∈ B, E x y := by
  subst ps
  exact cross_first (List.pairwise_append.mp h).2.1 rfl

private theorem cross_of_blocks {E : Fin N → Fin N → Prop}
    (hU : U.Pairwise (· < ·)) (hbs : bs.flatten = U)
    (hc : bs.Pairwise fun B C => ∀ x ∈ B, ∀ y ∈ C, E x y)
    {x y : Fin N} (hx : x ∈ U) (hy : y ∈ U) (hxy : x < y)
    (hs : ∀ B ∈ bs, x ∈ B → y ∉ B) : E x y := by
  subst U
  induction bs with
  | nil => simp at hx
  | cons B bs ih =>
    rw [List.flatten_cons] at hU hx hy
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hy with hy | hy
      · exact False.elim (hs B (by simp) hx hy)
      obtain ⟨C, hC, hy⟩ := List.mem_flatten.mp hy
      exact (List.pairwise_cons.mp hc).1 C hC x hx y hy
    · rcases List.mem_append.mp hy with hy | hy
      · have := hU.rel_of_mem_append hy hx
        omega
      exact ih (List.pairwise_cons.mp hc).2
        (fun C hC => hs C (List.mem_cons_of_mem B hC)) (List.pairwise_append.mp hU).2.1 hx hy

private theorem stage_root (t : Nat) (hw : 1 ≤ w) (hU : U.Pairwise (· < ·)) (hu : U ⊆ amb)
    (hbs : bs.flatten = U)
    (hc : bs.Pairwise fun B C => ∀ x ∈ B, ∀ y ∈ C, earlyAt T amb w (i+d) (j-e) x y) :
    ¬HasBoostedCup sg t w (d+5) U bs (lateAt T amb w i j) ∧
    ¬HasBoostedCap sg t w (e+5) U bs (lateAt T amb w i j) := by
  have lift : ∀ ps : List (List (Fin N)), SeparatedParts ps w → (∀ P ∈ ps, P ⊆ U) →
      PartsInDistinctBlocks bs ps →
      ps.Pairwise fun A B => ∀ x ∈ A, ∀ y ∈ B, earlyAt T amb w (i+d) (j-e) x y := by
    intro ps hsep hsub hdist
    apply List.pairwise_iff_forall_sublist.mpr
    intro A B hAB
    have hlt := List.pairwise_iff_forall_sublist.mp hsep.2 hAB
    have hs := List.pairwise_iff_forall_sublist.mp hdist hAB
    exact fun x hx y hy => cross_of_blocks hU hbs hc
      (hsub A (hAB.subset (by simp)) hx) (hsub B (hAB.subset (by simp)) hy)
      (hlt x hx y hy) (hs x hx y hy)
  constructor
  · rintro ⟨ps, hlen, hsep, hsub, hdist, hcon, _, htest⟩
    have he := lift ps hsep hsub hdist
    have := cup_len_between_marks T (i := i) (d := d) (l := d+4) hw hlen hsep hcon
      (fun P hP => (hsub P hP).trans hu)
      (fun A B rs h x hx y hy => (htest A B rs h x hx y hy).1)
      (fun _ _ _ h x hx y hy => (cross_last he h x hx y hy).1)
    omega
  · rintro ⟨ps, hlen, hsep, hsub, hdist, hcon, _, htest⟩
    have he := lift ps hsep hsub hdist
    have := cap_len_between_marks T (j := j) (e := e) (l := e+4) hw hlen hsep hcon
      (fun P hP => (hsub P hP).trans hu)
      (fun _ _ _ h x hx y hy => (cross_first he h x hx y hy).2)
      (fun rs A B h x hx y hy => (htest rs A B h x hx y hy).2)
    omega

private theorem boosted_sizes (ht : 3 ≤ t) (hw : 1 ≤ w) (hr : 2*G0_blk t w ≤ R) :
    1 ≤ R ∧ w ≤ R ∧ L_blk w ≤ R ∧ F_blk t w ≤ R := by
  have ht' : 1 ≤ t := by omega
  have h1 := Nat.le_mul_of_pos_right (2^29*t) ht'
  have h2 := Nat.le_mul_of_pos_right (2^29*t*t) ht'
  have h3 := Nat.mul_le_mul_right w (Nat.le_trans h1 h2)
  have h4 := Nat.mul_le_mul_right w (show 2^18*t ≤ 2^29*t by omega)
  have h5 := Nat.mul_le_mul_right w (show 32 ≤ 2^18*t by omega)
  unfold G0_blk at hr
  unfold F_blk L_blk
  omega

/-- Even when the sizes differ, trimming to 2^64 R leaves enough
    labels for the three-group iteration and all terminal boosts. -/
private theorem leaf_no_sets (ht : 3 ≤ t) (hw : 1 ≤ w) (hr : 2*G0_blk t w ≤ R)
    (hU : U.Pairwise (· < ·)) (hb : IsBlockPartition U bs R)
    {L : Fin N → Fin N → Prop} (hpq : min p q = 3)
    (hnc : ¬HasBoostedCup sg t w p U bs L)
    (hnd : ¬HasBoostedCap sg t w q U bs L)
    (ps : List (List (Fin N))) (hlen : ps.length = max p q)
    (hs : SeparatedParts ps (2^65 * R)) (hsub : ∀ P ∈ ps, P ⊆ U)
    (hl : ps.Pairwise (fun P Q => ∀ x ∈ P, ∀ y ∈ Q, L x y)) : False := by
  obtain ⟨hR, hwR, hL, hF⟩ := boosted_sizes ht hw hr
  have hsep : SeparatedParts ps (2^64 * R + R) :=
    ⟨fun P hP => ⟨(hs.1 P hP).1, by have := (hs.1 P hP).2; omega⟩, hs.2⟩
  obtain ⟨qs, hq, hqs, hqu, hqe⟩ :=
    trim_sets hU hb.1 (fun B hB => (hb.2 B hB).2) hsep hsub L hl
  let E := fun x y => L x y ∧ ∀ B ∈ bs, x ∈ B → y ∉ B
  obtain ⟨rs, hrs, hru, hre, hc⟩ :=
    three_groups_chain sg E U qs hR hpq (hq.trans hlen) hqs hqu hqe
  have hwide : SeparatedParts rs w :=
    ⟨fun P hP => ⟨(hrs.1 P hP).1, Nat.le_trans hwR (hrs.1 P hP).2⟩, hrs.2⟩
  have hd : PartsInDistinctBlocks bs rs :=
    hre.imp fun h x hx y hy => (h x hx y hy).2
  rcases hc with ⟨hlen', hc⟩ | ⟨hlen', hc⟩
  · apply hnc
    refine ⟨rs, hlen', hwide, hru, hd, hc, ?_, ?_⟩
    · intro pref A B he
      exact ⟨Nat.le_trans hL (hrs.1 A (by simp [he])).2,
        Nat.le_trans hF (hrs.1 B (by simp [he])).2⟩
    · exact fun _ _ _ h x hx y hy => (cross_first hre h x hx y hy).1
  · apply hnd
    refine ⟨rs, hlen', hwide, hru, hd, hc, ?_, ?_⟩
    · intro A B tail he
      exact ⟨Nat.le_trans hF (hrs.1 A (by simp [he])).2,
        Nat.le_trans hL (hrs.1 B (by simp [he])).2⟩
    · exact fun _ _ _ h x hx y hy => (cross_last hre h x hx y hy).1

/-- A mark for every prefix, including the empty prefix and the full list. -/
def visitsMarks (T : CrossingOrder sg) (amb : List (Fin N)) (w a b : Nat) (x : Fin N)
    (steps : List (Nat × Nat)) : Prop :=
  ∀ pre post, steps = pre ++ post →
    visitsVertex T amb w a b x (pre.map Prod.fst).sum (b - (pre.map Prod.snd).sum)

private def stageWeight (steps : List (Nat × Nat)) : Nat :=
  2 ^ (94 * steps.length) *
    (steps.map (fun (d,e) => choose (d+e+6) (d+3))).prod

private theorem stageWeight_pos (steps : List (Nat × Nat)) : 1 ≤ stageWeight steps := by
  unfold stageWeight
  apply Nat.mul_pos (Nat.pow_pos (by decide))
  induction steps with
  | nil => simp
  | cons s steps ih =>
    rw [List.map_cons, List.prod_cons]
    exact Nat.mul_pos (blk_choose_pos (by omega)) ih

private theorem stageWeight_append (pre : List (Nat × Nat)) (d e : Nat) (R : Nat) :
    6 * C_es (d+5) (e+5) * (2^82 * R * stageWeight pre) ≤
      R * stageWeight (pre ++ [(d,e)]) := by
  have hbin : C_es (d+5) (e+5) = choose (d+e+6) (d+3) := by
    unfold C_es
    rw [show d+5+(e+5)-4 = d+e+6 by omega, show d+5-2 = d+3 by omega]
  rw [hbin]
  calc
    _ = 6 * 2^82 * (R * stageWeight pre * choose (d+e+6) (d+3)) := by ac_rfl
    _ ≤ 2^94 * (R * stageWeight pre * choose (d+e+6) (d+3)) :=
      Nat.mul_le_mul_right _ (by decide)
    _ = _ := by
      simp only [stageWeight, List.length_append, List.length_cons, List.length_nil,
        Nat.mul_add, Nat.mul_one, Nat.pow_add, List.map_append, List.map_cons,
        List.map_nil, List.prod_append, List.prod_cons, List.prod_nil]
      ac_rfl

/-- The corrected first interval. All pairs are already late, so use
    consecutive slices of size u+R and discard the last R of each slice.
    There is no assumption that a pair of bands is impossible. -/
private theorem first_leaf_bound {J G : Nat} {L : Fin N → Fin N → Prop}
    (hU : U.Pairwise (· < ·)) (hJ : 1 ≤ J) (hR : 1 ≤ R) (hr : 2*G ≤ R)
    (hb : IsBlockPartition U bs R) (hall : ∀ x ∈ U, ∀ y ∈ U, L x y)
    (hno : ∀ ps : List (List (Fin N)), ps.length = J → SeparatedParts ps (2^65 * R) →
      (∀ P ∈ ps, P ⊆ U) → ps.Pairwise (fun P Q => ∀ x ∈ P, ∀ y ∈ Q, L x y) → False) :
    U.length + 2*G ≤ J * (2^82 * R * stageWeight []) := by
  let u := 2^65 * R
  have hn : U.length < J * (u + R) := by
    apply Nat.lt_of_not_ge
    intro h
    obtain ⟨ps, hlen, hs, hsub⟩ := slice_sets hU h
    have hall' : ps.Pairwise (fun P Q => ∀ x ∈ P, ∀ y ∈ Q, L x y) :=
      hs.2.imp_of_mem fun hP hQ _ x hx y hy => hall x (hsub _ hP hx) y (hsub _ hQ hy)
    obtain ⟨qs, hq, hqs, hqu, hqe⟩ :=
      trim_sets hU hb.1 (fun B hB => (hb.2 B hB).2) hs hsub L hall'
    exact hno qs (hq.trans hlen) hqs hqu (hqe.imp fun h x hx y hy => (h x hx y hy).1)
  have h66 : U.length < 2^66 * J * R := calc
    U.length < J * (u + R) := hn
    _ < J * (2*u) := Nat.mul_lt_mul_of_pos_left (by unfold u; omega) hJ
    _ = 2 * J * u := by ac_rfl
    _ = 2^66 * J * R := by
      unfold u
      rw [show (2 : Nat)^66 = 2 * 2^65 by decide]
      ac_rfl
  have h67 : U.length + 2*G < 2^67 * J * R := by
    have : R ≤ J * R := Nat.le_mul_of_pos_left R hJ
    rw [Nat.mul_assoc] at h66 ⊢
    omega
  calc
    _ ≤ 2^67 * J * R := Nat.le_of_lt h67
    _ ≤ 2^82 * J * R := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    _ = _ := by simp only [stageWeight, List.length_nil, Nat.mul_zero, Nat.pow_zero,
                            List.map_nil, List.prod_nil, Nat.mul_one]; ac_rfl

private theorem next_leaf_bound {n h J G W : Nat}
    (hJ : 1 ≤ J) (hW : 1 ≤ W) (hr : 2*G ≤ R) (hn : n ≤ 200*J*h)
    (hi : h + 2*G ≤ 4*(2^65 * R) * W) :
    n + 2*G ≤ J * (2^82 * R * W) := by
  have h0 : 2*G ≤ J * R * W := Nat.le_trans hr
    (Nat.le_trans (Nat.le_mul_of_pos_left _ hJ) (Nat.le_mul_of_pos_right _ hW))
  calc
    n + 2*G ≤ 200*J * (4 * (2^65 * R) * W) + J * R * W :=
      Nat.add_le_add (Nat.le_trans hn (Nat.mul_le_mul_left _ (Nat.le_trans
        (Nat.le_add_right _ _) hi))) h0
    _ = (200 * 4 * 2^65 + 1) * (J * R * W) := by rw [Nat.add_mul, Nat.one_mul]; ac_rfl
    _ ≤ 2^82 * (J * R * W) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ac_rfl

private def StageBound (T : CrossingOrder sg) (amb Z : List (Fin N)) (t w b : Nat)
    (steps : List (Nat × Nat)) : Prop :=
  ∀ {U : List (Fin N)} {bs : List (List (Fin N))} {R : Nat},
    U.Pairwise (· < ·) → U ⊆ Z → 2*G0_blk t w ≤ R → IsBlockPartition U bs R →
    (bs.Pairwise fun B C => ∀ x ∈ B, ∀ y ∈ C,
      earlyAt T amb w (steps.map Prod.fst).sum (b - (steps.map Prod.snd).sum) x y) →
    U.length + 2*G0_blk t w ≤ R * stageWeight steps

private theorem charge_leaf {pre : List (Nat × Nat)}
    (ht : 3 ≤ t) (hw : 1 ≤ w) (hb : RankBox T amb w a b) (hz : Z ⊆ amb)
    (hv : ∀ x ∈ Z, visitsVertex T amb w a b x (pre.map Prod.fst).sum
      (b - (pre.map Prod.snd).sum))
    (ih : pre ≠ [] → StageBound T amb Z t w b pre)
    (hU : U.Pairwise (· < ·)) (hu : U ⊆ Z) (hr : 2*G0_blk t w ≤ R)
    (hbs : IsBlockPartition U bs R) (hpq : min p q = 3)
    (hnc : ¬HasBoostedCup sg t w p U bs
      (lateAt T amb w (pre.map Prod.fst).sum (b - (pre.map Prod.snd).sum)))
    (hnd : ¬HasBoostedCap sg t w q U bs
      (lateAt T amb w (pre.map Prod.fst).sum (b - (pre.map Prod.snd).sum))) :
    U.length + 2*G0_blk t w ≤ max p q * (2^82 * R * stageWeight pre) := by
  have hno := leaf_no_sets ht hw hr hU hbs hpq hnc hnd
  have hJ : 1 ≤ max p q := by omega
  have hR := (boosted_sizes ht hw hr).1
  by_cases hpre : pre = []
  · subst pre
    apply first_leaf_bound hU hJ hR hr hbs _ hno
    intro x hx y _
    exact ⟨Nat.zero_le _, (hb x (hz (hu hx)) (T.time x y)).2⟩
  · let i := (pre.map Prod.fst).sum
    let j := b - (pre.map Prod.snd).sum
    obtain ⟨ord, hord⟩ := mark_order_eq6 T hw hb hU (hu.trans hz) (fun x hx => hv x (hu hx))
    obtain ⟨cs, hcs, hsub, he, hn⟩ :=
      orders_chunks hU (u := 2^65 * R) (by omega) hJ ord
        (lateAt T amb w i j) (earlyAt T amb w i j) hord hno
    -- The next stage uses only its new upper-mark comparisons. Therefore
    -- the sorted chunks themselves suffice as its consecutive blocks.
    have hs : cs.flatten.Pairwise (· < ·) :=
      List.pairwise_flatten.mpr ⟨fun C hC => (hcs.1 C hC).1, hcs.2⟩
    have hsub' : cs.flatten ⊆ Z := by
      intro x hx
      obtain ⟨C,hC,hx⟩ := List.mem_flatten.mp hx
      exact hu ((hsub C hC).1 hx)
    have hpart : IsBlockPartition cs.flatten cs (4*(2^65 * R)) :=
      ⟨rfl, fun C hC => ⟨List.ne_nil_of_length_pos (hcs.1 C hC).2, (hsub C hC).2⟩⟩
    have hi := ih hpre hs hsub' (by omega) hpart he
    exact next_leaf_bound hJ (stageWeight_pos _) hr hn hi

private theorem append_stage {pre : List (Nat × Nat)}
    (hStep : BlockStepOracle sg t w) (ht : 3 ≤ t) (hw : 1 ≤ w)
    (hc : ¬HasThickCup sg t w) (hd : ¬HasThickCap sg t w)
    (hb : RankBox T amb w a b) (hz : Z ⊆ amb)
    (hv : ∀ x ∈ Z, visitsMarks T amb w a b x (pre ++ [(d,e)]))
    (hde : d + e ≤ 2*t)
    (ih : pre ≠ [] → StageBound T amb Z t w b pre) :
    StageBound T amb Z t w b (pre ++ [(d,e)]) := by
  intro U bs R hU hu hr hbs he
  let i := (pre.map Prod.fst).sum
  let j := b - (pre.map Prod.snd).sum
  let L := lateAt T amb w i j
  have he' : bs.Pairwise (fun B C => ∀ x ∈ B, ∀ y ∈ C, earlyAt T amb w (i+d) (j-e) x y) := by
    simpa only [i, j, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, Nat.add_zero, Nat.sub_sub] using he
  have hroot := stage_root t hw hU (hu.trans hz) hbs.1 he'
  have hmark : ∀ x ∈ Z, visitsVertex T amb w a b x i j :=
    fun x hx => hv x hx pre [(d,e)] rfl
  let P := fun p q n => ∃ V : List (Fin N), ∃ cs : List (List (Fin N)),
    V.Pairwise (· < ·) ∧ V ⊆ Z ∧ IsBlockPartition V cs R ∧
    ¬HasBoostedCup sg t w p V cs L ∧ ¬HasBoostedCap sg t w q V cs L ∧
    n = V.length + 2*G0_blk t w
  have hleaf : ∀ p q n, min p q = 3 → P p q n →
      n ≤ max p q * (2^82 * R * stageWeight pre) := by
    rintro p q _ hpq ⟨V,cs,hV,hvZ,hcs,hnc,hnd,rfl⟩
    exact charge_leaf ht hw hb hz hmark ih hV hvZ hr hcs hpq hnc hnd
  have hnext : ∀ p q n, 4 ≤ p → 4 ≤ q → P p q n →
      ∃ l r, P (p-1) q l ∧ P p (q-1) r ∧ (16*t-1)*n ≤ 16*t*(l+r) := by
    rintro p q _ hp hq ⟨V,cs,hV,hvZ,hcs,hnc,hnd,rfl⟩
    obtain ⟨V₁,V₂,cs₁,cs₂,h₁,h₂,hv₁,hv₂,hbs₁,hbs₂,hc₁,hd₁,hc₂,hd₂,hsize⟩ :=
      hStep.block_step_eq3 L ht hw hc hd hp hq hr hV hcs hnc hnd
    exact ⟨_, _, ⟨V₁,cs₁,hv₁,h₁.trans hvZ,hbs₁,hc₁,hd₁,rfl⟩,
      ⟨V₂,cs₂,hv₂,h₂.trans hvZ,hbs₂,hc₂,hd₂,rfl⟩, hsize⟩
  have hbase : P (d+5) (e+5) (U.length + 2*G0_blk t w) :=
    ⟨U,bs,hU,hu,hbs,hroot.1,hroot.2,rfl⟩
  exact Nat.le_trans (stage_pascal ht P hleaf hnext (by omega) (by omega) (by omega) hbase)
    (stageWeight_append pre d e R)

private theorem stages_bound (hStep : BlockStepOracle sg t w) (ht : 3 ≤ t) (hw : 1 ≤ w)
    (hc : ¬HasThickCup sg t w) (hd : ¬HasThickCap sg t w)
    (hb : RankBox T amb w a b) (hz : Z ⊆ amb)
    (steps : List (Nat × Nat)) (hne : steps ≠ [])
    (hs : (steps.map Prod.fst).sum + (steps.map Prod.snd).sum ≤ 2*t)
    (hv : ∀ x ∈ Z, visitsMarks T amb w a b x steps) :
    StageBound T amb Z t w b steps := by
  rw [← List.reverse_reverse steps] at hne hs hv ⊢
  generalize steps.reverse = rev at hne hs hv ⊢
  induction rev with
  | nil => exact False.elim (hne rfl)
  | cons de rev ih =>
    obtain ⟨d,e⟩ := de
    rw [List.reverse_cons] at hs hv ⊢
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil, Nat.add_zero] at hs
    apply append_stage hStep ht hw hc hd hb hz hv (by omega)
    intro hrev
    apply ih hrev (by omega)
    intro x hx pre post he
    apply hv x hx pre (post ++ [(d,e)])
    rw [he, List.append_assoc]

/-- Equation (7), for any rectangle bounding the two ranks. All marks
    use one ambient set. Only the tested block step is required. -/
theorem common_mark_lemma_eq7 {k : Nat} (hStep : BlockStepOracle sg t w)
    (T : CrossingOrder sg) (ht : 3 ≤ t) (hw : 1 ≤ w)
    (hc : ¬HasThickCup sg t w) (hd : ¬HasThickCap sg t w)
    (_hamb : amb.Pairwise (· < ·)) (hb : RankBox T amb w a b)
    (ha : a ≤ t-1) (hb' : b ≤ t-1)
    (steps : List (Nat × Nat)) (hk : 1 ≤ k) (hlen : steps.length = k)
    (_hpos : ∀ de ∈ steps, 1 ≤ de.1 + de.2)
    (he : (steps.map Prod.fst).sum = a) (hs : (steps.map Prod.snd).sum = b)
    (hZ : Z.Pairwise (· < ·)) (hz : Z ⊆ amb)
    (hv : ∀ x ∈ Z, visitsMarks T amb w a b x steps) :
    Z.length ≤ G0_blk t w * 2 ^ (100 * k) *
      (steps.map (fun (d,e) => choose (d+e+6) (d+3))).prod := by
  let R := 2 * G0_blk t w
  let bs := Z.map (fun x => [x])
  have hR : 1 ≤ R := (boosted_sizes ht hw (Nat.le_refl _)).1
  have hbs : IsBlockPartition Z bs R := by
    constructor
    · have flatten : ∀ xs : List (Fin N), (xs.map (fun x => [x])).flatten = xs := by
        intro xs
        induction xs with
        | nil => rfl
        | cons x xs ih => simp [ih]
      exact flatten Z
    · intro B hB
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hB
      exact ⟨by simp, hR⟩
  have hfinal : bs.Pairwise fun B C => ∀ x ∈ B, ∀ y ∈ C, earlyAt T amb w a 0 x y := by
    apply List.pairwise_map.mpr
    apply hZ.imp_of_mem
    intro x y hx _ _ u hu v hv'
    have heq : u = x := List.mem_singleton.mp hu
    subst u
    exact ⟨(hb x (hz hx) _).1, Nat.zero_le _⟩
  have hne : steps ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hbound := stages_bound hStep ht hw hc hd hb hz steps hne (by omega) hv
    hZ (List.Subset.refl _) (Nat.le_refl _) hbs
    (by rw [he, hs, Nat.sub_self]; exact hfinal)
  have hp : 2 * 2 ^ (94 * k) ≤ 2 ^ (100 * k) := by
    rw [Nat.mul_comm, ← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc
    Z.length ≤ R * stageWeight steps := Nat.le_trans (Nat.le_add_right _ _) hbound
    _ = G0_blk t w * (2 * 2 ^ (94 * k)) *
        (steps.map (fun (d,e) => choose (d+e+6) (d+3))).prod := by
      unfold stageWeight R
      rw [hlen]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp)

end CommonMarks

end PosFracSignotopes.Block
