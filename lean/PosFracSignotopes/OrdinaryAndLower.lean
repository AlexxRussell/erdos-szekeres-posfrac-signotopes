module
public import PosFracSignotopes.Signotope
public import PosFracSignotopes.ThickDefs
import all PosFracSignotopes.Signotope
import all PosFracSignotopes.ThickDefs
public section
namespace PosFracSignotopes.Thick

/-! ## Ordinary cup and cap thresholds -/

private theorem ord_sorted_sublist {N : Nat} {L X : List (Fin N)}
    (hl : L.Pairwise (· < ·)) (hx : X.Pairwise (· < ·)) (hs : L ⊆ X) :
    L.Sublist X := by
  induction X generalizing L with
  | nil =>
    cases L with
    | nil => exact .slnil
    | cons a L => exact False.elim (List.not_mem_nil (hs List.mem_cons_self))
  | cons a X ih =>
    obtain ⟨ha, hX⟩ := List.pairwise_cons.mp hx
    by_cases ham : a ∈ L
    · cases L with
      | nil => exact False.elim (List.not_mem_nil ham)
      | cons b L =>
        obtain ⟨hb, hL⟩ := List.pairwise_cons.mp hl
        have he : b = a := by
          rcases List.mem_cons.mp (hs List.mem_cons_self) with eq | h
          · exact eq
          · have hab := ha b h
            rcases List.mem_cons.mp ham with eq | haL
            · exact eq.symm
            · have := hb a haL
              omega
        subst b
        apply List.Sublist.cons_cons
        refine ih hL hX ?_
        intro z hz
        rcases List.mem_cons.mp (hs (List.mem_cons_of_mem a hz)) with eq | h
        · have := hb z hz
          omega
        · exact h
    · apply List.Sublist.cons
      refine ih hl hX ?_
      intro z hz
      rcases List.mem_cons.mp (hs hz) with rfl | h
      · exact False.elim (ham hz)
      · exact h

private theorem ord_last_pair {α : Type} (L : List α) (hl : 2 ≤ L.length) :
    ∃ (T : List α) (p x : α), L = T ++ [p, x] := by
  induction L with
  | nil => simp at hl
  | cons a L ih =>
    by_cases h : 2 ≤ L.length
    · obtain ⟨T, p, x, rfl⟩ := ih h
      exact ⟨a :: T, p, x, rfl⟩
    · cases L with
      | nil => simp at hl
      | cons p L =>
        cases L with
        | nil => exact ⟨[], a, p, rfl⟩
        | cons => simp at h

private theorem ord_extend {N : Nat} (sg : Signotope3 N) (T : List (Fin N))
    {p x q : Fin N} (hc : PosFracSignotopes.Base.ConsecConst sg true (T ++ [p, x]))
    (h : sg.chi p x q = true) :
    PosFracSignotopes.Base.ConsecConst sg true (T ++ [p, x, q]) := by
  induction T with
  | nil => exact ⟨h, trivial⟩
  | cons a T ih =>
    cases T with
    | nil => exact ⟨hc.1, ih hc.2⟩
    | cons b T =>
      cases T with
      | nil => exact ⟨hc.1, ih hc.2⟩
      | cons => exact ⟨hc.1, ih hc.2⟩

private theorem ord_partition {α : Type} (m : α → Bool) (X : List α) :
    (X.filter m).length + (X.filter (fun x => !m x)).length = X.length := by
  induction X with
  | nil => rfl
  | cons a X ih =>
    cases h : m a <;> simp [List.filter, h] <;> omega

/-- Mark the endpoints of cups of length one short of the target. -/
theorem ord_es_sublist {a b N : Nat} (sg : Signotope3 N) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (X : List (Fin N)) (hx : X.Pairwise (· < ·)) (hn : C_es a b + 1 ≤ X.length) :
    (∃ L, L.Sublist X ∧ L.length = a ∧ IsCup sg L) ∨
    (∃ L, L.Sublist X ∧ L.length = b ∧ IsCap sg L) := by
  classical
  by_cases hbase : a = 2 ∨ b = 2
  · have hC : C_es a b = 1 := by
      unfold C_es
      rcases hbase with rfl | rfl
      · exact choose_zero_right _
      · rw [show a + 2 - 4 = a - 2 by omega, choose_self]
    have hlen : 2 ≤ X.length := by omega
    cases X with
    | nil => simp at hlen
    | cons x X =>
      cases X with
      | nil => simp at hlen
      | cons y X =>
        have hs : [x, y].Sublist (x :: y :: X) := List.sublist_append_left [x, y] X
        rcases hbase with rfl | rfl
        · exact Or.inl ⟨_, hs, rfl, hx.sublist hs, trivial⟩
        · exact Or.inr ⟨_, hs, rfl, hx.sublist hs, trivial⟩
  have ha3 : 3 ≤ a := by omega
  have hb3 : 3 ≤ b := by omega
  let mark (x : Fin N) : Prop := ∃ (T : List (Fin N)) (p : Fin N),
    (T ++ [p, x]).Sublist X ∧ (T ++ [p, x]).length = a - 1 ∧ IsCup sg (T ++ [p, x])
  let m (x : Fin N) := decide (mark x)
  have hs : (X.filter m).Sublist X := List.filter_sublist
  have hu : (X.filter (fun x => !m x)).Sublist X := List.filter_sublist
  by_cases hsmall : (X.filter m).length ≤ C_es a (b-1)
  · have hp := ord_partition m X
    rw [C_es_pascal ha3 hb3] at hn
    rcases ord_es_sublist (a := a-1) (b := b) sg (by omega) hb _ (hx.sublist hu)
        (by omega) with ⟨L, hL, hl, hc⟩ | ⟨L, hL, hl, hc⟩
    · obtain ⟨T, p, x, rfl⟩ := ord_last_pair L (by omega)
      have hmem := hL.mem (show x ∈ T ++ [p, x] by simp)
      have hm : mark x := ⟨T, p, hL.trans hu, hl, hc⟩
      have hno := (List.mem_filter.mp hmem).2
      simp [m, hm] at hno
    · exact Or.inr ⟨_, hL.trans hu, hl, hc⟩
  rcases ord_es_sublist (a := a) (b := b-1) sg ha (by omega) _ (hx.sublist hs)
      (by omega) with ⟨L, hL, hl, hc⟩ | ⟨L, hL, hl, hc⟩
  · exact Or.inl ⟨_, hL.trans hs, hl, hc⟩
  cases L with
  | nil => simp at hl; omega
  | cons x L =>
    cases L with
    | nil => simp at hl; omega
    | cons q R =>
      have hm : mark x := of_decide_eq_true (List.mem_filter.mp (hL.mem List.mem_cons_self)).2
      obtain ⟨T, p, ht, hlen, htc⟩ := hm
      have hpx : p < x := (List.pairwise_cons.mp (List.pairwise_append.mp htc.1).2.1).1 x
        List.mem_cons_self
      have hxq : x < q := (List.pairwise_cons.mp hc.1).1 q List.mem_cons_self
      cases h : sg.chi p x q with
      | true =>
        have hsort : (T ++ [p, x, q]).Pairwise (· < ·) := by
          rw [show T ++ [p, x, q] = T ++ [p, x] ++ [q] by simp]
          refine List.pairwise_append.mpr ⟨htc.1, List.pairwise_singleton _ _, ?_⟩
          intro z hz w hw
          obtain rfl := List.mem_singleton.mp hw
          rcases List.mem_append.mp hz with hz | hz
          · have : z < x := (List.pairwise_append.mp htc.1).2.2 z hz x (by simp)
            omega
          · simp at hz
            omega
        have hsub : T ++ [p, x, q] ⊆ X := by
          rw [show T ++ [p, x, q] = T ++ [p, x] ++ [q] by simp]
          refine List.append_subset.mpr ⟨ht.subset, ?_⟩
          intro z hz
          obtain rfl := List.mem_singleton.mp hz
          exact (hL.trans hs).mem (by simp)
        left
        refine ⟨_, ord_sorted_sublist hsort hx hsub, ?_, hsort, ord_extend sg T htc.2 h⟩
        simp at hlen ⊢
        omega
      | false =>
        have hsort : (p :: x :: q :: R).Pairwise (· < ·) := by
          refine List.pairwise_cons.mpr ⟨?_, hc.1⟩
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact hpx
          · have := (List.pairwise_cons.mp hc.1).1 z hz
            omega
        have hsub : p :: x :: q :: R ⊆ X :=
          List.cons_subset.mpr ⟨ht.mem (by simp), (hL.trans hs).subset⟩
        right
        refine ⟨_, ord_sorted_sublist hsort hx hsub, ?_, hsort, h, hc.2⟩
        simp at hl ⊢
        omega
termination_by a + b
decreasing_by all_goals omega

/-- The ordinary asymmetric Erdos-Szekeres threshold. -/
theorem ord_es_bound : ∀ a b N, 2 ≤ a → 2 ≤ b → C_es a b + 1 ≤ N →
    ∀ sg : Signotope3 N, (∃ L : List (Fin N), L.length = a ∧ IsCup sg L) ∨
      (∃ L : List (Fin N), L.length = b ∧ IsCap sg L) := by
  intro a b N ha hb hn sg
  rcases ord_es_sublist sg ha hb (List.finRange N) (List.pairwise_lt_finRange N)
      (by simpa using hn) with ⟨L, _, hl, h⟩ | ⟨L, _, hl, h⟩
  · exact Or.inl ⟨L, hl, h⟩
  · exact Or.inr ⟨L, hl, h⟩

theorem exists_esM : ∀ t, 3 ≤ t → ESThresholdExists t := by
  intro t ht
  refine ⟨C_es t t + 1, fun sg => ?_⟩
  rcases ord_es_bound t t _ (by omega) (by omega) (Nat.le_refl _) sg with
    ⟨L, hL, hc⟩ | ⟨L, hL, hc⟩
  · exact ⟨L, hL, isCup_isConvexCupCap sg hc⟩
  · exact ⟨L, hL, isCap_isConvexCupCap sg hc⟩

/-! ## Block substitution and the lower bound -/

namespace Block

variable {m : Nat} {sz : Fin m → Nat}

abbrev Point (sz : Fin m → Nat) := Σ i, Fin (sz i)

def before (x y : Point sz) : Prop :=
  x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2.val < y.2.val)

private theorem weak {x y : Point sz} (h : before x y) : x.1 ≤ y.1 := by
  rcases h with h | ⟨h, _⟩ <;> omega

private theorem notBoth {x y : Point sz} (h : before x y) (k : before y x) : False := by
  unfold before at h k
  omega

private theorem same {i : Fin m} {u v : Fin (sz i)} :
    before (sz := sz) ⟨i, u⟩ ⟨i, v⟩ ↔ u < v := by
  simp [before, Fin.lt_def]

def points (sz : Fin m → Nat) : List (Point sz) :=
  (List.finRange m).flatMap fun i => (List.finRange (sz i)).map fun x => ⟨i, x⟩

private theorem sorted (sz : Fin m → Nat) : (points sz).Pairwise before := by
  refine List.pairwise_flatMap.mpr ⟨fun i _ => List.pairwise_map.mpr ?_, ?_⟩
  · exact (List.pairwise_lt_finRange (sz i)).imp fun h => same.mpr h
  · refine (List.pairwise_lt_finRange m).imp ?_
    intro i j hij x hx y hy
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
    exact Or.inl hij

def size (sz : Fin m → Nat) := ((List.finRange m).map sz).sum

theorem count (sz : Fin m → Nat) : (points sz).length = size sz := by
  simp [points, List.length_flatMap, size]

def decode (sz : Fin m → Nat) (x : Fin (size sz)) : Point sz :=
  (points sz)[x.val]'(by rw [count]; exact x.isLt)

private theorem increasing {x y : Fin (size sz)} (h : x < y) :
    before (decode sz x) (decode sz y) :=
  List.pairwise_iff_getElem.mp (sorted sz) x.val y.val _ _ h

private theorem reflectLt {x y : Fin (size sz)} (h : before (decode sz x) (decode sz y)) :
    x < y := by
  rcases Nat.lt_or_ge x.val y.val with h' | h'
  · exact h'
  rcases Nat.eq_or_lt_of_le h' with e | e
  · have e' : y = x := Fin.ext e
    subst y
    exact False.elim (notBoth h h)
  exact False.elim (notBoth h (increasing e))

/-- The sign e applies to the pair in the earlier block. -/
def triple (base : Signotope3 m) (block : ∀ i, Signotope3 (sz i)) (e : Bool)
    (x y z : Point sz) : Bool :=
  if h : y.1 = x.1 then
    if k : z.1 = x.1 then
      (block x.1).chi x.2 (Fin.cast (congrArg sz h) y.2) (Fin.cast (congrArg sz k) z.2)
    else e
  else if z.1 = y.1 then !e
  else base.chi x.1 y.1 z.1

private theorem packet (base : Signotope3 m) (block : ∀ i, Signotope3 (sz i)) (e : Bool)
    (x y z w : Point sz) (hxy : before x y) (hyz : before y z) (hzw : before z w) :
    PosFracSignotopes.Base.atMostOneChange (triple base block e x y z) (triple base block e x y w)
      (triple base block e x z w) (triple base block e y z w) := by
  obtain ⟨i, a⟩ := x
  obtain ⟨j, b⟩ := y
  obtain ⟨k, c⟩ := z
  obtain ⟨l, d⟩ := w
  have ij : i ≤ j := weak hxy
  have jk : j ≤ k := weak hyz
  have kl : k ≤ l := weak hzw
  by_cases h : i = j
  · subst j
    by_cases h : i = k
    · subst k
      by_cases h : i = l
      · subst l
        simpa [triple] using (block i).packet_rule a b c d
          (same.mp hxy) (same.mp hyz) (same.mp hzw)
      · simp only [triple, ↓reduceDIte, ne_comm.mp h, Fin.cast_refl, id_eq]
        cases (block i).chi a b c <;> cases e <;> decide
    · have li : l ≠ i := by omega
      by_cases h' : k = l
      · subst l
        simp only [triple, ↓reduceDIte, ↓reduceIte, ne_comm.mp h]
        cases e <;> decide
      · simp only [triple, ↓reduceDIte, ↓reduceIte, ne_comm.mp h, li, ne_comm.mp h']
        cases base.chi i k l <;> cases e <;> decide
  · have ki : k ≠ i := by omega
    by_cases h' : j = k
    · subst k
      by_cases h'' : j = l
      · subst l
        simp only [triple, ↓reduceDIte, ↓reduceIte, ne_comm.mp h, Fin.cast_refl, id_eq]
        cases (block j).chi b c d <;> cases e <;> decide
      · simp only [triple, ↓reduceDIte, ↓reduceIte, ne_comm.mp h, ne_comm.mp h'']
        cases base.chi i j l <;> cases e <;> decide
    · have lj : l ≠ j := by omega
      by_cases h'' : k = l
      · subst l
        simp only [triple, ↓reduceDIte, ↓reduceIte, ne_comm.mp h, ne_comm.mp h', ki]
        cases base.chi i j k <;> cases e <;> decide
      · simpa only [triple, ↓reduceDIte, ↓reduceIte, ne_comm.mp h, ne_comm.mp h',
          ne_comm.mp h'', ki, lj] using
          base.packet_rule i j k l (by omega) (by omega) (by omega)

def assemble (base : Signotope3 m) (sz : Fin m → Nat)
    (block : ∀ i, Signotope3 (sz i)) (e : Bool) : Signotope3 (size sz) where
  chi x y z := triple base block e (decode sz x) (decode sz y) (decode sz z)
  packet_rule _ _ _ _ hxy hyz hzw :=
    packet base block e _ _ _ _ (increasing hxy) (increasing hyz) (increasing hzw)

end Block

/-- Consecutive blocks with negative earlier pairs and positive later pairs. -/
def substSignotope {m : Nat} (base : Signotope3 m) (sz : Fin m → Nat)
    (block : ∀ i, Signotope3 (sz i)) : Signotope3 (Block.size sz) :=
  Block.assemble base sz block false

namespace Block

variable {m : Nat} {sz : Fin m → Nat} {block : ∀ i, Signotope3 (sz i)}
    {base : Signotope3 m} {e v : Bool}

def constant (m : Nat) (v : Bool) : Signotope3 m where
  chi _ _ _ := v
  packet_rule _ _ _ _ _ _ _ := by cases v <;> decide

private def chain (base : Signotope3 m) (block : ∀ i, Signotope3 (sz i)) (e v : Bool)
    (L : List (Point sz)) : Prop :=
  L.Pairwise before ∧
  ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L, before x y → before y z → triple base block e x y z = v

private theorem liftChain {L : List (Fin (size sz))}
    (h : IsConstChain (assemble base sz block e) v L) :
    chain base block e v (L.map (decode sz)) := by
  refine ⟨List.pairwise_map.mpr (h.1.imp fun hxy => increasing hxy), ?_⟩
  intro x hx y hy z hz hxy hyz
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hz
  exact ((PosFracSignotopes.Base.isConstChain_iff_allTriplesConst _ _ _).mp h).2
    a ha b hb c hc (reflectLt hxy) (reflectLt hyz)

private theorem subChain {L S : List (Point sz)} (h : chain base block e v L)
    (hs : List.Sublist S L) : chain base block e v S :=
  ⟨h.1.sublist hs, fun x hx y hy z hz =>
    h.2 x (hs.subset hx) y (hs.subset hy) z (hs.subset hz)⟩

private theorem inOne (i : Fin m) (L : List (Point sz)) (hs : ∀ x ∈ L, x.1 = i) :
    ∃ P : List (Fin (sz i)), L = P.map (fun x => ⟨i, x⟩) := by
  induction L with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨P, hP⟩ := ih fun y hy => hs y (List.mem_cons_of_mem _ hy)
    obtain ⟨j, y⟩ := x
    have h : j = i := hs _ List.mem_cons_self
    subst j
    exact ⟨y :: P, by rw [hP]; rfl⟩

private theorem localChain {L : List (Point sz)} (h : chain base block e v L)
    (i : Fin m) (hs : ∀ x ∈ L, x.1 = i) :
    ∃ P : List (Fin (sz i)), P.length = L.length ∧ IsConstChain (block i) v P := by
  obtain ⟨P, rfl⟩ := inOne i L hs
  refine ⟨P, by simp, (PosFracSignotopes.Base.isConstChain_iff_allTriplesConst _ _ _).mpr
    ⟨(List.pairwise_map.mp h.1).imp (fun hxy => same.mp hxy), ?_⟩⟩
  intro a ha b hb c hc hab hbc
  have H := h.2 ⟨i, a⟩ (List.mem_map.mpr ⟨a, ha, rfl⟩)
    ⟨i, b⟩ (List.mem_map.mpr ⟨b, hb, rfl⟩)
    ⟨i, c⟩ (List.mem_map.mpr ⟨c, hc, rfl⟩) (same.mpr hab) (same.mpr hbc)
  simpa [triple] using H

/-- For the opposite sign, every step before the final block advances its index. -/
private theorem lastBound (B : Nat)
    (hb : ∀ i P, IsConstChain (block i) (!e) P → P.length + i.val ≤ B)
    (x : Point sz) (xs : List (Point sz)) (h : chain base block e (!e) (x :: xs)) :
    (x :: xs).length + x.1.val ≤ B := by
  induction xs generalizing x with
  | nil =>
    obtain ⟨P, hP, hc⟩ := localChain h x.1 (by simp)
    rw [← hP]
    exact hb _ _ hc
  | cons y ys ih =>
    have hxy := (List.pairwise_cons.mp h.1).1 y List.mem_cons_self
    by_cases hx : y.1 = x.1
    · have hs : ∀ z ∈ x :: y :: ys, z.1 = x.1 := by
        intro z hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | rfl | hz
        · rfl
        · exact hx
        · have hyz := (List.pairwise_cons.mp (List.pairwise_cons.mp h.1).2).1 z hz
          have H := h.2 x (by simp) y (by simp) z (by simp [hz]) hxy hyz
          by_cases he : z.1 = x.1
          · exact he
          · simp [triple, hx, he] at H
      obtain ⟨P, hP, hc⟩ := localChain h x.1 hs
      rw [← hP]
      exact hb _ _ hc
    · have hlt := weak hxy
      have hi := ih y (subChain h (List.Sublist.cons _ (List.Sublist.refl _)))
      rw [List.length_cons]
      omega

/-- For the earlier-pair sign in an opposite constant base, all but possibly
the last vertex belong to the first block. -/
private theorem firstBound (B : Fin m → Nat)
    (hb : ∀ i P, IsConstChain (block i) e P → P.length ≤ B i)
    (x : Point sz) (xs : List (Point sz)) (h : chain (constant m (!e)) block e e (x :: xs)) :
    (x :: xs).length ≤ B x.1 ∨
      (x.1.val + 1 < m ∧ (x :: xs).length ≤ B x.1 + 1) := by
  by_cases he : ∀ y ∈ x :: xs, y.1 = x.1
  · obtain ⟨P, hP, hc⟩ := localChain h x.1 he
    rw [← hP]
    exact Or.inl (hb _ _ hc)
  have hne : xs ≠ [] := by intro H; subst xs; simp at he
  have hlt : x.1.val + 1 < m := by
    apply Classical.byContradiction
    intro hge
    apply he
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · rfl
    · have := weak ((List.pairwise_cons.mp h.1).1 y hy)
      omega
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast hne)
  generalize xs.getLast hne = z at hys
  subst xs
  have hs : ∀ y ∈ x :: ys, y.1 = x.1 := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · rfl
    have hxy := (List.pairwise_cons.mp h.1).1 y (by simp [hy])
    have hyz := (List.pairwise_append.mp (List.pairwise_cons.mp h.1).2).2.2
      y hy z List.mem_cons_self
    have H := h.2 x (by simp) y (by simp [hy]) z (by simp) hxy hyz
    by_cases h' : y.1 = x.1
    · exact h'
    · simp [triple, h', constant] at H
  have hs' : List.Sublist (x :: ys) (x :: (ys ++ [z])) :=
    List.sublist_append_left (x :: ys) [z]
  obtain ⟨P, hP, hc⟩ := localChain (subChain h hs') x.1 hs
  have := hb _ _ hc
  exact Or.inr ⟨hlt, by simp only [List.length_cons, List.length_append,
    List.length_nil] at *; omega⟩

private theorem firstLimit (B : Fin m → Nat)
    (hb : ∀ i P, IsConstChain (block i) e P → P.length ≤ B i)
    {L : List (Fin (size sz))} {x : Fin (size sz)} (hx : L.head? = some x)
    (h : IsConstChain (assemble (constant m (!e)) sz block e) e L) :
    L.length ≤ B (decode sz x).1 ∨
      ((decode sz x).1.val + 1 < m ∧ L.length ≤ B (decode sz x).1 + 1) := by
  obtain ⟨xs, rfl⟩ := List.head?_eq_some_iff.mp hx
  simpa using firstBound B hb (decode sz x) (xs.map (decode sz)) (liftChain h)

private theorem lastLimit (B : Nat)
    (hb : ∀ i P, IsConstChain (block i) (!e) P → P.length + i.val ≤ B)
    {L : List (Fin (size sz))} {x : Fin (size sz)} (hx : L.head? = some x)
    (h : IsConstChain (assemble base sz block e) (!e) L) :
    L.length + (decode sz x).1.val ≤ B := by
  obtain ⟨xs, rfl⟩ := List.head?_eq_some_iff.mp hx
  simpa using lastBound B hb (decode sz x) (xs.map (decode sz)) (liftChain h)

private def AvoidAt (a b n : Nat) : Prop :=
  ∃ s : Signotope3 n, (∀ L, IsCup s L → L.length < a) ∧ (∀ L, IsCap s L → L.length < b)

private theorem small {a b : Nat} (ha : 2 ≤ a) (hb : 2 ≤ b) : AvoidAt a b 1 := by
  have hs : ∀ L : List (Fin 1), L.Pairwise (· < ·) → L.length ≤ 1 := by
    intro L hp
    have hn : L.Nodup := hp.imp (fun {_ _} h => Fin.ne_of_lt h)
    simpa using hn.length_le_of_subset (show L ⊆ List.finRange 1 from fun _ _ => List.mem_finRange _)
  exact ⟨constant 1 true, fun L h => Nat.lt_of_le_of_lt (hs L h.1) ha,
    fun L h => Nat.lt_of_le_of_lt (hs L h.1) hb⟩

private theorem join {a b u v : Nat} (ha : 3 ≤ a) (hb : 3 ≤ b)
    (hu : AvoidAt (a - 1) b u) (hv : AvoidAt a (b - 1) v) : AvoidAt a b (u + v) := by
  obtain ⟨left, lc, ld⟩ := hu
  obtain ⟨right, rc, rd⟩ := hv
  let widths : Fin 2 → Nat := Fin.cases u (fun _ => v)
  let parts : ∀ i, Signotope3 (widths i) :=
    Fin.cases (motive := fun i => Signotope3 (widths i)) left (fun _ => right)
  have hsize : size widths = u + v := by
    simp [size, widths, List.finRange_succ]
    rfl
  have hc : ∀ i P, IsConstChain (parts i) true P → P.length ≤ a - 2 + i.val := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · intro P h
      have hh : P.length < a - 1 := lc P h
      simp
      omega
    · intro P h
      have hh : P.length < a := rc P h
      rw [Fin.val_succ]
      omega
  have hd : ∀ i P, IsConstChain (parts i) (!true) P → P.length + i.val ≤ b - 1 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · intro P h
      have hh : P.length < b := ld P h
      simp
      omega
    · intro P h
      have hh : P.length < b - 1 := rd P h
      rw [Fin.val_succ]
      omega
  rw [← hsize]
  refine ⟨assemble (constant 2 (!true)) widths parts true, ?_, ?_⟩
  · rintro (_ | ⟨x, xs⟩) h
    · simp; omega
    · have := firstLimit (e := true) (block := parts) (fun i => a - 2 + i.val)
        hc (L := x :: xs) (x := x) rfl h
      omega
  · rintro (_ | ⟨x, xs⟩) h
    · simp; omega
    · have := lastLimit (e := true) (block := parts) (base := constant 2 (!true))
        (b - 1) hd (L := x :: xs) (x := x) rfl h
      omega

private theorem construct (n a b : Nat) (hn : a + b = n) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    AvoidAt a b (C_es a b) := by
  induction n generalizing a b with
  | zero => omega
  | succ n ih =>
    by_cases ha' : a = 2
    · subst a
      rw [show C_es 2 b = 1 from choose_zero_right _]
      exact small ha hb
    by_cases hb' : b = 2
    · subst b
      rw [show C_es a 2 = 1 by
        unfold C_es
        rw [show a + 2 - 4 = a - 2 by omega, choose_self]]
      exact small ha hb
    rw [C_es_pascal (by omega) (by omega)]
    exact join (by omega) (by omega)
      (ih (a - 1) b (by omega) (by omega) hb)
      (ih a (b - 1) (by omega) ha (by omega))

end Block

/-- Pascal construction avoiding the two target chains. -/
theorem es_avoid_exists : ∀ a b, 2 ≤ a → 2 ≤ b →
    ∃ sg : Signotope3 (C_es a b),
      (∀ L, IsCup sg L → L.length < a) ∧ (∀ L, IsCap sg L → L.length < b) :=
  fun a b => Block.construct (a + b) a b rfl

/-- The two arcs of a nontrivial convex set have exactly the two endpoints in common. -/
theorem convex_cup_cap_arcs {N : Nat} (sg : Signotope3 N) {S : List (Fin N)}
    (hs : IsConvexCupCap sg S) (hlen : 2 ≤ S.length) :
    ∃ (x : Fin N) (cup cap : List (Fin N)), cup ⊆ S ∧ cap ⊆ S ∧
      cup.head? = some x ∧ cap.head? = some x ∧ IsCup sg cup ∧ IsCap sg cap ∧
      S.length + 2 = cup.length + cap.length := by
  obtain ⟨x, y, hx, hy⟩ := PosFracSignotopes.Base.getLast_of_length_ge_two hlen
  have hxy := PosFracSignotopes.Base.head_lt_last_of_length_ge_two hs.1 hlen hx hy
  obtain hshort | ⟨cup, cap, hc, hd, hcx, hcy, hdx, hdy, hm⟩ := hs.2
  · omega
  rw [hx] at hcx hdx
  rw [hy] at hcy hdy
  have hsubc : cup ⊆ S := fun z hz => (hm z).mpr (Or.inl hz)
  have hsubd : cap ⊆ S := fun z hz => (hm z).mpr (Or.inr hz)
  refine ⟨x, cup, cap, hsubc, hsubd, hcx, hdx, hc, hd, ?_⟩
  have nd : cap.Nodup := hd.1.imp (fun h => Fin.ne_of_lt h)
  let rest := (cap.erase x).erase y
  have memd : ∀ z ∈ rest, z ∈ cap :=
    fun z hz => List.mem_of_mem_erase (List.mem_of_mem_erase hz)
  have nd' : (cup ++ rest).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hc.1.imp (fun h => Fin.ne_of_lt h), (nd.erase x).erase y, ?_⟩
    intro a ha b hb he
    subst b
    rcases cup_cap_disjoint_interiors sg hc hd hcx hcy hdx hdy ha (memd a hb) with rfl | rfl
    · exact nd.not_mem_erase (List.mem_of_mem_erase hb)
    · exact (nd.erase _).not_mem_erase hb
  have hu : S ⊆ cup ++ rest := by
    intro a ha
    apply List.mem_append.mpr
    rcases (hm a).mp ha with hc' | hd'
    · exact Or.inl hc'
    by_cases e : a = x
    · subst a; exact Or.inl (PosFracSignotopes.Base.head_mem hcx)
    by_cases f : a = y
    · subst a; exact Or.inl (PosFracSignotopes.Base.last_mem hcy)
    exact Or.inr ((List.mem_erase_of_ne f).mpr ((List.mem_erase_of_ne e).mpr hd'))
  have hv : cup ++ rest ⊆ S := by
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact hsubc h
    · exact hsubd (memd _ h)
  have ns : S.Nodup := hs.1.imp (fun h => Fin.ne_of_lt h)
  have eq := Nat.le_antisymm (ns.length_le_of_subset hu) (nd'.length_le_of_subset hv)
  have hym : y ∈ cap.erase x :=
    (List.mem_erase_of_ne (Fin.ne_of_lt hxy).symm).mpr (PosFracSignotopes.Base.last_mem hdy)
  have hp := List.length_pos_of_mem hym
  unfold rest at eq
  rw [List.length_append, List.length_erase_of_mem hym] at eq
  rw [List.length_erase_of_mem (PosFracSignotopes.Base.head_mem hdx)] at eq hp
  omega

/-- Any bounds for cup and cap lengths inside S bound its cardinality. -/
theorem convex_cup_cap_split {N : Nat} (sg : Signotope3 N) {S : List (Fin N)}
    (hs : IsConvexCupCap sg S) (hlen : 2 ≤ S.length)
    (maxCupLen maxCapLen : Nat)
    (hc : ∀ L, L ⊆ S → IsCup sg L → L.length ≤ maxCupLen)
    (hd : ∀ L, L ⊆ S → IsCap sg L → L.length ≤ maxCapLen) :
    S.length + 2 ≤ maxCupLen + maxCapLen := by
  obtain ⟨_, C, D, hC, hD, _, _, hcup, hcap, eq⟩ := convex_cup_cap_arcs sg hs hlen
  rw [eq]
  exact Nat.add_le_add (hc C hC hcup) (hd D hD hcap)

/-- Global length bounds work for every convex set in an ambient order
with at least two labels. The same pair gives both bounds in the short cases. -/
theorem convex_cup_cap_split_global {N : Nat} (sg : Signotope3 N) (hN : 2 ≤ N)
    {S : List (Fin N)} (hs : IsConvexCupCap sg S) (maxCupLen maxCapLen : Nat)
    (hc : ∀ L, IsCup sg L → L.length ≤ maxCupLen)
    (hd : ∀ L, IsCap sg L → L.length ≤ maxCapLen) :
    S.length + 2 ≤ maxCupLen + maxCapLen := by
  by_cases h : 2 ≤ S.length
  · exact convex_cup_cap_split sg hs h _ _ (fun L _ => hc L) (fun L _ => hd L)
  let x : Fin N := ⟨0, by omega⟩
  let y : Fin N := ⟨1, by omega⟩
  have hxy : x < y := Fin.mk_lt_mk.mpr (by decide)
  have hsrt : [x, y].Pairwise (· < ·) := by simp [hxy]
  have hu : 2 ≤ maxCupLen := hc [x, y] ⟨hsrt, trivial⟩
  have hv : 2 ≤ maxCapLen := hd [x, y] ⟨hsrt, trivial⟩
  omega

namespace Block

private theorem addSum {α : Type} (f g : α → Nat) (xs : List α) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem rowSum (n : Nat) :
    ((List.finRange (n + 1)).map fun i => choose n i.val).sum = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have other : ((List.finRange (n + 1)).map fun i => choose n (i.val + 1)).sum + 1 =
        2 ^ n := by
      rw [List.finRange_succ_last, List.map_append, List.sum_append]
      rw [List.finRange_succ] at ih
      simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def, Fin.val_zero,
        Fin.val_succ, choose_zero_right] at ih
      simp only [List.map_map, Function.comp_def, Fin.val_castSucc, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, Fin.val_last,
        choose_eq_zero_of_lt (Nat.lt_succ_self n)]
      omega
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
    simp only [Function.comp_def, Fin.val_zero, choose_zero_right, Fin.val_succ, choose]
    rw [addSum, ih, Nat.pow_succ]
    omega

private def widths (n : Nat) (i : Fin (n + 1)) := C_es (n + 2 - i.val) (i.val + 2)

private theorem total (n : Nat) : size (widths n) = 2 ^ n := by
  unfold size
  rw [← rowSum, List.map_congr_left (g := fun i : Fin (n + 1) => choose n i.val) ?_]
  intro i _
  unfold widths C_es
  rw [show n + 2 - i.val + (i.val + 2) - 4 = n by omega,
      show n + 2 - i.val - 2 = n - i.val by omega,
      ← choose_symm (show i.val ≤ n by omega)]

/-- Substitute E(n + 2 - i, i + 2) into a cup. For arcs starting in block i,
the cup has at most n + 1 - i vertices and the cap at most i + 2. These bounds
include the case in which neither arc leaves its first block. -/
theorem avoidsConvex (n : Nat) :
    ∃ sg : Signotope3 (2 ^ n), HasNoConvexSet sg (n + 2) := by
  rw [← total]
  have hex : ∀ i : Fin (n + 1), ∃ s : Signotope3 (widths n i),
      (∀ L, IsCup s L → L.length < n + 2 - i.val) ∧
      (∀ L, IsCap s L → L.length < i.val + 2) :=
    fun i => es_avoid_exists (n + 2 - i.val) (i.val + 2) (by omega) (by omega)
  let block := fun i => Classical.choose (hex i)
  have cupBd : ∀ i P, IsConstChain (block i) (!false) P → P.length + i.val ≤ n + 1 := by
    intro i P h
    have := (Classical.choose_spec (hex i)).1 P h
    omega
  have capBd : ∀ i P, IsConstChain (block i) false P → P.length ≤ i.val + 1 := by
    intro i P h
    have := (Classical.choose_spec (hex i)).2 P h
    omega
  let outer := constant (n + 1) true
  let sg := substSignotope outer (widths n) block
  refine ⟨sg, ?_⟩
  rintro ⟨S, hS, hs⟩
  obtain ⟨x, C, D, _, _, hC, hD, hcup, hcap, eq⟩ := convex_cup_cap_arcs sg hs (by omega)
  have hc := lastLimit (e := false) (base := outer) (block := block) (n + 1) cupBd hC hcup
  have hd := firstLimit (e := false) (block := block) (fun i => i.val + 1) capBd hD hcap
  omega

end Block

/-- Restrict the construction to the least forcing size if it were too small. -/
theorem lower_bound_M : LowerBoundMStatement := by
  intro t ht
  have he := exists_esM t ht
  refine ⟨he, ?_⟩
  obtain ⟨sg, hsg⟩ := Block.avoidsConvex (t - 2)
  rw [show t - 2 + 2 = t by omega] at hsg
  apply Nat.lt_of_not_ge
  intro hm
  let f := fun x : Fin (esM t) => Fin.castLE hm x
  have hf : ∀ {i j : Fin (esM t)}, i < j → f i < f j := fun h => h
  obtain ⟨S, hS, hconv⟩ := esM_spec he (sg.restrict f hf)
  apply hsg
  exact ⟨S.map f, by rw [List.length_map, hS],
    (isConvexCupCap_iff_isConvexSet4 _ _).mpr
      (PosFracSignotopes.Base.isConvexSet4_map_restrict sg f hf S
        ((isConvexCupCap_iff_isConvexSet4 _ _).mp hconv))⟩

/-! ## Changing the reference order at a left anchor -/

/-- Change the order to the sign order seen from the left label `l`. -/
def anchorLtAt {N : Nat} (sg : Signotope3 N) (l p q : Fin N) : Bool :=
  decide (l < p ∧ l < q ∧ ((p < q ∧ sg.chi l p q = true) ∨
    (q < p ∧ sg.chi l q p = false)))

theorem anchorLtAt_irrefl {N : Nat} (sg : Signotope3 N) (l p : Fin N) :
    anchorLtAt sg l p p = false := by
  simp [anchorLtAt]

theorem anchorLtAt_asymm {N : Nat} (sg : Signotope3 N) {l p q : Fin N}
    (h : anchorLtAt sg l p q = true) : anchorLtAt sg l q p = false := by
  simp only [anchorLtAt, decide_eq_true_eq, decide_eq_false_iff_not] at *
  rintro ⟨_, _, h'⟩
  rcases h.2.2 with ⟨_, h1⟩ | ⟨_, h1⟩ <;>
    rcases h' with ⟨_, h2⟩ | ⟨_, h2⟩ <;> first | omega | simp [h1] at h2

theorem anchorLtAt_total {N : Nat} (sg : Signotope3 N) {l p q : Fin N}
    (hp : l < p) (hq : l < q) (hne : p ≠ q) :
    anchorLtAt sg l p q = true ∨ anchorLtAt sg l q p = true := by
  simp only [anchorLtAt, decide_eq_true_eq, hp, hq, true_and]
  by_cases h : p < q
  · cases he : sg.chi l p q
    · exact Or.inr (Or.inr ⟨h, rfl⟩)
    · exact Or.inl (Or.inl ⟨h, rfl⟩)
  · have h' : q < p := by omega
    cases he : sg.chi l q p
    · exact Or.inl (Or.inr ⟨h', rfl⟩)
    · exact Or.inr (Or.inl ⟨h', rfl⟩)

private theorem anchor_no_alternation {N : Nat} (sg : Signotope3 N) {l p q r : Fin N}
    (hp : l < p) (hpq : p < q) (hqr : q < r) :
    ¬ (sg.chi l p q = true ∧ sg.chi l p r = false ∧ sg.chi l q r = true) ∧
    ¬ (sg.chi l p q = false ∧ sg.chi l p r = true ∧ sg.chi l q r = false) := by
  have hpkt := sg.packet_noAlt3 hp hpq hqr
  exact ⟨fun h => hpkt (.inl h), fun h => hpkt (.inr (.inl h))⟩

theorem anchorLtAt_trans {N : Nat} (sg : Signotope3 N) {l p q r : Fin N}
    (hpq : anchorLtAt sg l p q = true) (hqr : anchorLtAt sg l q r = true) :
    anchorLtAt sg l p r = true := by
  have hne : p ≠ r := by
    rintro rfl
    exact Bool.noConfusion (hqr.symm.trans (anchorLtAt_asymm sg hpq))
  simp only [anchorLtAt, decide_eq_true_eq] at *
  obtain ⟨hp, hq, h₁⟩ := hpq
  obtain ⟨_, hr, h₂⟩ := hqr
  refine ⟨hp, hr, ?_⟩
  rcases h₁ with ⟨hpq, spq⟩ | ⟨hqp, sqp⟩ <;> rcases h₂ with ⟨hqr, sqr⟩ | ⟨hrq, srq⟩
  · refine Or.inl ⟨by omega, ?_⟩
    cases h : sg.chi l p r with
    | true => rfl
    | false => exact False.elim ((anchor_no_alternation sg hp hpq hqr).1 ⟨spq, h, sqr⟩)
  · by_cases hpr : p < r
    · refine Or.inl ⟨hpr, ?_⟩
      cases h : sg.chi l p r with
      | true => rfl
      | false => exact False.elim ((anchor_no_alternation sg hp hpr hrq).2 ⟨h, spq, srq⟩)
    · have hrp : r < p := by omega
      refine Or.inr ⟨hrp, ?_⟩
      cases h : sg.chi l r p with
      | false => rfl
      | true => exact False.elim ((anchor_no_alternation sg hr hrp hpq).1 ⟨h, srq, spq⟩)
  · by_cases hpr : p < r
    · refine Or.inl ⟨hpr, ?_⟩
      cases h : sg.chi l p r with
      | true => rfl
      | false => exact False.elim ((anchor_no_alternation sg hq hqp hpr).2 ⟨sqp, sqr, h⟩)
    · have hrp : r < p := by omega
      refine Or.inr ⟨hrp, ?_⟩
      cases h : sg.chi l r p with
      | false => rfl
      | true => exact False.elim ((anchor_no_alternation sg hq hqr hrp).1 ⟨sqr, sqp, h⟩)
  · refine Or.inr ⟨by omega, ?_⟩
    cases h : sg.chi l r p with
    | false => rfl
    | true => exact False.elim ((anchor_no_alternation sg hr hrq hqp).2 ⟨srq, h, sqp⟩)

theorem anchorLtAt_strictLinearOrder {N : Nat} (sg : Signotope3 N) (l : Fin N)
    (P : List (Fin N)) (hp : ∀ p ∈ P, l < p) :
    (∀ p ∈ P, anchorLtAt sg l p p = false) ∧
    (∀ p ∈ P, ∀ q ∈ P, anchorLtAt sg l p q = true → anchorLtAt sg l q p = false) ∧
    (∀ p ∈ P, ∀ q ∈ P, p ≠ q → anchorLtAt sg l p q = true ∨ anchorLtAt sg l q p = true) ∧
    (∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, anchorLtAt sg l p q = true →
      anchorLtAt sg l q r = true → anchorLtAt sg l p r = true) :=
  ⟨fun p _ => anchorLtAt_irrefl sg l p, fun _ _ _ _ => anchorLtAt_asymm sg,
   fun _ h _ g => anchorLtAt_total sg (hp _ h) (hp _ g),
   fun _ _ _ _ _ _ => anchorLtAt_trans sg⟩

private theorem anchor_neq {N : Nat} {sg : Signotope3 N} {l p q : Fin N}
    (h : anchorLtAt sg l p q = true) : p ≠ q := by
  rintro rfl
  rw [anchorLtAt_irrefl] at h
  contradiction

private theorem anchor_turn_sign {N : Nat} (sg : Signotope3 N) {l p q r : Fin N}
    (hl : l < p) (hpq : p < q) (hqr : q < r) (v : Bool)
    (h₁ : sg.chi l p q = !v) (h₂ : sg.chi l q r = v) : sg.chi p q r = v := by
  by_cases h : sg.chi p q r = v
  · exact h
  have he : sg.chi p q r = !v := by
    cases hv : sg.chi p q r <;> cases v <;> simp_all
  have he' := (sg.packet_eq_outer hl hpq hqr (h₁.trans he.symm)).2
  rw [h₁, h₂] at he'
  cases v <;> contradiction

/-- At a physical turn, the sign is determined by the direction of the first edge. -/
private theorem anchor_turn {N : Nat} (sg : Signotope3 N) {l p q r : Fin N}
    (hpq : anchorLtAt sg l p q = true) (hqr : anchorLtAt sg l q r = true)
    (hpr : anchorLtAt sg l p r = true) :
    decide (p < q) = decide (q < r) ∨ chiAlt sg p q r = decide (p < q) := by
  simp only [anchorLtAt, decide_eq_true_eq] at hpq hqr hpr
  obtain ⟨hp, hq, h₁⟩ := hpq
  obtain ⟨_, hr, h₂⟩ := hqr
  rcases h₁ with ⟨hpq, spq⟩ | ⟨hqp, sqp⟩ <;> rcases h₂ with ⟨hqr, sqr⟩ | ⟨hrq, srq⟩
  · exact Or.inl (by simp [hpq, hqr])
  · right
    have hn : ¬q < r := by omega
    rcases hpr.2.2 with ⟨hpr, spr⟩ | ⟨hrp, srp⟩
    · simp [chiAlt, hpq, hn, hpr, anchor_turn_sign sg hp hpr hrq false spr srq]
    · have hn' : ¬p < r := by omega
      simp [chiAlt, hpq, hn, hn', anchor_turn_sign sg hr hrp hpq true srp spq]
  · right
    have hn : ¬p < q := by omega
    rcases hpr.2.2 with ⟨hpr, spr⟩ | ⟨hrp, srp⟩
    · simp [chiAlt, hn, hpr, anchor_turn_sign sg hq hqp hpr true sqp spr]
    · have hn' : ¬p < r := by omega
      simp [chiAlt, hn, hn', hqr, anchor_turn_sign sg hq hqr hrp false sqr srp]
  · exact Or.inl (by rw [decide_eq_false (by omega), decide_eq_false (by omega)])

private theorem anchor_reverse_lt {N : Nat} {p q : Fin N} (h : p ≠ q) :
    decide (q < p) = !decide (p < q) := by
  by_cases hp : p < q
  · simp [hp, show ¬q < p by omega]
  · simp [hp, show q < p by omega]

/-- A monotone packet can be read in either physical direction. -/
private theorem anchor_straight {N : Nat} (sg : Signotope3 N) {a b c d : Fin N}
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d)
    (h : decide (a < b) = decide (b < c)) (g : decide (b < c) = decide (c < d)) :
    PosFracSignotopes.Base.atMostOneChange (chiAlt sg a b c) (chiAlt sg a b d)
      (chiAlt sg a c d) (chiAlt sg b c d) := by
  by_cases ab : a < b
  · have bc := of_decide_eq_true (h.symm.trans (decide_eq_true ab))
    have cd := of_decide_eq_true (g.symm.trans (decide_eq_true bc))
    rw [chiAlt_of_lt sg ab bc, chiAlt_of_lt sg ab (by omega : b < d),
      chiAlt_of_lt sg (by omega : a < c) cd, chiAlt_of_lt sg bc cd]
    exact sg.packet_rule _ _ _ _ ab bc cd
  · have bc := decide_eq_false_iff_not.mp (h.symm.trans (decide_eq_false ab))
    have cd := decide_eq_false_iff_not.mp (g.symm.trans (decide_eq_false bc))
    have hpkt := sg.packet_rule d c b a (by omega) (by omega) (by omega)
    simp only [chiAlt, ite_eq_right ab, ite_eq_right bc, ite_eq_right cd, ite_eq_right (show ¬a < c by omega),
      ite_eq_right (show ¬a < d by omega), ite_eq_right (show ¬b < d by omega)]
    revert hpkt
    cases sg.chi d c b <;> cases sg.chi d c a <;> cases sg.chi d b a <;>
      cases sg.chi c b a <;> decide

section
local instance anchorDecAll (p : Bool → Prop) [dp : ∀ b, Decidable (p b)] :
    Decidable (∀ b, p b) :=
  decidable_of_iff (p false ∧ p true) ⟨fun h b => by cases b; exact h.1; exact h.2, fun h => ⟨h _, h _⟩⟩

set_option synthInstance.maxSize 1024 in
open PosFracSignotopes.Base in
/-- Four turn constraints suffice, except possibly for a monotone ordering
or one obtained from it by a single adjacent swap. -/
private theorem packet_anchor_bool :
    ∀ ab ac bc bd cd x y z w : Bool,
      (ab = bc ∨ x = ab) → (ab = bd ∨ y = ab) →
      (ac = cd ∨ z = ac) → (bc = cd ∨ w = bc) →
      (ab = bc → bc = cd → atMostOneChange x y z w) →
      ((!ab) = ac → ac = cd → atMostOneChange (!x) (!y) w z) →
      (ac = (!bc) → (!bc) = bd → atMostOneChange (!x) z y (!w)) →
      (ab = bd → bd = (!cd) → atMostOneChange y x (!z) (!w)) →
      atMostOneChange x y z w := by
  decide

end

theorem anchorLtAt_packet {N : Nat} (sg : Signotope3 N) {l a b c d : Fin N}
    (hab : anchorLtAt sg l a b = true) (hbc : anchorLtAt sg l b c = true)
    (hcd : anchorLtAt sg l c d = true) :
    PosFracSignotopes.Base.atMostOneChange (chiAlt sg a b c) (chiAlt sg a b d)
      (chiAlt sg a c d) (chiAlt sg b c d) := by
  have hac := anchorLtAt_trans sg hab hbc
  have hbd := anchorLtAt_trans sg hbc hcd
  have had := anchorLtAt_trans sg hac hcd
  have ab := anchor_neq hab
  have ac := anchor_neq hac
  have ad := anchor_neq had
  have bc := anchor_neq hbc
  have bd := anchor_neq hbd
  have cd := anchor_neq hcd
  refine packet_anchor_bool _ _ _ _ _ _ _ _ _ (anchor_turn sg hab hbc hac)
    (anchor_turn sg hab hbd had) (anchor_turn sg hac hcd had) (anchor_turn sg hbc hcd hbd)
    (anchor_straight sg ab bc cd) ?_ ?_ ?_
  · rw [← anchor_reverse_lt ab, ← chiAlt_swap12 sg ab ac bc, ← chiAlt_swap12 sg ab ad bd]
    exact anchor_straight sg ab.symm ac cd
  · rw [← anchor_reverse_lt bc, ← chiAlt_swap23 sg ab ac bc, ← chiAlt_swap12 sg bc bd cd]
    exact anchor_straight sg ac bc.symm bd
  · rw [← anchor_reverse_lt cd, ← chiAlt_swap23 sg ac ad cd, ← chiAlt_swap23 sg bc bd cd]
    exact anchor_straight sg ab bd cd.symm

def insertAtAnchor {N : Nat} (sg : Signotope3 N) (l p : Fin N) :
    List (Fin N) → List (Fin N)
  | [] => [p]
  | q :: qs => if anchorLtAt sg l p q then p :: q :: qs else q :: insertAtAnchor sg l p qs

/-- Insertion sort using the strict order from `l`. -/
def sortAtAnchor {N : Nat} (sg : Signotope3 N) (l : Fin N) :
    List (Fin N) → List (Fin N)
  | [] => []
  | p :: ps => insertAtAnchor sg l p (sortAtAnchor sg l ps)

private theorem insertAtAnchor_perm {N : Nat} (sg : Signotope3 N) (l p : Fin N)
    (P : List (Fin N)) : (insertAtAnchor sg l p P).Perm (p :: P) := by
  induction P with
  | nil => exact .refl _
  | cons q qs ih =>
    rw [insertAtAnchor]
    split
    · exact .refl _
    · exact (List.Perm.cons q ih).trans (.swap _ _ _)

theorem sortAtAnchor_perm {N : Nat} (sg : Signotope3 N) (l : Fin N)
    (P : List (Fin N)) : (sortAtAnchor sg l P).Perm P := by
  induction P with
  | nil => exact .refl _
  | cons p ps ih =>
    exact (insertAtAnchor_perm sg l p _).trans (.cons p ih)

private theorem insertAtAnchor_pairwise {N : Nat} (sg : Signotope3 N) {l p : Fin N}
    {P : List (Fin N)} (hp : l < p) (hl : ∀ q ∈ P, l < q) (hn : p ∉ P)
    (h : P.Pairwise (fun a b => anchorLtAt sg l a b = true)) :
    (insertAtAnchor sg l p P).Pairwise (fun a b => anchorLtAt sg l a b = true) := by
  induction P with
  | nil => exact List.pairwise_singleton _ _
  | cons q qs ih =>
    have hq := (List.pairwise_cons.mp h).1
    rw [insertAtAnchor]
    split
    · rename_i hpq
      refine List.pairwise_cons.mpr ⟨?_, h⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hpq
      · exact anchorLtAt_trans sg hpq (hq _ hr)
    · rename_i hnot
      have hne : p ≠ q := fun he => hn (List.mem_cons.mpr (.inl he))
      have hqp := (anchorLtAt_total sg hp (hl _ List.mem_cons_self) hne).resolve_left hnot
      refine List.pairwise_cons.mpr ⟨?_, ih (fun _ hr => hl _ (List.mem_cons_of_mem q hr))
        (fun hr => hn (List.mem_cons_of_mem q hr)) (List.pairwise_cons.mp h).2⟩
      intro r hr
      rcases List.mem_cons.mp ((insertAtAnchor_perm sg l p qs).mem_iff.mp hr) with rfl | hr
      · exact hqp
      · exact hq _ hr

theorem sortAtAnchor_pairwise {N : Nat} (sg : Signotope3 N) {l : Fin N}
    {P : List (Fin N)} (hl : ∀ p ∈ P, l < p) (hn : P.Nodup) :
    (sortAtAnchor sg l P).Pairwise (fun a b => anchorLtAt sg l a b = true) := by
  induction P with
  | nil => exact .nil
  | cons p ps ih =>
    have hps : ∀ q ∈ ps, l < q := fun q h => hl q (List.mem_cons_of_mem p h)
    obtain ⟨hnot, hnd⟩ := List.nodup_cons.mp hn
    have hp := sortAtAnchor_perm sg l ps
    exact insertAtAnchor_pairwise sg (hl _ List.mem_cons_self)
      (fun _ h => hps _ (hp.mem_iff.mp h)) (fun h => hnot (hp.mem_iff.mp h)) (ih hps hnd)

/-- Pull back the alternating extension along any list ordered from the left label. -/
def reorderedSignotope {N : Nat} (sg : Signotope3 N) (l : Fin N)
    (Q : List (Fin N)) (hq : Q.Pairwise (fun p q => anchorLtAt sg l p q = true)) :
    Signotope3 Q.length where
  chi i j k := chiAlt sg (Q.get i) (Q.get j) (Q.get k)
  packet_rule a b c d hab hbc hcd := by
    have hlt (i j : Fin Q.length) (h : i < j) :
        anchorLtAt sg l (Q.get i) (Q.get j) = true :=
      List.pairwise_iff_getElem.mp hq i.val j.val i.isLt j.isLt h
    exact anchorLtAt_packet sg (hlt a b hab) (hlt b c hbc) (hlt c d hcd)

theorem reordered_signotope {N : Nat} (sg : Signotope3 N) (l : Fin N) (P : List (Fin N))
    (hp : P.Pairwise (· < ·)) (hl : ∀ p ∈ P, l < p) :
    let Q := sortAtAnchor sg l P
    Q.Nodup ∧ Q.length = P.length ∧ (∀ z, z ∈ Q ↔ z ∈ P) ∧
    Q.Pairwise (fun p q => anchorLtAt sg l p q = true) ∧
    ∃ sgQ : Signotope3 Q.length, ∀ i j k,
      sgQ.chi i j k = chiAlt sg (Q.get i) (Q.get j) (Q.get k) := by
  have hn : P.Nodup := hp.imp (fun h => by omega)
  have hs := sortAtAnchor_perm sg l P
  have hq := sortAtAnchor_pairwise sg hl hn
  exact ⟨hs.symm.nodup hn, hs.length_eq, fun _ => hs.mem_iff, hq,
    reorderedSignotope sg l _ hq, fun _ _ _ => rfl⟩

/-! ## Counting homogeneous subsets and fixing the odd positions -/

/-- Read positions 1, 3, 5 and so on, counting the first position as 1. -/
def spikeOdds {α : Type} : List α → List α
  | [] => []
  | [a] => [a]
  | a :: _ :: xs => a :: spikeOdds xs

namespace SpikeCount

variable {α β : Type}

private def mass (X : List α) (f : α → Nat) : Nat := (X.map f).sum

private theorem mass_nil (f : α → Nat) : mass [] f = 0 := rfl

private theorem mass_cons (x : α) (X : List α) (f : α → Nat) :
    mass (x :: X) f = f x + mass X f := by
  simp [mass]

private theorem mass_const (X : List α) (c : Nat) :
    mass X (fun _ => c) = X.length * c := by
  induction X with
  | nil => simp [mass_nil]
  | cons x X ih => rw [mass_cons, ih, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem mass_add (X : List α) (f g : α → Nat) :
    mass X (fun x => f x + g x) = mass X f + mass X g := by
  induction X with
  | nil => rfl
  | cons x X ih => rw [mass_cons, ih, mass_cons, mass_cons]; omega

private theorem mass_mul (X : List α) (f : α → Nat) (c : Nat) :
    mass X (fun x => f x * c) = mass X f * c := by
  induction X with
  | nil => simp [mass_nil]
  | cons x X ih => rw [mass_cons, ih, mass_cons, Nat.add_mul]

private theorem mass_mono (X : List α) (f g : α → Nat) (h : ∀ x ∈ X, f x ≤ g x) :
    mass X f ≤ mass X g := by
  induction X with
  | nil => exact Nat.le_refl _
  | cons x X ih =>
    rw [mass_cons, mass_cons]
    exact Nat.add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem x hy))

private theorem mass_switch (X : List α) (Y : List β) (f : α → β → Nat) :
    mass X (fun x => mass Y (f x)) = mass Y (fun y => mass X (fun x => f x y)) := by
  induction X with
  | nil => simp [mass_nil, mass_const]
  | cons x X ih =>
    simp only [mass_cons, ih]
    exact (mass_add Y (f x) (fun y => mass X (fun z => f z y))).symm

private theorem mass_filter (X : List α) (p : α → Bool) :
    mass X (fun x => if p x then 1 else 0) = (X.filter p).length := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    rw [mass_cons, ih, List.filter_cons]
    split <;> simp [Nat.add_comm]

private theorem mass_max {X : List α} (hx : X ≠ []) (f : α → Nat) :
    ∃ a ∈ X, mass X f ≤ X.length * f a := by
  suffices ∃ a ∈ X, ∀ b ∈ X, f b ≤ f a by
    obtain ⟨a, ha, hmax⟩ := this
    exact ⟨a, ha, Nat.le_trans (mass_mono X f (fun _ => f a) hmax) (Nat.le_of_eq (mass_const X (f a)))⟩
  induction X with
  | nil => contradiction
  | cons a X ih =>
    by_cases he : X = []
    · subst X; exact ⟨a, List.mem_cons_self, by simp⟩
    obtain ⟨b, hb, hmax⟩ := ih he
    by_cases h : f a ≤ f b
    · refine ⟨b, List.mem_cons_of_mem _ hb, ?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h
      · exact hmax c hc
    · refine ⟨a, List.mem_cons_self, ?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact Nat.le_refl _
      · exact Nat.le_trans (hmax c hc) (by omega)

private def subs : List α → List (List α)
  | [] => [[]]
  | x :: X => subs X ++ (subs X).map (x :: ·)

private theorem mem_subs {X L : List α} : L ∈ subs X ↔ L.Sublist X := by
  induction X generalizing L with
  | nil => simp [subs]
  | cons x X ih =>
    simp only [subs, List.mem_append, List.mem_map, ih, List.sublist_cons_iff]
    constructor
    · rintro (h | ⟨r, h, rfl⟩)
      · exact .inl h
      · exact .inr ⟨r, rfl, h⟩
    · rintro (h | ⟨r, rfl, h⟩)
      · exact .inl h
      · exact .inr ⟨r, h, rfl⟩

private theorem nodup_subs {X : List α} (hx : X.Nodup) : (subs X).Nodup := by
  induction X with
  | nil => simp [subs]
  | cons x X ih =>
    obtain ⟨hnot, hx⟩ := List.nodup_cons.mp hx
    have hn := ih hx
    rw [subs, List.nodup_append]
    refine ⟨hn, ?_, ?_⟩
    · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      exact List.Pairwise.imp (fun h e => h (List.cons.inj e).2) hn
    · intro a ha b hb hab
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hb
      subst a
      exact hnot ((mem_subs.mp ha).subset List.mem_cons_self)

/-- The loss from deleting one of n vertices is bounded by the probability
of retaining all r draws with replacement, in integer form. -/
private theorem deletion_factor (n r : Nat) :
    (n - r) * n ^ r ≤ n * (n - 1) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hs : (n - (r + 1)) * n ≤ (n - r) * (n - 1) := by
      rw [Nat.sub_mul, Nat.succ_mul, Nat.mul_sub, Nat.mul_one, Nat.sub_mul]
      omega
    calc
      _ = (n - (r + 1)) * n * n ^ r := by rw [Nat.pow_succ, Nat.mul_right_comm, Nat.mul_assoc]
      _ ≤ (n - r) * (n - 1) * n ^ r := Nat.mul_le_mul_right _ hs
      _ = (n - r) * n ^ r * (n - 1) := Nat.mul_right_comm _ _ _
      _ ≤ n * (n - 1) ^ r * (n - 1) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [Nat.pow_succ, Nat.mul_assoc]

private theorem count_omitted {N : Nat} {X : List (Fin N)} {H : List (List (Fin N))}
    {r : Nat} (hx : X.Nodup)
    (hh : ∀ L ∈ H, L.Sublist X ∧ L.length = r) :
    mass X (fun x => (H.filter (fun L => !(decide (x ∈ L)))).length) ≤
      H.length * (X.length - r) := by
  simp only [← mass_filter]
  rw [mass_switch X H (fun x L => if !(decide (x ∈ L)) then 1 else 0)]
  rw [← mass_const]
  apply mass_mono
  intro L hl
  obtain ⟨hs, hlen⟩ := hh L hl
  rw [mass_filter X (fun x => !(decide (x ∈ L)))]
  have hb : L.length ≤ (X.filter (fun x => decide (x ∈ L))).length := by
    apply (hs.nodup hx).length_le_of_subset
    intro x hxl
    exact List.mem_filter.mpr ⟨hs.subset hxl, decide_eq_true hxl⟩
  have h := ord_partition (fun x => decide (x ∈ L)) X
  omega

/-- Double-count incidences with one-vertex deletions. Iterating the
estimate avoids introducing factorials or division. -/
private theorem count_forced {N r m : Nat} (P : List (Fin N) → Prop)
    (hr : r ≤ m)
    (force : ∀ X : List (Fin N), X.Pairwise (· < ·) → m ≤ X.length →
      ∃ L, L.Sublist X ∧ L.length = r ∧ P L)
    (n : Nat) (X : List (Fin N)) (hs : X.Pairwise (· < ·)) (hm : m ≤ n)
    (hn : X.length = n) :
    ∃ H : List (List (Fin N)), H.Nodup ∧
      (∀ L ∈ H, L.Sublist X ∧ L.length = r ∧ P L) ∧
      n ^ r ≤ H.length * m ^ r := by
  classical
  induction n using Nat.strongRecOn generalizing X with
  | ind n ih =>
    have hd : X.Nodup := List.Pairwise.imp (fun h => Fin.ne_of_lt h) hs
    let H := (subs X).filter (fun L => decide (L.length = r ∧ P L))
    have hmem : ∀ L, L ∈ H ↔ L.Sublist X ∧ L.length = r ∧ P L := by
      intro L
      simp only [H, List.mem_filter, mem_subs, decide_eq_true_eq]
    have hgood : ∀ L ∈ H, L.Sublist X ∧ L.length = r ∧ P L := fun L => (hmem L).mp
    refine ⟨H, List.filter_sublist.nodup (nodup_subs hd), hgood, ?_⟩
    by_cases eq : m = n
    · obtain ⟨L, hl⟩ := force X hs (by omega)
      have hpos := List.length_pos_of_mem ((hmem L).mpr hl)
      rw [eq]
      exact Nat.le_mul_of_pos_left _ hpos
    let excluded := fun x : Fin N => H.filter (fun L => !(decide (x ∈ L)))
    have hdel : ∀ x ∈ X, (n - 1) ^ r ≤ (excluded x).length * m ^ r := by
      intro x hx
      obtain ⟨T, ht, hspec, hcount⟩ :=
        ih (n - 1) (by omega) (X.erase x) (hs.sublist List.erase_sublist) (by omega)
          (by rw [List.length_erase_of_mem hx, hn])
      apply Nat.le_trans hcount
      apply Nat.mul_le_mul_right
      apply ht.length_le_of_subset
      intro L hl
      obtain ⟨hsub, hlen, hp⟩ := hspec L hl
      have hnot : x ∉ L := fun h => hd.not_mem_erase (hsub.subset h)
      exact List.mem_filter.mpr ⟨(hmem L).mpr ⟨hsub.trans List.erase_sublist, hlen, hp⟩,
        by simp [hnot]⟩
    have hsum := mass_mono X (fun _ => (n - 1) ^ r)
      (fun x => (excluded x).length * m ^ r) hdel
    rw [mass_const, hn, mass_mul X (fun x => (excluded x).length)] at hsum
    have hupper : mass X (fun x => (excluded x).length) ≤ H.length * (n - r) := by
      rw [← hn]
      exact count_omitted hd (fun L h => ⟨(hgood L h).1, (hgood L h).2.1⟩)
    apply Nat.le_of_mul_le_mul_left (c := n - r) _ (by omega)
    calc
      _ ≤ n * (n - 1) ^ r := deletion_factor _ _
      _ ≤ mass X (fun x => (excluded x).length) * m ^ r := hsum
      _ ≤ H.length * (n - r) * m ^ r := Nat.mul_le_mul_right _ hupper
      _ = _ := by rw [Nat.mul_comm H.length, Nat.mul_assoc]

private theorem largest_group (X : List α) (Y : List β) (p : α → β → Prop)
    (hy : Y ≠ []) (hcover : ∀ x ∈ X, ∃ y ∈ Y, p x y) :
    ∃ y ∈ Y, ∃ G : List α, G.Sublist X ∧ (∀ x ∈ G, p x y) ∧
      X.length ≤ Y.length * G.length := by
  classical
  let f := fun x y => if p x y then 1 else 0
  have hlow : ∀ x ∈ X, 1 ≤ mass Y (f x) := by
    intro x hx
    obtain ⟨y, hy', hp⟩ := hcover x hx
    have h := mass_filter Y (fun z => decide (p x z))
    simp only [decide_eq_true_eq] at h
    unfold f
    rw [h]
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hy', decide_eq_true hp⟩)
  have hs := mass_mono X (fun _ => 1) (fun x => mass Y (f x)) hlow
  rw [mass_const, Nat.mul_one, mass_switch X Y f] at hs
  obtain ⟨y, hy', hmax⟩ := mass_max hy (fun y => mass X (fun x => f x y))
  refine ⟨y, hy', X.filter (fun x => decide (p x y)), List.filter_sublist, ?_, ?_⟩
  · intro x hx
    exact of_decide_eq_true (List.mem_filter.mp hx).2
  · rw [← mass_filter]
    simp only [decide_eq_true_eq]
    exact Nat.le_trans hs hmax

private def words (N : Nat) : Nat → List (List (Fin N))
  | 0 => [[]]
  | n + 1 => (List.finRange N).flatMap (fun a => (words N n).map (a :: ·))

private theorem words_length (N n : Nat) : (words N n).length = N ^ n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words, List.length_flatMap]
    simp only [List.length_map, ih]
    rw [← show mass (List.finRange N) (fun _ => N ^ n) =
        ((List.finRange N).map (fun _ => N ^ n)).sum from rfl,
      mass_const, List.length_finRange, Nat.pow_succ, Nat.mul_comm]

private theorem mem_words {N n : Nat} (L : List (Fin N)) :
    L ∈ words N n ↔ L.length = n := by
  induction n generalizing L with
  | zero => simp [words]
  | succ n ih =>
    cases L with
    | nil => simp [words]
    | cons x xs =>
      simp [words, ih, List.mem_finRange]

private theorem length_spikeOdds {X : List α} {k : Nat} (h : X.length = 2 * k + 1) :
    (spikeOdds X).length = k + 1 := by
  induction k generalizing X with
  | zero =>
    cases X with
    | nil => simp at h
    | cons a X =>
      have hz : X = [] := by simp at h; exact h
      subst X
      rfl
  | succ k ih =>
    cases X with
    | nil => simp at h
    | cons a X =>
      cases X with
      | nil => simp at h
      | cons b X =>
        simp only [List.length_cons] at h
        rw [spikeOdds, List.length_cons, ih (X := X) (by omega)]

private theorem cup_negate {N : Nat} {L : List (Fin N)} {sg : Signotope3 N}
    (h : IsCap sg L) : IsCup sg.negate L := by
  obtain ⟨hp, hc⟩ := (isCap_iff_all_neg _ _).mp h
  apply (isCup_iff_all_pos _ _).mpr
  refine ⟨hp, ?_⟩
  intro a ha b hb c hc' hab hbc
  change (!(sg.chi a b c)) = true
  rw [hc a ha b hb c hc' hab hbc]
  rfl

private theorem group_by_anchor {N k : Nat} (sg : Signotope3 N) (hN : 0 < N)
    (H : List (List (Fin N)))
    (hh : ∀ L ∈ H, L.length = 2 * k + 1 ∧ (IsCup sg L ∨ IsCap sg L)) :
    ∃ (flipped : Bool) (as : List (Fin N)) (Ls : List (List (Fin N))),
      as.length = k + 1 ∧ Ls.Sublist H ∧
      (∀ L ∈ Ls, IsCup (if flipped then sg.negate else sg) L ∧ spikeOdds L = as) ∧
      H.length ≤ (2 * N ^ (k + 1)) * Ls.length := by
  let A := words N (k + 1)
  let Y := A.map (fun a => (false, a)) ++ A.map (fun a => (true, a))
  have hlen : Y.length = 2 * N ^ (k + 1) := by
    simp [Y, A, words_length, Nat.two_mul]
  have hy : Y ≠ [] := List.length_pos_iff.mp (by rw [hlen]; exact Nat.mul_pos (by decide) (Nat.pow_pos hN))
  let p := fun L (y : Bool × List (Fin N)) =>
    IsCup (if y.1 then sg.negate else sg) L ∧ spikeOdds L = y.2
  have hc : ∀ L ∈ H, ∃ y ∈ Y, p L y := by
    intro L hl
    obtain ⟨hsize, hh'⟩ := hh L hl
    have ha : spikeOdds L ∈ A := (mem_words _).mpr (length_spikeOdds hsize)
    rcases hh' with hp | hn
    · exact ⟨(false, spikeOdds L), List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_, ha, rfl⟩)), hp, rfl⟩
    · exact ⟨(true, spikeOdds L), List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_, ha, rfl⟩)),
        cup_negate hn, rfl⟩
  obtain ⟨⟨b, as⟩, hm, G, hsub, hall, hcount⟩ := largest_group H Y p hy hc
  rw [hlen] at hcount
  refine ⟨b, as, G, ?_, hsub, hall, hcount⟩
  rcases List.mem_append.mp hm with h | h <;>
    obtain ⟨a, ha, he⟩ := List.mem_map.mp h <;>
    cases he <;> exact (mem_words _).mp ha

private theorem choose_strict (n r : Nat) : choose (n + 1) r + 1 ≤ 2 ^ (n + 1) := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => decide
    | succ r =>
      cases r with
      | zero => decide
      | succ r => rw [choose_eq_zero_of_lt (by omega)]; decide
  | succ n ih =>
    rw [Nat.pow_succ]
    cases r with
    | zero =>
      rw [choose_zero_right]
      have hp : 0 < 2 ^ (n + 1) := Nat.pow_pos (by decide)
      omega
    | succ r =>
      rw [choose]
      have := ih r
      have := ih (r + 1)
      omega

theorem threshold_upper (k : Nat) (hk : 2 ≤ k) :
    C_es (2 * k + 1) (2 * k + 1) + 1 ≤ 2 ^ (4 * k - 2) := by
  unfold C_es
  rw [show 2 * k + 1 + (2 * k + 1) - 4 = 4 * k - 2 by omega,
      show 4 * k - 2 = 4 * k - 3 + 1 by omega]
  exact choose_strict _ _

private theorem density_factor (k : Nat) (hk : 2 ≤ k) :
    2 * (C_es (2 * k + 1) (2 * k + 1) + 1) ^ (2 * k + 1) ≤ 2 ^ (8 * k * k) := by
  have h : (4 * k - 2) * (2 * k + 1) + 1 ≤ 8 * k * k := by
    rw [Nat.sub_mul, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_right_comm 4 k 2, show 4 * 2 = 8 by decide]
    have hp : 0 < 8 * k * k := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
    omega
  calc
    _ ≤ 2 * (2 ^ (4 * k - 2)) ^ (2 * k + 1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (threshold_upper k hk) _)
    _ = 2 ^ ((4 * k - 2) * (2 * k + 1) + 1) := by
      rw [← Nat.pow_mul, Nat.pow_succ, Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) h

end SpikeCount

open SpikeCount in
/-- Average over both orientations and all anchor words simultaneously. -/
theorem spike_many_common (k N : Nat) (hk : 2 ≤ k)
    (hN : C_es (2 * k + 1) (2 * k + 1) + 1 ≤ N) (sg : Signotope3 N) :
    ∃ (flipped : Bool) (as : List (Fin N)) (Ls : List (List (Fin N))),
      as.length = k + 1 ∧ Ls.Nodup ∧
      (∀ L ∈ Ls, L.length = 2 * k + 1 ∧
        IsCup (if flipped then sg.negate else sg) L ∧ spikeOdds L = as) ∧
      N ^ k ≤ Ls.length * 2 ^ (8 * k * k) := by
  let r := 2 * k + 1
  let m := C_es r r + 1
  have hyp : ∀ X : List (Fin N), X.Pairwise (· < ·) → m ≤ X.length →
      ∃ L, L.Sublist X ∧ L.length = r ∧ (IsCup sg L ∨ IsCap sg L) := by
    intro X hx hlen
    have hr : 2 ≤ r := by unfold r; omega
    rcases ord_es_sublist sg hr hr X hx hlen with ⟨L, hs, hl, hc⟩ | ⟨L, hs, hl, hc⟩
    · exact ⟨L, hs, hl, Or.inl hc⟩
    · exact ⟨L, hs, hl, Or.inr hc⟩
  have hp : 0 < N := by omega
  have hr : r ≤ m := by
    let X := (List.finRange N).take m
    have hx : X.length = m := by
      rw [List.length_take, List.length_finRange]
      exact Nat.min_eq_left hN
    obtain ⟨L, hs, hl, _⟩ := hyp X ((List.pairwise_lt_finRange N).sublist (List.take_sublist _ _))
      (Nat.le_of_eq hx.symm)
    exact Nat.le_trans (Nat.le_of_eq hl.symm) (Nat.le_trans hs.length_le (Nat.le_of_eq hx))
  obtain ⟨H, hd, hh, hb⟩ := count_forced (fun L => IsCup sg L ∨ IsCap sg L)
    hr hyp N (List.finRange N) (List.pairwise_lt_finRange N) hN List.length_finRange
  obtain ⟨b, as, G, ha, hs, hc, hcount⟩ := group_by_anchor (k := k) sg hp H
    (fun L hl => (hh L hl).2)
  refine ⟨b, as, G, ha, hs.nodup hd, fun L hl => ⟨(hh L (hs.subset hl)).2.1, hc L hl⟩, ?_⟩
  apply Nat.le_of_mul_le_mul_left (c := N ^ (k + 1)) _ (Nat.pow_pos hp)
  calc
    _ = N ^ r := by rw [← Nat.pow_add, show k + 1 + k = r by unfold r; omega]
    _ ≤ H.length * m ^ r := hb
    _ ≤ 2 * N ^ (k + 1) * G.length * m ^ r := Nat.mul_le_mul_right _ hcount
    _ = N ^ (k + 1) * (G.length * (2 * m ^ r)) := by
      rw [Nat.mul_comm 2, Nat.mul_right_comm (N ^ (k + 1)) 2, Nat.mul_assoc,
          Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (density_factor k hk))

/-! ## Extracting independent spikes -/

/-- Interleave a list of anchors with the selected gap labels. -/
def spikeInterleave {α : Type} : List α → List α → List α
  | x :: xs, p :: ps => x :: p :: spikeInterleave xs ps
  | xs, _ => xs

/-- A nonempty increasing list in each consecutive anchor gap. Every
transversal, interleaved with all the anchors, must be a cup. The length
equalities supply the bounds for the three list indices. -/
def IsSpikeFamily {N : Nat} (sg : Signotope3 N) (k : Nat) (anchors : List (Fin N))
    (spikes : List (List (Fin N))) : Prop :=
  ∃ (ha : anchors.length = k + 1) (_ : anchors.Pairwise (· < ·))
    (hs : spikes.length = k),
    (∀ P ∈ spikes, P.Pairwise (· < ·) ∧ P ≠ []) ∧
    (∀ (i : Nat) (hi : i < k), ∀ p ∈ spikes[i]'(by omega),
      anchors[i]'(by omega) < p ∧ p < anchors[i+1]'(by omega)) ∧
    ∀ ps, IsTransversal spikes ps → IsCup sg (spikeInterleave anchors ps)

namespace SpikeExtraction

private theorem sumBound {α : Type} (d : α → Nat) (xs : List α) (u : Nat)
    (h : ∀ a ∈ xs, d a ≤ u) : (xs.map d).sum ≤ u * xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ, Nat.add_comm]
    exact Nat.add_le_add (ih fun x hx => h x (by simp [hx])) (h a (by simp))

private theorem sumSplit {α : Type} (d : α → Nat) (p : α → Bool) (xs : List α) :
    (xs.map d).sum = ((xs.filter p).map d).sum +
      ((xs.filter fun a => !p a).map d).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : p x <;> simp [h, ih, Nat.add_assoc, Nat.add_left_comm]

/-- Split at half the current ceiling. Only the low half needs another split.
The additive term bounds all the degrees discarded below the last scale. -/
private theorem scales {α : Type} (d : α → Nat) (n u : Nat) (xs : List α)
    (h : ∀ a ∈ xs, d a ≤ u) :
    ∃ (ys : List α) (m : Nat), ys.Sublist xs ∧ (∀ a ∈ ys, m ≤ d a) ∧
      (xs.map d).sum * 2^n ≤ u * xs.length + 2*n * (m * ys.length) * 2^n := by
  induction n generalizing u xs with
  | zero =>
    exact ⟨xs, 0, .refl _, fun _ _ => Nat.zero_le _, by simpa using sumBound d xs u h⟩
  | succ n ih =>
    let p := fun a => decide (d a ≤ u / 2)
    let lo := xs.filter p
    let hi := xs.filter fun a => !p a
    have ls : lo.Sublist xs := List.filter_sublist
    have hs : hi.Sublist xs := List.filter_sublist
    have low : ∀ a ∈ lo, d a ≤ u / 2 :=
      fun _ ha => of_decide_eq_true (List.mem_filter.mp ha).2
    have high : ∀ a ∈ hi, (u+1)/2 ≤ d a := by
      intro a ha
      have := (List.mem_filter.mp ha).2
      simp [p] at this
      omega
    obtain ⟨zs, m, sub, hz, bound⟩ := ih (u/2) lo low
    have bheavy : (hi.map d).sum ≤ 2 * ((u+1)/2 * hi.length) := by
      rw [← Nat.mul_assoc]
      exact Nat.le_trans (sumBound d hi u fun a ha => h a (hs.subset ha))
        (Nat.mul_le_mul_right _ (by omega))
    have step : ∀ M, m * zs.length ≤ M → (u+1)/2 * hi.length ≤ M →
        (xs.map d).sum * 2^(n+1) ≤ u * xs.length + 2*(n+1) * M * 2^(n+1) := by
      intro M h₁ h₂
      have l := Nat.le_trans bound (Nat.add_le_add_left
        (Nat.mul_le_mul_right (2^n) (Nat.mul_le_mul_left (2*n) h₁)) _)
      have r := Nat.mul_le_mul_right (2^n)
        (Nat.le_trans bheavy (Nat.mul_le_mul_left 2 h₂))
      have hcap : u/2 * lo.length * 2 ≤ u * xs.length := by
        rw [Nat.mul_right_comm]
        exact Nat.mul_le_mul (Nat.div_mul_le_self u 2) ls.length_le
      rw [sumSplit d p xs, Nat.pow_succ]
      change ((lo.map d).sum + (hi.map d).sum) * (2^n * 2) ≤ _
      rw [← Nat.mul_assoc, Nat.add_mul, Nat.mul_succ 2 n, Nat.add_mul, Nat.add_mul, Nat.add_mul,
        ← Nat.mul_assoc (2*n*M), ← Nat.mul_assoc (2*M)]
      omega
    rcases Nat.le_total (m * zs.length) ((u+1)/2 * hi.length) with hle | hle
    · exact ⟨hi, (u+1)/2, hs, high, step _ hle (Nat.le_refl _)⟩
    · exact ⟨zs, m, sub.trans ls, hz, step _ (Nat.le_refl _) hle⟩

private theorem denseScale {α : Type} (d : α → Nat) (D u s : Nat) (xs : List α)
    (h : ∀ a ∈ xs, d a ≤ u) (hp : 0 < s)
    (hl : s ≤ (xs.map d).sum) (hd : u * xs.length ≤ s * 2^D) :
    ∃ (ys : List α) (m : Nat), ys.Sublist xs ∧ (∀ a ∈ ys, m ≤ d a) ∧
      ys ≠ [] ∧ 0 < m ∧ s ≤ 4*(D+1) * (m * ys.length) := by
  obtain ⟨ys, m, hs, hm, hle⟩ := scales d (D+1) u xs h
  have hh := Nat.le_trans (Nat.mul_le_mul_right _ hl) hle
  rw [Nat.pow_succ, ← Nat.mul_assoc, ← Nat.mul_assoc (2*(D+1)*(m*ys.length))] at hh
  have hmul : s ≤ 4*(D+1) * (m * ys.length) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (a := 2) (n := D) (by decide))
    rw [show 4 = 2 * 2 from rfl, Nat.mul_assoc 2 2, Nat.mul_assoc 2 (2*(D+1)),
      Nat.mul_assoc 2 (2*(D+1)*(m*ys.length))]
    omega
  refine ⟨ys, m, hs, hm, ?_, ?_, hmul⟩
  · intro he
    simp [he] at hmul
    omega
  · cases m with
    | zero => simp at hmul; omega
    | succ => omega

private theorem distinct {α : Type} (xs : List α) :
    ∃ ys : List α, ys.Nodup ∧ ∀ x, x ∈ ys ↔ x ∈ xs := by
  induction xs with
  | nil => exact ⟨[], .nil, fun _ => Iff.rfl⟩
  | cons a xs ih =>
    obtain ⟨ys, hn, hm⟩ := ih
    by_cases h : a ∈ ys
    · refine ⟨ys, hn, fun x => ⟨fun hx => List.mem_cons_of_mem a ((hm _).mp hx), ?_⟩⟩
      intro hx
      rcases List.mem_cons.mp hx with rfl | hh
      · exact h
      · exact (hm _).mpr hh
    · exact ⟨a :: ys, List.nodup_cons.mpr ⟨h, hn⟩, fun x => by simp [hm]⟩

private theorem minFiber {α β : Type} (F : α → List β) (xs : List α)
    (he : xs ≠ []) (h : ∀ a ∈ xs, ∀ b ∈ xs, F a ⊆ F b ∨ F b ⊆ F a) :
    ∃ a ∈ xs, ∀ b ∈ xs, F a ⊆ F b := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases ht : xs = []
    · subst xs
      exact ⟨x, by simp, fun b hb => by simp at hb; subst b; exact fun _ h => h⟩
    obtain ⟨y, hy, hm⟩ := ih ht fun a ha b hb =>
      h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    have hy' := List.mem_cons_of_mem x hy
    rcases h x List.mem_cons_self y hy' with xy | yx
    · refine ⟨x, List.mem_cons_self, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hh
      · exact fun _ h => h
      · exact fun _ h => hm _ hh (xy h)
    · refine ⟨y, hy', fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hh
      · exact yx
      · exact hm _ hh

variable {N : Nat}

/-- Each suffix contributes every possible first-gap choice that extends it. -/
private noncomputable def fiber (sg : Signotope3 N) (x : Fin N) (T : List (Fin N)) :
    List (Fin N) := by
  classical
  exact (List.finRange N).filter fun p => decide (IsCup sg (x :: p :: T))

private theorem memFiber {sg : Signotope3 N} {x p : Fin N} {T : List (Fin N)} :
    p ∈ fiber sg x T ↔ IsCup sg (x :: p :: T) := by
  classical
  simp [fiber, List.mem_finRange]

private theorem fiberSize (sg : Signotope3 N) (x : Fin N) (T : List (Fin N)) :
    (fiber sg x T).length ≤ N := by
  unfold fiber
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

private theorem fiberSorted (sg : Signotope3 N) (x : Fin N) (T : List (Fin N)) :
    (fiber sg x T).Pairwise (· < ·) := by
  exact (List.pairwise_lt_finRange N).sublist List.filter_sublist

private theorem grow {sg : Signotope3 N} {x p y : Fin N} {T : List (Fin N)}
    (h : IsCup sg (y :: T)) (hxp : x < p) (hpy : p < y) (hxy : sg.chi x p y = true)
    (step : ∀ q, T.head? = some q → sg.chi p y q = true) :
    IsCup sg (x :: p :: y :: T) := by
  constructor
  · have hp : ∀ z ∈ y :: T, p < z := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hpy
      · exact Fin.lt_trans hpy ((List.pairwise_cons.mp h.1).1 _ hz)
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨hp, h.1⟩⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hxp
    · exact Fin.lt_trans hxp (hp _ hz)
  · refine ⟨hxy, ?_⟩
    cases T with
    | nil => trivial
    | cons q ts => exact ⟨step q rfl, h.2⟩

private theorem gap {sg : Signotope3 N} {x p y : Fin N} {T : List (Fin N)}
    (h : IsCup sg (x :: p :: y :: T)) : x < p ∧ p < y ∧ sg.chi x p y = true :=
  ⟨(List.pairwise_cons.mp h.1).1 p List.mem_cons_self,
   (List.pairwise_cons.mp (List.pairwise_cons.mp h.1).2).1 y List.mem_cons_self,
   h.2.1⟩

private theorem growSame {sg : Signotope3 N} {x p : Fin N} {T U : List (Fin N)}
    (h : IsCup sg (x :: p :: T)) (hu : IsCup sg U) (he : U.take 2 = T.take 2) :
    IsCup sg (x :: p :: U) := by
  cases T with
  | nil =>
    cases U with
    | nil => exact h
    | cons => simp at he
  | cons y T =>
    cases U with
    | nil => simp at he
    | cons z U =>
      simp only [List.take_succ_cons, List.cons.injEq] at he
      obtain ⟨rfl, he⟩ := he
      obtain ⟨hxp, hpy, hxy⟩ := gap h
      apply grow hu hxp hpy hxy
      intro q hq
      cases U with
      | nil => simp at hq
      | cons a U =>
        cases T with
        | nil => simp at he
        | cons b T =>
          simp at he hq
          subst b
          subst q
          exact h.2.2.1

/-- For q < r, the packet on p, y, q, r orders the two neighborhoods
uniformly for all p to the left of the anchor y. -/
private theorem nestedStep (sg : Signotope3 N) (x y q r : Fin N) (T U : List (Fin N))
    (ht : IsCup sg (y :: q :: T)) (hu : IsCup sg (y :: r :: U)) (hqr : q < r) :
    fiber sg x (y :: q :: T) ⊆ fiber sg x (y :: r :: U) ∨
    fiber sg x (y :: r :: U) ⊆ fiber sg x (y :: q :: T) := by
  have hyq := (List.pairwise_cons.mp ht.1).1 q List.mem_cons_self
  cases hz : sg.chi y q r with
  | true =>
    left
    intro p hp
    have hc := memFiber.mp hp
    obtain ⟨hxp, hpy, hxy⟩ := gap hc
    apply memFiber.mpr
    apply grow hu hxp hpy hxy
    intro a ha
    cases ha
    exact (sg.packet_all_eq hpy hyq hqr true hc.2.2.1 hz).1
  | false =>
    right
    intro p hp
    have hc := memFiber.mp hp
    obtain ⟨hxp, hpy, hxy⟩ := gap hc
    apply memFiber.mpr
    apply grow ht hxp hpy hxy
    intro a ha
    cases ha
    cases hh : sg.chi p y q with
    | true => rfl
    | false =>
      have he := (sg.packet_all_eq hpy hyq hqr false hh hz).1
      exact absurd hc.2.2.1 (by simp [he])

private theorem nested (sg : Signotope3 N) (x y : Fin N) (T U : List (Fin N))
    (ht : IsCup sg (y :: T)) (hu : IsCup sg (y :: U)) :
    fiber sg x (y :: T) ⊆ fiber sg x (y :: U) ∨
    fiber sg x (y :: U) ⊆ fiber sg x (y :: T) := by
  cases T with
  | nil =>
    right
    intro p hp
    obtain ⟨a, b, c⟩ := gap (memFiber.mp hp)
    exact memFiber.mpr (grow ht a b c (by simp))
  | cons q T =>
    cases U with
    | nil =>
      left
      intro p hp
      obtain ⟨a, b, c⟩ := gap (memFiber.mp hp)
      exact memFiber.mpr (grow hu a b c (by simp))
    | cons r U =>
      by_cases lt : q < r
      · exact nestedStep sg x y q r T U ht hu lt
      by_cases gt : r < q
      · exact (nestedStep sg x y r q U T hu ht gt).symm
      have eq : q = r := by omega
      subst r
      left
      intro p hp
      exact memFiber.mpr (growSame (memFiber.mp hp) hu (by simp))

private def collection (sg : Signotope3 N) (k : Nat) (as : List (Fin N))
    (Ls : List (List (Fin N))) : Prop :=
  Ls.Nodup ∧ ∀ L ∈ Ls, L.length = 2*k+1 ∧ IsCup sg L ∧ spikeOdds L = as

private theorem starts {sg : Signotope3 N} {k : Nat} {x : Fin N} {as : List (Fin N)}
    {Ls : List (List (Fin N))} (h : collection sg k (x :: as) Ls)
    {L : List (Fin N)} (hl : L ∈ Ls) : ∃ T, L = x :: T := by
  have he := (h.2 _ hl).2.2
  cases L with
  | nil => simp [spikeOdds] at he
  | cons y ys =>
    have : y = x := by cases ys <;> simp [spikeOdds] at he <;> exact he.1
    exact ⟨ys, by rw [this]⟩

private theorem decompose {sg : Signotope3 N} {k : Nat} {x : Fin N} {as : List (Fin N)}
    {L : List (Fin N)}
    (h : L.length = 2*(k+1)+1 ∧ IsCup sg L ∧ spikeOdds L = x :: as) :
    ∃ p T, L = x :: p :: T ∧ T.length = 2*k+1 ∧ IsCup sg T ∧ spikeOdds T = as := by
  obtain ⟨hl, hc, he⟩ := h
  match L with
  | [] => simp at hl
  | [_] => simp at hl
  | y :: p :: T =>
    rw [spikeOdds] at he
    obtain ⟨rfl, heq⟩ := List.cons.inj he
    refine ⟨p, T, rfl, by simp at hl; omega, ?_, heq⟩
    obtain ⟨hw, htr⟩ := (isCup_iff_all_pos sg _).mp hc
    apply (isCup_iff_all_pos sg _).mpr
    refine ⟨(List.pairwise_cons.mp (List.pairwise_cons.mp hw).2).2, ?_⟩
    intro a ha b hb c hc'
    exact htr _ (by simp [ha]) _ (by simp [hb]) _ (by simp [hc'])

/-- Require that each first pair already occurs. This keeps every constraint
involving the preceding gap valid when the next spike is extracted. -/
private noncomputable def choices (sg : Signotope3 N) (x : Fin N) (Ls : List (List (Fin N)))
    (T : List (Fin N)) : List (Fin N) :=
  (fiber sg x T).filter fun p => decide ([x, p] ∈ Ls.map (List.take 2))

private theorem memChoices {sg : Signotope3 N} {x p : Fin N} {T : List (Fin N)}
    {Ls : List (List (Fin N))} :
    p ∈ choices sg x Ls T ↔
      IsCup sg (x :: p :: T) ∧ ∃ L ∈ Ls, L.take 2 = [x, p] := by
  simp [choices, memFiber]

private theorem choicesSize (sg : Signotope3 N) (x : Fin N) (Ls : List (List (Fin N)))
    (T : List (Fin N)) : (choices sg x Ls T).length ≤ N :=
  Nat.le_trans (List.length_filter_le _ _) (fiberSize sg x T)

private theorem nestedChoices {sg : Signotope3 N} {k : Nat} {x y : Fin N} {as : List (Fin N)}
    {Ls Ts : List (List (Fin N))} (h : collection sg k (y :: as) Ts)
    (T : List (Fin N)) (ht : T ∈ Ts) (U : List (Fin N)) (hu : U ∈ Ts) :
    choices sg x Ls T ⊆ choices sg x Ls U ∨ choices sg x Ls U ⊆ choices sg x Ls T := by
  obtain ⟨V, rfl⟩ := starts h ht
  obtain ⟨W, rfl⟩ := starts h hu
  rcases nested sg x y V W (h.2 _ ht).2.1 (h.2 _ hu).2.1 with hs | hs
  · left
    intro p hp
    obtain ⟨hp, he⟩ := List.mem_filter.mp hp
    exact List.mem_filter.mpr ⟨hs hp, he⟩
  · right
    intro p hp
    obtain ⟨hp, he⟩ := List.mem_filter.mp hp
    exact List.mem_filter.mpr ⟨hs hp, he⟩

private theorem peel {sg : Signotope3 N} {k : Nat} {x : Fin N} {as : List (Fin N)}
    {Ls : List (List (Fin N))} (h : collection sg (k+1) (x :: as) Ls) :
    ∃ Ts, collection sg k as Ts ∧
      Ls.length ≤ (Ts.map fun T => (choices sg x Ls T).length).sum := by
  obtain ⟨Ts, hn, hm⟩ := distinct (Ls.map (List.drop 2))
  refine ⟨Ts, ⟨hn, ?_⟩, ?_⟩
  · intro T hT
    obtain ⟨L, hl, rfl⟩ := List.mem_map.mp ((hm T).mp hT)
    obtain ⟨p, U, rfl, hs⟩ := decompose (h.2 _ hl)
    exact hs
  · let f := fun T => (choices sg x Ls T).map fun p => x :: p :: T
    have hi : Ls ⊆ Ts.flatMap f := by
      intro L hl
      obtain ⟨p, U, rfl, _⟩ := decompose (h.2 _ hl)
      refine List.mem_flatMap.mpr ⟨U, (hm _).mpr (List.mem_map.mpr ⟨_, hl, rfl⟩),
        List.mem_map.mpr ⟨p, memChoices.mpr ⟨(h.2 _ hl).2.1, _, hl, rfl⟩, rfl⟩⟩
    have hb := h.1.length_le_of_subset hi
    simpa [List.length_flatMap, f] using hb

private theorem onlyAnchor {sg : Signotope3 N} {x : Fin N}
    {Ls : List (List (Fin N))} (h : collection sg 0 [x] Ls) :
    Ls ⊆ [[x]] := by
  intro L hl
  have len := (h.2 _ hl).1
  obtain ⟨T, rfl⟩ := starts h hl
  simp at len
  simp [len]

private theorem sizeBound {sg : Signotope3 N} {k : Nat} {as : List (Fin N)}
    {Ls : List (List (Fin N))} (ha : as.length = k+1) (h : collection sg k as Ls) :
    Ls.length ≤ N^k := by
  induction k generalizing as Ls with
  | zero =>
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp ha
    exact h.1.length_le_of_subset (onlyAnchor h)
  | succ k ih =>
    cases as with
    | nil => simp at ha
    | cons x as =>
      obtain ⟨Ts, ht, hb⟩ := peel h
      rw [Nat.pow_succ']
      exact Nat.le_trans hb (Nat.le_trans
        (sumBound _ Ts N (fun T _ => choicesSize _ _ _ T))
        (Nat.mul_le_mul_left _ (ih (Nat.succ.inj ha) ht)))

/-- Remove one gap at a cost of at most R, retaining a nonempty set of
suffixes and a common sorted spike whose choices all extend every suffix. -/
private theorem extractStep {sg : Signotope3 N} {k D R : Nat} {x y : Fin N}
    {as : List (Fin N)} {Ls : List (List (Fin N))}
    (ha : as.length = k) (h : collection sg (k+1) (x :: y :: as) Ls)
    (hpos : 0 < Ls.length) (hd : N^(k+1) ≤ Ls.length * 2^D)
    (hr : 4*(D+1) ≤ R) :
    ∃ (Ts : List (List (Fin N))) (P : List (Fin N)),
      collection sg k (y :: as) Ts ∧ Ts ≠ [] ∧ P ≠ [] ∧ P.Pairwise (· < ·) ∧
      (∀ T ∈ Ts, P ⊆ choices sg x Ls T) ∧
      P.length ≤ N ∧ Ls.length ≤ R * (P.length * Ts.length) := by
  obtain ⟨Us, hu, hb⟩ := peel h
  have hd' : N * Us.length ≤ Ls.length * 2^D := by
    rw [Nat.pow_succ'] at hd
    exact Nat.le_trans (Nat.mul_le_mul_left N (sizeBound (by simp [ha]) hu)) hd
  obtain ⟨Ts, m, sub, hm, ht, hmp, he⟩ :=
    denseScale (fun T => (choices sg x Ls T).length) D N Ls.length Us
      (fun T _ => choicesSize _ _ _ T) hpos hb hd'
  have good : collection sg k (y :: as) Ts :=
    ⟨sub.nodup hu.1, fun T hT => hu.2 _ (sub.subset hT)⟩
  obtain ⟨T, hT, hmin⟩ := minFiber (choices sg x Ls) Ts ht (nestedChoices good)
  exact ⟨Ts, choices sg x Ls T, good, ht, List.length_pos_iff.mp (Nat.lt_of_lt_of_le hmp (hm T hT)),
    (fiberSorted sg x T).sublist List.filter_sublist, hmin, choicesSize _ _ _ _,
    Nat.le_trans he (Nat.mul_le_mul hr (Nat.mul_le_mul_right _ (hm T hT)))⟩

private theorem spikeCons {sg : Signotope3 N} {k : Nat} {x y : Fin N}
    {as P : List (Fin N)} {Ls Ts ps : List (List (Fin N))}
    (hc : collection sg k (y :: as) Ts) (hne : Ts ≠ [])
    (hp : P ≠ []) (hs : P.Pairwise (· < ·)) (hall : ∀ T ∈ Ts, P ⊆ choices sg x Ls T)
    (hf : IsSpikeFamily sg k (y :: as) ps)
    (hfirst : ∀ vs, IsTransversal ps vs →
      ∃ T ∈ Ts, T.take 2 = (spikeInterleave (y :: as) vs).take 2) :
    IsSpikeFamily sg (k+1) (x :: y :: as) (P :: ps) ∧
    ∀ vs, IsTransversal (P :: ps) vs →
      ∃ L ∈ Ls, L.take 2 = (spikeInterleave (x :: y :: as) vs).take 2 := by
  obtain ⟨T, ht⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨U, rfl⟩ := starts hc ht
  have hb : ∀ p ∈ P, x < p ∧ p < y := by
    intro p h
    have hg := gap (memChoices.mp (hall _ ht h)).1
    exact ⟨hg.1, hg.2.1⟩
  obtain ⟨p, h⟩ := List.exists_mem_of_ne_nil _ hp
  have hxy := Fin.lt_trans (hb _ h).1 (hb _ h).2
  obtain ⟨ha, hsort, hlen, hparts, hgap, hcup⟩ := hf
  constructor
  · refine ⟨by rw [List.length_cons, ha], List.pairwise_cons.mpr ⟨?_, hsort⟩,
      by rw [List.length_cons, hlen], ?_, ?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxy
      · exact Fin.lt_trans hxy ((List.pairwise_cons.mp hsort).1 _ hz)
    · intro Q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨hs, hp⟩
      · exact hparts _ hq
    · intro i hi
      cases i with
      | zero => exact hb
      | succ j => exact hgap j (Nat.lt_of_succ_lt_succ hi)
    · intro vs hv
      cases hv with
      | @cons _ _ q qs hq hqs =>
        obtain ⟨V, hv, he⟩ := hfirst qs hqs
        exact growSame (memChoices.mp (hall V hv hq)).1 (hcup qs hqs) he.symm
  · intro vs hv
    cases hv with
    | cons hq _ =>
      obtain ⟨L, hl, he⟩ := (memChoices.mp (hall _ ht hq)).2
      exact ⟨L, hl, he⟩

/-- The budget F counts loss already spent. Each recursive call spends R,
and the invariant F * R^k ≤ 2^D keeps the discarded tail small. -/
private theorem extract {sg : Signotope3 N} {k D F R : Nat} {as : List (Fin N)}
    {Ls : List (List (Fin N))} (hN : 0 < N) (ha : as.length = k+1)
    (h : collection sg k as Ls) (hd : N^k ≤ Ls.length * F)
    (hr : 4*(D+1) ≤ R) (budget : F * R^k ≤ 2^D) :
    ∃ ps, IsSpikeFamily sg k as ps ∧
      (∀ vs, IsTransversal ps vs → ∃ L ∈ Ls, L.take 2 = (spikeInterleave as vs).take 2) ∧
      Ls.length ≤ (ps.map List.length).prod * R^k := by
  induction k generalizing F as Ls with
  | zero =>
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp ha
    have he : Ls ≠ [] := by intro he; simp [he] at hd
    obtain ⟨L, hl⟩ := List.exists_mem_of_ne_nil _ he
    have eq := List.mem_singleton.mp (onlyAnchor h hl)
    refine ⟨[], ⟨rfl, by simp, rfl, by simp, by simp, ?_⟩, ?_, ?_⟩
    · intro vs hv
      cases hv
      exact ⟨List.pairwise_singleton _ _, trivial⟩
    · intro vs hv
      cases hv
      exact ⟨L, hl, by rw [eq]; rfl⟩
    · simpa using sizeBound (by rfl) h
  | succ k ih =>
    match as with
    | [] => simp at ha
    | [_] => simp at ha
    | x :: y :: as =>
      have hpos : 0 < Ls.length := by
        have := Nat.lt_of_lt_of_le (Nat.pow_pos hN) hd
        cases Ls with
        | nil => simp at this
        | cons => exact Nat.zero_lt_succ _
      have hF : F ≤ 2^D := by
        have hR : 0 < R := by omega
        exact Nat.le_trans (Nat.le_mul_of_pos_right F (Nat.pow_pos hR)) budget
      obtain ⟨Ts, P, ht, hne, hp, hsort, hall, hsize, hb⟩ :=
        extractStep (by simpa using ha) h hpos
          (Nat.le_trans hd (Nat.mul_le_mul_left _ hF)) hr
      have hd' : N^k ≤ Ts.length * (F*R) := by
        apply Nat.le_of_mul_le_mul_left _ hN
        calc
          N * N^k = N^(k+1) := Nat.pow_succ'.symm
          _ ≤ Ls.length * F := hd
          _ ≤ R * (N * Ts.length) * F :=
            Nat.mul_le_mul_right _ (Nat.le_trans hb
              (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hsize)))
          _ = N * (Ts.length * (F*R)) := by ac_rfl
      have budget' : F * R * R^k ≤ 2^D := by
        rw [Nat.mul_assoc, ← Nat.pow_succ']
        exact budget
      obtain ⟨ps, hf, hfirst, bound⟩ :=
        ih (F := F*R) (by simpa using ha) ht hd' budget'
      obtain ⟨hf', hfirst'⟩ := spikeCons ht hne hp hsort hall hf hfirst
      refine ⟨P :: ps, hf', hfirst', Nat.le_trans hb ?_⟩
      rw [List.map_cons, List.prod_cons, Nat.pow_succ]
      exact Nat.le_trans (Nat.mul_le_mul_left R (Nat.mul_le_mul_left P.length bound))
        (Nat.le_of_eq (by ac_rfl))

private theorem lossBudget (k : Nat) (hk : 2 ≤ k) :
    4 * (16*k*k + 1) ≤ 128*k*k ∧
    2^(8*k*k) * (128*k*k)^k ≤ 2^(16*k*k) := by
  have pos : 0 < k*k := Nat.mul_pos (by omega) (by omega)
  constructor
  · rw [Nat.mul_assoc 16, Nat.mul_assoc 128]
    omega
  · have factor : 128*k*k ≤ 2^(8*k) := by
      calc
        _ ≤ 2^7 * 2^k * 2^k :=
          Nat.mul_le_mul (Nat.mul_le_mul (by decide) (Nat.le_of_lt Nat.lt_two_pow_self))
            (Nat.le_of_lt Nat.lt_two_pow_self)
        _ = 2^(7+k+k) := by rw [← Nat.pow_add, ← Nat.pow_add]
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left factor k)) ?_
    rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mul_assoc 16, Nat.mul_assoc 8]
    exact Nat.pow_le_pow_right (by decide) (by omega)

end SpikeExtraction

open SpikeExtraction in
/-- The integer product bound of Section 5.1, equation (4). -/
theorem spike_product_eq4 (k N : Nat) (hk : 2 ≤ k)
    (hN : C_es (2 * k + 1) (2 * k + 1) + 1 ≤ N) (sg : Signotope3 N) :
    ∃ (flipped : Bool) (anchors : List (Fin N)) (spikes : List (List (Fin N))),
      IsSpikeFamily (if flipped then sg.negate else sg) k anchors spikes ∧
      N ^ k ≤ (spikes.map List.length).prod * 2 ^ (8 * k * k) * (128 * k * k) ^ k := by
  obtain ⟨b, as, Ls, ha, hn, hc, hd⟩ := spike_many_common k N hk hN sg
  obtain ⟨hr, hbudget⟩ := lossBudget k hk
  have h : collection (if b then sg.negate else sg) k as Ls := ⟨hn, hc⟩
  obtain ⟨ps, hf, _, hb⟩ := extract (by omega) ha h hd hr hbudget
  refine ⟨b, as, ps, hf, Nat.le_trans hd ?_⟩
  rw [Nat.mul_right_comm (ps.map List.length).prod]
  exact Nat.mul_le_mul_right _ hb

/-- A selection from a sublist of nonempty parts extends to a full transversal. -/
theorem extend_spike_choices {α : Type} {spikes selected : List (List α)} {vs : List α}
    (hne : ∀ P ∈ spikes, P ≠ []) (sub : selected.Sublist spikes)
    (ht : IsTransversal selected vs) :
    ∃ ws, IsTransversal spikes ws ∧ vs.Sublist ws := by
  induction sub generalizing vs with
  | slnil =>
    cases ht
    exact ⟨[], .nil, .slnil⟩
  | cons P sub ih =>
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil P (hne _ List.mem_cons_self)
    obtain ⟨ws, hw, hs⟩ := ih (fun Q hq => hne Q (List.mem_cons_of_mem P hq)) ht
    exact ⟨p :: ws, .cons hp hw, hs.cons _⟩
  | cons_cons P sub ih =>
    cases ht with
    | cons hp ht =>
      obtain ⟨ws, hw, hs⟩ := ih (fun Q hq => hne Q (List.mem_cons_of_mem P hq)) ht
      exact ⟨_ :: ws, .cons hp hw, hs.cons_cons _⟩

private theorem interleaveContains {α : Type} (as ps : List α)
    (hl : as.length = ps.length + 1) : as ++ ps ⊆ spikeInterleave as ps := by
  induction ps generalizing as with
  | nil => simp [spikeInterleave]
  | cons p ps ih =>
    cases as with
    | nil => simp at hl
    | cons a as =>
      intro x hx
      have h := ih as (Nat.succ.inj hl)
      rw [spikeInterleave]
      rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (h (List.mem_append.mpr (.inl hx))))
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (h (List.mem_append.mpr (.inr hx))))

/-- Take one vertex from each of any sublist of spikes, and include as many
or as few anchors as desired. The increasing list is a cup. -/
theorem spike_subchoice_isCup {N k : Nat} {sg : Signotope3 N} {anchors : List (Fin N)}
    {spikes selected : List (List (Fin N))} {vs L : List (Fin N)}
    (hf : IsSpikeFamily sg k anchors spikes) (hs : selected.Sublist spikes)
    (ht : IsTransversal selected vs) (hl : L.Pairwise (· < ·))
    (hsub : L ⊆ anchors ++ vs) : IsCup sg L := by
  obtain ⟨ha, _, hn, hp, _, hc⟩ := hf
  obtain ⟨ws, hw, hv⟩ := extend_spike_choices (fun P hP => (hp P hP).2) hs ht
  have hmem := interleaveContains anchors ws (by rw [ha, isTransversal_length hw, hn])
  have hfull := hc _ hw
  have hL : L.Sublist (spikeInterleave anchors ws) := by
    apply ord_sorted_sublist hl hfull.1
    intro x hx
    apply hmem
    exact List.mem_append.mpr ((List.mem_append.mp (hsub hx)).imp_right (fun h => hv.mem h))
  refine (isCup_iff_all_pos sg L).mpr ⟨hl, ?_⟩
  intro a ha' b hb c hc'
  exact ((isCup_iff_all_pos sg _).mp hfull).2 _ (hL.mem ha') _ (hL.mem hb) _ (hL.mem hc')

end PosFracSignotopes.Thick
