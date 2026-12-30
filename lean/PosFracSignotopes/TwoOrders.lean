module
public import PosFracSignotopes.Signotope
public import PosFracSignotopes.ThickDefs
import all PosFracSignotopes.Signotope
import all PosFracSignotopes.ThickDefs
public section
namespace PosFracSignotopes.Thick

/-!
# Two orders with linear loss

Section 4 of the positive fraction argument. We measure positions from zero
and take intervals closed on the left and open on the right. Within each
rank class, the second coordinate measures position in the reverse of Z.
The signotope bounds at the end use Theorem 1 as an explicit hypothesis.
-/

/-- A strict total order on the labels, with a Boolean comparison. -/
structure StrictLinOrder (n : Nat) where
  lt : Fin n → Fin n → Bool
  irrefl : ∀ x, lt x x = false
  asymm : ∀ {x y}, lt x y = true → lt y x = false
  total : ∀ {x y}, x ≠ y → lt x y = true ∨ lt y x = true
  trans : ∀ {x y z}, lt x y = true → lt y z = true → lt x z = true

/-- The physical order of the labels in a signotope. -/
def stdOrder {n : Nat} : StrictLinOrder n where
  lt x y := decide (x < y)
  irrefl := by simp
  asymm := by simp only [decide_eq_true_eq, decide_eq_false_iff_not]; intros; omega
  total := by simp only [decide_eq_true_eq]; intros; omega
  trans := by simp only [decide_eq_true_eq]; intros; omega

/-- The number of labels strictly preceding x. -/
def orderPos {n : Nat} (ord : StrictLinOrder n) (x : Fin n) : Nat :=
  ((List.finRange n).filter (fun y => ord.lt y x)).length

/-- Blocks of at least w vertices, increasing in A. In Z they increase
when sameDir is true and decrease otherwise. -/
def IsBlockSeq {n : Nat} (A Z : StrictLinOrder n) (w : Nat) (sameDir : Bool)
    (blocks : List (List (Fin n))) : Prop :=
  (∀ B ∈ blocks, B.Nodup ∧ w ≤ B.length) ∧
  blocks.Pairwise (fun B₁ B₂ => ∀ x ∈ B₁, ∀ y ∈ B₂, A.lt x y = true ∧
    (if sameDir then Z.lt x y = true else Z.lt y x = true))

/-- Nonempty chunks of bounded size. The two orders agree in reverse
between chunks, with no condition on the order within a chunk. -/
def IsChunkDecomp {n : Nat} (A Z : StrictLinOrder n) (maxChunk : Nat)
    (chunks : List (List (Fin n))) : Prop :=
  (∀ C ∈ chunks, C ≠ [] ∧ C.Nodup ∧ C.length ≤ maxChunk) ∧
  chunks.Pairwise (fun C₁ C₂ => ∀ x ∈ C₁, ∀ y ∈ C₂, A.lt x y = true ∧ Z.lt y x = true)

private def Wide {n : Nat} (M : List (Fin n)) (w : Nat) (P : List (Fin n)) : Prop :=
  P ⊆ M ∧ P.Nodup ∧ w ≤ P.length

private def Before {n : Nat} (A Z : StrictLinOrder n) (P Q : List (Fin n)) : Prop :=
  ∀ x ∈ P, ∀ y ∈ Q, A.lt x y = true ∧ Z.lt x y = true

private def NoThree {n : Nat} (A Z : StrictLinOrder n) (w : Nat) (M : List (Fin n)) : Prop :=
  ∀ P Q R, Wide M w P → Wide M w Q → Wide M w R → Before A Z P Q → Before A Z Q R → False

private def NoTwo {n : Nat} (A Z : StrictLinOrder n) (w : Nat) (M : List (Fin n)) : Prop :=
  ∀ P Q, Wide M w P → Wide M w Q → Before A Z P Q → False

/-- The two permutation certificates use the same set of indices. -/
private structure Coord {n : Nat} (A Z : StrictLinOrder n) (M : List (Fin n)) where
  a : Fin n → Nat
  z : Fin n → Nat
  nd : M.Nodup
  pa : (M.map a).Perm (List.range M.length)
  pz : (M.map z).Perm (List.range M.length)
  la : ∀ x ∈ M, ∀ y ∈ M, a x < a y ↔ A.lt x y = true
  lz : ∀ x ∈ M, ∀ y ∈ M, z x < z y ↔ Z.lt y x = true

/- Positions in a finite order, including restrictions to a list. -/

private def posIn {n : Nat} (M : List (Fin n)) (O : StrictLinOrder n) (x : Fin n) : Nat :=
  (M.filter (fun y => O.lt y x)).length

private theorem posIn_bound {n : Nat} {M : List (Fin n)} (O : StrictLinOrder n)
    (hM : M.Nodup) {x : Fin n} (hx : x ∈ M) : posIn M O x < M.length := by
  let L := M.filter (fun y => O.lt y x)
  have hd : (x :: L).Nodup := List.nodup_cons.mpr
    ⟨by simp [L, O.irrefl], hM.sublist List.filter_sublist⟩
  have hs : x :: L ⊆ M := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    · exact (List.mem_filter.mp hy).1
  exact hd.length_le_of_subset hs

private theorem posIn_mono {n : Nat} {M : List (Fin n)} (O : StrictLinOrder n)
    (hM : M.Nodup) {x y : Fin n} (hx : x ∈ M) (hxy : O.lt x y = true) :
    posIn M O x < posIn M O y := by
  let L := M.filter (fun p => O.lt p x)
  have hd : (x :: L).Nodup := List.nodup_cons.mpr
    ⟨by simp [L, O.irrefl], hM.sublist List.filter_sublist⟩
  have hs : x :: L ⊆ M.filter (fun p => O.lt p y) := by
    intro p hp
    apply List.mem_filter.mpr
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨hx, hxy⟩
    · obtain ⟨hp, hl⟩ := List.mem_filter.mp hp
      exact ⟨hp, O.trans hl hxy⟩
  exact hd.length_le_of_subset hs

private theorem posIn_iff {n : Nat} {M : List (Fin n)} (O : StrictLinOrder n)
    (hM : M.Nodup) {x y : Fin n} (hx : x ∈ M) (hy : y ∈ M) :
    posIn M O x < posIn M O y ↔ O.lt x y = true := by
  refine ⟨fun h => ?_, posIn_mono O hM hx⟩
  have hne : x ≠ y := by intro he; subst y; omega
  rcases O.total hne with hc | hc
  · exact hc
  · have := posIn_mono O hM hy hc
    omega

theorem orderPos_lt_iff {n : Nat} (ord : StrictLinOrder n) (x y : Fin n) :
    ord.lt x y = true ↔ orderPos ord x < orderPos ord y :=
  (posIn_iff ord (List.nodup_finRange n) (List.mem_finRange x) (List.mem_finRange y)).symm

theorem orderPos_inj {n : Nat} (ord : StrictLinOrder n) {x y : Fin n}
    (h : orderPos ord x = orderPos ord y) : x = y := by
  by_cases e : x = y
  · exact e
  · rcases ord.total e with hc | hc
    · have := (orderPos_lt_iff ord x y).mp hc
      omega
    · have := (orderPos_lt_iff ord y x).mp hc
      omega

theorem orderPos_inj_iff {n : Nat} (ord : StrictLinOrder n) {x y : Fin n} :
    orderPos ord x = orderPos ord y ↔ x = y :=
  ⟨orderPos_inj ord, congrArg (orderPos ord)⟩

private theorem posIn_perm {n : Nat} {M : List (Fin n)} (O : StrictLinOrder n)
    (hM : M.Nodup) : (M.map (posIn M O)).Perm (List.range M.length) := by
  have hd : (M.map (posIn M O)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ hM
    intro x y hx hy hne he
    rcases O.total hne with hc | hc
    · have := posIn_mono O hM hx hc
      omega
    · have := posIn_mono O hM hy hc
      omega
  have hs : M.map (posIn M O) ⊆ List.range M.length := by
    intro i hi
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
    exact List.mem_range.mpr (posIn_bound O hM hx)
  apply (List.perm_ext_iff_of_nodup hd List.nodup_range).mpr
  intro i
  refine ⟨fun hi => hs hi, fun hi => ?_⟩
  by_cases hm : i ∈ M.map (posIn M O)
  · exact hm
  · have hd' := List.nodup_cons.mpr ⟨hm, hd⟩
    have hs' : i :: M.map (posIn M O) ⊆ List.range M.length := by
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hi
      · exact hs hj
    have := hd'.length_le_of_subset hs'
    simp at this
    omega

private theorem coordsExist {n : Nat} (A Z : StrictLinOrder n) (M : List (Fin n))
    (hM : M.Nodup) : Nonempty (Coord A Z M) := by
  let R : StrictLinOrder n := {
    lt := fun x y => Z.lt y x
    irrefl := Z.irrefl
    asymm := fun h => Z.asymm h
    total := fun h => Z.total (Ne.symm h)
    trans := fun h h' => Z.trans h' h
  }
  exact ⟨⟨posIn M A, posIn M R, hM, posIn_perm A hM, posIn_perm R hM,
    fun _ hx _ hy => posIn_iff A hM hx hy, fun _ hx _ hy => posIn_iff R hM hx hy⟩⟩

/- A largest color class, retaining the order of the input list. -/
private theorem pigeon {α : Type} (M : List α) (f : α → Nat) {k : Nat}
    (hk : 1 ≤ k) (hf : ∀ x ∈ M, f x < k) :
    ∃ T : List α, T.Sublist M ∧ M.length ≤ k * T.length ∧ ∀ x ∈ T, ∀ y ∈ T, f x = f y := by
  induction k generalizing M with
  | zero => omega
  | succ k ih =>
    by_cases hk' : 1 ≤ k
    · let L := M.filter (fun x => decide (f x < k))
      let R := M.filter (fun x => !decide (f x < k))
      have hsum : M.length = L.length + R.length := by
        unfold L R
        clear hf
        induction M with
        | nil => rfl
        | cons x xs ih =>
          by_cases hx : f x < k <;> simp [hx, ih] <;> omega
      have hR : ∀ x ∈ R, f x = k := by
        intro x hx
        obtain ⟨hm, hn⟩ := List.mem_filter.mp hx
        have := hf x hm
        simp at hn
        omega
      obtain ⟨T, hT, hsize, he⟩ := ih L hk' (fun _ hx =>
        of_decide_eq_true (List.mem_filter.mp hx).2)
      by_cases hs : T.length ≤ R.length
      · refine ⟨R, List.filter_sublist, ?_, fun x hx y hy => (hR x hx).trans (hR y hy).symm⟩
        rw [Nat.succ_mul]
        have := Nat.mul_le_mul_left k hs
        omega
      · refine ⟨T, hT.trans List.filter_sublist, ?_, he⟩
        rw [Nat.succ_mul]
        omega
    · have hk0 : k = 0 := by omega
      subst k
      refine ⟨M, List.Sublist.refl M, by simp, ?_⟩
      intro x hx y hy
      have h₁ := hf x hx
      have h₂ := hf y hy
      omega

private theorem rankMax (P : Nat → Prop) (h0 : P 0) (J : Nat) :
    ∃ k, k ≤ J ∧ P k ∧ ∀ l, l ≤ J → P l → l ≤ k := by
  induction J with
  | zero => exact ⟨0, Nat.le_refl _, h0, fun _ hl _ => hl⟩
  | succ j ih =>
    by_cases h : P (j + 1)
    · exact ⟨j + 1, Nat.le_refl _, h, fun _ hl _ => hl⟩
    · obtain ⟨k, hk, hp, hm⟩ := ih
      refine ⟨k, by omega, hp, fun l hl hpl => hm l ?_ hpl⟩
      have : l ≠ j + 1 := fun e => h (e ▸ hpl)
      omega

/-- Equal ranks exclude three blocks since the middle block extends the
witness at any member of the first to a longer witness at the third. -/
private theorem rankClass {n : Nat} (A Z : StrictLinOrder n) {w J : Nat}
    (hw : 1 ≤ w) (hJ : 1 ≤ J)
    (hno : ¬ ∃ blocks : List (List (Fin n)), blocks.length = J ∧ IsBlockSeq A Z w true blocks) :
    ∃ M : List (Fin n), M.Nodup ∧ n ≤ J * M.length ∧ NoThree A Z w M := by
  let Reaches := fun (x : Fin n) (k : Nat) =>
    ∃ bs : List (List (Fin n)), bs.length = k ∧ IsBlockSeq A Z w true bs ∧
      ∀ B ∈ bs, ∀ p ∈ B, A.lt p x = true ∧ Z.lt p x = true
  have zero : ∀ x, Reaches x 0 :=
    fun _ => ⟨[], rfl, ⟨by simp, .nil⟩, by simp⟩
  obtain ⟨rank, hs⟩ := Classical.skolem.mp
    (fun x : Fin n => rankMax (Reaches x) (zero x) J)
  have hlt : ∀ x, rank x < J := by
    intro x
    obtain ⟨hk, ⟨bs, hb, hbs, _⟩, _⟩ := hs x
    have : rank x ≠ J := fun e => hno ⟨bs, hb.trans e, hbs⟩
    omega
  obtain ⟨M, hM, hsize, heq⟩ := pigeon (List.finRange n) rank hJ (fun x _ => hlt x)
  rw [List.length_finRange] at hsize
  refine ⟨M, (List.nodup_finRange n).sublist hM, hsize, ?_⟩
  intro P Q R hP hQ hR hpq hqr
  obtain ⟨x, hx⟩ := P.exists_mem_of_ne_nil (List.ne_nil_of_length_pos (Nat.le_trans hw hP.2.2))
  obtain ⟨y, hy⟩ := Q.exists_mem_of_ne_nil (List.ne_nil_of_length_pos (Nat.le_trans hw hQ.2.2))
  obtain ⟨z, hz⟩ := R.exists_mem_of_ne_nil (List.ne_nil_of_length_pos (Nat.le_trans hw hR.2.2))
  obtain ⟨bs, hlen, hbs, hpre⟩ := (hs x).2.1
  have hjoin : ∀ B ∈ bs, Before A Z B Q := by
    intro B hB p hp q hq
    obtain ⟨ha, hb⟩ := hpre B hB p hp
    obtain ⟨hc, hd⟩ := hpq x hx q hq
    exact ⟨A.trans ha hc, Z.trans hb hd⟩
  have hnext : Reaches z (rank x + 1) := by
    refine ⟨bs ++ [Q], by simp [hlen], ⟨?_, ?_⟩, ?_⟩
    · intro B hB
      rcases List.mem_append.mp hB with hB | hB
      · exact hbs.1 B hB
      · obtain rfl := List.mem_singleton.mp hB
        exact hQ.2
    · refine List.pairwise_append.mpr ⟨hbs.2, List.pairwise_singleton _ _, ?_⟩
      intro B hB D hD
      obtain rfl := List.mem_singleton.mp hD
      exact hjoin B hB
    · intro B hB p hp
      rcases List.mem_append.mp hB with hB | hB
      · obtain ⟨ha, hb⟩ := hjoin B hB p hp y hy
        obtain ⟨hc, hd⟩ := hqr y hy z hz
        exact ⟨A.trans ha hc, Z.trans hb hd⟩
      · obtain rfl := List.mem_singleton.mp hB
        exact hqr p hp z hz
  have hl := (hs z).2.2 (rank x + 1) (hlt x) hnext
  have he := heq x (hP.1 hx) z (hR.1 hz)
  omega

private def cross {n : Nat} (M : List (Fin n)) (a z : Fin n → Nat) (i : Nat) :=
  M.filter fun p => decide (a p < i ∧ i ≤ z p)

private def D {n : Nat} (M : List (Fin n)) (a z : Fin n → Nat) (i : Nat) :=
  (cross M a z i).length

/- Counting bands and cuts in the two permutations. -/

private theorem bandLength {n : Nat} {M : List (Fin n)} {a : Fin n → Nat}
    (pa : (M.map a).Perm (List.range M.length)) (i j : Nat) :
    (M.filter (fun p => decide (i ≤ a p ∧ a p < j))).length = min j M.length - i := by
  let test := fun x : Nat => decide (i ≤ x ∧ x < j)
  have h : ∀ m, ((List.range m).filter test).length = min j m - i := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih]
      simp only [test, List.filter_cons, List.filter_nil, decide_eq_true_eq]
      split <;> simp only [List.length_cons, List.length_nil] <;> omega
  have e := (pa.filter test).length_eq
  rw [List.filter_map, List.length_map, h] at e
  exact e

private theorem bandBound {n : Nat} {M : List (Fin n)} {a : Fin n → Nat}
    (pa : (M.map a).Perm (List.range M.length)) {i j : Nat} :
    (M.filter (fun p => decide (i ≤ a p ∧ a p < j))).length ≤ j - i := by
  rw [bandLength pa]
  omega

/-- Both prefixes have the same size, so their two differences also agree in size. -/
private theorem balance {n : Nat} {A Z : StrictLinOrder n} {M : List (Fin n)}
    (c : Coord A Z M) (i : Nat) : D M c.a c.z i = D M c.z c.a i := by
  have diff : ∀ L : List (Fin n),
      D L c.a c.z i + (L.filter fun p => decide (0 ≤ c.z p ∧ c.z p < i)).length =
      D L c.z c.a i + (L.filter fun p => decide (0 ≤ c.a p ∧ c.a p < i)).length := by
    intro L
    unfold D cross
    induction L with
    | nil => rfl
    | cons p L ih =>
      by_cases ha : c.a p < i <;> by_cases hz : c.z p < i <;>
        simp [ha, hz, Nat.le_of_not_lt, Nat.not_le] at * <;> omega
  have h := diff M
  rw [bandLength c.pa, bandLength c.pz] at h
  exact Nat.add_right_cancel h

private theorem cutCover {α : Type} (L : List α) {f g h : α → Bool}
    (cover : ∀ p, f p = true → g p = true ∨ h p = true) :
    (L.filter f).length ≤ (L.filter g).length + (L.filter h).length := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have := cover x
    simp only [List.filter_cons]
    grind [List.length_cons]

/-- Moving a cut can gain or lose at most one crossing per position. -/
private theorem drift {n : Nat} {A Z : StrictLinOrder n} {M : List (Fin n)}
    (c : Coord A Z M) {i j : Nat} (hij : i ≤ j) :
    D M c.a c.z j ≤ D M c.a c.z i + (j-i) ∧ D M c.a c.z i ≤ D M c.a c.z j + (j-i) := by
  unfold D cross
  constructor
  · refine Nat.le_trans ?_ (Nat.add_le_add_left (bandBound c.pa) _)
    apply cutCover
    simp only [decide_eq_true_eq]
    intros; omega
  · refine Nat.le_trans ?_ (Nat.add_le_add_left (bandBound c.pz) _)
    apply cutCover
    simp only [decide_eq_true_eq]
    intros; omega

/- Counting displacements between the two chunk numbers. -/

private def idx (cuts : List Nat) (u : Nat) : Nat :=
  (cuts.filter fun j => decide (j ≤ u)).length

private def gap (x y : Nat) := (x - y) + (y - x)

private def cost {n : Nat} (M : List (Fin n)) (a z : Fin n → Nat) (cuts : List Nat) :=
  (M.map fun p => gap (idx cuts (a p)) (idx cuts (z p))).sum

private theorem idxMono (cuts : List Nat) {x y : Nat} (h : x ≤ y) : idx cuts x ≤ idx cuts y := by
  induction cuts with
  | nil => exact Nat.le_refl _
  | cons j cuts ih =>
    simp only [idx, List.filter_cons] at ih ⊢
    split <;> split <;> simp_all only [decide_eq_true_eq, List.length_cons] <;> omega

private theorem idxStep (j : Nat) (cuts : List Nat) (x : Nat) :
    idx (j :: cuts) x = idx cuts x + if j ≤ x then 1 else 0 := by
  simp only [idx, List.filter_cons, decide_eq_true_eq]
  split <;> simp

/-- Inserting a cut charges exactly one unit for each label crossing it
in either direction, including when the other cuts are unordered. -/
private theorem costInsert {n : Nat} (M : List (Fin n)) (a z : Fin n → Nat)
    (j : Nat) (cuts : List Nat) :
    cost M a z (j :: cuts) = D M a z j + D M z a j + cost M a z cuts := by
  induction M with
  | nil => rfl
  | cons p M ih =>
    have hlo : a p ≤ z p → idx cuts (a p) ≤ idx cuts (z p) := idxMono cuts
    have hhi : z p ≤ a p → idx cuts (z p) ≤ idx cuts (a p) := idxMono cuts
    simp only [cost, D, cross, List.map_cons, List.sum_cons, List.filter_cons, decide_eq_true_eq,
      idxStep, gap] at ih ⊢
    split <;> split <;> split <;> split <;> (try simp only [List.length_cons]) <;> omega

private theorem costStep {n : Nat} {A Z : StrictLinOrder n} {M : List (Fin n)}
    (c : Coord A Z M) (j : Nat) (cuts : List Nat) :
    cost M c.a c.z (j :: cuts) ≤ 2 * D M c.a c.z j + cost M c.a c.z cuts := by
  rw [costInsert, ← balance c j, Nat.two_mul]
  exact Nat.le_refl _

private theorem markovGap {α : Type} (M : List α) (f : α → Nat) :
    12 * M.length ≤ 12 * (M.filter fun p => decide (f p ≤ 12)).length + (M.map f).sum := by
  induction M with
  | nil => exact Nat.le_refl _
  | cons p M ih =>
    simp only [List.length_cons, List.filter_cons, decide_eq_true_eq, List.map_cons, List.sum_cons]
    split
    · rw [List.length_cons]
      omega
    · omega

/-- Retain short displacements and encode their signed values by adding 12. -/
private theorem commonOffset {n : Nat} {A Z : StrictLinOrder n} {M : List (Fin n)}
    (c : Coord A Z M) (cuts : List Nat) (hc : cost M c.a c.z cuts ≤ 6 * M.length) :
    ∃ T : List (Fin n), T.Sublist M ∧ M.length ≤ 50 * T.length ∧
      ∀ x ∈ T, ∀ y ∈ T, idx cuts (c.z x) + idx cuts (c.a y) = idx cuts (c.z y) + idx cuts (c.a x) := by
  let dist := fun p => gap (idx cuts (c.a p)) (idx cuts (c.z p))
  let S := M.filter fun p => decide (dist p ≤ 12)
  have half : M.length ≤ 2 * S.length := by
    have h : 12 * M.length ≤ 12 * S.length + cost M c.a c.z cuts := markovGap M dist
    omega
  let code := fun p => idx cuts (c.z p) + 12 - idx cuts (c.a p)
  have small : ∀ p ∈ S, dist p ≤ 12 :=
    fun _ hp => of_decide_eq_true (List.mem_filter.mp hp).2
  have bound : ∀ p ∈ S, code p < 25 := by
    intro p hp
    have h := small p hp
    unfold dist gap at h
    unfold code
    omega
  obtain ⟨T, hT, hsize, he⟩ := pigeon S code (by decide) bound
  refine ⟨T, hT.trans List.filter_sublist, by omega, ?_⟩
  intro x hx y hy
  have h := he x hx y hy
  have h1 := small x (hT.subset hx)
  have h2 := small y (hT.subset hy)
  unfold dist gap at h1 h2
  unfold code at h
  omega

/- The internal cuts encode a chunk number by counting all ends at or
before a position. The recursive construction keeps a certificate for
each fibre of that number, including the possibly short last fibre. -/
private def GreedyAt (m w : Nat) (d : Nat → Nat) (i : Nat) (cuts : List Nat) : Prop :=
  (∀ j ∈ cuts, i < j) ∧
  ∀ x, i ≤ x → x < m → ∃ l r, i ≤ l ∧ l ≤ x ∧ x < r ∧
    r = min m (l + max w ((d l + 1) / 2)) ∧
    ∀ y, i ≤ y → y < m → (idx cuts y = idx cuts x ↔ l ≤ y ∧ y < r)

private theorem idxFirst {cuts : List Nat} {j : Nat} (h : ∀ k ∈ cuts, j < k)
    {x : Nat} (hx : x < j) : idx (j :: cuts) x = 0 := by
  rw [idxStep, ite_eq_right (by omega), Nat.add_zero]
  unfold idx
  rw [List.filter_eq_nil_iff.mpr]
  · rfl
  · intro k hk
    have := h k hk
    simp [show ¬ k ≤ x by omega]

private theorem greedyStep {d : Nat → Nat} {m w i j : Nat} {cuts : List Nat}
    (he : j = i + max w ((d i + 1) / 2)) (hi : i < j) (hj : j < m)
    (ht : GreedyAt m w d j cuts) : GreedyAt m w d i (j :: cuts) := by
  constructor
  · intro k hk
    rcases List.mem_cons.mp hk with rfl | h
    · exact hi
    · exact Nat.lt_trans hi (ht.1 k h)
  intro x hix hxm
  by_cases hx : x < j
  · refine ⟨i, j, Nat.le_refl _, hix, hx, ?_, ?_⟩
    · rw [← he, Nat.min_eq_right (Nat.le_of_lt hj)]
    intro y hiy _
    rw [idxFirst ht.1 hx]
    by_cases hy : y < j
    · exact iff_of_true (idxFirst ht.1 hy) ⟨hiy, hy⟩
    · rw [idxStep, ite_eq_left (by omega)]
      omega
  obtain ⟨l, r, hjl, hl, hr, heq, hm⟩ := ht.2 x (by omega) hxm
  refine ⟨l, r, by omega, hl, hr, heq, ?_⟩
  intro y _ hym
  rw [idxStep j cuts x, ite_eq_left (by omega)]
  by_cases hy : y < j
  · rw [idxFirst ht.1 hy]
    omega
  · rw [idxStep, ite_eq_left (by omega), Nat.add_right_cancel_iff]
    exact hm y (by omega) hym

private theorem costEmpty {n : Nat} (M : List (Fin n)) (a z : Fin n → Nat) :
    cost M a z [] = 0 := by
  unfold cost
  induction M with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, List.sum_cons, ih]; rfl

/-- Each internal end contributes at most six times the width of its
preceding interval. The final interval contributes no internal end. -/
private theorem greedyCuts {n : Nat} {A Z : StrictLinOrder n} {M : List (Fin n)}
    (c : Coord A Z M) {w : Nat} (hw : 1 ≤ w) (i : Nat) :
    ∃ cuts, GreedyAt M.length w (D M c.a c.z) i cuts ∧
      cost M c.a c.z cuts ≤ 6 * (M.length - i) := by
  induction h : M.length - i using Nat.strongRecOn generalizing i with
  | ind k ih =>
    let e := max w ((D M c.a c.z i + 1) / 2)
    let j := i + e
    have hi : i < j := by unfold j e; omega
    by_cases hj : j < M.length
    · obtain ⟨cuts, ht, hc⟩ := ih (M.length - j) (by omega) j rfl
      refine ⟨j :: cuts, greedyStep rfl hi hj ht, ?_⟩
      have hd := (drift c (Nat.le_of_lt hi)).1
      have hdi : D M c.a c.z i ≤ 2 * e := by unfold e; omega
      have hdj : D M c.a c.z j ≤ 3 * e := by omega
      apply Nat.le_trans (costStep c j cuts)
      omega
    · refine ⟨[], ⟨by simp, ?_⟩, by rw [costEmpty]; omega⟩
      intro x hix hxm
      refine ⟨i, M.length, Nat.le_refl _, hix, hxm, (Nat.min_eq_left (Nat.le_of_not_lt hj)).symm, ?_⟩
      intro y hiy hym
      exact iff_of_true rfl ⟨hiy, hym⟩

private theorem inRange {n : Nat} {M : List (Fin n)} {a : Fin n → Nat}
    (pa : (M.map a).Perm (List.range M.length)) {x : Fin n} (hx : x ∈ M) :
    a x < M.length :=
  List.mem_range.mp (pa.mem_iff.mp (List.mem_map_of_mem hx))

private theorem cutRoom {n : Nat} {A Z : StrictLinOrder n} {M : List (Fin n)}
    (c : Coord A Z M) (i : Nat) : D M c.a c.z i ≤ M.length - i := by
  refine Nat.le_trans ?_ (bandBound c.pz)
  apply (c.nd.sublist List.filter_sublist).length_le_of_subset
  intro x hx
  simp only [List.mem_filter, decide_eq_true_eq] at hx ⊢
  exact ⟨hx.1, hx.2.2, inRange c.pz hx.1⟩

/-- Note 2. A fibre containing two blocks cannot be a shortened final
interval. Its proposed length fits, and that many positions can be
discarded from the crossing set while leaving a full block. -/
private theorem longChunk {m w i j d : Nat} (hw : 1 ≤ w) (hd : d ≤ m - i)
    (he : j = min m (i + max w ((d + 1) / 2))) (hs : 2 * w ≤ j - i) :
    j = i + max w ((d + 1) / 2) ∧ w + (j - i) ≤ d := by
  let e := max w ((d + 1) / 2)
  have hlarge : 2 * w ≤ e := by unfold e; omega
  have hcross : 2 * e - 1 ≤ d := by unfold e at hlarge ⊢; omega
  have hfit : i + e ≤ m := by omega
  have hj := he.trans (Nat.min_eq_right hfit)
  exact ⟨hj, by omega⟩

/-- The points crossing i whose second position reaches j. -/
private theorem farWide {n : Nat} {M : List (Fin n)} (hM : M.Nodup)
    {a z : Fin n → Nat} (pz : (M.map z).Perm (List.range M.length))
    {w i j : Nat} (hd : w + (j - i) ≤ D M a z i) :
    ∃ R, Wide M w R ∧ ∀ x ∈ R, a x < i ∧ j ≤ z x := by
  let R := M.filter fun x => decide (a x < i ∧ j ≤ z x)
  have h : D M a z i ≤ R.length + (j - i) := by
    refine Nat.le_trans ?_ (Nat.add_le_add_left (bandBound pz) _)
    apply cutCover
    simp only [decide_eq_true_eq]
    intros; omega
  refine ⟨R, ⟨List.filter_sublist.subset, hM.sublist List.filter_sublist, by omega⟩, ?_⟩
  exact fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2

/-- A common signed displacement makes both chunk numbers constant
across an increasing pair of blocks. -/
private theorem sameChunk {n : Nat} {A Z : StrictLinOrder n} {M T : List (Fin n)}
    (c : Coord A Z M) {cuts : List Nat} (hT : T ⊆ M)
    (hoff : ∀ x ∈ T, ∀ y ∈ T,
      idx cuts (c.z x) + idx cuts (c.a y) = idx cuts (c.z y) + idx cuts (c.a x))
    {w : Nat} (hw : 1 ≤ w) {P Q : List (Fin n)} (hP : Wide T w P)
    (hQ : Wide T w Q) (hpq : Before A Z P Q) :
    ∃ u v, u < M.length ∧ ∀ x ∈ P ++ Q,
      idx cuts (c.a x) = idx cuts u ∧ idx cuts (c.z x) = v := by
  have he : ∀ x ∈ P, ∀ y ∈ Q,
      idx cuts (c.a x) = idx cuts (c.a y) ∧ idx cuts (c.z x) = idx cuts (c.z y) := by
    intro x hx y hy
    have mx := hT (hP.1 hx)
    have my := hT (hQ.1 hy)
    have ha := idxMono cuts (Nat.le_of_lt ((c.la x mx y my).mpr (hpq x hx y hy).1))
    have hz := idxMono cuts (Nat.le_of_lt ((c.lz y my x mx).mpr (hpq x hx y hy).2))
    have := hoff x (hP.1 hx) y (hQ.1 hy)
    omega
  obtain ⟨p, hp⟩ := List.length_pos_iff_exists_mem.mp (Nat.le_trans hw hP.2.2)
  obtain ⟨q, hq⟩ := List.length_pos_iff_exists_mem.mp (Nat.le_trans hw hQ.2.2)
  refine ⟨c.a p, idx cuts (c.z p), inRange c.pa (hT (hP.1 hp)), ?_⟩
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨ha, hz⟩ := he p hp q hq
    rw [ha, hz]
    exact he x hx q hq
  · obtain ⟨ha, hz⟩ := he p hp x hx
    exact ⟨ha.symm, hz.symm⟩

/-- The common displacement fixes which side of the left boundary
contains all the reversed positions. Use the corresponding direction
of crossing to add a block before or after the pair. -/
private theorem noPair {n : Nat} {A Z : StrictLinOrder n} {M T : List (Fin n)}
    (c : Coord A Z M) {w : Nat} (hw : 1 ≤ w) (hno : NoThree A Z w M)
    {cuts : List Nat} (hg : GreedyAt M.length w (D M c.a c.z) 0 cuts)
    (hT : T ⊆ M) (hoff : ∀ x ∈ T, ∀ y ∈ T,
      idx cuts (c.z x) + idx cuts (c.a y) = idx cuts (c.z y) + idx cuts (c.a x)) :
    NoTwo A Z w T := by
  intro P Q hP hQ hpq
  have hP' : Wide M w P := ⟨fun _ hx => hT (hP.1 hx), hP.2⟩
  have hQ' : Wide M w Q := ⟨fun _ hx => hT (hQ.1 hx), hQ.2⟩
  have hsub : P ++ Q ⊆ M := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun h => hP'.1 h) (fun h => hQ'.1 h)
  have hnd : (P ++ Q).Nodup := by
    refine List.nodup_append.mpr ⟨hP.2.1, hQ.2.1, ?_⟩
    intro x hx y hy e
    subst y
    have := (hpq x hx x hy).1
    simp [A.irrefl] at this
  obtain ⟨u, v, hu, hn⟩ := sameChunk c hT hoff hw hP hQ hpq
  obtain ⟨i, j, _, hi, hj, he, hcell⟩ := hg.2 u (Nat.zero_le _) hu
  have hband : ∀ x ∈ P ++ Q, i ≤ c.a x ∧ c.a x < j := by
    intro x hx
    exact (hcell _ (Nat.zero_le _) (inRange c.pa (hsub hx))).mp (hn x hx).1
  have hsize : (P ++ Q).length ≤ j - i := by
    refine Nat.le_trans (hnd.length_le_of_subset ?_) (bandBound c.pa)
    intro x hx
    exact List.mem_filter.mpr ⟨hsub hx, decide_eq_true (hband x hx)⟩
  rw [List.length_append] at hsize
  have htwo := Nat.add_le_add hP.2.2 hQ.2.2
  obtain ⟨_, hd⟩ := longChunk hw (cutRoom c i) he (by omega)
  have side : ∀ x ∈ P ++ Q, c.z x < i ↔ v < idx cuts u := by
    intro x hx
    have hz := (hn x hx).2
    constructor
    · intro h
      have hle := idxMono cuts (show c.z x ≤ u by omega)
      have hne : idx cuts (c.z x) ≠ idx cuts u := by
        intro eq
        have := (hcell _ (Nat.zero_le _) (by omega : c.z x < M.length)).mp eq
        omega
      omega
    · intro hv
      apply Nat.lt_of_not_ge
      intro hge
      have hle := idxMono cuts hge
      have := (hcell i (Nat.zero_le _) (by omega)).mpr ⟨Nat.le_refl _, by omega⟩
      omega
  by_cases hv : v < idx cuts u
  · obtain ⟨R, hR, hr⟩ := farWide c.nd c.pz hd
    refine hno R P Q hR hP' hQ' ?_ hpq
    intro x hx y hy
    have hy' : y ∈ P ++ Q := List.mem_append.mpr (.inl hy)
    have ha := hband y hy'
    have hz := (side y hy').mpr hv
    have hxy := hr x hx
    exact ⟨(c.la x (hR.1 hx) y (hP'.1 hy)).mp (by omega),
      (c.lz y (hP'.1 hy) x (hR.1 hx)).mp (by omega)⟩
  · rw [balance c i] at hd
    obtain ⟨R, hR, hr⟩ := farWide c.nd c.pa hd
    refine hno P Q R hP' hQ' hR hpq ?_
    intro x hx y hy
    have hx' : x ∈ P ++ Q := List.mem_append.mpr (.inr hx)
    have ha := hband x hx'
    have hz := mt (side x hx').mp hv
    have hxy := hr y hy
    exact ⟨(c.la x (hQ'.1 hx) y (hR.1 hy)).mp (by omega),
      (c.lz y (hR.1 hy) x (hQ'.1 hx)).mp (by omega)⟩

/- Reindex the common displacement class before taking full bands. -/

/-- Large crossing sets in opposite directions give two increasing blocks. -/
private theorem smallCut {n : Nat} {A Z : StrictLinOrder n} {T : List (Fin n)}
    (c : Coord A Z T) {w : Nat} (hno : NoTwo A Z w T) (i : Nat) :
    D T c.a c.z i < w := by
  apply Nat.lt_of_not_ge
  intro h
  have hz : w ≤ D T c.z c.a i := (balance c i) ▸ h
  refine hno (cross T c.a c.z i) (cross T c.z c.a i)
    ⟨List.filter_sublist.subset, c.nd.sublist List.filter_sublist, h⟩
    ⟨List.filter_sublist.subset, c.nd.sublist List.filter_sublist, hz⟩ ?_
  intro x hx y hy
  simp only [cross, List.mem_filter, decide_eq_true_eq] at hx hy
  exact ⟨(c.la x hx.1 y hy.1).mp (by omega), (c.lz y hy.1 x hx.1).mp (by omega)⟩

/-- A full band loses fewer than w labels at either end. -/
private theorem fullBand {n : Nat} {A Z : StrictLinOrder n} {T : List (Fin n)}
    (c : Coord A Z T) {w : Nat} (hno : NoTwo A Z w T) {i : Nat}
    (hi : i + 4 * w ≤ T.length) :
    ∃ B : List (Fin n), B.Nodup ∧ 2 * w ≤ B.length ∧ B.length ≤ 4 * w ∧
      ∀ x ∈ B, x ∈ T ∧ i ≤ c.a x ∧ c.a x < i + 4 * w ∧ i ≤ c.z x ∧ c.z x < i + 4 * w := by
  let j := i + 4 * w
  let f := fun p => decide (i ≤ c.a p ∧ c.a p < j)
  let g := fun p => decide (i ≤ c.a p ∧ c.a p < j ∧ i ≤ c.z p)
  let k := fun p => decide (i ≤ c.a p ∧ c.a p < j ∧ i ≤ c.z p ∧ c.z p < j)
  have len : (T.filter f).length = 4 * w := by
    unfold f
    rw [bandLength c.pa, Nat.min_eq_left hi]
    omega
  have lo : (T.filter f).length ≤ D T c.z c.a i + (T.filter g).length := by
    apply cutCover
    simp only [f, g, decide_eq_true_eq]
    intros; omega
  have up : (T.filter g).length ≤ D T c.a c.z j + (T.filter k).length := by
    apply cutCover
    simp only [g, k, decide_eq_true_eq]
    intros; omega
  have hleft := smallCut c hno i
  have hright := smallCut c hno j
  rw [balance c i] at hleft
  refine ⟨T.filter k, c.nd.sublist List.filter_sublist, by omega, ?_, ?_⟩
  · rw [← len]
    apply (c.nd.sublist List.filter_sublist).length_le_of_subset
    intro p hp
    simp only [k, f, List.mem_filter, decide_eq_true_eq] at *
    exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
  · intro x hx
    simpa only [k, List.mem_filter, decide_eq_true_eq] using hx

/-- Pack all full bands, accounting for a single leftover band. -/
private theorem packBands {n : Nat} {A Z : StrictLinOrder n} {T : List (Fin n)}
    (c : Coord A Z T) {w : Nat} (hw : 1 ≤ w) (hno : NoTwo A Z w T)
    (r i : Nat) (hr : i + r = T.length) :
    ∃ chunks : List (List (Fin n)), IsChunkDecomp A Z (4 * w) chunks ∧
      (∀ C ∈ chunks, ∀ y ∈ C, y ∈ T ∧ i ≤ c.a y ∧ i ≤ c.z y) ∧
      r < 2 * (chunks.map List.length).sum + 4 * w ∧
      (4 * w ≤ r → 2 * w ≤ (chunks.map List.length).sum) := by
  induction r using Nat.strongRecOn generalizing i with
  | ind r ih =>
    by_cases h : r < 4 * w
    · exact ⟨[], ⟨by simp, .nil⟩, by simp, by simpa using h, by omega⟩
    obtain ⟨B, hnd, hlo, hhi, hB⟩ := fullBand c hno (i := i) (by omega)
    obtain ⟨cs, ⟨hs, hp⟩, hc, hlen, _⟩ :=
      ih (r - 4 * w) (by omega) (i + 4 * w) (by omega)
    refine ⟨B :: cs, ⟨?_, List.pairwise_cons.mpr ⟨?_, hp⟩⟩, ?_, ?_⟩
    · intro C hC
      rcases List.mem_cons.mp hC with rfl | hm
      · exact ⟨List.length_pos_iff.mp (by omega), hnd, hhi⟩
      · exact hs C hm
    · intro C hC x hx y hy
      have h₁ := hB x hx
      have h₂ := hc C hC y hy
      exact ⟨(c.la x h₁.1 y h₂.1).mp (by omega), (c.lz x h₁.1 y h₂.1).mp (by omega)⟩
    · intro C hC x hx
      rcases List.mem_cons.mp hC with rfl | hm
      · have H := hB x hx
        exact ⟨H.1, H.2.1, H.2.2.2.1⟩
      · have H := hc C hm x hx
        exact ⟨H.1, by omega, by omega⟩
    · simp only [List.map_cons, List.sum_cons]
      omega

private theorem alignedChunks {n : Nat} {A Z : StrictLinOrder n} {T : List (Fin n)}
    (c : Coord A Z T) {w : Nat} (hw : 1 ≤ w) (hno : NoTwo A Z w T) :
    ∃ chunks : List (List (Fin n)), IsChunkDecomp A Z (4 * w) chunks ∧
      T.length ≤ 4 * (chunks.map List.length).sum := by
  by_cases he : T = []
  · exact ⟨[], ⟨by simp, .nil⟩, by simp [he]⟩
  by_cases hs : T.length < 4 * w
  · refine ⟨[T], ⟨?_, List.pairwise_singleton _ _⟩, ?_⟩
    · intro B hB
      rw [List.mem_singleton.mp hB]
      exact ⟨he, c.nd, Nat.le_of_lt hs⟩
    · simp; omega
  obtain ⟨cs, hcs, _, hlen, hmin⟩ := packBands c hw hno T.length 0 (Nat.zero_add _)
  refine ⟨cs, hcs, ?_⟩
  have := hmin (Nat.le_of_not_lt hs)
  omega

/-- Two orders with linear loss (Section 4). -/
theorem two_orders_lemma {n : Nat} (A Z : StrictLinOrder n) {w J : Nat}
    (hw : 1 ≤ w) (hJ : 1 ≤ J)
    (hno : ¬ ∃ blocks : List (List (Fin n)), blocks.length = J ∧ IsBlockSeq A Z w true blocks) :
    ∃ chunks : List (List (Fin n)), IsChunkDecomp A Z (4 * w) chunks ∧
      n ≤ 200 * J * (chunks.map List.length).sum := by
  -- The successive losses are J for rank, 50 for displacement and 4 for alignment.
  obtain ⟨M, hnd, hn, hthree⟩ := rankClass A Z hw hJ hno
  obtain ⟨c⟩ := coordsExist A Z M hnd
  obtain ⟨cuts, hg, hc⟩ := greedyCuts c hw 0
  obtain ⟨T, hT, hm, hoff⟩ := commonOffset c cuts hc
  have htwo := noPair c hw hthree hg hT.subset hoff
  obtain ⟨ct⟩ := coordsExist A Z T (hnd.sublist hT)
  obtain ⟨chunks, hchunks, ht⟩ := alignedChunks ct hw htwo
  refine ⟨chunks, hchunks, ?_⟩
  calc
    n ≤ J * M.length := hn
    _ ≤ J * (50 * T.length) := Nat.mul_le_mul_left J hm
    _ ≤ J * (50 * (4 * (chunks.map List.length).sum)) :=
      Nat.mul_le_mul_left J (Nat.mul_le_mul_left 50 ht)
    _ = 200 * J * (chunks.map List.length).sum := by
      rw [show (200 : Nat) = 50 * 4 by decide]
      ac_rfl

/- The two applications of Theorem 1 use the same trimming and restriction arguments. -/
namespace EqThree

private def Apart {n : Nat} (Z : StrictLinOrder n) (forward : Bool)
    (C D : List (Fin n)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ D, x < y ∧ (if forward then Z.lt x y = true else Z.lt y x = true)

private theorem compareChunks {α : Type} {cs : List α} {R : α → α → Prop}
    (hp : cs.Pairwise R) {C D : α} (hc : C ∈ cs) (hd : D ∈ cs) :
    C = D ∨ R C D ∨ R D C := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact Or.inr (Or.inl (List.pairwise_iff_getElem.mp hp i j hi hj h))
  · subst j
    exact Or.inl rfl
  · exact Or.inr (Or.inr (List.pairwise_iff_getElem.mp hp j i hj hi h))

/-- If at least k vertices of the union intervene, the endpoints must be
in distinct chunks of size at most k. This yields separation in both orders. -/
private theorem apartOfGap {n k : Nat} {Z : StrictLinOrder n} {forward : Bool}
    {cs : List (List (Fin n))} (hs : ∀ C ∈ cs, C.length ≤ k)
    (hp : cs.Pairwise (Apart Z forward)) {x y : Fin n}
    (hx : x ∈ cs.flatten) (hy : y ∈ cs.flatten) (hxy : x < y)
    (gap : List (Fin n)) (hnd : gap.Nodup) (hsize : k ≤ gap.length)
    (hgap : ∀ z ∈ gap, z ∈ cs.flatten ∧ x < z ∧ z < y) :
    if forward then Z.lt x y = true else Z.lt y x = true := by
  obtain ⟨C, hc, hxc⟩ := List.mem_flatten.mp hx
  obtain ⟨D, hd, hyd⟩ := List.mem_flatten.mp hy
  rcases compareChunks hp hc hd with rfl | h | h
  · have hsub : x :: gap ⊆ C := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxc
      obtain ⟨hm, hxz, hzy⟩ := hgap z hz
      obtain ⟨E, he, hze⟩ := List.mem_flatten.mp hm
      rcases compareChunks hp hc he with rfl | h | h
      · exact hze
      · have := (h y hyd z hze).1
        omega
      · have := (h z hze x hxc).1
        omega
    have hnd' : (x :: gap).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, hnd⟩
      intro hxg
      exact (Nat.lt_irrefl x.val) (hgap x hxg).2.1
    have := Nat.le_trans (hnd'.length_le_of_subset hsub) (hs C hc)
    rw [List.length_cons] at this
    omega
  · exact (h x hxc y hyd).2
  · have := (h y hyd x hxc).1
    omega

private theorem flattenNodup {n : Nat} {Z : StrictLinOrder n} {forward : Bool}
    {cs : List (List (Fin n))} (hnd : ∀ C ∈ cs, C.Nodup)
    (hp : cs.Pairwise (Apart Z forward)) : cs.flatten.Nodup := by
  induction cs with
  | nil => exact List.nodup_nil
  | cons C cs ih =>
    rw [List.flatten_cons, List.nodup_append]
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hp
    refine ⟨hnd _ List.mem_cons_self, ih (fun D hd => hnd D (List.mem_cons_of_mem C hd)) htail, ?_⟩
    intro x hx y hy
    obtain ⟨D, hd, hyd⟩ := List.mem_flatten.mp hy
    exact Fin.ne_of_lt (hhead D hd x hx y hyd).1

private def middle {α : Type} (k w : Nat) (P : List α) : List α :=
  (P.drop k).take w

private theorem middleSubset {α : Type} (k w : Nat) (P : List α) : middle k w P ⊆ P :=
  fun _ hx => List.drop_subset k P (List.take_subset w _ hx)

/-- Reserve k vertices at either end of each separated part. The k after
the retained part suffice to rule out sharing a chunk with a later part. -/
private theorem trim {n k w : Nat} {Z : StrictLinOrder n} {forward : Bool}
    {cs : List (List (Fin n))} (hs : ∀ C ∈ cs, C.length ≤ k)
    (hp : cs.Pairwise (Apart Z forward))
    {ps : List (List (Fin n))} (hsep : SeparatedParts ps (w + 2 * k))
    (hsub : ∀ P ∈ ps, P ⊆ cs.flatten) :
    IsBlockSeq stdOrder Z w forward (ps.map (middle k w)) := by
  constructor
  · intro B hb
    obtain ⟨P, hm, rfl⟩ := List.mem_map.mp hb
    obtain ⟨hsort, hw⟩ := hsep.1 P hm
    have hnd : P.Nodup := hsort.imp (fun h => Fin.ne_of_lt h)
    refine ⟨(hnd.sublist (List.drop_sublist k _)).sublist (List.take_sublist w _), ?_⟩
    rw [middle, List.length_take, List.length_drop]
    omega
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ hsep.2
    intro P Q hm hn hPQ x hx y hy
    have hxp := middleSubset k w P hx
    have hyq := middleSubset k w Q hy
    have hxy := hPQ x hxp y hyq
    refine ⟨decide_eq_true hxy, ?_⟩
    obtain ⟨hsort, hw⟩ := hsep.1 P hm
    have hsplit := hsort.sublist (List.drop_sublist k P)
    rw [← List.take_append_drop w (P.drop k), List.pairwise_append] at hsplit
    refine apartOfGap hs hp (hsub P hm hxp) (hsub Q hn hyq) hxy ((P.drop k).drop w)
      (hsplit.2.1.imp (fun h => Fin.ne_of_lt h)) ?_ ?_
    · simp only [List.length_drop]
      omega
    · intro z hz
      have hzp := List.drop_subset k P (List.drop_subset w _ hz)
      exact ⟨hsub P hm hzp, hsplit.2.2 x hx z hz, hPQ z hzp y hyq⟩

private theorem untrim {α : Type} {k w : Nat} {ps : List (List α)} {xs : List α}
    (ht : IsTransversal (ps.map (middle k w)) xs) : IsTransversal ps xs := by
  induction ps generalizing xs with
  | nil => exact ht
  | cons P ps ih =>
    cases ht with
    | cons hx ht' => exact .cons (middleSubset k w P hx) (ih ht')

private theorem unmap {α β : Type} {f : α → β} {ps : List (List α)} {ys : List β}
    (ht : IsTransversal (ps.map (List.map f)) ys) :
    ∃ xs, IsTransversal ps xs ∧ xs.map f = ys := by
  induction ps generalizing ys with
  | nil =>
    cases ht
    exact ⟨[], .nil, rfl⟩
  | cons P ps ih =>
    cases ht with
    | cons hy ht' =>
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      obtain ⟨xs, hxs, rfl⟩ := ih ht'
      exact ⟨x :: xs, .cons hx hxs, rfl⟩

private theorem getLt {n : Nat} {U : List (Fin n)} (hU : U.Pairwise (· < ·))
    {i j : Fin U.length} (h : i < j) : U.get i < U.get j :=
  List.pairwise_iff_getElem.mp hU _ _ i.isLt j.isLt h

private theorem getInj {n : Nat} {U : List (Fin n)} (hU : U.Pairwise (· < ·))
    {i j : Fin U.length} (h : U.get i = U.get j) : i = j := by
  rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
  · exact absurd h (Fin.ne_of_lt (getLt hU hlt))
  · exact Fin.ext heq
  · exact absurd h.symm (Fin.ne_of_lt (getLt hU hgt))

private theorem liftChain {n : Nat} {sg : Signotope3 n} {U : List (Fin n)}
    {hU : U.Pairwise (· < ·)} {sign : Bool} {xs : List (Fin U.length)}
    (hc : IsConstChain (sg.restrictList U hU) sign xs) :
    IsConstChain sg sign (xs.map U.get) := by
  rw [PosFracSignotopes.Base.isConstChain_iff_allTriplesConst] at hc ⊢
  refine ⟨List.pairwise_map.mpr (hc.1.imp (fun h => getLt hU h)), ?_⟩
  intro a ha b hb c hc' hab hbc
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc'
  have reflLt : ∀ {p q : Fin U.length}, U.get p < U.get q → p < q := by
    intro p q h
    rcases Nat.lt_trichotomy p.val q.val with hlt | heq | hgt
    · exact hlt
    · exact absurd (congrArg U.get (Fin.ext heq)) (Fin.ne_of_lt h)
    · have : U.get q < U.get p := getLt hU hgt
      omega
  exact hc.2 i hi j hj k hk (reflLt hab) (reflLt hbc)

private theorem liftSeparated {n s : Nat} {U : List (Fin n)}
    (hU : U.Pairwise (· < ·)) {ps : List (List (Fin U.length))}
    (hsep : SeparatedParts ps s) : SeparatedParts (ps.map (List.map U.get)) s := by
  constructor
  · intro P hp
    obtain ⟨Q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hnd, hw⟩ := hsep.1 Q hq
    exact ⟨List.pairwise_map.mpr (hnd.imp (fun h => getLt hU h)), by simpa using hw⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ hsep.2
    intro P Q hpq x hx y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
    exact getLt hU (hpq i hi j hj)

private theorem trimContradiction {n k w r : Nat} {Z : StrictLinOrder n} {forward sign : Bool}
    {sg : Signotope3 n} {cs : List (List (Fin n))}
    (hs : ∀ C ∈ cs, C.length ≤ k) (hp : cs.Pairwise (Apart Z forward))
    {U : List (Fin n)} (hU : U.Pairwise (· < ·)) (hsub : U ⊆ cs.flatten)
    (hno : ¬ ∃ bs : List (List (Fin n)), bs.length = r ∧ IsBlockSeq stdOrder Z w forward bs ∧
      ∀ xs, IsTransversal bs xs → IsConstChain sg sign xs)
    (hex : ∃ ps : List (List (Fin U.length)), ps.length = r ∧ SeparatedParts ps (w + 2 * k) ∧
      ∀ xs, IsTransversal ps xs → IsConstChain (sg.restrictList U hU) sign xs) : False := by
  obtain ⟨ps, hlen, hsep, hchain⟩ := hex
  apply hno
  refine ⟨(ps.map (List.map U.get)).map (middle k w), by simp [hlen],
    trim hs hp (liftSeparated hU hsep) ?_, ?_⟩
  · intro P hm x hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact hsub (List.get_mem U i)
  · intro ys ht
    obtain ⟨xs, ht', rfl⟩ := unmap (untrim ht)
    exact liftChain (hchain xs ht')

/-- Theorem 1 on the sorted union, with two boundary losses per part. -/
private theorem unionBound (hThm1 : Theorem1Statement)
    {n t a b w k : Nat} {sg : Signotope3 n} {Z : StrictLinOrder n} {forward : Bool}
    (ht : 3 ≤ t) (hw : 1 ≤ w) (ha : 1 ≤ a) (ha' : a ≤ t - 1)
    (hb : 1 ≤ b) (hb' : b ≤ t - 1)
    (hcup : ¬ ∃ bs : List (List (Fin n)), bs.length = a + 1 ∧
      IsBlockSeq stdOrder Z w forward bs ∧ ∀ xs, IsTransversal bs xs → IsCup sg xs)
    (hcap : ¬ ∃ bs : List (List (Fin n)), bs.length = b + 1 ∧
      IsBlockSeq stdOrder Z w forward bs ∧ ∀ xs, IsTransversal bs xs → IsCap sg xs)
    {cs : List (List (Fin n))} (hcs : ∀ C ∈ cs, C.Nodup ∧ C.length ≤ k)
    (hp : cs.Pairwise (Apart Z forward)) :
    (cs.map List.length).sum < B_pf t * (w + 2 * k) * choose (a + b - 2) (a - 1) := by
  obtain ⟨hU, hlen, hmem⟩ := sortFin_spec cs.flatten
    (flattenNodup (fun C hc => (hcs C hc).1) hp)
  have hsub : sortFin cs.flatten ⊆ cs.flatten := fun x hx => (hmem x).mp hx
  have hsize : ∀ C ∈ cs, C.length ≤ k := fun C hc => (hcs C hc).2
  apply Nat.lt_of_not_ge
  intro hbig
  have hm : B_pf t * (w + 2 * k) * C_es (a + 1) (b + 1) ≤ (sortFin cs.flatten).length := by
    rw [hlen, List.length_flatten, C_es, show a + 1 + (b + 1) - 4 = a + b - 2 by omega,
      show a + 1 - 2 = a - 1 by omega]
    exact hbig
  rcases hThm1 t (a + 1) (b + 1) (w + 2 * k) _ ht (by omega) (by omega)
      (by omega) (by omega) (by omega) hm (sg.restrictList _ hU) with h | h
  · exact trimContradiction (sign := true) hsize hp hU hsub hcup h
  · exact trimContradiction (sign := false) hsize hp hU hsub hcap h

private theorem choosePos {m k : Nat} (h : k ≤ m) : 0 < choose m k := by
  induction m generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst k
    exact Nat.zero_lt_one
  | succ m ih =>
    cases k with
    | zero => exact Nat.zero_lt_one
    | succ k =>
      rw [choose]
      exact Nat.lt_of_lt_of_le (ih (k := k) (by omega)) (Nat.le_add_right _ _)

private theorem exactWidth {n w : Nat} {Z : StrictLinOrder n}
    {bs : List (List (Fin n))} (hbs : IsBlockSeq stdOrder Z w true bs) :
    ∃ cs : List (List (Fin n)), (∀ C ∈ cs, C.Nodup ∧ C.length ≤ w) ∧
      cs.Pairwise (Apart Z true) ∧ (cs.map List.length).sum = bs.length * w := by
  refine ⟨bs.map (List.take w), ?_, ?_, ?_⟩
  · intro C hc
    obtain ⟨B, hb, rfl⟩ := List.mem_map.mp hc
    exact ⟨(hbs.1 B hb).1.sublist (List.take_sublist _ _), by rw [List.length_take]; omega⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ hbs.2
    intro P Q hpq x hx y hy
    obtain ⟨hxy, hz⟩ := hpq x (List.take_subset _ _ hx) y (List.take_subset _ _ hy)
    exact ⟨of_decide_eq_true hxy, hz⟩
  · induction bs with
    | nil => simp
    | cons B bs ih =>
      have hw := (hbs.1 B List.mem_cons_self).2
      have htail : IsBlockSeq stdOrder Z w true bs :=
        ⟨fun C hc => hbs.1 C (List.mem_cons_of_mem B hc), (List.pairwise_cons.mp hbs.2).2⟩
      simp only [List.map_cons, List.sum_cons, List.length_take, Nat.min_eq_left hw, ih htail,
        List.length_cons, Nat.succ_mul]
      exact Nat.add_comm _ _

private def pull {n : Nat} (Z : StrictLinOrder n)
    (V : List (Fin n)) (hV : V.Pairwise (· < ·)) : StrictLinOrder V.length where
  lt i j := Z.lt (V.get i) (V.get j)
  irrefl i := Z.irrefl (V.get i)
  asymm := fun h => Z.asymm h
  total := fun h => Z.total (fun e => h (getInj hV e))
  trans := fun h₁ h₂ => Z.trans h₁ h₂

private theorem liftBlocks {n w : Nat} {forward : Bool} {Z : StrictLinOrder n}
    {V : List (Fin n)} {hV : V.Pairwise (· < ·)}
    {bs : List (List (Fin V.length))}
    (hbs : IsBlockSeq stdOrder (pull Z V hV) w forward bs) :
    IsBlockSeq stdOrder Z w forward (bs.map (List.map V.get)) := by
  constructor
  · intro C hc
    obtain ⟨B, hb, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hnd, hw⟩ := hbs.1 B hb
    refine ⟨List.pairwise_map.mpr ?_, by simpa using hw⟩
    exact List.Pairwise.imp (fun hne e => hne (getInj hV e)) hnd
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ hbs.2
    intro P Q hpq x hx y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
    obtain ⟨hij, hz⟩ := hpq i hi j hj
    exact ⟨decide_eq_true (getLt hV (of_decide_eq_true hij)), hz⟩

private theorem forbidRestriction {n w r : Nat} {forward sign : Bool}
    {sg : Signotope3 n} {Z : StrictLinOrder n}
    {U V : List (Fin n)} (hV : V.Pairwise (· < ·)) (hsub : V ⊆ U)
    (hno : ¬ ∃ bs : List (List (Fin n)), bs.length = r ∧ IsBlockSeq stdOrder Z w forward bs ∧
      (∀ B ∈ bs, B ⊆ U) ∧ ∀ xs, IsTransversal bs xs → IsConstChain sg sign xs) :
    ¬ ∃ bs : List (List (Fin V.length)), bs.length = r ∧
      IsBlockSeq stdOrder (pull Z V hV) w forward bs ∧
      ∀ xs, IsTransversal bs xs → IsConstChain (sg.restrictList V hV) sign xs := by
  rintro ⟨bs, hlen, hbs, hchain⟩
  apply hno
  refine ⟨bs.map (List.map V.get), by simpa using hlen, liftBlocks hbs, ?_, ?_⟩
  · intro C hc x hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact hsub (V.get_mem i)
  · intro ys ht
    obtain ⟨xs, ht', rfl⟩ := unmap ht
    exact liftChain (hchain xs ht')

end EqThree

/-- Section 4, Eq. (3), for the physical order and a second arbitrary order. -/
theorem two_orders_signotope_eq3 (hThm1 : Theorem1Statement) {t w a b c d : Nat}
    (ht : 3 ≤ t) (hw : 1 ≤ w)
    (ha : 1 ≤ a) (ha' : a ≤ t - 1) (hb : 1 ≤ b) (hb' : b ≤ t - 1)
    (hc : 1 ≤ c) (hc' : c ≤ t - 1) (hd : 1 ≤ d) (hd' : d ≤ t - 1)
    {n : Nat} (sg : Signotope3 n) (Z : StrictLinOrder n)
    (hvcup : ¬ ∃ bs : List (List (Fin n)), bs.length = a + 1 ∧
      IsBlockSeq stdOrder Z w false bs ∧ ∀ xs, IsTransversal bs xs → IsCup sg xs)
    (hvcap : ¬ ∃ bs : List (List (Fin n)), bs.length = b + 1 ∧
      IsBlockSeq stdOrder Z w false bs ∧ ∀ xs, IsTransversal bs xs → IsCap sg xs)
    (hhcup : ¬ ∃ bs : List (List (Fin n)), bs.length = c + 1 ∧
      IsBlockSeq stdOrder Z w true bs ∧ ∀ xs, IsTransversal bs xs → IsCup sg xs)
    (hhcap : ¬ ∃ bs : List (List (Fin n)), bs.length = d + 1 ∧
      IsBlockSeq stdOrder Z w true bs ∧ ∀ xs, IsTransversal bs xs → IsCap sg xs) :
    n < 5400 * w * B_pf t * B_pf t * choose (a + b - 2) (a - 1) * choose (c + d - 2) (c - 1) := by
  let h := choose (c + d - 2) (c - 1)
  let v := choose (a + b - 2) (a - 1)
  let J := 3 * B_pf t * h
  have hB : 0 < B_pf t := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega))
  have hh : 0 < h := EqThree.choosePos (by omega)
  have hJ : 1 ≤ J := Nat.mul_pos (Nat.mul_pos (by decide) hB) hh
  have hno : ¬ ∃ bs : List (List (Fin n)), bs.length = J ∧ IsBlockSeq stdOrder Z w true bs := by
    rintro ⟨bs, hlen, hbs⟩
    obtain ⟨cs, hsize, hp, he⟩ := EqThree.exactWidth hbs
    have hlt := EqThree.unionBound hThm1 ht hw hc hc' hd hd' hhcup hhcap hsize hp
    rw [he, hlen, show w + 2 * w = 3 * w by omega] at hlt
    have heq : J * w = B_pf t * (3 * w) * h := by unfold J; ac_rfl
    exact Nat.lt_irrefl _ (heq ▸ hlt : B_pf t * (3 * w) * h < B_pf t * (3 * w) * h)
  -- At width w the horizontal bound used k = w. The vertical bound uses k = 4w.
  obtain ⟨cs, hcs, hn⟩ := two_orders_lemma stdOrder Z hw hJ hno
  have hp : cs.Pairwise (EqThree.Apart Z false) := by
    apply List.Pairwise.imp _ hcs.2
    intro C D hCD x hx y hy
    obtain ⟨hxy, hz⟩ := hCD x hx y hy
    exact ⟨of_decide_eq_true hxy, hz⟩
  have hlt := EqThree.unionBound hThm1 ht hw ha ha' hb hb' hvcup hvcap
    (fun C hc => (hcs.1 C hc).2) hp
  rw [show w + 2 * (4 * w) = 9 * w by omega] at hlt
  calc
    n ≤ 200 * J * (cs.map List.length).sum := hn
    _ < 200 * J * (B_pf t * (9 * w) * v) :=
      Nat.mul_lt_mul_of_pos_left hlt (Nat.mul_pos (by decide) hJ)
    _ = 5400 * w * B_pf t * B_pf t * v * h := by
      unfold J
      rw [show (5400 : Nat) = 200 * 3 * 9 by decide]
      ac_rfl

/-- Eq. (3) on any subset, presented without repetitions in any order. -/
theorem two_orders_signotope_eq3_sub (hThm1 : Theorem1Statement) {t w a b c d : Nat}
    (ht : 3 ≤ t) (hw : 1 ≤ w)
    (ha : 1 ≤ a) (ha' : a ≤ t - 1) (hb : 1 ≤ b) (hb' : b ≤ t - 1)
    (hc : 1 ≤ c) (hc' : c ≤ t - 1) (hd : 1 ≤ d) (hd' : d ≤ t - 1)
    {N : Nat} (sg : Signotope3 N) (Z : StrictLinOrder N) (U : List (Fin N)) (hU : U.Nodup)
    (hvcup : ¬ ∃ bs : List (List (Fin N)), bs.length = a + 1 ∧
      IsBlockSeq stdOrder Z w false bs ∧ (∀ B ∈ bs, B ⊆ U) ∧
      ∀ xs, IsTransversal bs xs → IsCup sg xs)
    (hvcap : ¬ ∃ bs : List (List (Fin N)), bs.length = b + 1 ∧
      IsBlockSeq stdOrder Z w false bs ∧ (∀ B ∈ bs, B ⊆ U) ∧
      ∀ xs, IsTransversal bs xs → IsCap sg xs)
    (hhcup : ¬ ∃ bs : List (List (Fin N)), bs.length = c + 1 ∧
      IsBlockSeq stdOrder Z w true bs ∧ (∀ B ∈ bs, B ⊆ U) ∧
      ∀ xs, IsTransversal bs xs → IsCup sg xs)
    (hhcap : ¬ ∃ bs : List (List (Fin N)), bs.length = d + 1 ∧
      IsBlockSeq stdOrder Z w true bs ∧ (∀ B ∈ bs, B ⊆ U) ∧
      ∀ xs, IsTransversal bs xs → IsCap sg xs) :
    U.length < 5400 * w * B_pf t * B_pf t * choose (a + b - 2) (a - 1) *
      choose (c + d - 2) (c - 1) := by
  obtain ⟨hV, hlen, hmem⟩ := sortFin_spec U hU
  have hsub : sortFin U ⊆ U := fun x hx => (hmem x).mp hx
  rw [← hlen]
  exact two_orders_signotope_eq3 hThm1 ht hw ha ha' hb hb' hc hc' hd hd'
    (sg.restrictList _ hV) (EqThree.pull Z _ hV)
    (EqThree.forbidRestriction (sign := true) hV hsub hvcup)
    (EqThree.forbidRestriction (sign := false) hV hsub hvcap)
    (EqThree.forbidRestriction (sign := true) hV hsub hhcup)
    (EqThree.forbidRestriction (sign := false) hV hsub hhcap)

end PosFracSignotopes.Thick
