module
public import PosFracSignotopes.Signotope
public import PosFracSignotopes.ThickDefs
public import PosFracSignotopes.Crossings
public import PosFracSignotopes.Params
import all PosFracSignotopes.Signotope
import all PosFracSignotopes.ThickDefs
import all PosFracSignotopes.Crossings
import all PosFracSignotopes.Params
public section
namespace PosFracSignotopes.Block
open PosFracSignotopes.Base PosFracSignotopes.Thick

/-!
# Block induction for thick cups and caps

The split in equation (3) uses coarsening, depth in the coarsened blocks,
and marking by earliest completion. The direct estimate is conditional on
avoiding the target lengths. The last section checks why that condition
is needed when the depth parameter is larger than the targets.
-/

/-- Consecutive nonempty sorted blocks with size at most R. -/
def IsBlockPartition {N : Nat} (R : Nat) (U : List (Fin N)) (blocks : List (List (Fin N))) : Prop :=
  (∀ B ∈ blocks, B ≠ [] ∧ B.Pairwise (· < ·) ∧ B.length ≤ R) ∧
  blocks.Pairwise (fun A B => ∀ a ∈ A, ∀ b ∈ B, a < b) ∧ blocks.flatten = U

/-- Zero-based index of the block containing x, or the block count when absent. -/
def bIdx {N : Nat} (bs : List (List (Fin N))) (x : Fin N) : Nat :=
  bs.findIdx (fun B => decide (x ∈ B))

/-- Each part uses only labels of the partition. All blocks used by an
    earlier part precede every block used by a later part. -/
def PartsInDistinctBlocks {N : Nat} (blocks parts : List (List (Fin N))) : Prop :=
  (∀ P ∈ parts, ∀ x ∈ P, x ∈ blocks.flatten) ∧
  parts.Pairwise (fun P Q => ∀ x ∈ P, ∀ y ∈ Q, bIdx blocks x < bIdx blocks y)

/-- Sizes in order from the boosted end. -/
def BoostSizes {N : Nat} (w F L : Nat) : List (List (Fin N)) → Prop
  | [] => True
  | [X] => X.length = F
  | X :: P :: As => X.length = F ∧ P.length = L ∧ ∀ A ∈ As, A.length = w

/-- Test the first edge in the given order, with the arguments in physical order. -/
def FirstEdge {N : Nat} (cup : Bool) (e : Option (Fin N → Fin N → Bool)) :
    List (List (Fin N)) → Prop
  | A :: B :: _ => ∀ f, e = some f → ∀ a ∈ A, ∀ b ∈ B, (if cup then f a b else f b a) = true
  | _ => True

/-- Cup with final widths L, F and an optional test on the first edge. -/
def HasBoostedCup {N : Nat} (sg : Signotope3 N) (blocks : List (List (Fin N)))
    (p w F L : Nat) (edgeTest : Option (Fin N → Fin N → Bool)) : Prop :=
  ∃ parts : List (List (Fin N)), parts.length = p ∧ PartsInDistinctBlocks blocks parts ∧
    (∀ P ∈ parts, P.Pairwise (· < ·)) ∧ BoostSizes w F L parts.reverse ∧
    (∀ xs, IsTransversal parts xs → IsCup sg xs) ∧ FirstEdge true edgeTest parts

/-- Cap with initial widths F, L and an optional test on the last edge. -/
def HasBoostedCap {N : Nat} (sg : Signotope3 N) (blocks : List (List (Fin N)))
    (q w F L : Nat) (edgeTest : Option (Fin N → Fin N → Bool)) : Prop :=
  ∃ parts : List (List (Fin N)), parts.length = q ∧ PartsInDistinctBlocks blocks parts ∧
    (∀ P ∈ parts, P.Pairwise (· < ·)) ∧ BoostSizes w F L parts ∧
    (∀ xs, IsTransversal parts xs → IsCap sg xs) ∧ FirstEdge false edgeTest parts.reverse

end PosFracSignotopes.Block
end

namespace PosFracSignotopes.Block
open PosFracSignotopes.Base PosFracSignotopes.Thick

section
variable {N : Nat}
private def NextBlock (v : Bool) (bs : List (List (Fin N))) (x y : Fin N) : Prop :=
  if v then bIdx bs y < bIdx bs x else bIdx bs x < bIdx bs y

private def Pass (sg : Signotope3 N) (v : Bool) (P A : List (Fin N)) (x : Fin N) : Prop :=
  ∀ p ∈ P, ∀ a ∈ A, (if v then sg.chi a p x else sg.chi x p a) = v

private def Fits (sg : Signotope3 N) (v : Bool) (bs : List (List (Fin N))) (V : List (Fin N)) :
    List (List (Fin N)) → Prop
  | [] => True
  | X :: xs => X.Pairwise (· < ·) ∧ X ⊆ V ∧
    (∀ x ∈ X, ∀ y ∈ xs.headD [], NextBlock v bs x y) ∧
    (∀ x ∈ X, Pass sg v (xs.headD []) (xs.tail.headD []) x) ∧ Fits sg v bs V xs

private def Run (sg : Signotope3 N) (v : Bool) (bs : List (List (Fin N))) (V : List (Fin N))
    (k w F L : Nat) (e : Option (Fin N → Fin N → Bool)) : Prop :=
  ∃ ps : List (List (Fin N)), ps.length = k ∧ BoostSizes w F L ps ∧
    Fits sg v bs V ps ∧ FirstEdge v e ps.reverse
end

/-! ## Partitions, coarsening and depth loss -/

section
variable {N R t w : Nat} {bs : List (List (Fin N))} {U V : List (Fin N)} {x y : Fin N}

private theorem block_idx_lt (hx : x ∈ bs.flatten) : bIdx bs x < bs.length := by
  obtain ⟨B, hB, h⟩ := List.mem_flatten.mp hx
  exact List.findIdx_lt_length.mpr ⟨B, hB, decide_eq_true h⟩

private theorem block_idx_mem (hx : x ∈ bs.flatten) : x ∈ bs[bIdx bs x]'(block_idx_lt hx) :=
  of_decide_eq_true (List.findIdx_getElem (w := block_idx_lt hx))

private theorem block_idx_of_get (h : IsBlockPartition R U bs) {i : Nat} (hi : i < bs.length)
    (hx : x ∈ bs[i]) : bIdx bs x = i := by
  refine (List.findIdx_eq hi).mpr ⟨decide_eq_true hx, ?_⟩
  intro j hji
  apply decide_eq_false
  intro hj
  exact Fin.lt_irrefl x (List.pairwise_iff_getElem.mp h.2.1 j i (by omega) hi hji x hj x hx)

private theorem part_sorted (h : IsBlockPartition R U bs) : U.Pairwise (· < ·) := by
  rw [← h.2.2]
  exact List.pairwise_flatten.mpr ⟨fun B hB => (h.1 B hB).2.1, h.2.1⟩

private theorem block_lt (h : IsBlockPartition R U bs) (hx : x ∈ bs.flatten)
    (hy : y ∈ bs.flatten) (hlt : bIdx bs x < bIdx bs y) : x < y :=
  List.pairwise_iff_getElem.mp h.2.1 _ _ (block_idx_lt hx) (block_idx_lt hy) hlt
    x (block_idx_mem hx) y (block_idx_mem hy)

private theorem idx_same (h : IsBlockPartition R U bs) {B : List (Fin N)} (hB : B ∈ bs)
    (hx : x ∈ B) (hy : y ∈ B) : bIdx bs x = bIdx bs y := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hB
  exact (block_idx_of_get h hi hx).trans (block_idx_of_get h hi hy).symm

private theorem block_same (hx : x ∈ bs.flatten) (hy : y ∈ bs.flatten)
    (he : bIdx bs x = bIdx bs y) : ∃ B ∈ bs, x ∈ B ∧ y ∈ B := by
  refine ⟨_, List.getElem_mem (block_idx_lt hx), block_idx_mem hx, ?_⟩
  simp only [he]
  exact block_idx_mem hy

private theorem blocks_of_flatten (hp : U.Pairwise (· < ·)) (he : bs.flatten = U)
    (hw : ∀ B ∈ bs, B ≠ [] ∧ B.length ≤ R) : IsBlockPartition R U bs := by
  rw [← he] at hp
  obtain ⟨hi, ho⟩ := List.pairwise_flatten.mp hp
  exact ⟨fun B hB => ⟨(hw B hB).1, hi B hB, (hw B hB).2⟩, ho, he⟩

private theorem idx_lt (h : IsBlockPartition R U bs) (hx : x ∈ U) (hy : y ∈ U)
    (hl : bIdx bs x < bIdx bs y) : x < y :=
  block_lt h (h.2.2.symm ▸ hx) (h.2.2.symm ▸ hy) hl

private theorem singleton_part (h : U.Pairwise (· < ·)) (hr : 1 ≤ R) :
    IsBlockPartition R U (U.map (fun x => [x])) := by
  refine blocks_of_flatten h ?_ ?_
  · induction U with
    | nil => rfl
    | cons x xs ih => simp [ih (List.pairwise_cons.mp h).2]
  · intro B hB
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hB
    simp [hr]

/-- Fold from right to left. The length of the leading block is the credit for
    the next merge, so a short block at either end needs no separate estimate. -/
private theorem greedy_blocks {G : Nat} (hR : 2 * G ≤ R)
    (hw : ∀ B ∈ bs, B ≠ [] ∧ B.length ≤ R) :
    ∃ cs : List (List (Fin N)), cs.flatten = bs.flatten ∧
      (∀ B ∈ cs, B ≠ [] ∧ B.length ≤ R) ∧
      (∀ B ∈ bs, ∃ C ∈ cs, B ⊆ C) ∧
      2 * G * cs.length + (cs.headD []).length ≤ 2 * bs.flatten.length + 2 * G := by
  induction bs with
  | nil => exact ⟨[], by simp⟩
  | cons A bs ih =>
    have ha := hw A List.mem_cons_self
    obtain ⟨cs, he, hc, hm, hl⟩ := ih (fun B hB => hw B (List.mem_cons_of_mem _ hB))
    cases cs with
    | nil =>
      refine ⟨[A], by simp [← he], by simpa using ha, ?_, ?_⟩
      · intro B hB
        rcases List.mem_cons.mp hB with rfl | hb
        · exact ⟨_, List.mem_cons_self, List.Subset.refl _⟩
        · obtain ⟨_, h, _⟩ := hm B hb
          contradiction
      · simp only [List.length_cons, List.length_nil, List.headD_cons, List.flatten_cons,
          List.length_append]
        omega
    | cons B cs =>
      by_cases hab : A.length + B.length ≤ R
      · refine ⟨(A ++ B) :: cs, by simp [← he], ?_, ?_, ?_⟩
        · intro D hD
          rcases List.mem_cons.mp hD with rfl | hd
          · exact ⟨by simp [ha.1], by simpa using hab⟩
          · exact hc D (List.mem_cons_of_mem _ hd)
        · intro D hD
          rcases List.mem_cons.mp hD with rfl | hd
          · exact ⟨_, List.mem_cons_self, fun _ h => List.mem_append_left _ h⟩
          obtain ⟨C, hc', hd'⟩ := hm D hd
          rcases List.mem_cons.mp hc' with rfl | hc''
          · exact ⟨_, List.mem_cons_self, fun _ h => List.mem_append_right _ (hd' h)⟩
          · exact ⟨C, List.mem_cons_of_mem _ hc'', hd'⟩
        · simp only [List.headD_cons, List.length_cons, List.flatten_cons, List.length_append] at hl ⊢
          omega
      · refine ⟨A :: B :: cs, by rw [List.flatten_cons, he, List.flatten_cons], ?_, ?_, ?_⟩
        · intro D hD
          rcases List.mem_cons.mp hD with rfl | hd
          · exact ha
          · exact hc D hd
        · intro D hD
          rcases List.mem_cons.mp hD with rfl | hd
          · exact ⟨_, List.mem_cons_self, List.Subset.refl _⟩
          obtain ⟨C, hc', hd'⟩ := hm D hd
          exact ⟨C, List.mem_cons_of_mem _ hc', hd'⟩
        · simp only [List.headD_cons, List.length_cons, List.flatten_cons, List.length_append,
            Nat.mul_succ] at hl ⊢
          omega

private theorem block_mono {cs : List (List (Fin N))} (h : IsBlockPartition R U bs)
    (h' : IsBlockPartition R V cs) (hv : V ⊆ U)
    (hs : ∀ B ∈ bs, ∀ x ∈ V, x ∈ B → ∀ y ∈ V, y ∈ B → bIdx cs x = bIdx cs y) :
    ∀ x ∈ V, ∀ y ∈ V, bIdx cs x < bIdx cs y → bIdx bs x < bIdx bs y := by
  intro a ha b hb hl
  have ha' := hv ha
  have hb' := hv hb
  have hlt := idx_lt h' ha hb hl
  have hle : bIdx bs a ≤ bIdx bs b := by
    apply Nat.le_of_not_gt
    intro hr
    have := idx_lt h hb' ha' (by omega)
    omega
  have hne : bIdx bs a ≠ bIdx bs b := by
    intro he
    rw [← h.2.2] at ha' hb'
    obtain ⟨B, hB, haB, hbB⟩ := block_same ha' hb' he
    exact Nat.ne_of_lt hl (hs B hB a ha haB b hb hbB)
  omega

private theorem flatten_nonempty (cs : List (List (Fin N))) :
    (cs.filter (fun B => decide (B ≠ []))).flatten = cs.flatten := by
  induction cs with
  | nil => rfl
  | cons B cs ih =>
    simp at ih
    by_cases hb : B = [] <;> simp [hb, ih]

private theorem part_restrict (h : IsBlockPartition R U bs) (hv : V.Sublist U) :
    ∃ cs, IsBlockPartition R V cs ∧
      ∀ x ∈ V, ∀ y ∈ V, bIdx cs x < bIdx cs y → bIdx bs x < bIdx bs y := by
  let f := fun x => decide (x ∈ V)
  let cs := (bs.map (List.filter f)).filter (fun B => decide (B ≠ []))
  have hu := part_sorted h
  have hp := hu.sublist hv
  have he : U.filter f = V := by
    have hs : V.Sublist (U.filter f) := by
      have hm := hv.filter f
      rwa [List.filter_eq_self.mpr (by intro a ha; exact decide_eq_true ha : ∀ a ∈ V, f a = true)] at hm
    have hd : (U.filter f).Nodup := (hu.filter _).imp (fun h => Fin.ne_of_lt h)
    have hm : U.filter f ⊆ V := fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2
    exact (hs.eq_of_length (Nat.le_antisymm hs.length_le (hd.length_le_of_subset hm))).symm
  have hc : IsBlockPartition R V cs := by
    apply blocks_of_flatten hp
    · unfold cs
      rw [flatten_nonempty, ← List.filter_flatten, h.2.2, he]
    intro C hC
    obtain ⟨hm, hn⟩ := List.mem_filter.mp hC
    obtain ⟨B, hb, rfl⟩ := List.mem_map.mp hm
    exact ⟨of_decide_eq_true hn, Nat.le_trans List.filter_sublist.length_le (h.1 B hb).2.2⟩
  refine ⟨cs, hc, block_mono h hc hv.subset ?_⟩
  intro B hB a ha hab b hb hbb
  have ha' : a ∈ B.filter f := List.mem_filter.mpr ⟨hab, decide_eq_true ha⟩
  have hn : B.filter f ≠ [] := fun he => by rw [he] at ha'; contradiction
  have hm : B.filter f ∈ cs :=
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨B, hB, rfl⟩, decide_eq_true hn⟩
  exact idx_same hc hm ha' (List.mem_filter.mpr ⟨hbb, decide_eq_true hb⟩)

private theorem deep_block_union {sg : Signotope3 N} (T : CrossingOrder sg)
    (ht : 3 ≤ t) (hw : 1 ≤ w) (hc : ¬HasThickCup sg t w) (hn : ¬HasThickCap sg t w)
    (hp : ∀ B ∈ bs, B.Pairwise (· < ·)) :
    ∃ V : List (Fin N), V.Sublist bs.flatten ∧
      (∀ x ∈ V, ∃ B ∈ bs, x ∈ B ∧ IsDeep T B (2 * F_blk t w) x) ∧
      bs.flatten.length ≤ V.length + 32 * t * (2 * F_blk t w) * bs.length := by
  induction bs with
  | nil => exact ⟨[], by simp⟩
  | cons B bs ih =>
    obtain ⟨V, hv, hd, hl⟩ := ih (fun A ha => hp A (List.mem_cons_of_mem _ ha))
    have hfw : w ≤ 2 * F_blk t w := by
      unfold F_blk
      have h : 0 < 2 ^ 18 * t := Nat.mul_pos (by decide) (by omega)
      have := Nat.le_mul_of_pos_left w h
      omega
    obtain ⟨S, hs, hm, hdeep, hlen⟩ :=
      shallow_bound_linear T ht hw hfw hc hn B (hp B List.mem_cons_self)
    let D := B.filter (fun x => decide (x ∈ S))
    have hds : S ⊆ D := fun a ha => List.mem_filter.mpr ⟨hm a ha, decide_eq_true ha⟩
    have hdn : S.Nodup := hs.imp (fun h => Fin.ne_of_lt h)
    have hdl := hdn.length_le_of_subset hds
    refine ⟨D ++ V, List.filter_sublist.append hv, ?_, ?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨haB, haS⟩ := List.mem_filter.mp ha
        exact ⟨B, List.mem_cons_self, haB, hdeep a (of_decide_eq_true haS)⟩
      obtain ⟨A, haA, haa, hda⟩ := hd a ha
      exact ⟨A, List.mem_cons_of_mem _ haA, haa, hda⟩
    · rw [List.flatten_cons, List.length_append, List.length_append, List.length_cons, Nat.mul_succ]
      omega

private theorem block_loss_scale (t w : Nat) :
    16 * t * (32 * t * (2 * F_blk t w)) ≤ G0_blk t w := by
  unfold F_blk G0_blk
  calc
    _ = (16 * 32 * 2 * 2 ^ 18) * t * t * t * w := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))))

private theorem block_loss_sum {n m k G a d : Nat}
    (ha : 1 ≤ a) (hk : 2 * G * k ≤ 2 * n + 2 * G)
    (hd : a * d ≤ G) (hm : n ≤ m + d * k) :
    (a - 1) * (n + 2 * G) ≤ a * (m + 4 * G) := by
  have hdk := Nat.mul_le_mul_right k hd
  have hn := Nat.mul_le_mul_left a hm
  have hg := Nat.le_mul_of_pos_left G ha
  rw [Nat.mul_add, ← Nat.mul_assoc] at hn
  rw [Nat.mul_assoc] at hk
  rw [Nat.sub_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add,
      Nat.mul_left_comm a 2, Nat.mul_left_comm a 4]
  omega

private theorem coarsen_deep {sg : Signotope3 N} (T : CrossingOrder sg)
    (ht : 3 ≤ t) (hw : 1 ≤ w) (hr : 2 * G0_blk t w ≤ R)
    (hc : ¬HasThickCup sg t w) (hn : ¬HasThickCap sg t w) (h : IsBlockPartition R U bs) :
    ∃ (cs : List (List (Fin N))) (V : List (Fin N)), IsBlockPartition R U cs ∧ V.Sublist U ∧
      (∀ x ∈ U, ∀ y ∈ U, bIdx cs x < bIdx cs y → bIdx bs x < bIdx bs y) ∧
      (∀ x ∈ V, ∃ B ∈ cs, x ∈ B ∧ IsDeep T B (2 * F_blk t w) x) ∧
      (16 * t - 1) * (U.length + 2 * G0_blk t w) ≤ 16 * t * (V.length + 4 * G0_blk t w) := by
  obtain ⟨cs, he, hcs, hm, hk⟩ :=
    greedy_blocks hr (fun B hb => ⟨(h.1 B hb).1, (h.1 B hb).2.2⟩)
  have hs := blocks_of_flatten (part_sorted h) (he.trans h.2.2) hcs
  obtain ⟨V, hv, hd, hl⟩ :=
    deep_block_union T ht hw hc hn (fun B hb => (hs.1 B hb).2.1)
  rw [hs.2.2] at hv hl
  rw [h.2.2] at hk
  refine ⟨cs, V, hs, hv, block_mono h hs (List.Subset.refl _) ?_, hd,
    block_loss_sum (by omega) (by omega) (block_loss_scale t w) hl⟩
  intro B hb a _ ha b _ hb'
  obtain ⟨C, hc', hsub⟩ := hm B hb
  exact idx_same hs hc' (hsub ha) (hsub hb')

private theorem blocks_prefix {F : Nat} (h : ∀ B ∈ bs, B.length ≤ R)
    (hl : F ≤ bs.flatten.length) :
    ∃ as cs, bs = as ++ cs ∧ F ≤ as.flatten.length ∧ as.flatten.length ≤ F + R := by
  induction bs generalizing F with
  | nil => exact ⟨[], [], rfl, hl, Nat.zero_le _⟩
  | cons B bs ih =>
    have hb := h B List.mem_cons_self
    by_cases hf : F ≤ B.length
    · exact ⟨[B], bs, rfl, by simpa using hf, by simp; omega⟩
    · rw [List.flatten_cons, List.length_append] at hl
      obtain ⟨as, cs, he, h1, h2⟩ :=
        ih (fun A ha => h A (List.mem_cons_of_mem _ ha)) (F := F - B.length) (by omega)
      refine ⟨B :: as, cs, by rw [he, List.cons_append], ?_, ?_⟩ <;>
        rw [List.flatten_cons, List.length_append] <;> omega

private theorem idx_append_lt {as cs : List (List (Fin N))}
    (h : IsBlockPartition R U (as ++ cs))
    (hx : x ∈ as.flatten) (hy : y ∈ cs.flatten) : bIdx (as ++ cs) x < bIdx (as ++ cs) y := by
  have hx' := block_idx_lt hx
  have hy' : ¬bIdx as y < as.length := by
    intro hr
    have hm : y ∈ as[bIdx as y] := of_decide_eq_true (List.findIdx_getElem (w := hr))
    obtain ⟨C, hc, hcy⟩ := List.mem_flatten.mp hy
    exact Fin.lt_irrefl y ((List.pairwise_append.mp h.2.1).2.2 _ (List.getElem_mem hr) C hc y hm y hcy)
  unfold bIdx at hx' hy' ⊢
  rw [List.findIdx_append, List.findIdx_append, ite_eq_left hx', ite_eq_right hy']
  omega

private theorem base_split {F : Nat} (h : IsBlockPartition R U bs)
    (hl : 2 * F + 2 * R ≤ U.length) :
    ∃ A B : List (Fin N), A.Pairwise (· < ·) ∧ B.Pairwise (· < ·) ∧
      A.length = F ∧ B.length = F ∧ PartsInDistinctBlocks bs [A,B] := by
  rw [← h.2.2] at hl
  obtain ⟨as, cs, rfl, ha, hr⟩ :=
    blocks_prefix (F := F) (fun B hb => (h.1 B hb).2.2) (by omega)
  rw [List.flatten_append, List.length_append] at hl
  have hp := part_sorted h
  rw [← h.2.2, List.flatten_append] at hp
  obtain ⟨pa, pc, _⟩ := List.pairwise_append.mp hp
  refine ⟨as.flatten.take F, cs.flatten.take F, pa.sublist (List.take_sublist _ _),
    pc.sublist (List.take_sublist _ _), List.length_take_of_le ha, List.length_take_of_le (by omega),
    ?_, ?_⟩
  · intro D hd z hz
    rw [List.flatten_append]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact List.mem_append_left _ (List.take_subset _ _ hz)
    · exact List.mem_append_right _ (List.take_subset _ _ hz)
  · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩
    intro A hA
    obtain rfl := List.mem_singleton.mp hA
    intro a ha b hb
    exact idx_append_lt h (List.take_subset _ _ ha) (List.take_subset _ _ hb)

end

/- Color each pair of exterior labels by a majority sign on the middle
   part. A row of one color or a column of the other is large. -/
private theorem density_row_or_column {α : Type} {P Q : List α} {w : Nat}
    (hw : 1 ≤ w) (hp : 16 * w ≤ P.length) (hq : 16 * w ≤ Q.length)
    (E : α → α → Bool) :
    (∃ z ∈ Q, ∃ A : List α, A.Sublist P ∧ 2 * w ≤ A.length ∧
      ∀ p ∈ A, E p z = false) ∨
    (∃ p ∈ P, ∃ B : List α, B.Sublist Q ∧ 2 * w ≤ B.length ∧
      ∀ z ∈ B, E p z = true) := by
  by_cases h : ∃ p ∈ P, 2 * w ≤ (Q.filter (E p)).length
  · obtain ⟨p, hpm, hlen⟩ := h
    exact .inr ⟨p, hpm, _, List.filter_sublist, hlen, fun _ hz => (List.mem_filter.mp hz).2⟩
  let A := P.take (16 * w)
  have ha : A.length = 16 * w := by simp [A, Nat.min_eq_left hp]
  have sa : A.Sublist P := List.take_sublist _ _
  have hc : ∀ p ∈ A, Q.countP (E p) ≤ 2 * w := by
    intro p hpm
    rw [List.countP_eq_length_filter]
    exact Nat.le_of_not_lt fun hn => h ⟨p, sa.subset hpm, Nat.le_of_lt hn⟩
  obtain ⟨z, hzm, hz⟩ := Shallow.good_anchor A [] Q E (2 * w) (by omega)
    (by simp only [List.length_nil]; omega) hc (by simp)
  simp only [List.countP_eq_length_filter] at hz
  have hl := Shallow.count_split A (fun p => E p z)
  refine .inl ⟨z, hzm, A.filter (fun p => !E p z), List.filter_sublist.trans sa, by omega, ?_⟩
  intro p hpm
  simpa using (List.mem_filter.mp hpm).2

/- A largest exterior crossing time gives a common set of middle labels.
   For each of them the favorable comparison persists for every earlier
   exterior crossing in the selected row or column. -/
private theorem get_density {N w : Nat} {sg : Signotope3 N} (T : CrossingOrder sg)
    (hw : 1 ≤ w) {P U Q : List (Fin N)}
    (hp : P.Pairwise (· < ·)) (hu : U.Pairwise (· < ·)) (hq : Q.Pairwise (· < ·))
    (hpu : ∀ p ∈ P, ∀ u ∈ U, p < u) (huq : ∀ u ∈ U, ∀ q ∈ Q, u < q)
    (lp : 16 * w ≤ P.length) (lu : 256 * w ≤ U.length) (lq : 16 * w ≤ Q.length) :
    (∃ z ∈ Q, ∃ A B : List (Fin N), A ⊆ P ∧ B ⊆ U ∧ A.Pairwise (· < ·) ∧ B.Pairwise (· < ·) ∧
      2 * w ≤ A.length ∧ 2 * L_blk w ≤ B.length ∧ ∀ a ∈ A, ∀ b ∈ B, sg.chi a b z = true) ∨
    (∃ z ∈ P, ∃ A B : List (Fin N), A ⊆ Q ∧ B ⊆ U ∧ A.Pairwise (· < ·) ∧ B.Pairwise (· < ·) ∧
      2 * w ≤ A.length ∧ 2 * L_blk w ≤ B.length ∧ ∀ a ∈ A, ∀ b ∈ B, sg.chi z b a = false) := by
  let E := fun p z => decide (128 * w ≤ (U.filter (fun u => !sg.chi p u z)).length)
  rcases density_row_or_column hw lp lq E with
    ⟨z, hz, A, sa, la, ea⟩ | ⟨p, hp', B, sb, lb, eb⟩
  · obtain ⟨m, hm, hmax⟩ := extremalInList (fun a b => T.time a z ≤ T.time b z)
      (fun _ _ => Nat.le_total _ _) (fun _ _ _ => Nat.le_trans) A
      (fun h => by rw [h, List.length_nil] at la; omega)
    let V := U.filter fun u => sg.chi m u z
    have sv : V.Sublist U := List.filter_sublist
    refine .inl ⟨z, hz, A, V, sa.subset, sv.subset, hp.sublist sa, hu.sublist sv, la, ?_, ?_⟩
    · have he := ea m hm
      simp only [E, decide_eq_false_iff_not] at he
      have hl := Shallow.count_split U (fun u => sg.chi m u z)
      unfold V L_blk
      omega
    intro p hpm u hum
    have huz := huq u (sv.subset hum) z hz
    have ht := (T.pos_order (hpu m (sa.subset hm) u (sv.subset hum)) huz
      (List.mem_filter.mp hum).2).2
    cases h : sg.chi p u z with
    | true => rfl
    | false =>
      have hn := (T.neg_order (hpu p (sa.subset hpm) u (sv.subset hum)) huz h).1
      have := hmax p hpm
      omega
  · obtain ⟨m, hm, hmax⟩ := extremalInList (fun a b => T.time p a ≤ T.time p b)
      (fun _ _ => Nat.le_total _ _) (fun _ _ _ => Nat.le_trans) B
      (fun h => by rw [h, List.length_nil] at lb; omega)
    let V := U.filter fun u => !sg.chi p u m
    have sv : V.Sublist U := List.filter_sublist
    refine .inr ⟨p, hp', B, V, sb.subset, sv.subset, hq.sublist sb, hu.sublist sv, lb, ?_, ?_⟩
    · have he : 128 * w ≤ V.length := of_decide_eq_true (eb m hm)
      unfold L_blk
      omega
    intro z hzm u hum
    have hph := hpu p hp' u (sv.subset hum)
    have ht := (T.neg_order hph (huq u (sv.subset hum) m (sb.subset hm))
      (by simpa using (List.mem_filter.mp hum).2)).2
    cases h : sg.chi p u z with
    | false => rfl
    | true =>
      have hn := (T.pos_order hph (huq u (sv.subset hum) z (sb.subset hzm)) h).1
      have := hmax z hzm
      omega

/- An intervening wire that fails the left test passes the right test.
   The right test time places both exterior wires above q, while the
   left crossing places both below p. -/
private theorem fail_pass {N : Nat} {sg : Signotope3 N} (T : CrossingOrder sg)
    {a p x v u q z : Fin N} {e : Nat} (hap : a < p) (hpx : p < x) (hxv : x < v)
    (hvu : v < u) (hvq : v < q) (hqz : q < z) (hx : sg.chi a p x = true)
    (hu : sg.chi a p u = true) (hv : sg.chi a p v = false) (he : T.time q z ≤ e)
    (hex : wireAbove T e q x = true) (heu : wireAbove T e q u = true) :
    sg.chi v q z = false := by
  cases h : sg.chi v q z with
  | false => rfl
  | true =>
    have ⟨h₁, h₂⟩ := T.pos_order hvq hqz h
    have heq : wireAbove T e v q = true := decide_eq_true (.inr ⟨hvq, by omega⟩)
    have hevx := wireAbove_trans T heq hex
    have hevu := wireAbove_trans T heq heu
    let d := T.time a p
    have hpx' : wireAbove T d x p = true := by
      have ⟨h₁, h₂⟩ := T.pos_order hap hpx hx
      exact decide_eq_true (.inl ⟨hpx, Nat.lt_trans h₁ h₂⟩)
    have hpu' : wireAbove T d u p = true := by
      have hpu := Fin.lt_trans (Fin.lt_trans hpx hxv) hvu
      have ⟨h₁, h₂⟩ := T.pos_order hap hpu hu
      exact decide_eq_true (.inl ⟨hpu, Nat.lt_trans h₁ h₂⟩)
    have hpv' : wireAbove T d p v = true := by
      have hpv := Fin.lt_trans hpx hxv
      have ⟨h₁, h₂⟩ := T.neg_order hap hpv hv
      exact decide_eq_true (.inr ⟨hpv, Nat.lt_trans h₁ h₂⟩)
    have hdxv := wireAbove_trans T hpx' hpv'
    have hduv := wireAbove_trans T hpu' hpv'
    simp only [wireAbove, decide_eq_true_eq] at hevx hevu hdxv hduv
    omega

section
variable {N : Nat} {sg : Signotope3 N} {v : Bool} {bs ps : List (List (Fin N))}
    {U : List (Fin N)}

private theorem chain_nonempty {w F L : Nat} (hw : 1 ≤ w) (hf : 1 ≤ F) (hl : 1 ≤ L)
    (hs : BoostSizes w F L ps) : ∀ A ∈ ps, A ≠ [] := by
  cases ps with
  | nil => simp
  | cons X ps =>
    cases ps with
    | nil =>
      simp only [BoostSizes] at hs
      intro A hA
      rw [List.mem_singleton.mp hA, ne_eq, ← List.length_eq_zero_iff]
      omega
    | cons P As =>
      obtain ⟨hx, hp, ha⟩ := hs
      intro A hA
      rw [ne_eq, ← List.length_eq_zero_iff]
      rcases List.mem_cons.mp hA with rfl | hA
      · omega
      rcases List.mem_cons.mp hA with rfl | hA
      · omega
      have := ha A hA
      omega

private theorem chain_transversal (hne : ∀ A ∈ ps, A ≠ []) :
    ∃ xs, IsTransversal ps xs := by
  induction ps with
  | nil => exact ⟨[], .nil⟩
  | cons A ps ih =>
    obtain ⟨x, hx⟩ := A.exists_mem_of_ne_nil (hne _ List.mem_cons_self)
    obtain ⟨xs, ht⟩ := ih (fun P h => hne P (List.mem_cons_of_mem _ h))
    exact ⟨_, .cons hx ht⟩

private theorem chain_consec (hne : ∀ A ∈ ps, A ≠ [])
    (h : ∀ xs, IsTransversal ps xs → IsConstChain sg v xs) : ConsecParts sg v ps := by
  induction ps with
  | nil => trivial
  | cons A ps ih =>
    have hn : ∀ P ∈ ps, P ≠ [] := fun P hP => hne P (List.mem_cons_of_mem A hP)
    cases ps with
    | nil => trivial
    | cons B ps =>
      cases ps with
      | nil => trivial
      | cons C ps =>
        constructor
        · intro a ha b hb c hc
          obtain ⟨xs, ht⟩ := chain_transversal (ps := ps)
            (fun P hP => hn P (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hP)))
          exact (h (a :: b :: c :: xs) (.cons ha (.cons hb (.cons hc ht)))).2.1
        · apply ih hn
          intro xs hxs
          obtain ⟨a, ha⟩ := A.exists_mem_of_ne_nil (hne _ List.mem_cons_self)
          obtain ⟨hs, ht⟩ := h (a :: xs) (.cons ha hxs)
          refine ⟨(List.pairwise_cons.mp hs).2, ?_⟩
          cases hxs with
          | cons _ hxs =>
            cases hxs with
            | cons _ _ => exact ht.2

private theorem chain_snoc (sg : Signotope3 N) (ps : List (List (Fin N)))
    (A B C : List (Fin N)) :
    ConsecParts sg true (ps ++ [A,B,C]) ↔
      (∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, sg.chi a b c = true) ∧ ConsecParts sg true (ps ++ [A,B]) := by
  induction ps with
  | nil => rfl
  | cons P ps ih =>
    cases ps with
    | nil =>
      simp only [List.cons_append, List.nil_append, ConsecParts]
      exact and_left_comm
    | cons Q ps =>
      cases ps with
      | nil =>
        simp only [List.cons_append, List.nil_append, ConsecParts] at ih ⊢
        rw [ih, and_left_comm]
      | cons R ps =>
        simp only [List.cons_append, ConsecParts] at ih ⊢
        rw [ih, and_left_comm]

private theorem chain_pass (X : List (Fin N)) :
    ((∀ x ∈ X, Pass sg v (ps.headD []) (ps.tail.headD []) x) ∧
      ConsecParts sg v (if v then ps.reverse else ps)) ↔
      ConsecParts sg v (if v then (X :: ps).reverse else X :: ps) := by
  cases ps with
  | nil => cases v <;> simp [Pass, ConsecParts]
  | cons P ps =>
    cases ps with
    | nil => cases v <;> simp [Pass, ConsecParts]
    | cons A ps =>
      cases v with
      | false => rfl
      | true =>
        simp only [List.headD_cons, List.tail_cons, Pass, ite_true, List.reverse_cons,
          List.append_assoc, List.cons_append, List.nil_append]
        rw [chain_snoc sg ps.reverse A P X]
        exact and_congr_left' ⟨fun h a ha p hp x hx => h x hx p hp a ha,
          fun h x hx p hp a ha => h a ha p hp x hx⟩

private theorem chain_edges (X : List (Fin N)) (hne : ∀ A ∈ ps, A ≠ []) :
    ((∀ x ∈ X, ∀ y ∈ ps.headD [], NextBlock v bs x y) ∧
      ps.Pairwise (fun A B => ∀ a ∈ A, ∀ b ∈ B, NextBlock v bs a b)) ↔
      (X :: ps).Pairwise (fun A B => ∀ a ∈ A, ∀ b ∈ B, NextBlock v bs a b) := by
  rw [List.pairwise_cons]
  cases ps with
  | nil => simp
  | cons P ps =>
    constructor
    · rintro ⟨h, ht⟩
      refine ⟨?_, ht⟩
      intro B hb x hx y hy
      rcases List.mem_cons.mp hb with rfl | hb
      · exact h x hx y hy
      obtain ⟨p, hp⟩ := P.exists_mem_of_ne_nil (hne _ List.mem_cons_self)
      have h₁ := h x hx p hp
      have h₂ := (List.pairwise_cons.mp ht).1 B hb p hp y hy
      cases v with
      | true => exact Nat.lt_trans h₂ h₁
      | false => exact Nat.lt_trans h₁ h₂
    · exact fun h => ⟨h.1 _ List.mem_cons_self, h.2⟩

private theorem chain_fits (hne : ∀ A ∈ ps, A ≠ []) :
    Fits sg v bs U ps ↔
      (∀ A ∈ ps, A.Pairwise (· < ·) ∧ A ⊆ U) ∧
      ps.Pairwise (fun A B => ∀ a ∈ A, ∀ b ∈ B, NextBlock v bs a b) ∧
      ConsecParts sg v (if v then ps.reverse else ps) := by
  induction ps with
  | nil => simp [Fits, ConsecParts]
  | cons X ps ih =>
    have hn : ∀ A ∈ ps, A ≠ [] := fun A h => hne _ (List.mem_cons_of_mem X h)
    rw [Fits, ih hn, List.forall_mem_cons, ← chain_edges X hn, ← chain_pass X]
    exact ⟨fun ⟨a,b,c,d,e,f,g⟩ => ⟨⟨⟨a,b⟩,e⟩,⟨c,f⟩,d,g⟩,
      fun ⟨⟨⟨a,b⟩,e⟩,⟨c,f⟩,d,g⟩ => ⟨a,b,c,d,e,f,g⟩⟩

private theorem chain_order :
    ps.Pairwise (fun A B => ∀ a ∈ A, ∀ b ∈ B, NextBlock v bs a b) ↔
      (if v then ps.reverse else ps).Pairwise
        (fun A B => ∀ a ∈ A, ∀ b ∈ B, bIdx bs a < bIdx bs b) := by
  cases v with
  | false => rfl
  | true =>
    rw [ite_eq_left rfl, List.pairwise_reverse]
    exact ⟨fun h => h.imp (fun h b hb a ha => h a ha b hb),
      fun h => h.imp (fun h a ha b hb => h b hb a ha)⟩

private theorem chain_view {R : Nat} (hb : IsBlockPartition R U bs)
    (hne : ∀ A ∈ ps, A ≠ []) :
    Fits sg v bs U ps ↔
      let qs := if v then ps.reverse else ps
      PartsInDistinctBlocks bs qs ∧ (∀ A ∈ qs, A.Pairwise (· < ·)) ∧
        (∀ xs, IsTransversal qs xs → IsConstChain sg v xs) := by
  rw [chain_fits hne, chain_order]
  let qs := if v then ps.reverse else ps
  have mem : ∀ A, A ∈ qs ↔ A ∈ ps := by
    intro A
    cases v <;> simp [qs]
  constructor
  · rintro ⟨hp, hsep, hc⟩
    have sub : ∀ A ∈ qs, A ⊆ U := fun A ha => (hp A ((mem A).mp ha)).2
    refine ⟨⟨fun A ha x hx => hb.2.2.symm ▸ sub A ha hx, hsep⟩,
      fun A ha => (hp A ((mem A).mp ha)).1, ?_⟩
    intro xs ht
    have ho : qs.Pairwise (fun A B => ∀ a ∈ A, ∀ b ∈ B, a < b) :=
      hsep.imp_of_mem (fun hm hn hi _ ha _ hb' =>
        idx_lt hb (sub _ hm ha) (sub _ hn hb') (hi _ ha _ hb'))
    exact ⟨(transversal_sorted ht ho).1, transversal_consec ht hc⟩
  · rintro ⟨⟨hm, hs⟩, hp, ht⟩
    refine ⟨?_, hs, chain_consec (fun A ha => hne A ((mem A).mp ha)) ht⟩
    intro A ha
    have hA := (mem A).mpr ha
    refine ⟨hp A hA, ?_⟩
    intro x hx
    rw [← hb.2.2]
    exact hm A hA x hx
end

private theorem run_iff {N R k w F L : Nat} {sg : Signotope3 N} {bs : List (List (Fin N))}
    {U : List (Fin N)} (hb : IsBlockPartition R U bs) (v : Bool)
    (hw : 1 ≤ w) (hf : 1 ≤ F) (hl : 1 ≤ L) (e : Option (Fin N → Fin N → Bool)) :
    Run sg v bs U k w F L e ↔
      if v then HasBoostedCup sg bs k w F L e else HasBoostedCap sg bs k w F L e := by
  cases v with
  | true =>
    rw [ite_eq_left rfl]
    constructor
    · rintro ⟨ps, hlen, hs, hfits, he⟩
      obtain ⟨hd, hp, ht⟩ := (chain_view hb (chain_nonempty hw hf hl hs)).mp hfits
      refine ⟨ps.reverse, by simpa using hlen, hd, hp, ?_, ht, he⟩
      rwa [List.reverse_reverse]
    · rintro ⟨ps, hlen, hd, hp, hs, ht, he⟩
      refine ⟨ps.reverse, by simpa using hlen, hs, ?_, by simpa using he⟩
      apply (chain_view hb (chain_nonempty hw hf hl hs)).mpr
      simp only [ite_true, List.reverse_reverse]
      exact ⟨hd, hp, ht⟩
  | false =>
    rw [ite_eq_right (by decide)]
    constructor
    · rintro ⟨ps, hlen, hs, hfits, he⟩
      obtain ⟨hd, hp, ht⟩ := (chain_view hb (chain_nonempty hw hf hl hs)).mp hfits
      exact ⟨ps, hlen, hd, hp, hs, ht, he⟩
    · rintro ⟨ps, hlen, hd, hp, hs, ht, he⟩
      refine ⟨ps, hlen, hs, ?_, he⟩
      exact (chain_view hb (chain_nonempty hw hf hl hs)).mpr ⟨hd, hp, ht⟩
private theorem marking {N : Nat} (V : List (Fin N)) (hs : V.Pairwise (· < ·))
    (stops : List (Fin N) → Prop) (record : List (Fin N) → Fin N → Prop)
    (step : ∀ W ⊆ V, ¬stops W → ∃ x ∈ W, record W x) :
    ∃ U1 U2 : List (Fin N), U1.Sublist V ∧ U2.Sublist V ∧ (∀ x ∈ U1, x ∉ U2) ∧
      V.length = U1.length + U2.length ∧ stops U1 ∧
      ∃ hist : Fin N → List (Fin N), (∀ x ∈ U2, hist x ⊆ V ∧ record (hist x) x) ∧
        (∀ x ∈ U2, ∀ y ∈ U2, hist x ⊆ hist y ∨ hist y ⊆ hist x) := by
  by_cases done : stops V
  · exact ⟨V, [], by simp, by simp, by simp, by simp, done, fun _ => V, by simp, by simp⟩
  obtain ⟨x, hx, hr⟩ := step V (List.Subset.refl _) done
  have hl := (List.perm_cons_erase hx).length_eq
  rw [List.length_cons] at hl
  have sub : (V.erase x).Sublist V := List.erase_sublist
  obtain ⟨A, B, ha, hb, hab, hlen, hd, hist, hrec, hord⟩ :=
    marking (V.erase x) (hs.erase x) stops record
      (fun W hW => step W (List.Subset.trans hW sub.subset))
  have hn : V.Nodup := hs.imp (fun h => Fin.ne_of_lt h)
  have hnb : (x :: B).Nodup :=
    List.nodup_cons.mpr ⟨fun h => hn.not_mem_erase (hb.subset h), hb.nodup (hn.erase x)⟩
  have hsub : x :: B ⊆ V := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | h
    · exact hx
    · exact sub.subset (hb.subset h)
  let C := V.filter (fun y => decide (y ∈ x :: B))
  have hcb : C ⊆ x :: B := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have hbc : x :: B ⊆ C := fun _ h => List.mem_filter.mpr ⟨hsub h, decide_eq_true h⟩
  have hnc : C.Nodup := List.filter_sublist.nodup hn
  have hc := Nat.le_antisymm (hnc.length_le_of_subset hcb) (hnb.length_le_of_subset hbc)
  rw [List.length_cons] at hc
  let H := fun y => if y = x then V else hist y
  have hhist : ∀ y ∈ C, H y ⊆ V ∧ record (H y) y := by
    intro y hy
    by_cases he : y = x
    · subst y
      rw [show H x = V from ite_eq_left rfl]
      exact ⟨List.Subset.refl _, hr⟩
    · rw [show H y = hist y from ite_eq_right he]
      obtain ⟨h1, h2⟩ := hrec y ((List.mem_cons.mp (hcb hy)).resolve_left he)
      exact ⟨List.Subset.trans h1 sub.subset, h2⟩
  refine ⟨A, C, ha.trans sub, List.filter_sublist, ?_, by omega, hd, H, hhist, ?_⟩
  · intro y hy h
    rcases List.mem_cons.mp (hcb h) with rfl | hm
    · exact hn.not_mem_erase (ha.subset hy)
    · exact hab y hy hm
  · intro y hy z hz
    by_cases ey : y = x
    · rw [show H y = V from ite_eq_left ey]
      exact Or.inr (hhist z hz).1
    by_cases ez : z = x
    · rw [show H z = V from ite_eq_left ez]
      exact Or.inl (hhist y hy).1
    rw [show H y = hist y from ite_eq_right ey, show H z = hist z from ite_eq_right ez]
    exact hord y ((List.mem_cons.mp (hcb hy)).resolve_left ey)
      z ((List.mem_cons.mp (hcb hz)).resolve_left ez)
termination_by V.length
decreasing_by
  have h := (List.perm_cons_erase hx).length_eq
  rw [List.length_cons] at h
  omega

private theorem mark_loss (t w : Nat) :
    4 * (32 * t * (2 * H_blk w)) ≤ F_blk t w := by
  unfold H_blk L_blk F_blk
  calc
    _ = (4 * 32 * 2 * 8 * 32) * t * w := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

private theorem pick_deep {N t w : Nat} {sg : Signotope3 N} (T : CrossingOrder sg)
    (ht : 3 ≤ t) (hw : 1 ≤ w) (hc : ¬HasThickCup sg t w) (hn : ¬HasThickCap sg t w)
    {W : List (Fin N)} (hs : W.Pairwise (· < ·)) (hl : W.length = F_blk t w) :
    ∃ x ∈ W, IsDeep T W (2 * H_blk w) x ∧
      3 * F_blk t w ≤ 4 * (W.filter (fun z => decide (z < x))).length := by
  have hh : w ≤ 2 * H_blk w := by unfold H_blk L_blk; omega
  obtain ⟨S, hp, hm, hd, hlen⟩ := shallow_bound_linear T ht hw hh hc hn W hs
  have hlim := mark_loss t w
  have hsne : S ≠ [] := by
    intro h
    rw [h, List.length_nil] at hlen
    omega
  obtain ⟨A, x, rfl⟩ : ∃ A x, S = A ++ [x] := by
    obtain ⟨A, he⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast hsne)
    exact ⟨A, _, he⟩
  have hx : x ∈ A ++ [x] := List.mem_append_right _ List.mem_cons_self
  refine ⟨x, hm x hx, hd x hx, ?_⟩
  obtain ⟨ha, _, hlt⟩ := List.pairwise_append.mp hp
  have hnd : A.Nodup := ha.imp (fun h => Fin.ne_of_lt h)
  have hsub : A ⊆ W.filter (fun z => decide (z < x)) := by
    intro a h
    exact List.mem_filter.mpr ⟨hm a (List.mem_append_left _ h),
      decide_eq_true (hlt a h x List.mem_cons_self)⟩
  have := hnd.length_le_of_subset hsub
  rw [List.length_append, List.length_singleton] at hlen
  omega
/-! ## Local chain operations

For either sign we list the parts starting at the boosted end. The comparison
with the next part and the sign with the next two parts are then local. -/

section
variable {N : Nat} {sg : Signotope3 N} {v : Bool} {bs cs : List (List (Fin N))}
  {W V : List (Fin N)} {ps : List (List (Fin N))}

private theorem fit_head (h : Fits sg v bs W ps) :
    (ps.headD []).Pairwise (· < ·) ∧ ps.headD [] ⊆ W := by
  cases ps with
  | nil => exact ⟨.nil, List.nil_subset _⟩
  | cons A As => exact ⟨h.1, h.2.1⟩

private theorem fit_lift (h : Fits sg v bs W ps) (hs : W ⊆ V)
    (hm : ∀ x ∈ W, ∀ y ∈ W, bIdx bs x < bIdx bs y → bIdx cs x < bIdx cs y) :
    Fits sg v cs V ps := by
  induction ps with
  | nil => trivial
  | cons A As ih =>
    obtain ⟨ha, sa, hab, hpass, ht⟩ := h
    refine ⟨ha, sa.trans hs, ?_, hpass, ih ht⟩
    intro x hx y hy
    have hx' := sa hx
    have hy' := (fit_head ht).2 hy
    cases v
    · exact hm x hx' y hy' (hab x hx y hy)
    · exact hm y hy' x hx' (hab x hx y hy)

private theorem run_lift {k w F L : Nat} {e : Option (Fin N → Fin N → Bool)}
    (h : Run sg v bs W k w F L e) (hs : W ⊆ V)
    (hm : ∀ x ∈ W, ∀ y ∈ W, bIdx bs x < bIdx bs y → bIdx cs x < bIdx cs y) :
    Run sg v cs V k w F L e := by
  obtain ⟨ps, hl, hw, hf, he⟩ := h
  exact ⟨ps, hl, hw, fit_lift hf hs hm, he⟩

private theorem edge_extend {e : Option (Fin N → Fin N → Bool)} {P P' : List (Fin N)}
    {As : List (List (Fin N))} (h : FirstEdge v e (P :: As).reverse)
    (hne : e = none ∨ As ≠ []) (hs : P' ⊆ P) (xs : List (List (Fin N))) :
    FirstEdge v e (xs ++ P' :: As).reverse := by
  rw [List.reverse_append, List.reverse_cons]
  rw [List.reverse_cons] at h
  cases hh : As.reverse with
  | nil =>
    have he : e = none := hne.resolve_right (by simp [List.reverse_eq_nil_iff.mp hh])
    subst e
    cases xs.reverse <;> simp [FirstEdge]
  | cons A Bs =>
    rw [hh] at h
    cases Bs with
    | nil =>
      intro f ef a ha b hb
      exact h f ef a ha b (hs hb)
    | cons B Bs => exact h

private theorem edge_drop {e : Option (Fin N → Fin N → Bool)} {X P : List (Fin N)}
    {As : List (List (Fin N))} (h : FirstEdge v e (X :: P :: As).reverse) :
    FirstEdge v e (P :: As).reverse := by
  rw [List.reverse_cons] at h
  generalize (P :: As).reverse = ps at *
  match ps with
  | [] => trivial
  | [_] => trivial
  | _ :: _ :: _ => exact h
end

/-- Fixed data during one split. Only the two child searches change the allowed labels. -/
private structure Sweep (N : Nat) where
  sg : Signotope3 N
  T : CrossingOrder sg
  spaced : T.Spaced
  t : Nat
  w : Nat
  ht : 3 ≤ t
  hw : 1 ≤ w
  hc : ¬HasThickCup sg t w
  hn : ¬HasThickCap sg t w
  R : Nat
  bs : List (List (Fin N))
  U : List (Fin N)
  V : List (Fin N)
  part : IsBlockPartition R U bs
  sub : V ⊆ U
  deep : ∀ x ∈ V, ∃ B ∈ bs, x ∈ B ∧ IsDeep T B (2 * F_blk t w) x
  e : Option (Fin N → Fin N → Bool)
  k : Bool → Nat
  low : ∀ v, 3 ≤ k v
  tested : ∀ v, e = none ∨ 4 ≤ k v
  avoid : ∀ v, ¬Run sg v bs U (k v) w (F_blk t w) (L_blk w) e

namespace Sweep
variable {N : Nat} (s : Sweep N)

private abbrev F := F_blk s.t s.w
private abbrev L := L_blk s.w
private abbrev H := H_blk s.w
private abbrev idx := bIdx s.bs
private abbrev Child (v : Bool) (W : List (Fin N)) :=
  Run s.sg v s.bs W (s.k v - 1) s.w s.F s.L s.e

private theorem widths : 1 ≤ s.F ∧ s.H ≤ s.F ∧ 4 * s.H ≤ s.F ∧ 1 ≤ s.H := by
  have ht := s.ht
  have hw := s.hw
  have : 1 * s.w ≤ s.t * s.w := Nat.mul_le_mul_right _ (by omega)
  simp only [F, H, H_blk, L_blk, F_blk, Nat.mul_assoc]
  omega

private theorem earlier {x y : Fin N} (hx : x ∈ s.V) (hy : y ∈ s.V)
    (h : s.idx x < s.idx y) : x < y :=
  idx_lt s.part (s.sub hx) (s.sub hy) h

private theorem idx_le {x y : Fin N} (hx : x ∈ s.V) (hy : y ∈ s.V)
    (h : x ≤ y) : s.idx x ≤ s.idx y :=
  Nat.le_of_not_gt fun hr => by have := s.earlier hy hx hr; omega

/-- The arm includes the part of size L and the unchanged exterior parts. -/
private structure Arm (v : Bool) (W P : List (Fin N)) (As : List (List (Fin N))) : Prop where
  len : As.length + 3 = s.k v
  widths : ∀ A ∈ As, A.length = s.w
  fit : Fits s.sg v s.bs W (P :: As)
  edge : FirstEdge v s.e (P :: As).reverse

private structure EndPart (v : Bool) (W X P : List (Fin N)) (As : List (List (Fin N))) : Prop where
  arm : s.Arm v W P As
  psize : P.length = s.L
  xsize : X.length = s.F
  sorted : X.Pairwise (· < ·)
  sub : X ⊆ W
  ord : ∀ x ∈ X, ∀ p ∈ P, NextBlock v s.bs x p
  pass : ∀ x ∈ X, Pass s.sg v P (As.headD []) x

variable {s} {v : Bool} {W W' X P P' : List (Fin N)} {As : List (List (Fin N))}

private theorem Arm.sorted (a : s.Arm v W P As) : P.Pairwise (· < ·) := a.fit.1
private theorem Arm.sub (a : s.Arm v W P As) : P ⊆ W := a.fit.2.1
private theorem Arm.outer (a : s.Arm v W P As) :
    (As.headD []).Pairwise (· < ·) ∧ As.headD [] ⊆ W := fit_head a.fit.2.2.2.2
private theorem Arm.ord (a : s.Arm v W P As) :
    ∀ p ∈ P, ∀ b ∈ As.headD [], NextBlock v s.bs p b := a.fit.2.2.1

private theorem Arm.tested (a : s.Arm v W P As) : s.e = none ∨ As ≠ [] := by
  rcases s.tested v with h | h
  · exact .inl h
  right
  intro he
  have := a.len
  rw [he, List.length_nil] at this
  omega

private theorem Arm.trim (a : s.Arm v W P As) (hs : P' ⊆ P) (hp : P'.Pairwise (· < ·)) :
    s.Arm v W P' As := by
  refine ⟨a.len, a.widths, ⟨hp, hs.trans a.sub, ?_, ?_, a.fit.2.2.2.2⟩,
    edge_extend a.edge a.tested hs []⟩
  · exact fun x hx => a.ord x (hs hx)
  · exact fun x hx => a.fit.2.2.2.1 x (hs hx)

private theorem Arm.lift (a : s.Arm v W P As) (hs : W ⊆ W') : s.Arm v W' P As :=
  ⟨a.len, a.widths, fit_lift a.fit hs (fun _ _ _ _ h => h), a.edge⟩

private theorem EndPart.lift (a : s.EndPart v W X P As) (hs : W ⊆ W') :
    s.EndPart v W' X P As :=
  ⟨a.arm.lift hs, a.psize, a.xsize, a.sorted, a.sub.trans hs, a.ord, a.pass⟩

private theorem EndPart.child (a : s.EndPart v W X P As) : s.Child v W := by
  refine ⟨X :: P :: As, ?_, ⟨a.xsize, a.psize, a.arm.widths⟩,
    ⟨a.sorted, a.sub, a.ord, a.pass, a.arm.fit⟩, ?_⟩
  · have := a.arm.len
    simp only [List.length_cons]
    omega
  · exact edge_extend a.arm.edge a.arm.tested (List.Subset.refl P) [X]

private theorem child_end (h : s.Child v W) :
    ∃ X P As, s.EndPart v W X P As := by
  obtain ⟨ps, hl, hs, hf, he⟩ := h
  have := s.low v
  match ps with
  | [] => simp only [List.length_nil] at hl; omega
  | [_] => simp only [List.length_cons, List.length_nil] at hl; omega
  | X :: P :: As =>
    simp only [List.length_cons] at hl
    exact ⟨X, P, As, ⟨by omega, hs.2.2, hf.2.2.2.2, edge_drop he⟩,
      hs.2.1, hs.1, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1⟩

/-! ## The intervening part, equation (4) -/

variable {M Y Q : List (Fin N)} {Bs : List (List (Fin N))} {z : Fin N}

/-- Finish a parent chain after the two new parts have been selected. -/
private theorem Arm.finish (a : s.Arm v s.V P As)
    (sm : M ⊆ s.V) (sx : X ⊆ s.U) (pm : M.Pairwise (· < ·)) (px : X.Pairwise (· < ·))
    (lp : s.w ≤ P.length) (lm : s.L ≤ M.length) (lx : s.F ≤ X.length)
    (hmp : ∀ m ∈ M, ∀ p ∈ P, NextBlock v s.bs m p)
    (hxm : ∀ x ∈ X, ∀ m ∈ M, NextBlock v s.bs x m)
    (tm : ∀ m ∈ M, Pass s.sg v P (As.headD []) m)
    (tx : ∀ x ∈ X, Pass s.sg v M P x) : False := by
  let p := P.take s.w
  let m := M.take s.L
  let x := X.take s.F
  have sp : p ⊆ P := List.take_subset _ _
  have sb : m ⊆ M := List.take_subset _ _
  have sc : x ⊆ X := List.take_subset _ _
  have b := (a.trim sp (a.sorted.sublist (List.take_sublist _ _))).lift s.sub
  apply s.avoid v
  refine ⟨x :: m :: p :: As, ?_, ⟨List.length_take_of_le lx, List.length_take_of_le lm, ?_⟩,
    ⟨px.sublist (List.take_sublist _ _), sc.trans sx, ?_, ?_,
      pm.sublist (List.take_sublist _ _), (sb.trans sm).trans s.sub, ?_, ?_, b.fit⟩,
    edge_extend b.edge b.tested (List.Subset.refl p) [x,m]⟩
  · exact a.len
  · intro A ha
    rcases List.mem_cons.mp ha with rfl | h
    · exact List.length_take_of_le lp
    · exact a.widths A h
  · exact fun u hu r hr => hxm u (sc hu) r (sb hr)
  · exact fun u hu r hr d hd => tx u (sc hu) r (sb hr) d (sp hd)
  · exact fun r hr d hd => hmp r (sb hr) d (sp hd)
  · exact fun r hr d hd => tm r (sb hr) d (sp hd)

private theorem orient_sign {p m x : Fin N} (hp : p ∈ s.U) (hm : m ∈ s.U) (hx : x ∈ s.U)
    (hmp : NextBlock v s.bs m p) (hxm : NextBlock v s.bs x m) :
    chiAlt s.sg p m x = true ↔ (if v then s.sg.chi p m x else s.sg.chi x m p) = v := by
  cases v with
  | true => rw [chiAlt_of_lt s.sg (idx_lt s.part hp hm hmp) (idx_lt s.part hm hx hxm)]; rfl
  | false =>
    have h₁ := idx_lt s.part hm hp hmp
    have h₂ := idx_lt s.part hx hm hxm
    simp [chiAlt, show ¬p < m by omega, show ¬p < x by omega, show ¬m < x by omega]

/-- The common choice from the opposite arm expands in its own coarsened block. -/
private theorem Arm.expand (a : s.Arm v s.V P As) (hz : z ∈ s.V)
    (sm : M ⊆ s.V) (pm : M.Pairwise (· < ·))
    (lp : 2 * s.w ≤ P.length) (lm : 2 * s.L ≤ M.length)
    (hmp : ∀ m ∈ M, ∀ p ∈ P, NextBlock v s.bs m p)
    (hzm : ∀ m ∈ M, NextBlock v s.bs z m)
    (tm : ∀ m ∈ M, Pass s.sg v P (As.headD []) m)
    (tz : Pass s.sg v M P z) : False := by
  obtain ⟨B, hb, hzb, hd⟩ := s.deep z hz
  have mb : B ⊆ s.U := by
    rw [← s.part.2.2]
    exact fun _ h => List.mem_flatten.mpr ⟨B, hb, h⟩
  have sep : (∀ p ∈ P, ∀ m ∈ M, p < m) ∨ (∀ p ∈ P, ∀ m ∈ M, m < p) := by
    cases v
    · exact .inr fun p hp m hm => s.earlier (sm hm) (a.sub hp) (hmp m hm p hp)
    · exact .inl fun p hp m hm => s.earlier (a.sub hp) (sm hm) (hmp m hm p hp)
  have hne : ∀ m ∈ M, z ≠ m := by
    intro m hm he
    have := hzm m hm
    subst m
    cases v <;> simp [NextBlock] at this
  have hnp : ∀ p ∈ P, z ≠ p := by
    have hw := s.hw
    obtain ⟨m, hm⟩ := List.exists_mem_of_length_pos
      (show 0 < M.length by unfold L L_blk at lm; omega)
    intro p hp he
    have h₁ := hmp m hm p hp
    have h₂ := hzm m hm
    subst p
    cases v <;> simp only [NextBlock, Bool.false_eq_true, ite_false, ite_true] at h₁ h₂ <;> omega
  have hsign : ∀ p ∈ P, ∀ m ∈ M, chiAlt s.sg p m z = true :=
    fun p hp m hm => (orient_sign (s := s) (s.sub (a.sub hp)) (s.sub (sm hm)) (s.sub hz)
      (hmp m hm p hp) (hzm m hm)).mpr (tz m hm p hp)
  obtain ⟨P', M', X, sp, sb, sx, pp, pb, px, hp, hm, hx, hsign'⟩ :=
    replace_deep_point s.T s.spaced (s.part.1 B hb).2.1 a.sorted pm hzb hd
      s.widths.1 sep hnp hne hsign
  have hxm : ∀ x ∈ X, ∀ m ∈ M', NextBlock v s.bs x m := by
    intro x hx' m hm'
    unfold NextBlock
    rw [idx_same s.part hb (sx hx') hzb]
    exact hzm m (sb hm')
  refine (a.trim sp pp).finish (sb.trans sm) (sx.trans mb) pb px (by omega) (by omega) hx
    (fun m hm' p hp' => hmp m (sb hm') p (sp hp')) hxm ?_ ?_
  · exact fun m hm' p hp' => tm m (sb hm') p (sp hp')
  · intro x hx' m hm' p hp'
    exact (orient_sign (s := s) (s.sub (a.sub (sp hp'))) (s.sub (sm (sb hm'))) (mb (sx hx'))
      (hmp m (sb hm') p (sp hp')) (hxm x hx' m hm')).mp (hsign' x hx' p hp' m hm')

private theorem intervening (a : s.Arm true s.V P As) (b : s.Arm false s.V Q Bs)
    (lp : 16 * s.w ≤ P.length) (lq : 16 * s.w ≤ Q.length)
    (sm : M ⊆ s.V) (pm : M.Pairwise (· < ·)) (lm : s.H ≤ M.length)
    (hpm : ∀ p ∈ P, ∀ m ∈ M, s.idx p < s.idx m)
    (hmq : ∀ m ∈ M, ∀ q ∈ Q, s.idx m < s.idx q)
    (tm : ∀ m ∈ M, Pass s.sg true P (As.headD []) m)
    (tn : ∀ m ∈ M, Pass s.sg false Q (Bs.headD []) m) : False := by
  have pm' := fun p hp m hm => s.earlier (a.sub hp) (sm hm) (hpm p hp m hm)
  have mq' := fun m hm q hq => s.earlier (sm hm) (b.sub hq) (hmq m hm q hq)
  have lm' : 256 * s.w ≤ M.length := by unfold H H_blk L_blk at lm; omega
  rcases get_density s.T s.hw a.sorted pm b.sorted pm' mq' lp lm' lq with
    ⟨z, hz, D, E, sd, se, pd, pe, ld, le, h⟩ | ⟨z, hz, D, E, sd, se, pd, pe, ld, le, h⟩
  · exact (a.trim sd pd).expand (b.sub hz) (se.trans sm) pe ld le
      (fun m hm p hp => hpm p (sd hp) m (se hm)) (fun m hm => hmq m (se hm) z hz)
      (fun m hm p hp => tm m (se hm) p (sd hp)) (fun m hm p hp => h p hp m hm)
  · exact (b.trim sd pd).expand (a.sub hz) (se.trans sm) pe ld le
      (fun m hm q hq => hmq m (se hm) q (sd hq)) (fun m hm => hpm z hz m (se hm))
      (fun m hm q hq => tn m (se hm) q (sd hq)) (fun m hm q hq => h q hq m hm)

/-! ## Earliest completion -/

variable {x y : Fin N}

/-- A mark records the whole terminal part. Its minimum completion time
    compares it to every candidate still available at that step. -/
private structure Mark (s : Sweep N) (W : List (Fin N)) (x : Fin N) (X P : List (Fin N))
    (As : List (List (Fin N))) : Prop where
  witness : s.EndPart true W X P As
  mem : x ∈ X
  deep : IsDeep s.T X (2 * s.H) x
  many : 3 * s.F ≤ 4 * (X.filter (fun z => decide (z < x))).length
  early : ∀ D E Cs, s.EndPart true W D E Cs → ∀ b : Fin N,
    (∀ d ∈ D, d < b) → ∀ a ∈ X, a < b

private def Recorded (s : Sweep N) (W : List (Fin N)) (x : Fin N) : Prop :=
  ∃ X P As, s.Mark W x X P As

private theorem least_completion (h : s.Child true W) : ∃ x ∈ W, s.Recorded W x := by
  let ends := fun n : Nat => ∃ X P As, s.EndPart true W X P As ∧ ∀ a ∈ X, a.val < n
  have init : ends N := by
    obtain ⟨X, P, As, a⟩ := child_end h
    exact ⟨X, P, As, a, fun z _ => z.isLt⟩
  have least : ∀ n, ends n → ∃ m, ends m ∧ ∀ i, ends i → m ≤ i := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases hprev : ∃ i, i < n ∧ ends i
      · obtain ⟨i, hi, e⟩ := hprev
        exact ih i hi e
      · exact ⟨n, hn, fun i e => Nat.le_of_not_gt (fun hi => hprev ⟨i, hi, e⟩)⟩
  obtain ⟨m, ⟨X, P, As, a, hm⟩, hmin⟩ := least N init
  obtain ⟨z, hz, hd, hl⟩ := pick_deep s.T s.ht s.hw s.hc s.hn a.sorted a.xsize
  refine ⟨z, a.sub hz, X, P, As, a, hz, hd, hl, ?_⟩
  intro D E Cs b u hu r hr
  exact Nat.lt_of_lt_of_le (hm r hr) (hmin u.val ⟨D, E, Cs, b, hu⟩)

private theorem EndPart.wide (a : s.EndPart v W X P As) : 16 * s.w ≤ P.length := by
  rw [a.psize]
  unfold L L_blk
  omega

private theorem Arm.ap (a : s.Arm true s.V P As) :
    ∀ r ∈ As.headD [], ∀ p ∈ P, r < p :=
  fun _ hr _ hp => s.earlier (a.outer.2 hr) (a.sub hp) (a.ord _ hp _ hr)

private theorem Arm.qb (a : s.Arm false s.V Q Bs) :
    ∀ q ∈ Q, ∀ r ∈ Bs.headD [], q < r :=
  fun _ hq _ hr => s.earlier (a.sub hq) (a.outer.2 hr) (a.ord _ hq _ hr)

/-- Step 1. The mark at y has its entire terminal part in blocks after
    the block of the least label x of the prospective cap. -/
private theorem after_first (a : s.EndPart true s.V X P As) (b : s.EndPart false s.V Y Q Bs)
    (hx : x ∈ Y) (hmin : ∀ z ∈ Y, x ≤ z) (hy : y ∈ Y) (hyx : y ∈ X)
    (hd : IsDeep s.T Y (2 * s.H) y) :
    ∀ z ∈ X, s.idx x < s.idx z := by
  intro z hz
  apply Nat.lt_of_not_ge
  intro hzx
  have hpy : ∀ p ∈ P, ∀ u ∈ Y, s.idx p < s.idx u := by
    intro p hp u hu
    have h₁ : s.idx p < s.idx z := a.ord z hz p hp
    have h₂ := s.idx_le (b.sub hx) (b.sub hu) (hmin u hu)
    omega
  by_cases hne : As.headD [] = []
  · refine intervening a.arm b.arm a.wide b.wide b.sub b.sorted
      (by rw [b.xsize]; exact s.widths.2.1) hpy b.ord ?_ b.pass
    intro u _ p _ r hr
    rw [hne] at hr
    contradiction
  have hlt := fun p hp u hu => s.earlier (a.arm.sub hp) (b.sub hu) (hpy p hp u hu)
  obtain ⟨D, E, sd, se, pd, pe, ld, le, he⟩ := extreme_test_left s.T s.spaced
    a.arm.outer.1 a.arm.sorted b.sorted a.arm.ap hlt hy hd s.widths.2.2.2 hne
    (fun r hr p hp => a.pass y hyx p hp r hr)
  have hl := a.psize
  unfold L L_blk at hl
  exact intervening (a.arm.trim sd pd) b.arm (by omega) b.wide (se.trans b.sub) pe le
    (fun p hp u hu => hpy p (sd hp) u (se hu)) (fun u hu => b.ord u (se hu))
    (fun u hu p hp r hr => he r hr p hp u hu) (fun u hu => b.pass u (se hu))

/-- At a maximum suffix test time the original mark is above q. -/
private theorem suffix_above (b : s.EndPart false s.V Y Q Bs)
    (hx : x ∈ Y) {q : Fin N} (hq : q ∈ Q) {e : Nat}
    (he : ∃ r ∈ Bs.headD [], e = s.T.time q r) : wireAbove s.T e q x = true := by
  obtain ⟨r, hr, rfl⟩ := he
  have hxq := s.earlier (b.sub hx) (b.arm.sub hq) (b.ord x hx q hq)
  have ⟨h₁, h₂⟩ := s.T.neg_order hxq (b.arm.qb q hq r hr) (b.pass x hx q hq r hr)
  exact decide_eq_true (.inl ⟨hxq, Nat.lt_trans h₁ h₂⟩)

/-- Steps 2 and 3. Retain half the suffix tests. A label strictly between
    x and y which fails a left test must pass every retained right test. -/
private theorem failing_passes (a : s.EndPart true s.V X P As)
    (b : s.EndPart false s.V Y Q Bs) (hx : x ∈ X) (hxy : x ∈ Y) (hy : y ∈ Y)
    (hd : IsDeep s.T X (2 * s.H) x) :
    (¬∀ u ∈ X, u < y) ∧ ∃ D ⊆ Q, s.Arm false s.V D Bs ∧ 16 * s.w ≤ D.length ∧
      ∀ r ∈ s.V, x < r → r < y → ¬Pass s.sg true P (As.headD []) r →
        Pass s.sg false D (Bs.headD []) r := by
  by_cases hne : Bs.headD [] = []
  · refine ⟨?_, Q, List.Subset.refl _, b.arm, b.wide, ?_⟩
    · intro lt
      refine intervening a.arm b.arm a.wide b.wide a.sub a.sorted
        (by rw [a.xsize]; exact s.widths.2.1) (fun p hp u hu => a.ord u hu p hp) ?_ a.pass ?_
      · exact fun u hu q hq => Nat.lt_of_le_of_lt
          (s.idx_le (a.sub hu) (b.sub hy) (Fin.le_of_lt (lt u hu))) (b.ord y hy q hq)
      · intro _ _ _ _ z hz
        rw [hne] at hz
        contradiction
    intro _ _ _ _ _ _ _ z hz
    rw [hne] at hz
    contradiction
  have hxq := fun q hq => s.earlier (b.sub hxy) (b.arm.sub hq) (b.ord x hxy q hq)
  obtain ⟨e, D, E, he, sd, se, pd, pe, ld, le, hwire, hgood⟩ :=
    extreme_test_right s.T s.spaced b.arm.sorted b.arm.outer.1 a.sorted hxq b.arm.qb hx hd
      s.widths.2.2.2 hne (fun q hq r hr => b.pass x hxy q hq r hr)
  have hd' : 16 * s.w ≤ D.length := by
    have hl := b.psize
    unfold L L_blk at hl
    omega
  have hu : ∃ u ∈ E, y < u := by
    apply Classical.byContradiction
    intro hn
    have heq : ∀ u ∈ E, ∀ q ∈ D, s.idx u < s.idx q := by
      intro u hu q hq
      have hle : u ≤ y := by
        have : ¬ y < u := fun h => hn ⟨u, hu, h⟩
        omega
      exact Nat.lt_of_le_of_lt (s.idx_le (a.sub (se hu)) (b.sub hy) hle)
        (b.ord y hy q (sd hq))
    exact intervening a.arm (b.arm.trim sd pd) a.wide hd' (se.trans a.sub) pe le
      (fun p hp u hu => a.ord u (se hu) p hp) heq (fun u hu => a.pass u (se hu))
      (fun u hu q hq => hgood u hu q hq (s.earlier (a.sub (se hu)) (b.arm.sub (sd hq))
        (heq u hu q hq)))
  obtain ⟨u, hu, hyu⟩ := hu
  refine ⟨fun lt => Fin.lt_irrefl _ (Fin.lt_trans hyu (lt u (se hu))),
    D, sd, b.arm.trim sd pd, hd', ?_⟩
  intro r _ hxr hry fail q hq z hz
  change s.sg.chi r q z = false
  apply Classical.byContradiction
  intro hn
  apply fail
  intro p hp d md
  change s.sg.chi d p r = true
  cases h : s.sg.chi d p r with
  | true => rfl
  | false =>
    have hpx := s.earlier (a.arm.sub hp) (a.sub hx) (a.ord x hx p hp)
    have hyq := s.earlier (b.sub hy) (b.arm.sub (sd hq)) (b.ord y hy q (sd hq))
    exact False.elim (hn (fail_pass s.T (a.arm.ap d md p hp) hpx hxr (Fin.lt_trans hry hyu)
      (Fin.lt_trans hry hyq) (b.arm.qb q (sd hq) z hz) (a.pass x hx p hp d md)
      (a.pass u (se hu) p hp d md) h ((he q).2 z hz) (suffix_above b hxy (sd hq) (he q).1)
      (hwire u hu q hq)))

variable {Z D : List (Fin N)} {Cs : List (List (Fin N))}

/-- Fewer than H candidates below y can fail the left tests, since the
    failing set would itself satisfy (4) for the arm at y. -/
private theorem recover (a : s.EndPart true s.V X P As) (c : s.EndPart true s.V Z D Cs)
    (b : s.EndPart false s.V Y Q Bs) (hx : x ∈ X) (hxy : x ∈ Y) (hy : y ∈ Y)
    (hd : IsDeep s.T X (2 * s.H) x) (hz : ∀ r ∈ Z, s.idx x < s.idx r)
    (hl : 3 * s.F ≤ 4 * (Z.filter (fun r => decide (r < y))).length) :
    (¬∀ u ∈ X, u < y) ∧ ∃ E ⊆ Z, E.Pairwise (· < ·) ∧ 3 * s.F ≤ 4 * (E.length + s.H) ∧
      ∀ r ∈ E, r < y ∧ Pass s.sg true P (As.headD []) r := by
  classical
  obtain ⟨hnot, Q', sq, b', lq, hp⟩ := failing_passes a b hx hxy hy hd
  let B := Z.filter (fun r => decide (r < y))
  let f := fun r => decide (Pass s.sg true P (As.headD []) r)
  let J := B.filter (fun r => !f r)
  have sb : B ⊆ Z := List.filter_sublist.subset
  have sj : J ⊆ B := List.filter_sublist.subset
  have lt : ∀ r ∈ B, r < y := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have small : J.length < s.H := by
    apply Nat.lt_of_not_ge
    intro lj
    refine intervening c.arm b' c.wide lq ((sj.trans sb).trans c.sub)
      ((c.sorted.filter _).filter _) lj ?_ ?_ ?_ ?_
    · exact fun d md r mr => c.ord r (sb (sj mr)) d md
    · intro r mr q mq
      exact Nat.lt_of_le_of_lt
        (s.idx_le (c.sub (sb (sj mr))) (b.sub hy) (Fin.le_of_lt (lt r (sj mr))))
        (b.ord y hy q (sq mq))
    · exact fun r mr => c.pass r (sb (sj mr))
    · intro r mr
      have mr' := sb (sj mr)
      exact hp r (c.sub mr') (s.earlier (a.sub hx) (c.sub mr') (hz r mr')) (lt r (sj mr))
        (by simpa [f] using (List.mem_filter.mp mr).2)
  refine ⟨hnot, B.filter f, List.filter_sublist.subset.trans sb, (c.sorted.filter _).filter _, ?_, ?_⟩
  · have hcount : B.length = (B.filter f).length + J.length := Shallow.count_split B f
    change 3 * s.F ≤ 4 * B.length at hl
    omega
  · intro r mr
    obtain ⟨mb, h⟩ := List.mem_filter.mp mr
    exact ⟨lt r mb, of_decide_eq_true h⟩

/-- Step 4. In either order of the markings both witnesses were available
    at the earlier step. Combine two disjoint segments strictly below y. -/
private theorem contradict_early (ax : s.Mark W x X P As) (ay : s.Mark W' y Z D Cs)
    (sw : W ⊆ s.V) (sw' : W' ⊆ s.V) (cmp : W ⊆ W' ∨ W' ⊆ W)
    (hz : ∀ r ∈ Z, s.idx x < s.idx r) (hxy : ¬∀ u ∈ X, u < y)
    {E : List (Fin N)} (se : E ⊆ Z) (pe : E.Pairwise (· < ·))
    (le : 3 * s.F ≤ 4 * (E.length + s.H))
    (he : ∀ r ∈ E, r < y ∧ Pass s.sg true P (As.headD []) r) : False := by
  have a := ax.witness
  have c := ay.witness
  have hx := sw (a.sub ax.mem)
  have hy := sw' (c.sub ay.mem)
  have hlt := s.earlier hx hy (hz y ay.mem)
  let A := X.filter (fun z => decide (z < x))
  have sa : A ⊆ X := List.filter_sublist.subset
  have ha : ∀ z ∈ A, z < x := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have he' : ∀ z ∈ E, x < z := fun z h => s.earlier hx (sw' (c.sub (se h))) (hz z (se h))
  have sorted : (A ++ E).Pairwise (· < ·) :=
    List.pairwise_append.mpr ⟨a.sorted.filter _, pe, fun z h u hu => Fin.lt_trans (ha z h) (he' u hu)⟩
  have enough : s.F ≤ (A ++ E).length := by
    have hA : 3 * s.F ≤ 4 * A.length := ax.many
    have := s.widths.2.2.1
    rw [List.length_append]
    omega
  let J := (A ++ E).take s.F
  have sj : J ⊆ A ++ E := List.take_subset _ _
  have end_lt : ∀ z ∈ J, z < y := by
    intro z h
    rcases List.mem_append.mp (sj h) with h | h
    · exact Fin.lt_trans (ha z h) hlt
    · exact (he z h).1
  have combined : ∀ W₀ : List (Fin N), W ⊆ W₀ → W' ⊆ W₀ → s.EndPart true W₀ J P As := by
    intro W₀ h₁ h₂
    refine ⟨a.arm.lift h₁, a.psize, List.length_take_of_le enough,
      sorted.sublist (List.take_sublist _ _), ?_, ?_, ?_⟩
    · intro z h
      rcases List.mem_append.mp (sj h) with h | h
      · exact h₁ (a.sub (sa h))
      · exact h₂ (c.sub (se h))
    · intro z h p hp
      rcases List.mem_append.mp (sj h) with h | h
      · exact a.ord z (sa h) p hp
      · exact Nat.lt_trans (a.ord x ax.mem p hp) (hz z (se h))
    · intro z h
      rcases List.mem_append.mp (sj h) with h | h
      · exact a.pass z (sa h)
      · exact (he z h).2
  rcases cmp with h | h
  · have := ay.early J P As (combined W' h (List.Subset.refl _)) y end_lt y ay.mem
    exact Fin.lt_irrefl _ this
  · have := ax.early J P As (combined W (List.Subset.refl _) h) y end_lt
    exact hxy this

private theorem marked_no_cap {W : List (Fin N)} (sw : W ⊆ s.V)
    (hist : Fin N → List (Fin N))
    (hr : ∀ x ∈ W, hist x ⊆ s.V ∧ s.Recorded (hist x) x)
    (ho : ∀ x ∈ W, ∀ y ∈ W, hist x ⊆ hist y ∨ hist y ⊆ hist x) :
    ¬s.Child false W := by
  intro h
  obtain ⟨Y, Q, Bs, b₀⟩ := child_end h
  have b := b₀.lift sw
  have ne : Y ≠ [] := by
    have hl := b.xsize
    have hw := s.widths.1
    intro he
    rw [he, List.length_nil] at hl
    omega
  obtain ⟨x, hx, hmin⟩ := extremalInList (fun a b => b ≤ a)
    (fun a b => by omega) (fun a b c => by omega) Y ne
  obtain ⟨y, hy, hd, _⟩ := pick_deep s.T s.ht s.hw s.hc s.hn b.sorted b.xsize
  obtain ⟨sx, X, P, As, ax⟩ := hr x (b₀.sub hx)
  obtain ⟨sy, Z, D, Cs, ay⟩ := hr y (b₀.sub hy)
  have c := ay.witness.lift sy
  have hz := after_first c b hx hmin hy ay.mem hd
  obtain ⟨hnot, E, se, pe, le, he⟩ :=
    recover (ax.witness.lift sx) c b ax.mem hx hy ax.deep hz ay.many
  exact contradict_early ax ay sx sy (ho x (b₀.sub hx) y (b₀.sub hy)) hz hnot se pe le he

private theorem split (s : Sweep N) (hv : s.V.Pairwise (· < ·)) :
    ∃ U₁ U₂ : List (Fin N), U₁.Sublist s.V ∧ U₂.Sublist s.V ∧ (∀ x ∈ U₁, x ∉ U₂) ∧
      s.V.length = U₁.length + U₂.length ∧ ¬s.Child true U₁ ∧ ¬s.Child false U₂ := by
  obtain ⟨U₁, U₂, h₁, h₂, hdisj, hl, hstop, hist, hr, ho⟩ :=
    marking s.V hv (fun W => ¬s.Child true W) s.Recorded
      (fun _ _ h => least_completion (Classical.byContradiction h))
  exact ⟨U₁, U₂, h₁, h₂, hdisj, hl, hstop, marked_no_cap h₂.subset hist hr ho⟩

end Sweep

public section

/-- Equation (3), including the two inherited comparisons between distinct blocks. -/
theorem block_step_eq3 {N t w R : Nat} (ht : 3 ≤ t) (hw : 1 ≤ w)
    (hr : 2 * G0_blk t w ≤ R) (sg : Signotope3 N)
    (hc : ¬HasThickCup sg t w) (hn : ¬HasThickCap sg t w)
    {U : List (Fin N)} {blocks : List (List (Fin N))} (hb : IsBlockPartition R U blocks)
    (edgeTest : Option (Fin N → Fin N → Bool)) (p q : Nat)
    (hpq : if edgeTest.isSome then 4 ≤ p ∧ 4 ≤ q else 3 ≤ p ∧ 3 ≤ q)
    (hpc : ¬HasBoostedCup sg blocks p w (F_blk t w) (L_blk w) edgeTest)
    (hqn : ¬HasBoostedCap sg blocks q w (F_blk t w) (L_blk w) edgeTest) :
    ∃ (U1 U2 : List (Fin N)) (blocks1 blocks2 : List (List (Fin N))),
      IsBlockPartition R U1 blocks1 ∧ IsBlockPartition R U2 blocks2 ∧
      U1.Sublist U ∧ U2.Sublist U ∧ (∀ x ∈ U1, x ∉ U2) ∧
      (16 * t - 1) * (U.length + 2 * G0_blk t w) ≤
        16 * t * (U1.length + 2 * G0_blk t w + (U2.length + 2 * G0_blk t w)) ∧
      (∀ x ∈ U1, ∀ y ∈ U1, bIdx blocks1 x < bIdx blocks1 y → bIdx blocks x < bIdx blocks y) ∧
      (∀ x ∈ U2, ∀ y ∈ U2, bIdx blocks2 x < bIdx blocks2 y → bIdx blocks x < bIdx blocks y) ∧
      ¬HasBoostedCup sg blocks1 (p - 1) w (F_blk t w) (L_blk w) edgeTest ∧
      ¬HasBoostedCap sg blocks1 q w (F_blk t w) (L_blk w) edgeTest ∧
      ¬HasBoostedCup sg blocks2 p w (F_blk t w) (L_blk w) edgeTest ∧
      ¬HasBoostedCap sg blocks2 (q - 1) w (F_blk t w) (L_blk w) edgeTest := by
  obtain ⟨T, hT⟩ := exists_spaced_crossingOrder sg
  obtain ⟨cs, V, hcs, hv, hcoarse, hd, hl⟩ := coarsen_deep T ht hw hr hc hn hb
  have hf : 1 ≤ F_blk t w := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hw
  have hL : 1 ≤ L_blk w := by unfold L_blk; omega
  let k := fun v : Bool => if v then p else q
  have low : ∀ v, 3 ≤ k v := by
    intro v
    split at hpq <;> cases v <;> simp only [k, Bool.false_eq_true, ite_true, ite_false] <;> omega
  have tested : ∀ v, edgeTest = none ∨ 4 ≤ k v := by
    intro v
    cases edgeTest with
    | none => exact .inl rfl
    | some f =>
      change 4 ≤ p ∧ 4 ≤ q at hpq
      right
      cases v
      · exact hpq.2
      · exact hpq.1
  have avoid : ∀ v, ¬Run sg v cs U (k v) w (F_blk t w) (L_blk w) edgeTest := by
    intro v h
    have ho := (run_iff hb v hw hf hL edgeTest).mp (run_lift h (List.Subset.refl _) hcoarse)
    cases v
    · exact hqn ho
    · exact hpc ho
  let s : Sweep N :=
    ⟨sg, T, hT, t, w, ht, hw, hc, hn, R, cs, U, V, hcs, hv.subset, hd,
      edgeTest, k, low, tested, avoid⟩
  obtain ⟨U1, U2, h₁, h₂, hdisj, hsum, stop₁, stop₂⟩ :=
    s.split ((part_sorted hb).sublist hv)
  have sub₁ := h₁.trans hv
  have sub₂ := h₂.trans hv
  obtain ⟨bs₁, hb₁, hm₁⟩ := part_restrict hcs sub₁
  obtain ⟨bs₂, hb₂, hm₂⟩ := part_restrict hcs sub₂
  refine ⟨U1, U2, bs₁, bs₂, hb₁, hb₂, sub₁, sub₂, hdisj, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change V.length = U1.length + U2.length at hsum
    exact Nat.le_trans hl (Nat.mul_le_mul_left _ (by omega))
  · exact fun x hx y hy h => hcoarse x (sub₁.subset hx) y (sub₁.subset hy) (hm₁ x hx y hy h)
  · exact fun x hx y hy h => hcoarse x (sub₂.subset hx) y (sub₂.subset hy) (hm₂ x hx y hy h)
  · intro h
    exact stop₁ (run_lift ((run_iff hb₁ true hw hf hL edgeTest).mpr h) (List.Subset.refl _) hm₁)
  · intro h
    exact avoid false (run_lift ((run_iff hb₁ false hw hf hL edgeTest).mpr h) sub₁.subset hm₁)
  · intro h
    exact avoid true (run_lift ((run_iff hb₂ true hw hf hL edgeTest).mpr h) sub₂.subset hm₂)
  · intro h
    exact stop₂ (run_lift ((run_iff hb₂ false hw hf hL edgeTest).mpr h) (List.Subset.refl _) hm₂)

/-! ## Boosts at the root and at two-part leaves -/

private theorem base_widths {t w : Nat} (ht : 3 ≤ t) (_hw : 1 ≤ w) :
    w ≤ L_blk w ∧ L_blk w ≤ F_blk t w := by
  unfold F_blk L_blk
  exact ⟨by omega, Nat.mul_le_mul_right _ (by omega)⟩

private theorem boost_width {N t w k : Nat} {ps : List (List (Fin N))}
    (ht : 3 ≤ t) (hw : 1 ≤ w) (hk : 2 ≤ k) (hl : ps.length = k)
    (hs : BoostSizes w (F_blk t w) (L_blk w) ps) :
    ∀ P ∈ ps, w ≤ P.length := by
  obtain ⟨hw', hf⟩ := base_widths ht hw
  match ps with
  | [] | [_] => simp at hl; omega
  | X :: Y :: zs =>
    intro P hp
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [hs.1]
      exact Nat.le_trans hw' hf
    rcases List.mem_cons.mp hp with rfl | hp
    · rwa [hs.2.1]
    · simp only [hs.2.2 P hp, Nat.le_refl]

private theorem boost_sep {N R : Nat} {U : List (Fin N)} {bs ps : List (List (Fin N))}
    (hb : IsBlockPartition R U bs) (h : PartsInDistinctBlocks bs ps) :
    ps.Pairwise (fun A B => ∀ a ∈ A, ∀ b ∈ B, a < b) := by
  apply List.Pairwise.imp_of_mem _ h.2
  intro A B ma mb hidx a ha b hb'
  apply idx_lt hb _ _ (hidx a ha b hb')
  · rw [← hb.2.2]
    exact h.1 A ma a ha
  · rw [← hb.2.2]
    exact h.1 B mb b hb'

private theorem boost_thick_cup {N t w p R : Nat} {U : List (Fin N)} {bs : List (List (Fin N))}
    {sg : Signotope3 N} (ht : 3 ≤ t) (hw : 1 ≤ w) (hp : 2 ≤ p) (hb : IsBlockPartition R U bs)
    (h : HasBoostedCup sg bs p w (F_blk t w) (L_blk w) none) : HasThickCup sg p w := by
  obtain ⟨ps, hl, hbs, hs, hwid, hc, _⟩ := h
  refine ⟨ps, hl, ⟨fun P hm => ⟨hs P hm, ?_⟩, boost_sep hb hbs⟩, hc⟩
  exact boost_width ht hw hp (by rw [List.length_reverse, hl]) hwid P (List.mem_reverse.mpr hm)

private theorem boost_thick_cap {N t w q R : Nat} {U : List (Fin N)} {bs : List (List (Fin N))}
    {sg : Signotope3 N} (ht : 3 ≤ t) (hw : 1 ≤ w) (hq : 2 ≤ q) (hb : IsBlockPartition R U bs)
    (h : HasBoostedCap sg bs q w (F_blk t w) (L_blk w) none) : HasThickCap sg q w := by
  obtain ⟨ps, hl, hbs, hs, hwid, hc, _⟩ := h
  exact ⟨ps, hl, ⟨fun P hm => ⟨hs P hm, boost_width ht hw hq hl hwid P hm⟩, boost_sep hb hbs⟩, hc⟩

private theorem base_pair {N R : Nat} {U A B X Y : List (Fin N)} {bs : List (List (Fin N))}
    (sg : Signotope3 N) (v : Bool) (hb : IsBlockPartition R U bs)
    (hs : PartsInDistinctBlocks bs [A,B]) (hx : X ⊆ A) (hy : Y ⊆ B)
    (px : X.Pairwise (· < ·)) (py : Y.Pairwise (· < ·)) :
    PartsInDistinctBlocks bs [X,Y] ∧ (∀ P ∈ [X,Y], P.Pairwise (· < ·)) ∧
    ∀ xs, IsTransversal [X,Y] xs → IsConstChain sg v xs := by
  have hp : PartsInDistinctBlocks bs [X,Y] := by
    refine ⟨?_, List.pairwise_pair.mpr (fun x mx y my =>
      List.pairwise_pair.mp hs.2 x (hx mx) y (hy my))⟩
    intro P hP x mx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl
    · exact hs.1 A (by simp) x (hx mx)
    · exact hs.1 B (by simp) x (hy mx)
  refine ⟨hp, by simp [px, py], ?_⟩
  intro xs ht
  cases ht with
  | cons mx ht =>
    cases ht with
    | cons my ht =>
      cases ht
      exact ⟨List.pairwise_pair.mpr (List.pairwise_pair.mp (boost_sep hb hp) _ mx _ my), trivial⟩

private theorem two_boosts {N t w R : Nat} {U : List (Fin N)} {bs : List (List (Fin N))}
    (sg : Signotope3 N) (ht : 3 ≤ t) (hw : 1 ≤ w) (hb : IsBlockPartition R U bs)
    (hl : 2 * F_blk t w + 2 * R ≤ U.length) :
    HasBoostedCup sg bs 2 w (F_blk t w) (L_blk w) none ∧
    HasBoostedCap sg bs 2 w (F_blk t w) (L_blk w) none := by
  obtain ⟨A, B, pa, pb, la, lb, hs⟩ := base_split hb hl
  have hL := (base_widths ht hw).2
  have ma : (A.take (L_blk w)).length = L_blk w :=
    List.length_take_of_le (by rwa [la])
  have mb : (B.take (L_blk w)).length = L_blk w :=
    List.length_take_of_le (by rwa [lb])
  constructor
  · obtain ⟨h₁, h₂, h₃⟩ := base_pair (X := A.take (L_blk w)) (Y := B)
      sg true hb hs (fun _ h => List.mem_of_mem_take h) (fun _ h => h) pa.take pb
    refine ⟨_, rfl, h₁, h₂, ⟨lb, ma, by simp⟩, h₃, ?_⟩
    intro f h
    contradiction
  · obtain ⟨h₁, h₂, h₃⟩ := base_pair (X := A) (Y := B.take (L_blk w))
      sg false hb hs (fun _ h => h) (fun _ h => List.mem_of_mem_take h) pa pb.take
    refine ⟨_, rfl, h₁, h₂, ⟨la, mb, by simp⟩, h₃, ?_⟩
    intro f h
    contradiction

/-! ## The direct estimate -/

private theorem shorten_thick {N w p : Nat} {sg : Signotope3 N} {v : Bool}
    (hw : 1 ≤ w) (ps : List (List (Fin N))) (h : p ≤ ps.length)
    (hs : SeparatedParts ps w)
    (hc : ∀ xs, IsTransversal ps xs → IsConstChain sg v xs) :
    ∃ qs : List (List (Fin N)), qs.length = p ∧ SeparatedParts qs w ∧
      ∀ xs, IsTransversal qs xs → IsConstChain sg v xs := by
  induction ps with
  | nil => exact ⟨[], by simp at h; simp [h], hs, hc⟩
  | cons A ps ih =>
    by_cases he : (A :: ps).length = p
    · exact ⟨_, he, hs, hc⟩
    have ha := (hs.1 A List.mem_cons_self).2
    obtain ⟨a, ma⟩ := List.exists_mem_of_length_pos (Nat.le_trans hw ha)
    apply ih (by simp only [List.length_cons] at h he; omega)
      ⟨fun P m => hs.1 P (List.mem_cons_of_mem A m), (List.pairwise_cons.mp hs.2).2⟩
    intro xs hx
    obtain ⟨hp, ht⟩ := hc (a :: xs) (.cons ma hx)
    refine ⟨(List.pairwise_cons.mp hp).2, ?_⟩
    match xs with
    | [] => trivial
    | [_] => trivial
    | _ :: _ :: _ => exact ht.2

/-- A linear majorant absorbs the loss at each split while the total depth is at most 2t. -/
private theorem direct_loss {t k n m a : Nat} (ht : 3 ≤ t) (hk : k ≤ 2 * t)
    (h : (16 * t - 1) * n ≤ 16 * t * m)
    (hm : t * m ≤ (8 * t + k - 1) * a) :
    t * n ≤ (8 * t + k) * a := by
  have hr : 16 * t * (8 * t + k - 1) ≤ (16 * t - 1) * (8 * t + k) := by
    rw [Nat.mul_sub, Nat.sub_mul, Nat.mul_one, Nat.one_mul]
    omega
  apply Nat.le_of_mul_le_mul_left (c := 16 * t - 1) _ (by omega)
  calc
    _ = t * ((16 * t - 1) * n) := Nat.mul_left_comm _ _ _
    _ ≤ t * (16 * t * m) := Nat.mul_le_mul_left _ h
    _ = 16 * t * (t * m) := Nat.mul_left_comm _ _ _
    _ ≤ 16 * t * ((8 * t + k - 1) * a) := Nat.mul_le_mul_left _ hm
    _ ≤ _ := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hr

private theorem direct_scale (t w : Nat) : B_blk t * w = 16 * G0_blk t w := by
  simp only [B_blk, G0_blk, ← Nat.mul_assoc]

private theorem direct_G_pos {t w : Nat} (ht : 3 ≤ t) (hw : 1 ≤ w) :
    0 < G0_blk t w := by
  unfold G0_blk
  have ht' : 0 < t := by omega
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) ht') ht') ht') hw

private theorem direct_leaf {t p q n G : Nat} (hp : 2 ≤ p)
    (hleaf : p = 2 ∨ q = 2) (hn : n ≤ 8 * G) :
    t * n ≤ (8 * t + (p + q)) * (G * C_es p q) := by
  have hc : C_es p q = 1 := by
    rcases hleaf with rfl | rfl
    · exact choose_zero_right _
    · unfold C_es
      rw [show p + 2 - 4 = p - 2 by omega, choose_self]
  rw [hc, Nat.mul_one]
  calc
    _ ≤ t * (8 * G) := Nat.mul_le_mul_left _ hn
    _ = 8 * t * G := by rw [Nat.mul_left_comm, Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

private theorem direct_join {t p q n m₁ m₂ G : Nat} (ht : 3 ≤ t)
    (hp : 3 ≤ p) (hq : 3 ≤ q) (hs : p + q ≤ 2 * t)
    (he : (16 * t - 1) * n ≤ 16 * t * (m₁ + m₂))
    (h₁ : t * m₁ ≤ (8 * t + (p - 1 + q)) * (G * C_es (p - 1) q))
    (h₂ : t * m₂ ≤ (8 * t + (p + (q - 1))) * (G * C_es p (q - 1))) :
    t * n ≤ (8 * t + (p + q)) * (G * C_es p q) := by
  apply direct_loss ht hs he
  rw [C_es_pascal hp hq, Nat.mul_add G, Nat.mul_add, Nat.mul_add]
  rw [show 8 * t + (p - 1 + q) = 8 * t + (p + q) - 1 by omega] at h₁
  rw [show 8 * t + (p + (q - 1)) = 8 * t + (p + q) - 1 by omega] at h₂
  exact Nat.add_le_add h₁ h₂

private theorem direct_finish {t p q n G : Nat} (ht : 3 ≤ t)
    (hs : p + q ≤ 2 * t) (hn : t * n ≤ (8 * t + (p + q)) * (G * C_es p q)) :
    n ≤ 16 * G * C_es p q := by
  apply Nat.le_of_mul_le_mul_left (c := t) _ (by omega)
  calc
    _ ≤ _ := hn
    _ ≤ (16 * t) * (G * C_es p q) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by rw [Nat.mul_comm 16 t]; simp only [Nat.mul_assoc]

private theorem direct_F_le_G {t w : Nat} (ht : 3 ≤ t) : F_blk t w ≤ G0_blk t w := by
  unfold F_blk G0_blk
  apply Nat.mul_le_mul_right
  exact Nat.le_trans (Nat.mul_le_mul_right t (show 2^18 ≤ 2^29 by decide))
    (Nat.le_trans (Nat.le_mul_of_pos_right _ (show 0 < t by omega))
      (Nat.le_mul_of_pos_right _ (show 0 < t by omega)))

private theorem direct_aux {N t w p q : Nat} (ht : 3 ≤ t) (hw : 1 ≤ w)
    (sg : Signotope3 N) (hc : ¬HasThickCup sg t w) (hn : ¬HasThickCap sg t w)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : p + q ≤ 2 * t)
    {U : List (Fin N)} {bs : List (List (Fin N))}
    (hb : IsBlockPartition (2 * G0_blk t w) U bs)
    (hpc : ¬HasBoostedCup sg bs p w (F_blk t w) (L_blk w) none)
    (hqn : ¬HasBoostedCap sg bs q w (F_blk t w) (L_blk w) none) :
    t * (U.length + 2 * G0_blk t w) ≤ (8 * t + (p + q)) * (G0_blk t w * C_es p q) := by
  generalize he : p + q = k at *
  induction k using Nat.strongRecOn generalizing p q U bs with
  | ind k ih =>
    subst k
    by_cases h : p = 2 ∨ q = 2
    · apply direct_leaf hp h
      have hf : U.length < 2 * F_blk t w + 2 * (2 * G0_blk t w) := by
        apply Nat.lt_of_not_ge
        intro hbig
        obtain ⟨cup, cap⟩ := two_boosts sg ht hw hb hbig
        rcases h with rfl | rfl
        · exact hpc cup
        · exact hqn cap
      have := direct_F_le_G (w := w) ht
      omega
    have hp' : 3 ≤ p := by omega
    have hq' : 3 ≤ q := by omega
    obtain ⟨U₁, U₂, bs₁, bs₂, hb₁, hb₂, _, _, _, heq, _, _, hc₁, hn₁, hc₂, hn₂⟩ :=
      block_step_eq3 ht hw (Nat.le_refl _) sg hc hn hb none p q ⟨hp', hq'⟩ hpc hqn
    apply direct_join ht hp' hq' hs heq
    · exact ih (p - 1 + q) (by omega) (p := p - 1) (q := q) (by omega) hq
        hb₁ hc₁ hn₁ rfl (by omega)
    · exact ih (p + (q - 1)) (by omega) (p := p) (q := q - 1) hp (by omega)
        hb₂ hc₂ hn₂ rfl (by omega)

/-- Direct bound with absence at the target lengths as well as the depth parameter. -/
theorem block_direct_bound {N t p q w : Nat}
    (ht : 3 ≤ t) (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : p + q ≤ 2 * t) (hw : 1 ≤ w)
    (sg : Signotope3 N) (hc : ¬HasThickCup sg t w) (hn : ¬HasThickCap sg t w)
    (hpc : ¬HasThickCup sg p w) (hqn : ¬HasThickCap sg q w)
    (U : List (Fin N)) (hu : U.Pairwise (· < ·)) :
    U.length + 2 * G0_blk t w ≤ 16 * G0_blk t w * C_es p q := by
  have hg := direct_G_pos ht hw
  have hb := singleton_part hu (show 1 ≤ 2 * G0_blk t w by omega)
  apply direct_finish ht hs
  exact direct_aux ht hw sg hc hn hp hq hs hb
    (fun c => hpc (boost_thick_cup ht hw hp hb c))
    (fun c => hqn (boost_thick_cap ht hw hq hb c))

theorem direct_cup_cap_proof : DirectCupCapStatement := by
  intro t p q s N ht hp hpt hq hqt hs hN sg
  apply Classical.byContradiction
  intro h
  have hpc : ¬HasThickCup sg p s := fun c => h (.inl c)
  have hqc : ¬HasThickCap sg q s := fun c => h (.inr c)
  have htc : ¬HasThickCup sg t s := by
    rintro ⟨ps, hl, hsep, hcup⟩
    exact hpc (shorten_thick (sg := sg) (v := true) hs ps (hl.symm ▸ hpt) hsep hcup)
  have htn : ¬HasThickCap sg t s := by
    rintro ⟨ps, hl, hsep, hcap⟩
    exact hqc (shorten_thick (sg := sg) (v := false) hs ps (hl.symm ▸ hqt) hsep hcap)
  have hsorted : (List.finRange N).Pairwise (· < ·) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    rw [List.getElem_finRange, List.getElem_finRange]
    exact hij
  have hbound := block_direct_bound ht hp hq (by omega) hs sg htc htn hpc hqc
    (List.finRange N) hsorted
  rw [List.length_finRange] at hbound
  rw [direct_scale] at hN
  have := direct_G_pos ht hs
  omega

/-- Under the depth hypotheses alone, the only alternatives to the size bound
    are boosted chains supported on the input list. -/
theorem block_direct_alternative {N t p q w : Nat}
    (ht : 3 ≤ t) (hp : 2 ≤ p) (hq : 2 ≤ q) (hs : p + q ≤ 2 * t) (hw : 1 ≤ w)
    (sg : Signotope3 N) (hc : ¬HasThickCup sg t w) (hn : ¬HasThickCap sg t w)
    (U : List (Fin N)) (hu : U.Pairwise (· < ·)) :
    U.length + 2 * G0_blk t w ≤ 16 * G0_blk t w * C_es p q ∨
      HasBoostedCup sg (U.map (fun x => [x])) p w (F_blk t w) (L_blk w) none ∨
      HasBoostedCap sg (U.map (fun x => [x])) q w (F_blk t w) (L_blk w) none := by
  have hg := direct_G_pos ht hw
  have hb := singleton_part hu (show 1 ≤ 2 * G0_blk t w by omega)
  apply Classical.byContradiction
  intro h
  apply h
  left
  exact direct_finish ht hs (direct_aux ht hw sg hc hn hp hq hs hb
    (fun c => h (.inr (.inl c))) (fun c => h (.inr (.inr c))))

/-! ## The depth hypotheses alone do not control smaller target lengths -/

namespace BinaryExample

/-- Index of the most significant differing bit on distinct k-bit labels. -/
private def level : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, a, b => if a / 2 = b / 2 then 0 else level k (a / 2) (b / 2) + 1

private theorem level_lt {a b k : Nat} (hab : a < b) (hb : b < 2^k) : level k a b < k := by
  induction k generalizing a b with
  | zero => simp at hb; omega
  | succ k ih =>
    rw [Nat.pow_succ] at hb
    rw [level]
    split
    · omega
    · exact Nat.succ_lt_succ (ih (by omega) (by omega))

private theorem level_triple {a b c k : Nat} (hab : a < b) (hbc : b < c) (hc : c < 2^k) :
    level k a b ≠ level k b c ∧ level k a c = max (level k a b) (level k b c) := by
  induction k generalizing a b c with
  | zero => simp at hc; omega
  | succ k ih =>
    rw [Nat.pow_succ] at hc
    simp only [level, ite_eq_right (show a / 2 ≠ c / 2 by omega)]
    by_cases hx : a / 2 = b / 2
    · rw [ite_eq_left hx, ite_eq_right (show b / 2 ≠ c / 2 by omega), hx]
      omega
    by_cases hy : b / 2 = c / 2
    · rw [ite_eq_right hx, ite_eq_left hy, hy]
      omega
    rw [ite_eq_right hx, ite_eq_right hy]
    obtain ⟨h₁, h₂⟩ := ih (a := a / 2) (b := b / 2) (c := c / 2)
      (by omega) (by omega) (by omega)
    omega

private theorem level_packet (x y z : Nat) :
    atMostOneChange (decide (x < y)) (decide (x < max y z))
      (decide (max x y < z)) (decide (y < z)) := by
  rw [atMostOneChange_iff_noAlt3]
  simp only [noAlt3, decide_eq_true_eq, decide_eq_false_iff_not]
  omega

private def binary (k : Nat) : Signotope3 (2^k) where
  chi a b c := decide (level k a.val b.val < level k b.val c.val)
  packet_rule a b c d ab bc cd := by
    rw [(level_triple (a := a.val) (b := b.val) ab bc c.isLt).2,
        (level_triple (a := b.val) (b := c.val) bc cd d.isLt).2]
    exact level_packet _ _ _

private theorem chain_length {k : Nat} {a b : Fin (2^k)} {xs : List (Fin (2^k))} {v : Bool}
    (h : IsConstChain (binary k) v (a :: b :: xs)) :
    (if v then level k a.val b.val else k - 1 - level k a.val b.val) + xs.length < k := by
  induction xs generalizing a b with
  | nil =>
    have hab : a.val < b.val := (List.pairwise_pair.mp h.1 : a < b)
    have := level_lt hab b.isLt
    rw [List.length_nil]
    split <;> omega
  | cons c xs ih =>
    have hab : a.val < b.val := (List.pairwise_cons.mp h.1).1 _ List.mem_cons_self
    have hbc : b.val < c.val := (List.pairwise_cons.mp (List.pairwise_cons.mp h.1).2).1 _
      List.mem_cons_self
    have ht := ih (a := b) (b := c) ⟨(List.pairwise_cons.mp h.1).2, h.2.2⟩
    have hsign : decide (level k a.val b.val < level k b.val c.val) = v := h.2.1
    have hn := (level_triple hab hbc c.isLt).1
    have hx := level_lt hab b.isLt
    have hy := level_lt hbc c.isLt
    cases v <;> simp only [decide_eq_true_eq, decide_eq_false_iff_not, Bool.false_eq_true,
      ite_false, ite_true, List.length_cons] at ht hsign ⊢ <;> omega

private theorem select_one {N : Nat} {ps : List (List (Fin N))} (h : SeparatedParts ps 1) :
    ∃ xs, IsTransversal ps xs := by
  induction ps with
  | nil => exact ⟨[], .nil⟩
  | cons A ps ih =>
    obtain ⟨a, ma⟩ := List.exists_mem_of_length_pos (h.1 A List.mem_cons_self).2
    obtain ⟨xs, hx⟩ := ih ⟨fun P m => h.1 P (List.mem_cons_of_mem A m),
      (List.pairwise_cons.mp h.2).2⟩
    exact ⟨_, .cons ma hx⟩

private theorem no_chain {k : Nat} {v : Bool} {ps : List (List (Fin (2^k)))}
    (hl : ps.length = k + 2) (hs : SeparatedParts ps 1)
    (hc : ∀ xs, IsTransversal ps xs → IsConstChain (binary k) v xs) : False := by
  obtain ⟨xs, hx⟩ := select_one hs
  have hl' := (isTransversal_length hx).trans hl
  have h := hc xs hx
  match xs with
  | [] | [_] => simp at hl'
  | _ :: _ :: _ =>
    have hb := chain_length h
    simp only [List.length_cons] at hl'
    omega

end BinaryExample

/-- At t = 66 and p = q = 2, exclusion only at length t fails even for the
    unshifted size bound on the full increasing list. -/
theorem direct_bound_counterexample :
    ∃ sg : Signotope3 (2^64), ¬HasThickCup sg 66 1 ∧ ¬HasThickCap sg 66 1 ∧
      (List.finRange (2^64)).Pairwise (· < ·) ∧
      16 * G0_blk 66 1 * C_es 2 2 < (List.finRange (2^64)).length := by
  refine ⟨BinaryExample.binary 64, ?_, ?_, ?_, ?_⟩
  · rintro ⟨ps, hl, hs, hc⟩
    exact BinaryExample.no_chain (k := 64) (v := true) hl hs hc
  · rintro ⟨ps, hl, hs, hc⟩
    exact BinaryExample.no_chain (k := 64) (v := false) hl hs hc
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    rw [List.getElem_finRange, List.getElem_finRange]
    exact hij
  · rw [List.length_finRange]
    decide

/-- The universal direct inequality fails when avoidance is assumed only at t. -/
theorem block_direct_bound_without_targets_false :
    ¬ (∀ {N t p q w : Nat}, 3 ≤ t → 2 ≤ p → 2 ≤ q → p + q ≤ 2 * t → 1 ≤ w →
      ∀ sg : Signotope3 N, ¬HasThickCup sg t w → ¬HasThickCap sg t w →
      ∀ U : List (Fin N), U.Pairwise (· < ·) →
        U.length + 2 * G0_blk t w ≤ 16 * G0_blk t w * C_es p q) := by
  intro bound
  obtain ⟨sg, hc, hn, hs, hlt⟩ := direct_bound_counterexample
  have h := bound (p := 2) (q := 2) (t := 66) (w := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) sg hc hn _ hs
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_add_right _ _) h) hlt

end
end PosFracSignotopes.Block
