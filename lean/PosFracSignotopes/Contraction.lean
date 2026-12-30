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
public import PosFracSignotopes.AdaptiveExits
import all PosFracSignotopes.Signotope
import all PosFracSignotopes.ThickDefs
import all PosFracSignotopes.Crossings
import all PosFracSignotopes.Params
import all PosFracSignotopes.BlockInduction
import all PosFracSignotopes.WeakRanksAndMarks
import all PosFracSignotopes.Targets
import all PosFracSignotopes.AdaptiveExits
public section
namespace PosFracSignotopes
open PosFracSignotopes.Base PosFracSignotopes.Thick PosFracSignotopes.Block

/-!
# Adaptive rank contraction for positive fractions

Adaptive rank contraction bounds for abstract uniform 3-signotopes.
Each step keeps the same ambient signotope and a sorted list of surviving
labels. Its excess is the sum of the two maximal ranks minus t, truncated
at zero. The two secant vertices give a single loss in the excess, while
the exit and flag records bound the number of discarded labels.

The estimates for a run are proved independently of its geometry. The
last section applies them to both widths and rounds the fraction up.
-/

/-! ## From block induction to marked walks -/

section BlockAdapter

variable {N t w p R : Nat} {sg : Signotope3 N} {U : List (Fin N)}
  {bs ps qs : List (List (Fin N))} {e : Fin N → Fin N → Prop}

private inductive RCTrim {N : Nat} : List (List (Fin N)) → List (List (Fin N)) → Prop
  | nil : RCTrim [] []
  | cons {A B ps qs} : A.Sublist B → RCTrim ps qs → RCTrim (A::ps) (B::qs)

private theorem RCTrim.append {as cs : List (List (Fin N))} (h : RCTrim ps qs)
    (g : RCTrim as cs) : RCTrim (ps ++ as) (qs ++ cs) := by
  induction h with
  | nil => exact g
  | cons s _ ih => exact .cons s ih

private theorem RCTrim.rev (h : RCTrim ps qs) : RCTrim ps.reverse qs.reverse := by
  induction h with
  | nil => exact .nil
  | cons s _ ih =>
    rw [List.reverse_cons, List.reverse_cons]
    exact ih.append (.cons s .nil)

private theorem RCTrim.tr (h : RCTrim ps qs) {xs} (g : IsTransversal ps xs) :
    IsTransversal qs xs := by
  induction h generalizing xs with
  | nil => exact g
  | cons s _ ih =>
    cases g with
    | cons m r => exact .cons (s.subset m) (ih r)

private theorem RCTrim.mem (h : RCTrim ps qs) :
    ∀ A ∈ ps, ∃ B ∈ qs, A.Sublist B := by
  induction h with
  | nil => simp
  | cons s _ ih =>
    intro A ha
    rcases List.mem_cons.mp ha with rfl | hm
    · exact ⟨_, List.mem_cons_self, s⟩
    obtain ⟨B,hB,h⟩ := ih A hm
    exact ⟨B, List.mem_cons_of_mem _ hB, h⟩

private theorem RCTrim.idx (h : RCTrim ps qs) (g : PartsInDistinctBlocks bs qs) :
    PartsInDistinctBlocks bs ps := by
  induction h with
  | nil => exact ⟨by simp, .nil⟩
  | cons s r ih =>
    obtain ⟨ha,hq⟩ := List.pairwise_cons.mp g.2
    have hi := ih ⟨fun B hB => g.1 B (List.mem_cons_of_mem _ hB),hq⟩
    constructor
    · intro P hp x hx
      rcases List.mem_cons.mp hp with rfl | hm
      · exact g.1 _ List.mem_cons_self x (s.subset hx)
      exact hi.1 P hm x hx
    · refine List.pairwise_cons.mpr ⟨?_,hi.2⟩
      intro P hp x hx y hy
      obtain ⟨B,hB,h⟩ := r.mem _ hp
      exact ha B hB x (s.subset hx) y (h.subset hy)

private theorem RCTrim.first {v : Bool} {f : Option (Fin N → Fin N → Bool)}
    (h : RCTrim ps qs) (g : FirstEdge v f qs) : FirstEdge v f ps := by
  cases h with
  | nil => trivial
  | cons s r =>
    cases r with
    | nil => trivial
    | cons u _ => exact fun a ha x hx y hy => g a ha x (s.subset hx) y (u.subset hy)

private theorem rc_trim (h : ∀ A ∈ ps, w ≤ A.length) (hl : 2 ≤ ps.length)
    (hb : ∀ X P rs, ps = X :: P :: rs → F_blk t w ≤ X.length ∧ L_blk w ≤ P.length) :
    ∃ qs, RCTrim qs ps ∧ qs.length = ps.length ∧ BoostSizes w (F_blk t w) (L_blk w) qs := by
  match ps with
  | [] | [_] => simp at hl
  | X :: P :: rs =>
    obtain ⟨hx,hp⟩ := hb X P rs rfl
    have hr : RCTrim (rs.map (List.take w)) rs := by
      clear h hl hb
      induction rs with
      | nil => exact .nil
      | cons _ _ ih => exact .cons (List.take_sublist _ _) ih
    refine ⟨_, .cons (List.take_sublist (F_blk t w) X) (.cons (List.take_sublist (L_blk w) P) hr),
      by simp, ?_⟩
    refine ⟨by simp [Nat.min_eq_left hx], by simp [Nat.min_eq_left hp], ?_⟩
    intro A hA
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hA
    simp [Nat.min_eq_left (h B (by simp [hB]))]

private theorem rc_distinct (hb : IsBlockPartition R U bs) (h : PartsInDistinctBlocks bs ps) :
    (∀ A ∈ ps, A ⊆ U) ∧ MarkBlocks.PartsInDistinctBlocks bs ps := by
  constructor
  · rw [← hb.2.2]
    exact fun A ha {_} hx => h.1 A ha _ hx
  · apply h.2.imp
    intro A B hg x hx y hy C hC hxc hyc
    exact Nat.ne_of_lt (hg x hx y hy) (idx_same hb hC hxc hyc)

private theorem rc_indices (hb : IsBlockPartition R U bs) (hs : SeparatedParts ps w)
    (hu : ∀ A ∈ ps, A ⊆ U) (hd : MarkBlocks.PartsInDistinctBlocks bs ps) :
    PartsInDistinctBlocks bs ps := by
  have hsub : ∀ P ∈ ps, ∀ x ∈ P, x ∈ bs.flatten := by
    rw [hb.2.2]; exact fun P hp _ hx => hu P hp hx
  refine ⟨hsub, ?_⟩
  apply List.Pairwise.imp_of_mem _ (List.Pairwise.and hs.2 hd)
  intro A B ha hb' hg x hx y hy
  have mx := hsub A ha x hx
  have my := hsub B hb' y hy
  rcases Nat.lt_trichotomy (bIdx bs x) (bIdx bs y) with h|h|h
  · exact h
  · obtain ⟨C,hC,hx',hy'⟩ := block_same mx my h
    exact False.elim (hg.2 x hx y hy C hC hx' hy')
  · have := block_lt hb my mx h
    have := hg.1 x hx y hy
    omega

open Classical in
private noncomputable def rcEdge (e : Fin N → Fin N → Prop) :=
  some (fun x y => decide (e x y))

private theorem rc_boost_cup (ht : 3 ≤ t) (hw : 1 ≤ w) (hp : 2 ≤ p)
    (hb : IsBlockPartition R U bs) :
    HasBoostedCup sg bs p w (F_blk t w) (L_blk w) (rcEdge e) ↔
    MarkBlocks.HasBoostedCup sg t w p U bs e := by
  classical
  constructor
  · rintro ⟨ps,hl,hd,hs,hb',hc,he⟩
    have hwd := boost_width ht hw hp (by rw [List.length_reverse, hl]) hb'
    have hsep : SeparatedParts ps w :=
      ⟨fun A hA => ⟨hs A hA, hwd A (List.mem_reverse.mpr hA)⟩, boost_sep hb hd⟩
    obtain ⟨hu,hm⟩ := rc_distinct hb hd
    refine ⟨ps,hl,hsep,hu,hm,chain_consec (fun A hA =>
      List.ne_nil_of_length_pos (Nat.le_trans hw (hsep.1 A hA).2)) hc,?_,?_⟩
    · rintro rs A B rfl
      simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
        List.cons_append] at hb'
      exact ⟨Nat.le_of_eq hb'.2.1.symm,Nat.le_of_eq hb'.1.symm⟩
    · rintro A B rs rfl x hx y hy
      exact of_decide_eq_true (he _ rfl x hx y hy)
  · rintro ⟨ps,hl,hs,hu,hm,hc,hb',he⟩
    obtain ⟨rs,hr,hlen,hwid⟩ := rc_trim (t := t) (ps := ps.reverse)
      (fun A ha => (hs.1 A (List.mem_reverse.mp ha)).2) (by rw [List.length_reverse,hl]; exact hp)
      (by
        intro X P as h
        have hh := congrArg List.reverse h
        simp at hh
        exact (hb' as.reverse P X hh).symm)
    have h := hr.rev
    rw [List.reverse_reverse] at h
    refine ⟨rs.reverse, by simp [hlen,hl], h.idx (rc_indices hb hs hu hm), ?_,
      by rwa [List.reverse_reverse], ?_, h.first ?_⟩
    · intro A ha
      obtain ⟨B,hB,s⟩ := h.mem A ha
      exact (hs.1 B hB).1.sublist s
    · intro xs ht'
      exact ⟨(transversal_sorted (h.tr ht') hs.2).1,transversal_consec (h.tr ht') hc⟩
    · match ps with
      | [] | [_] => trivial
      | A::B::as =>
        intro f hf x hx y hy
        cases hf
        exact decide_eq_true (he A B as rfl x hx y hy)

private theorem rc_boost_cap (ht : 3 ≤ t) (hw : 1 ≤ w) (hp : 2 ≤ p)
    (hb : IsBlockPartition R U bs) :
    HasBoostedCap sg bs p w (F_blk t w) (L_blk w) (rcEdge e) ↔
    MarkBlocks.HasBoostedCap sg t w p U bs e := by
  classical
  constructor
  · rintro ⟨ps,hl,hd,hs,hb',hc,he⟩
    have hwd := boost_width ht hw hp hl hb'
    have hsep : SeparatedParts ps w :=
      ⟨fun A hA => ⟨hs A hA, hwd A hA⟩, boost_sep hb hd⟩
    obtain ⟨hu,hm⟩ := rc_distinct hb hd
    refine ⟨ps,hl,hsep,hu,hm,chain_consec (fun A hA =>
      List.ne_nil_of_length_pos (Nat.le_trans hw (hsep.1 A hA).2)) hc,?_,?_⟩
    · rintro A B rs rfl
      exact ⟨Nat.le_of_eq hb'.1.symm,Nat.le_of_eq hb'.2.1.symm⟩
    · rintro rs A B rfl x hx y hy
      simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
        List.cons_append] at he
      exact of_decide_eq_true (he _ rfl y hy x hx)
  · rintro ⟨ps,hl,hs,hu,hm,hc,hb',he⟩
    obtain ⟨rs,h,hlen,hwid⟩ := rc_trim
      (fun A ha => (hs.1 A ha).2) (by rw [hl]; exact hp) hb'
    refine ⟨rs, hlen.trans hl, h.idx (rc_indices hb hs hu hm), ?_, hwid, ?_, h.rev.first ?_⟩
    · intro A ha
      obtain ⟨B,hB,s⟩ := h.mem A ha
      exact (hs.1 B hB).1.sublist s
    · intro xs ht'
      exact ⟨(transversal_sorted (h.tr ht') hs.2).1,transversal_consec (h.tr ht') hc⟩
    · generalize hrev : ps.reverse = us
      match us with
      | [] | [_] => trivial
      | B::A::as =>
        intro f hf y hy x hx
        cases hf
        have hh := congrArg List.reverse hrev
        simp at hh
        exact decide_eq_true (he as.reverse A B hh x hx y hy)

private theorem rc_partition (hb : IsBlockPartition R U bs) :
    MarkBlocks.IsBlockPartition U bs R :=
  ⟨hb.2.2,fun B hB => ⟨(hb.1 B hB).1,(hb.1 B hB).2.2⟩⟩

private theorem blockStepOracle_of_induction {N : Nat} (sg : Signotope3 N) (t w : Nat) :
    BlockStepOracle sg t w := by
  constructor
  intro p q R U bs e ht hw hc hd hp hq hr hu hb hpc hqd
  have b := blocks_of_flatten hu hb.1 hb.2
  obtain ⟨u,v,us,vs,bu,bv,su,sv,_,loss,_,_,h₁,h₂,h₃,h₄⟩ :=
    block_step_eq3 ht hw hr sg hc hd b (rcEdge e) p q ⟨hp,hq⟩
      (fun h => hpc ((rc_boost_cup ht hw (by omega) b).mp h))
      (fun h => hqd ((rc_boost_cap ht hw (by omega) b).mp h))
  exact ⟨u,v,us,vs,su.subset,sv.subset,part_sorted bu,part_sorted bv,rc_partition bu,
    rc_partition bv,fun h => h₁ ((rc_boost_cup ht hw (by omega) bu).mpr h),
    fun h => h₂ ((rc_boost_cap ht hw (by omega) bu).mpr h),
    fun h => h₃ ((rc_boost_cup ht hw (by omega) bv).mpr h),
    fun h => h₄ ((rc_boost_cap ht hw (by omega) bv).mpr h),loss⟩

end BlockAdapter

section MarkBridge
variable {N a b t w : Nat} {sg : Signotope3 N} (T : CrossingOrder sg)
  {amb : List (Fin N)}

private theorem rc_walk_spec (hb : RankBox T amb w a b) :
    AEWalkSpec a b amb (walkPath T amb w a b) := by
  refine ⟨fun _ _ => walkPath_start T, fun _ hx => walkPath_end T hb hx, ?_,
    fun _ hx _ hu => walkPath_padded T hb hx hu⟩
  intro x _ u hu
  exact (walkPath_step T hu).imp_right And.symm

/- A pair stores a gap and its number of east steps. Convert each admissible
   signed displacement z by 2d = gap + z. The running budget accumulates
   the shifted binomial coefficients for exactly these pairs. -/
private def rcMatch {α : Type} (walk : α → Nat → Nat × Nat) (x : α) :
    Nat → List (Nat × Nat) → Prop
  | _, [] => True
  | u, (l,d) :: ms =>
    aeHeight 0 walk (u+l) x - aeHeight 0 walk u x = 2*(d:Int)-l ∧ rcMatch walk x (u+l) ms

private def rcWeight (k : Nat) (ms : List (Nat × Nat)) :=
  (ms.map fun z => choose (z.1+2*k) (z.2+k)).prod

private theorem rc_cells {α : Type} {walk : α → Nat → Nat × Nat}
    {m k u C : Nat} {vs : List Nat} {xs : List α}
    (hv : aeValid m u vs) (hend : (u::vs).getLast? = some m)
    (h : ∀ ms : List (Nat × Nat), ms.length = vs.length →
      (∀ z ∈ ms, 1 ≤ z.1 ∧ z.2 ≤ z.1) → u + (ms.map Prod.fst).sum = m →
      ∀ ys : List α, ys.Sublist xs → (∀ x ∈ ys, rcMatch walk x u ms) →
        ys.length ≤ C * rcWeight k ms) :
    aeMarkCells walk (2*k) u vs xs C := by
  induction vs generalizing u C xs with
  | nil =>
    simp only [List.getLast?_singleton, Option.some.injEq] at hend
    simpa [rcWeight, aeMarkCells] using
      h [] rfl (by simp) (by simp [hend]) xs (List.Sublist.refl _) (by simp [rcMatch])
  | cons v vs ih =>
    rw [aeValid] at hv
    rw [List.getLast?_cons_cons] at hend
    rw [aeMarkCells]
    intro z hz hp
    let d := ((↑(v-u : Nat) : Int) + z).toNat / 2
    have hd : d ≤ v-u := by unfold d; omega
    have he : z = 2*(d:Int) - (v-u : Nat) := by unfold d; omega
    have hk : ((↑(v-u+2*k : Nat) : Int) + z).toNat / 2 = d+k := by omega
    rw [hk]
    apply ih hv.2 hend
    intro ms hl hm hsum ys hys hmatch
    have h' : ∀ x ∈ ys, rcMatch walk x u ((v-u,d)::ms) := by
      intro x hx
      rw [rcMatch, Nat.add_sub_of_le (Nat.le_of_lt hv.1), ← he]
      exact ⟨of_decide_eq_true (List.mem_filter.mp (hys.subset hx)).2, hmatch x hx⟩
    have hh := h ((v-u,d)::ms) (by simp [hl]) (by
      intro p hmem
      rcases List.mem_cons.mp hmem with rfl | hh
      · exact ⟨by omega, hd⟩
      · exact hm p hh) (by simp only [List.map_cons,List.sum_cons]; omega)
      ys (hys.trans List.filter_sublist) h'
    simpa only [rcWeight,List.map_cons,List.prod_cons,Nat.mul_assoc] using hh

private theorem rc_mark_bound {α : Type} {walk : α → Nat → Nat × Nat}
    {m k P A0 : Nat} {labels : List α}
    (h : ∀ ms : List (Nat × Nat), 1 ≤ ms.length →
      (∀ z ∈ ms, 1 ≤ z.1 ∧ z.2 ≤ z.1) → (ms.map Prod.fst).sum = m →
      ∀ ys : List α, ys.Sublist labels → (∀ x ∈ ys, rcMatch walk x 0 ms) →
        ys.length ≤ P * 2^(A0 * ms.length) * rcWeight k ms) :
    AEMarkBound labels walk P A0 (2*k) m := by
  intro vs hv hend
  have hn : vs ≠ [] := by rintro rfl; simp at hend
  apply rc_cells hv ((List.getLast?_cons_of_ne_nil hn).trans hend)
  intro ms hl hms hs
  rw [← hl]
  exact h ms (hl.symm ▸ List.length_pos_iff.mpr hn) hms (by simpa using hs)

private def rcSteps (ms : List (Nat × Nat)) := ms.map fun z => (z.2, z.1-z.2)

private theorem rc_steps_end {α : Type} {labels : List α} {walk : α → Nat → Nat × Nat}
    (hw : AEWalkSpec a b labels walk) {x : α} (hx : x ∈ labels) (pre post : List (Nat × Nat))
    (hv : ∀ z ∈ pre, z.2 ≤ z.1) (u : Nat) (hu : u + (pre.map Prod.fst).sum ≤ a+b)
    (hm : rcMatch walk x u (pre ++ post)) :
    (walk x (u+(pre.map Prod.fst).sum)).1 = (walk x u).1 + ((rcSteps pre).map Prod.fst).sum ∧
    (walk x (u+(pre.map Prod.fst).sum)).2 + ((rcSteps pre).map Prod.snd).sum = (walk x u).2 := by
  induction pre generalizing u with
  | nil => simp [rcSteps]
  | cons z pre ih =>
    rcases z with ⟨l,d⟩
    simp only [List.cons_append, rcMatch] at hm
    simp only [List.map_cons,List.sum_cons,← Nat.add_assoc] at hu
    have h := ih (fun z hz => hv z (List.mem_cons_of_mem _ hz)) (u+l) hu hm.2
    have hd : d ≤ l := hv _ List.mem_cons_self
    have hc := ae_time hw hx (u := u+l) (by omega)
    have hc' := ae_time hw hx (u := u) (by omega)
    have he := hm.1
    unfold aeHeight at he
    simp only [rcSteps,List.map_cons,List.sum_cons,← Nat.add_assoc] at h ⊢
    omega

private theorem rc_thick_marks (ht : 3 ≤ t) (hw : 1 ≤ w) (hc : ¬HasThickCup sg t w)
    (hd : ¬HasThickCap sg t w) (ho : amb.Pairwise (· < ·)) (box : RankBox T amb w a b)
    (ha : a < t) (hb : b < t) :
    AEMarkBound amb (walkPath T amb w a b) (G0_blk t w) 100 6 (a+b) := by
  apply rc_mark_bound (k := 3)
  intro ms hne hv hs Z hZ hm
  by_cases hz : Z = []
  · simp [hz]
  have spec := rc_walk_spec T box
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hz
  have hx' := hZ.subset hx
  have htot := rc_steps_end spec hx' ms [] (fun z h => (hv z h).2) 0 (by omega)
    (by simpa using hm x hx)
  rw [Nat.zero_add,hs,walkPath_end T box hx',walkPath_start] at htot
  have hpos : ∀ z ∈ rcSteps ms, 1 ≤ z.1 + z.2 := by
    intro z hm
    obtain ⟨⟨l,d⟩,hl,rfl⟩ := List.mem_map.mp hm
    have := hv _ hl
    dsimp at *
    omega
  have hvisit : ∀ y ∈ Z, visitsMarks T amb w a b y (rcSteps ms) := by
    intro y hy pre post he
    have hy' := hZ.subset hy
    obtain ⟨p,q,rfl,hp,hq⟩ := List.map_eq_append_iff.mp he
    have hsum : (p.map Prod.fst).sum ≤ a+b := by
      simp only [List.map_append,List.sum_append] at hs
      omega
    have h := rc_steps_end spec hy' p q (fun z hz => (hv z (List.mem_append_left _ hz)).2)
      0 (by omega) (hm _ hy)
    rw [Nat.zero_add,walkPath_start] at h
    refine ⟨_,hsum,Prod.ext ?_ ?_⟩
    · rw [← hp]
      exact h.1.trans (Nat.zero_add _)
    · rw [← hp]
      exact Nat.eq_sub_of_add_eq h.2
  have H := common_mark_lemma_eq7 (blockStepOracle_of_induction sg t w) T ht hw hc hd ho box
    (by omega) (by omega) (rcSteps ms) hne
    (by simp [rcSteps]) hpos (by simpa using htot.1.symm) (by simpa using htot.2)
    (Z := Z) (ho.sublist hZ) hZ.subset hvisit
  have heq : ((rcSteps ms).map (fun (d,e) => choose (d+e+6) (d+3))).prod =
      rcWeight 3 ms := by
    unfold rcWeight rcSteps
    rw [List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro z hz
    simp only [Function.comp_apply, Nat.add_sub_of_le (hv z hz).2, show 2*3 = 6 by rfl]
  rwa [heq] at H

end MarkBridge

private theorem splitLength {α : Type} (xs : List α) (f : α → Bool) :
    xs.length = (xs.filter f).length + (xs.filter fun x => !(f x)).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : f x <;> simp [h] <;> omega

namespace OrdMarks

variable {α : Type} {a b : Nat} {labels : List α} {walk : α → Nat → Nat × Nat}
    {xs : List α} {u l d K : Nat}

private def Common (walk : α → Nat → Nat × Nat) (xs : List α) (u : Nat) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ xs, ∀ i ≤ u, aeHeight 0 walk i x = aeHeight 0 walk i y

private theorem extend {ys : List α} (h : Common walk xs u) (hy : ys.Sublist xs)
    {s : Int} (he : ∀ x ∈ ys, aeHeight 0 walk (u+1) x = aeHeight 0 walk u x + s) :
    Common walk ys (u+1) := by
  intro x hx y hy' i hi
  by_cases h' : i = u+1
  · rw [h', he x hx, he y hy', h x (hy.subset hx) y (hy.subset hy') u (Nat.le_refl _)]
  · exact h x (hy.subset hx) y (hy.subset hy') i (by omega)

/-- Each extra segment branches by Pascal's rule once for each step.
A fixed complete segment leaves at most K choices for the rest of the path. -/
private theorem segment (spec : AEWalkSpec a b labels walk)
    (hs : xs.Sublist labels) (hu : u+l ≤ a+b) (hc : Common walk xs u)
    (hstep : ∀ x ∈ xs, aeHeight 0 walk (u+l) x - aeHeight 0 walk u x = 2*(d:Int)-l)
    (hk : ∀ ys : List α, ys.Sublist xs → Common walk ys (u+l) → ys.length ≤ K) :
    xs.length ≤ choose l d * K := by
  induction l generalizing xs u d with
  | zero =>
    by_cases h : xs = []
    · simp [h]
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil xs h
    have := hstep x hx
    have hd : d = 0 := by simp only [Nat.add_zero] at this; omega
    rw [hd, choose_zero_right, Nat.one_mul]
    exact hk _ (List.Sublist.refl _) hc
  | succ l ih =>
    let f := fun x => decide (aeHeight 0 walk (u+1) x = aeHeight 0 walk u x + 1)
    let E := xs.filter f
    let S := xs.filter fun x => !(f x)
    have he : E.Sublist xs := List.filter_sublist
    have hd : S.Sublist xs := List.filter_sublist
    have hE : ∀ x ∈ E, aeHeight 0 walk (u+1) x = aeHeight 0 walk u x + 1 :=
      fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
    have hS : ∀ x ∈ S, aeHeight 0 walk (u+1) x = aeHeight 0 walk u x + (-1) := by
      intro x hx
      have hn : ¬aeHeight 0 walk (u+1) x = aeHeight 0 walk u x + 1 := by
        simpa [f] using (List.mem_filter.mp hx).2
      unfold aeHeight at hn ⊢
      rcases spec.step_unit x (hs.subset (hd.subset hx)) u (by omega) with h|⟨h, _⟩ <;>
        rw [h] at hn ⊢ <;> omega
    have eq : u+1+l = u+(l+1) := by omega
    have h₁ : S.length ≤ choose l d * K := by
      apply ih (hd.trans hs) (by omega) (extend hc hd hS)
      · intro x hx
        rw [eq]
        have := hstep x (hd.subset hx)
        have := hS x hx
        omega
      · intro ys hy h
        rw [eq] at h
        exact hk ys (hy.trans hd) h
    have hlen : xs.length = E.length + S.length := splitLength xs f
    cases d with
    | zero =>
      have hnil : E = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro x hx
        have h₁' := hstep x (he.subset hx)
        have h₂' := hE x hx
        have h₃' := ae_lip spec (hs.subset (he.subset hx)) (show u+1 ≤ u+(l+1) by omega) hu
        unfold aeHeight at h₁' h₂' h₃'
        omega
      rw [hlen, hnil, List.length_nil, Nat.zero_add, choose_zero_right]
      rwa [choose_zero_right] at h₁
    | succ d =>
      have h₂ : E.length ≤ choose l d * K := by
        apply ih (he.trans hs) (by omega) (extend hc he hE)
        · intro x hx
          rw [eq]
          have := hstep x (he.subset hx)
          have := hE x hx
          omega
        · intro ys hy h
          rw [eq] at h
          exact hk ys (hy.trans he) h
      rw [hlen, choose, Nat.add_mul]
      exact Nat.add_le_add h₂ h₁

private theorem marked (spec : AEWalkSpec a b labels walk)
    (hinj : ∀ x ∈ labels, ∀ y ∈ labels, walk x = walk y → x = y)
    (ho : labels.Nodup) (ms : List (Nat × Nat)) (hs : xs.Sublist labels)
    (hu : u + (ms.map Prod.fst).sum = a+b) (hc : Common walk xs u)
    (hm : ∀ x ∈ xs, rcMatch walk x u ms) :
    xs.length ≤ rcWeight 0 ms := by
  induction ms generalizing xs u with
  | nil =>
    simp only [List.map_nil, List.sum_nil, Nat.add_zero] at hu
    subst u
    have huniq : ∀ x ∈ xs, ∀ y ∈ xs, x = y := by
      intro x hx y hy
      apply hinj x (hs.subset hx) y (hs.subset hy)
      funext i
      by_cases hi : i ≤ a+b
      · have hxy := hc x hx y hy i hi
        have h₁ := ae_time spec (hs.subset hx) hi
        have h₂ := ae_time spec (hs.subset hy) hi
        unfold aeHeight at hxy
        apply Prod.ext <;> omega
      · rw [spec.pad_const x (hs.subset hx) i (by omega),
          spec.pad_const y (hs.subset hy) i (by omega)]
    cases xs with
    | nil => simp
    | cons x xs =>
      have hnil : xs = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro y hy
        have he := huniq x List.mem_cons_self y (List.mem_cons_of_mem _ hy)
        exact (List.nodup_cons.mp (ho.sublist hs)).1 (he ▸ hy)
      simp [hnil, rcWeight]
  | cons z ms ih =>
    rcases z with ⟨l, d⟩
    simp only [List.map_cons, List.sum_cons, ← Nat.add_assoc] at hu
    simp only [rcMatch] at hm
    rw [show rcWeight 0 ((l,d)::ms) = choose l d * rcWeight 0 ms by simp [rcWeight]]
    exact segment spec hs (by omega) hc (fun x hx => (hm x hx).1)
      (fun ys hy hc' => ih (hy.trans hs) hu hc' (fun x hx => (hm x (hy.subset hx)).2))

end OrdMarks

private theorem rc_choose_pow (n d : Nat) : choose n d ≤ 2^n := by
  induction n generalizing d with
  | zero => cases d <;> simp [choose]
  | succ n ih =>
    cases d with
    | zero => rw [choose_zero_right]; exact Nat.one_le_two_pow
    | succ d =>
      rw [choose,Nat.pow_succ,Nat.mul_two]
      exact Nat.add_le_add (ih d) (ih (d+1))

open OrdMarks in
private theorem rc_ord_marks {N a b : Nat} {sg : Signotope3 N} (T : CrossingOrder sg)
    {amb : List (Fin N)} (ho : amb.Pairwise (· < ·)) (box : RankBox T amb 1 a b)
    (spec : AEWalkSpec a b amb (walkPath T amb 1 a b)) :
    AEMarkBound amb (walkPath T amb 1 a b) 1 0 0 (a+b) ∧ amb.length ≤ 2^(a+b) := by
  let walk := walkPath T amb 1 a b
  have hn : amb.Nodup := ho.imp (fun h => Fin.ne_of_lt h)
  have hinj : ∀ x ∈ amb, ∀ y ∈ amb, walk x = walk y → x = y := by
    intro x hx y hy he
    by_cases h : x = y
    · exact h
    rcases Fin.lt_or_lt_of_ne h with hxy|hyx
    · exact (walkPath_ne_w1 T box hx hy hxy he).elim
    · exact (walkPath_ne_w1 T box hy hx hyx he.symm).elim
  have hstart : ∀ xs : List (Fin N), xs.Sublist amb → Common walk xs 0 := by
    intro xs hs x hx y hy i hi
    have h : i = 0 := by omega
    unfold aeHeight walk
    rw [h, spec.start_eq x (hs.subset hx), spec.start_eq y (hs.subset hy)]
  constructor
  · apply rc_mark_bound (k := 0)
    intro ms _ _ hsum xs hs hmatch
    simp only [Nat.zero_mul, Nat.pow_zero, Nat.one_mul]
    exact marked spec hinj hn ms hs (by simpa using hsum) (hstart _ hs) hmatch
  · have hmatch : ∀ x ∈ amb, rcMatch walk x 0 [(a+b,a)] := by
      intro x hx
      simp only [walk, rcMatch, aeHeight, Nat.zero_add, spec.start_eq x hx, spec.end_eq x hx,
        and_true]
      omega
    have h := marked spec hinj hn [(a+b,a)] (List.Sublist.refl amb) (by simp)
      (hstart _ (List.Sublist.refl amb)) hmatch
    simp [rcWeight] at h
    exact Nat.le_trans h (rc_choose_pow (a+b) a)

namespace AEScale

/-! ## Parameters for the energy and flag estimates

The finite and large ranges use different choices of c, h and L.
For each row the exit limit is at most k+B, where
10 k² E ≤ C t. This separates the square root from the rounding cost.
-/

private def c (large thick : Bool) : Nat :=
  if large then (if thick then 112 else 48) else (if thick then 256 else 100)

private def L (large thick : Bool) : Nat := if large then 2048 else if thick then 40 else 20

private def A (thick : Bool) : Nat := if thick then 114 else 4

private def h (large : Bool) (E : Nat) : Nat := if large then 19*E/100 else E/10

private def B (large : Bool) : Nat := if large then 12 else 1

private def C (large : Bool) : Nat := if large then 1112 else 9000

/- The local estimates use v = floor(t^(1/3)) + 1, so t < v³. -/
private def base (large thick : Bool) : Nat :=
  if large then 2^40 else if thick then 16 else 10

/-- The two finite thresholds are 16³ and 10³. Below either threshold
    the cube root u is below the corresponding base, so v = u+1 is at
    most that base. No execution is possible and the initial excess
    already satisfies the desired bound. -/
private theorem small_range {thick : Bool} {t v : Nat} (ht : 3 ≤ t)
    (hu : t < v*v*v) (hv : v ≤ base false thick) :
    t < c false thick*v ∧ t-2 ≤ 1024*(v-1) := by
  have hb : base false thick * base false thick = c false thick := by cases thick <;> decide
  have hs : t < c false thick*v := Nat.lt_of_lt_of_le hu
    (Nat.mul_le_mul_right v (Nat.le_trans (Nat.mul_self_le_mul_self hv) (Nat.le_of_eq hb)))
  have hp : 2 ≤ v := by
    apply Nat.le_of_not_gt
    intro hn
    have h : v ≤ 1 := by omega
    have := Nat.mul_le_mul (Nat.mul_self_le_mul_self h) h
    omega
  exact ⟨hs, by cases thick <;> simp [c] at hs <;> omega⟩

private theorem base_lt {large thick : Bool} {t E v : Nat} (ht : 3 ≤ t)
    (hu : t < v*v*v) (hlg : large = true → 2^120 ≤ t)
    (he : E ≤ t) (hcut : c large thick*v ≤ E) : base large thick < v := by
  cases large with
  | false =>
    apply Nat.lt_of_not_ge
    intro hle
    exact Nat.not_le_of_lt (small_range ht hu hle).1 (Nat.le_trans hcut he)
  | true =>
    apply Nat.lt_of_not_ge
    intro hle
    have hb := Nat.mul_le_mul (Nat.mul_self_le_mul_self hle) hle
    have heq : base true thick * base true thick * base true thick = 2^120 := by
      change 2^40 * 2^40 * 2^40 = 2^120
      rw [← Nat.pow_add, ← Nat.pow_add]
    rw [heq] at hb
    exact Nat.not_le_of_lt hu (Nat.le_trans hb (hlg rfl))

private theorem log_of_cube {t v : Nat} (ht : 3 ≤ t) (hu : t < v*v*v) :
    ceilLog2 (2*t+1) ≤ 3*ceilLog2 v + 1 := by
  have hv := (ceilLog2_spec v).1
  have h : 2*t+1 ≤ 2^(3*ceilLog2 v + 1) := by
    rw [Nat.pow_succ, Nat.mul_comm 3, Nat.pow_mul, Nat.pow_succ _ 2, Nat.pow_two]
    have := Nat.mul_le_mul (Nat.mul_self_le_mul_self hv) hv
    omega
  apply Nat.le_of_not_gt
  intro hlt
  have le : 2^(3*ceilLog2 v + 1) ≤ 2^(ceilLog2 (2*t+1) - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.not_le_of_lt ((ceilLog2_spec _).2 (by omega)) (Nat.le_trans h le)

/-- A linear bound valid from the first dyadic range used in each estimate. -/
private theorem log_linear {r d b : Nat} (hr : b+1 ≤ r)
    (hd : d * (3*(b+1)+1) ≤ 2^b) : d * (3*r+1) ≤ 2^(r-1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  induction j with
  | zero => simpa using hd
  | succ j ih =>
    rw [show b+1+j.succ - 1 = (b+1+j-1)+1 by omega, Nat.pow_succ]
    apply Nat.le_trans _ (Nat.mul_le_mul_right 2 ih)
    rw [Nat.mul_assoc d]
    exact Nat.mul_le_mul_left _ (by omega)

private theorem bound_log {large thick : Bool} {t v : Nat}
    (ht : 3 ≤ t) (hu : t < v*v*v) (hv : base large thick < v) :
    if large then 128*ceilLog2 (2*t+1) ≤ v else ceilLog2 (2*t+1) ≤ v+2 := by
  have h₁ := log_of_cube ht hu
  have h₂ : 2^(ceilLog2 v - 1) < v := (ceilLog2_spec v).2 (by
    have : 10 ≤ base large thick := by cases large <;> cases thick <;> decide
    omega)
  cases large with
  | false =>
    change ceilLog2 (2*t+1) ≤ v+2
    have : 10 ≤ base false thick := by cases thick <;> decide
    by_cases h : 4+1 ≤ ceilLog2 v
    · have := log_linear (d := 1) h (by decide)
      omega
    omega
  | true =>
    change 128*ceilLog2 (2*t+1) ≤ v
    have h : 39+1 ≤ ceilLog2 v := by
      apply Nat.le_of_not_gt
      intro hlt
      have hle : 2^ceilLog2 v ≤ 2^40 := Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.not_le_of_lt hv (Nat.le_trans (ceilLog2_spec v).1 hle)
    have := log_linear (d := 128) h (by decide)
    omega

private theorem flag_ineq {R X l d z : Nat}
    (hd : 0 < d) (hu : R ≤ d*(R-3*z)) (hb : 8*d*d*X ≤ 5*l*R) :
    8*R*X ≤ 5*l*(R-3*z)*(R-3*z) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hd hd)
  calc
    d*d*(8*R*X) = 8*d*d*X*R := by ac_rfl
    _ ≤ 5*l*R*R := Nat.mul_le_mul_right _ hb
    _ ≤ 5*l*(d*(R-3*z))*(d*(R-3*z)) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hu) hu
    _ = _ := by ac_rfl

/-- Check (F) using 2(R-3h) ≥ R or 20(R-3h) ≥ R, respectively. -/
private theorem flags {large thick : Bool} {t v E : Nat}
    (ht : 3 ≤ t) (hu : t < v*v*v) (hv : base large thick < v)
    (hcut : c large thick*v ≤ E) :
    let R := (3*E+4)/5
    8*R*(E+A thick*(2*L large thick+1)+2*L large thick*ceilLog2 (2*t+1)+3) ≤
      5*L large thick*(R-3*h large E)*(R-3*h large E) := by
  have hlog := bound_log ht hu hv
  let d := if large then 20 else 2
  apply flag_ineq (d := d) (by cases large <;> decide)
  · cases large <;> simp [h, d] <;> omega
  · cases large <;> cases thick <;>
      simp [L, A, c, d, base] at hlog hv hcut ⊢ <;> omega

private def slope (large thick : Bool) : Nat :=
  if large then (if thick then 5 else 8) else (if thick then 10 else 15)

private theorem k_upper {large thick : Bool} {t v E k : Nat} (he : 0 < E)
    (hu : t < v*v*v) (hcut : c large thick*v ≤ E) (hk : 10*k*k*E ≤ C large*t) :
    5*k ≤ slope large thick*v := by
  let d := slope large thick
  have hh : 25*C large ≤ 10*d*d*c large thick := by cases large <;> cases thick <;> decide
  apply Nat.mul_self_le_mul_self_iff.mp
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 10) he)
  calc
    10*E*(5*k*(5*k)) = 25*(10*k*k*E) := by change _ = (5*5)*_; ac_rfl
    _ ≤ 25*(C large*t) := Nat.mul_le_mul_left 25 hk
    _ = 25*C large*t := (Nat.mul_assoc _ _ _).symm
    _ ≤ 10*d*d*c large thick*(v*v*v) := Nat.mul_le_mul hh (Nat.le_of_lt hu)
    _ = 10*(c large thick*v)*(d*v*(d*v)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcut)

/-- Check (E) with the integer slope upper bounds for each row. -/
private theorem energy {large thick : Bool} {t v E k : Nat} (he : 0 < E)
    (hu : t < v*v*v) (hv : base large thick < v)
    (hcut : c large thick*v ≤ E) (hk : 10*k*k*E ≤ C large*t) :
    17*(E+(A thick+26+4)*(k+B large)+128) < 40*E := by
  have hs := k_upper he hu hcut hk
  have hv' : (if large then 1000 else 10) < v := Nat.lt_of_le_of_lt
    (by cases large <;> cases thick <;> decide) hv
  clear hv
  cases large <;> cases thick <;>
    simp [slope, c, B, A] at hs hcut hv' ⊢ <;> omega

private theorem integer_root {E : Nat} (he : 0 < E) (n : Nat) :
    ∃ k : Nat, 10*k*k*E ≤ n ∧ n ≤ 10*(k+1)*(k+1)*E := by
  let k := isqrt (n/(10*E))
  have hd := Nat.mul_pos (by decide : 0 < 10) he
  obtain ⟨h₁,h₂⟩ := isqrt_spec (n/(10*E))
  refine ⟨k, ?_, ?_⟩
  · rw [show 10*k*k*E = k*k*(10*E) by ac_rfl]
    exact (Nat.le_div_iff_mul_le hd).mp h₁
  · rw [show 10*(k+1)*(k+1)*E = (k+1)*(k+1)*(10*E) by ac_rfl]
    exact Nat.le_of_lt ((Nat.div_lt_iff_lt_mul hd).mp h₂)

/-- It suffices to round up once for the finite constants. In the large
    range a further 11 units pay for the E in m = t + E. -/
private theorem k_lower {large : Bool} {t E k : Nat} (he : E ≤ t)
    (hk : C large*t ≤ 10*(k+1)*(k+1)*E) :
    C large*(t+E) ≤ (if large then 10 else 20)*(k+B large)*(k+B large)*E := by
  cases large with
  | false =>
    change 9000*(t+E) ≤ 20*(k+1)*(k+1)*E
    change 9000*t ≤ 10*(k+1)*(k+1)*E at hk
    rw [Nat.mul_assoc 20, Nat.mul_assoc 20]
    rw [Nat.mul_assoc 10, Nat.mul_assoc 10] at hk
    omega
  | true =>
    change 1112*(t+E) ≤ 10*(k+12)*(k+12)*E
    change 1112*t ≤ 10*(k+1)*(k+1)*E at hk
    have ha : 10*(k+1)*(k+1)+1112 ≤ 10*(k+12)*(k+12) := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc]
      omega
    apply Nat.le_trans _ (Nat.mul_le_mul_right E ha)
    rw [Nat.add_mul, Nat.mul_add]
    exact Nat.add_le_add_right hk _

private theorem exit_bound {large : Bool} {t E k : Nat} (he : E ≤ t)
    (hee : 1000 ≤ E) (heg : large = true → 10000 ≤ E)
    (hk : C large*t ≤ 10*(k+1)*(k+1)*E) :
    4*(t+E)*E ≤ h large E*h large E*(k+B large)*(k+B large) := by
  let r := if large then 10 else 20
  let g := if large then 1899 else 990
  let K := k + B large
  have hr : 0 < r := by cases large <;> decide
  have hg : g*E ≤ 10000*h large E := by cases large <;> simp [h, g] at heg ⊢ <;> omega
  have hh : 4*r*10000*10000 ≤ g*g*C large := by cases large <;> decide
  have hm : C large*(t+E) ≤ r*K*K*E := k_lower he hk
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.mul_pos hr
    (by decide : 0 < 10000)) (by decide : 0 < 10000))
  calc
    r*10000*10000*(4*(t+E)*E) = 4*r*10000*10000*(t+E)*E := by ac_rfl
    _ ≤ g*g*C large*(t+E)*E := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hh)
    _ = g*g*(C large*(t+E))*E := by ac_rfl
    _ ≤ g*g*(r*K*K*E)*E := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm)
    _ = r*(g*E*(g*E))*K*K := by ac_rfl
    _ ≤ r*(10000*h large E*(10000*h large E))*K*K :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.mul_self_le_mul_self hg)))
    _ = _ := by unfold K; ac_rfl

/-- Local execution parameters. The integer variable k carries the square
    bound used for summation. The exit limit can be taken at most k+B. -/
private theorem scale {large thick : Bool} {t E : Nat} (ht : 3 ≤ t)
    (hlg : large = true → 2^120 ≤ t) (he : E ≤ t)
    (hcut : c large thick * (PosFracSignotopes.Block.cubeRootFloor t + 1) ≤ E) :
    1000 ≤ E ∧ ∃ k : Nat, 10*k*k*E ≤ C large*t ∧
      1 ≤ h large E ∧ 3*h large E < (3*E+4)/5 ∧ 1 ≤ k+B large ∧
      4*(t+E)*E ≤ h large E*h large E*(k+B large)*(k+B large) ∧
      17*(E+(A thick+26+4)*(k+B large)+128) < 40*E ∧
      (let R := (3*E+4)/5
       8*R*(E+A thick*(2*L large thick+1)+2*L large thick*ceilLog2 (2*t+1)+3) ≤
        5*L large thick*(R-3*h large E)*(R-3*h large E)) := by
  have hu := (PosFracSignotopes.Block.cubeRootFloor_spec t).2
  have hv := base_lt ht hu hlg he hcut
  have hee : 1000 ≤ E ∧ (large = true → 10000 ≤ E) := by
    cases large <;> cases thick <;> simp [base, c] at hv hcut ⊢ <;> omega
  have hp : 0 < E := Nat.lt_of_lt_of_le (by decide) hee.1
  obtain ⟨k, hk, hk'⟩ := integer_root hp (C large*t)
  refine ⟨hee.1, k, hk, ?_, ?_, ?_, exit_bound he hee.1 hee.2 hk',
    energy hp hu hv hcut hk, flags ht hu hv hcut⟩
  · cases large <;> simp [h] <;> omega
  · cases large <;> simp [h] <;> omega
  · cases large <;> simp [B] <;> omega

end AEScale

/-! ## Integer cost of a contraction and of a full run -/

namespace AECost

open AEScale

/-- The constant term in a step includes the bounded part B of K. -/
private def fee (large thick : Bool) (g : Nat) : Nat :=
  6*B large + (36+2*L large thick)*(g+3)

private def coeff (large thick : Bool) : Nat :=
  if large then (if thick then 172 else 140) else 1024

private def terminalBits (thick : Bool) : Nat := if thick then 7 else 0

/-- Use the least K satisfying the squared exit threshold. The upper
    estimate n supplied by the parameter calculation is used to sum K. -/
private theorem least_exits {x d n : Nat} (hx : 0 < x) (hn : x ≤ d*n*n) :
    ∃ K, 1 ≤ K ∧ K ≤ n ∧ x ≤ d*K*K ∧ d*(K-1)*(K-1) < x := by
  induction n with
  | zero => rw [Nat.mul_zero] at hn; omega
  | succ n ih =>
    by_cases h : x ≤ d*n*n
    · obtain ⟨K,hp,hle,hs,hlt⟩ := ih h
      exact ⟨K,hp,Nat.le_succ_of_le hle,hs,hlt⟩
    · exact ⟨n+1,Nat.succ_pos _,Nat.le_refl _,hn,Nat.lt_of_not_ge h⟩

/-- In (J) the split costs two bits and each anchor extraction has
    polynomial loss at most (2t)^15 on each side. -/
private theorem step_loss (t K L : Nat) :
    2 * 2^(6*K+1 + 2*L*(ceilLog2 t+3)) * (3 * ((2*t)^30 * (t*t))) ≤
      2^(6*K+(36+2*L)*(ceilLog2 t+3)) := by
  let g := ceilLog2 t
  have ht : t ≤ 2^g := (ceilLog2_spec _).1
  have htwo : 2*t ≤ 2^(1+g) := by
    rw [Nat.pow_add, Nat.pow_one]
    exact Nat.mul_le_mul_left _ ht
  have h : 3 * ((2*t)^30 * (t*t)) ≤ 2^(2+((1+g)*30+(g+g))) := by
    rw [Nat.pow_add 2 2, Nat.pow_add 2 (_*30), Nat.pow_mul, Nat.pow_add 2 g]
    exact Nat.mul_le_mul (by decide)
      (Nat.mul_le_mul (Nat.pow_le_pow_left htwo _) (Nat.mul_self_le_mul_self ht))
  apply Nat.le_trans (Nat.mul_le_mul_left _ h)
  rw [← Nat.pow_succ', ← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.add_mul 36]
  unfold g
  omega

private theorem log_min {t g : Nat} (ht : 3 ≤ t) (h : t ≤ 2^g) : ceilLog2 t ≤ g := by
  apply Nat.le_of_not_gt
  intro hn
  have h₁ := (ceilLog2_spec t).2 (by omega)
  have h₂ : 2^g ≤ 2^(ceilLog2 t-1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Cancel the threshold's factor u+1 against the cubic upper bound
    on t to obtain a test for the number of executed steps. -/
private theorem length_test {u k c : Nat}
    (hg : 100^(k-1)*c < 81^(k-1)*((u+1)*(u+1)))
    {d : Nat} (h : 81^d*((u+1)*(u+1)) ≤ 100^d*c) : k ≤ d := by
  apply Nat.le_of_not_gt
  intro hn
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show d ≤ k-1 by omega)
  apply Nat.not_le_of_lt hg
  rw [hj, Nat.pow_add, Nat.pow_add]
  calc
    _ = (81^d*((u+1)*(u+1)))*81^j := by ac_rfl
    _ ≤ (100^d*c)*100^j := Nat.mul_le_mul h (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by ac_rfl

private theorem fee_mono {large thick : Bool} {x y : Nat} (h : x ≤ y) :
    fee large thick x ≤ fee large thick y :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right h _)) _

/-- A finite interval of possible cube roots is certified by two powers.
    d bounds the number of steps and g bounds the binary logarithm. -/
private theorem interval_fee {t u k : Nat} {thick : Bool}
    (ht : 3 ≤ t) (hc : t < (u+1)*(u+1)*(u+1))
    (hg : 100^(k-1)*c false thick < 81^(k-1)*((u+1)*(u+1)))
    (V d g : Nat) (hu : u < V)
    (hd : 81^d*(V*V) ≤ 100^d*c false thick) (hl : V*V*V ≤ 2^g) :
    k*fee false thick (ceilLog2 t) ≤ d*fee false thick g := by
  have h := Nat.mul_self_le_mul_self (show u+1 ≤ V from hu)
  have hk := length_test hg (Nat.le_trans (Nat.mul_le_mul_left _ h) hd)
  have hb := Nat.le_trans (Nat.le_of_lt hc) (Nat.le_trans (Nat.mul_le_mul h hu) hl)
  exact Nat.mul_le_mul hk (fee_mono (log_min ht hb))

/-- The rows give the two endpoints, the step count and the log bound.
    All three inequalities on each row are checked as natural numbers. -/
private theorem finite_fee {t u k : Nat} {thick : Bool}
    (ht : 3 ≤ t) (hc : t < (u+1)*(u+1)*(u+1))
    (hu : u < 512) (hs : c false thick < (u+1)*(u+1))
    (hg : 100^(k-1)*c false thick < 81^(k-1)*((u+1)*(u+1))) :
    k*fee false thick (ceilLog2 t) + (if thick then 400 else 300) ≤
      (if thick then 655 else 744)*u := by
  have row (lo hi d g : Nat) (hlo : lo ≤ u) (hhi : u < hi)
      (cert : 81^d*(hi*hi) ≤ 100^d*c false thick ∧ hi*hi*hi ≤ 2^g ∧
        d*fee false thick g + (if thick then 400 else 300) ≤ (if thick then 655 else 744)*lo) :
      k*fee false thick (ceilLog2 t) + (if thick then 400 else 300) ≤
        (if thick then 655 else 744)*u := by
    have h := interval_fee ht hc hg hi d g hhi cert.1 cert.2.1
    exact Nat.le_trans (Nat.add_le_add_right h _)
      (Nat.le_trans cert.2.2 (Nat.mul_le_mul_left _ hlo))
  cases thick
  · have hu₀ : 10 ≤ u := by
      apply Nat.le_of_not_gt
      intro h
      exact Nat.not_le_of_lt hs (Nat.mul_self_le_mul_self (show u+1 ≤ 10 by omega))
    by_cases h : u < 16
    · exact row 10 16 5 12 hu₀ h (by decide)
    by_cases h : u < 23
    · exact row 16 23 8 14 (by omega) h (by decide)
    by_cases h : u < 32
    · exact row 23 32 12 15 (by omega) h (by decide)
    by_cases h : u < 48
    · exact row 32 48 15 17 (by omega) h (by decide)
    by_cases h : u < 82
    · exact row 48 82 20 20 (by omega) h (by decide)
    by_cases h : u < 212
    · exact row 82 212 29 24 (by omega) h (by decide)
    exact row 212 512 38 27 (by omega) hu (by decide)
  · have hu₀ : 16 ≤ u := by
      apply Nat.le_of_not_gt
      intro h
      exact Nat.not_le_of_lt hs (Nat.mul_self_le_mul_self (show u+1 ≤ 16 by omega))
    by_cases h : u < 25
    · exact row 16 25 5 14 hu₀ h (by decide)
    by_cases h : u < 33
    · exact row 25 33 7 16 (by omega) h (by decide)
    by_cases h : u < 41
    · exact row 33 41 9 17 (by omega) h (by decide)
    by_cases h : u < 50
    · exact row 41 50 11 17 (by omega) h (by decide)
    by_cases h : u < 62
    · exact row 50 62 13 18 (by omega) h (by decide)
    by_cases h : u < 77
    · exact row 62 77 15 19 (by omega) h (by decide)
    by_cases h : u < 101
    · exact row 77 101 18 20 (by omega) h (by decide)
    by_cases h : u < 161
    · exact row 101 161 22 22 (by omega) h (by decide)
    by_cases h : u < 406
    · exact row 161 406 31 26 (by omega) h (by decide)
    exact row 406 512 33 27 (by omega) hu (by decide)

/-- Past the first dyadic range, the count times the per-step fee
    grows by less than a factor of two when the log increases by one. -/
private theorem double_fee (large thick : Bool) {p : Nat} (hp : 9 ≤ p) :
    7*(p+2)*fee large thick (3*(p+2)) + 400 ≤
      2*(7*(p+1)*fee large thick (3*(p+1)) + 400) := by
  have hk : 3*(7*(p+2)) ≤ 4*(7*(p+1)) := by omega
  have hf : 3*fee large thick (3*(p+2)) ≤ 4*fee large thick (3*(p+1)) := by
    unfold fee
    rw [Nat.mul_add 3, Nat.mul_add 4, Nat.mul_left_comm 3 (36+_), Nat.mul_left_comm 4 (36+_)]
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (by omega))
  have hh := Nat.mul_le_mul hk hf
  rw [Nat.mul_mul_mul_comm 3 _ 3, Nat.mul_mul_mul_comm 4 _ 4] at hh
  omega

private theorem poly_fee (large thick : Bool) {p b : Nat} (hb : 9 ≤ b)
    {q w : Nat} (h : q*(7*(b+1)*fee large thick (3*(b+1)) + 400) ≤ w*2^b)
    (hp : b ≤ p) : q*(7*(p+1)*fee large thick (3*(p+1)) + 400) ≤ w*2^p := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hp
  clear hp
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [← Nat.add_assoc, Nat.pow_succ, ← Nat.mul_assoc]
    apply Nat.le_trans _ (Nat.mul_le_mul_right 2 ih)
    rw [Nat.mul_comm _ 2, Nat.mul_left_comm 2]
    exact Nat.mul_le_mul_left q (double_fee large thick (by omega))

private theorem dyadic_fee {t u k : Nat} {large thick : Bool}
    (ht : 3 ≤ t) (hc : t < (u+1)*(u+1)*(u+1))
    (hg : 100^(k-1)*c large thick < 81^(k-1)*((u+1)*(u+1)))
    {q w b : Nat} (hb : 9 ≤ b) (hu : 2^b ≤ u)
    (init : q*(7*(b+1)*fee large thick (3*(b+1)) + 400) ≤ w*2^b) :
    q*(k*fee large thick (ceilLog2 t) + 400) ≤ w*u := by
  let p := ceilLog2 (u+1) - 1
  have hu' : 2^9 ≤ u := Nat.le_trans (Nat.pow_le_pow_right (by decide) hb) hu
  have hlo : 2^p ≤ u := Nat.le_of_lt_succ ((ceilLog2_spec (u+1)).2 (by omega))
  have hhi : u+1 ≤ 2^(p+1) := Nat.le_trans (ceilLog2_spec (u+1)).1
    (Nat.pow_le_pow_right (by decide) (by unfold p; omega))
  have hp : b ≤ p := by
    apply Nat.le_of_not_gt
    intro hn
    have : 2^(p+1) ≤ 2^b := Nat.pow_le_pow_right (by decide) hn
    omega
  have hcl : 1 ≤ c large thick := by cases large <;> cases thick <;> decide
  have hk : k ≤ 7*(p+1) := by
    apply length_test hg
    calc
      _ ≤ 81^(7*(p+1))*(2^(p+1)*2^(p+1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_self_le_mul_self hhi)
      _ = (81^7*(2*2))^(p+1) := by rw [Nat.pow_mul, Nat.mul_pow, Nat.mul_pow]
      _ ≤ (100^7)^(p+1) := Nat.pow_le_pow_left (by decide) _
      _ ≤ _ := by rw [← Nat.pow_mul]; exact Nat.le_mul_of_pos_right _ hcl
  have hlog : ceilLog2 t ≤ 3*(p+1) := by
    apply log_min ht
    rw [Nat.mul_comm 3, Nat.pow_mul, Nat.pow_succ _ 2, Nat.pow_two]
    exact Nat.le_trans (Nat.le_of_lt hc) (Nat.mul_le_mul (Nat.mul_self_le_mul_self hhi) hhi)
  apply Nat.le_trans _ (Nat.mul_le_mul_left w hlo)
  apply Nat.le_trans _ (poly_fee large thick hb init hp)
  exact Nat.mul_le_mul_left q (Nat.add_le_add_right (Nat.mul_le_mul hk (fee_mono hlog)) _)

/-- Initial upper bound for 1000 times the variable part of K. We
    compare squares to avoid division and keep the large-case slack. -/
private def radius (large thick : Bool) : Nat :=
  if large then (if thick then 997 else 1523) else (if thick then 1875 else 3000)

private theorem unit_bound {large thick : Bool} {t u : Nat} (hu : t < (u+1)*(u+1)*(u+1)) :
    100000*(C large*t) ≤ (radius large thick*(u+1))*(radius large thick*(u+1))*
      (c large thick*(u+1)) := by
  have h : 100000*C large ≤ radius large thick*radius large thick*c large thick := by
    cases large <;> cases thick <;> decide
  rw [← Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul h (Nat.le_of_lt hu))
  exact Nat.le_of_eq (by ac_rfl)

private theorem scale_radius {E R t : Nat} {large : Bool} (h : 10*R*R*E ≤ C large*t) :
    1000*R*(1000*R)*E ≤ 100000*(C large*t) := by
  apply Nat.le_trans _ (Nat.mul_le_mul_left 100000 h)
  rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Nat.le_of_eq (by rw [Nat.mul_right_comm 1000 R 1000])

/-- Ten radii suffice for any backward run. After paying the current
    radius, nine are left, enough for ten at the preceding excess. -/
private theorem reserve_pay {E R A z : Nat} (he : 0 < E) (hr : R * R * E ≤ A)
    (hz : 100*A ≤ z*z*E) : R ≤ z ∧ 81*A ≤ (z-R)*(z-R)*E := by
  have h10 : 10*R ≤ z := by
    have hsq : 10*R*(10*R) ≤ z*z := by
      apply Nat.le_of_mul_le_mul_right _ he
      calc
        _ = 100*(R*R*E) := by change _ = (10*10)*_; ac_rfl
        _ ≤ 100*A := Nat.mul_le_mul_left _ hr
        _ ≤ _ := hz
    exact Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge hsq (Nat.mul_self_lt_mul_self h))
  refine ⟨by omega, ?_⟩
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 100)
  calc
    100*(81*A) = 81*(100*A) := by ac_rfl
    _ ≤ 81*(z*z*E) := Nat.mul_le_mul_left _ hz
    _ = 9*z*(9*z)*E := by change (9*9)*_ = _; ac_rfl
    _ ≤ 10*(z-R)*(10*(z-R))*E :=
      Nat.mul_le_mul_right _ (Nat.mul_self_le_mul_self (by omega))
    _ = 100*((z-R)*(z-R)*E) := by change _ = (10*10)*_; ac_rfl

private theorem reserve_step {A E E' z : Nat} (he : 100*E' ≤ 81*E)
    (hz : 81*A ≤ z*z*E') : 100*A ≤ z*z*E := by
  have h₁ : 100*(z*z*E') ≤ 81*(z*z*E) := by
    calc
      100*(z*z*E') = z*z*(100*E') := by ac_rfl
      _ ≤ z*z*(81*E) := Nat.mul_le_mul_left _ he
      _ = 81*(z*z*E) := by ac_rfl
  omega

private theorem geom_step {H E E' k : Nat} (he : 100*E' ≤ 81*E)
    (hg : 100^k * H ≤ 81^k * E') : 100^(k+1) * H ≤ 81^(k+1) * E := by
  calc
    _ = 100*(100^k * H) := by rw [Nat.pow_succ]; ac_rfl
    _ ≤ 100*(81^k * E') := Nat.mul_le_mul_left _ hg
    _ = 81^k * (100*E') := by ac_rfl
    _ ≤ 81^k * (81*E) := Nat.mul_le_mul_left _ he
    _ = _ := by rw [Nat.pow_succ]; ac_rfl

/-- k counts the executed steps and r sums their variable exit bounds.
    The unused budget is measured in thousandths of one exit. -/
private structure Account (H A U E k r : Nat) : Prop where
  room : 1000*r ≤ 10*U
  zero : k = 0 → r = 0
  cut : 0 < k → H ≤ E
  geom : 0 < k → 100^(k-1)*H ≤ 81^(k-1)*E
  reserve : 0 < k → 81*A ≤ (10*U-1000*r)*(10*U-1000*r)*E

private theorem Account.push {H A U E E' k r R : Nat} (acc : Account H A U E' k r)
    (hu : A ≤ U*U*H) (hc : H ≤ E) (he : 0 < E) (he' : 100*E' ≤ 81*E)
    (hr : 1000*R*(1000*R)*E ≤ A) : Account H A U E (k+1) (r+R) := by
  have hz : 100*A ≤ (10*U-1000*r)*(10*U-1000*r)*E := by
    cases Nat.eq_zero_or_pos k with
    | inl h =>
      rw [acc.zero h, Nat.mul_zero, Nat.sub_zero]
      calc
        100*A ≤ 100*(U*U*H) := Nat.mul_le_mul_left _ hu
        _ = 10*U*(10*U)*H := by change (10*10)*_ = _; ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ hc
    | inr h => exact reserve_step he' (acc.reserve h)
  have ⟨h₁,h₂⟩ := reserve_pay he hr hz
  have h₃ := acc.room
  refine ⟨by omega, by omega, fun _ => hc, ?_, ?_⟩
  · intro _
    cases k with
    | zero => simpa using hc
    | succ k => exact geom_step he' (acc.geom (Nat.succ_pos k))
  · intro _
    rwa [Nat.mul_add, ← Nat.sub_sub]

private theorem root_large {t u : Nat} (hu : t < (u+1)*(u+1)*(u+1)) (h : 2^120 ≤ t) :
    2^40 ≤ u := by
  apply Nat.le_of_not_gt
  intro hn
  have hh := Nat.mul_le_mul (Nat.mul_self_le_mul_self (show u+1 ≤ 2^40 from hn)) hn
  rw [← Nat.pow_add, ← Nat.pow_add] at hh
  exact Nat.not_le_of_lt hu (Nat.le_trans hh h)

private theorem budget {large thick : Bool} {t u E k r : Nat} (ht : 3 ≤ t)
    (hu : t < (u+1)*(u+1)*(u+1)) (hlg : large = true → 2^120 ≤ t) (he : E ≤ t)
    (acc : Account (c large thick*(u+1)) (100000*(C large*t))
      (radius large thick*(u+1)) E k r) :
    c large thick*(u+1) + 7 + 6*r + k*fee large thick (ceilLog2 t) < coeff large thick*u := by
  rcases Nat.eq_zero_or_pos k with h | h
  · rw [acc.zero h, h, Nat.zero_mul]
    have hp : 1 ≤ u := by
      apply Nat.le_of_not_gt
      intro hn
      rw [show u = 0 by omega] at hu
      omega
    have hl : large = true → 2^40 ≤ u := fun e => root_large hu (hlg e)
    cases large <;> cases thick <;> simp [c, coeff] at hl ⊢ <;> omega
  have hg : 100^(k-1)*c large thick < 81^(k-1)*((u+1)*(u+1)) := by
    apply Nat.lt_of_mul_lt_mul_right (a := u+1)
    rw [Nat.mul_assoc, Nat.mul_assoc (81^_)]
    exact Nat.lt_of_le_of_lt (acc.geom h) (Nat.mul_lt_mul_of_pos_left
      (Nat.lt_of_le_of_lt he hu) (Nat.pow_pos (by decide)))
  have hr := acc.room
  cases large
  · have hs : c false thick < (u+1)*(u+1) :=
      Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt (Nat.le_trans (acc.cut h) he) hu)
    have hh : k*fee false thick (ceilLog2 t) + (if thick then 400 else 300) ≤
        (if thick then 655 else 744)*u := by
      by_cases hl : u < 512
      · exact finite_fee ht hu hl hs hg
      have hdy := dyadic_fee (q := 1) (w := 655) (b := 9) ht hu hg
        (by decide) (by omega) (by cases thick <;> decide)
      rw [Nat.one_mul] at hdy
      exact Nat.le_trans (Nat.add_le_add_left (by cases thick <;> decide) _)
        (Nat.le_trans hdy (Nat.mul_le_mul_right u (by cases thick <;> decide)))
    cases thick <;> simp only [c, coeff, radius, Bool.false_eq_true, ↓reduceIte] at hr hh ⊢ <;> omega
  · have hl := root_large hu (hlg rfl)
    have hh := dyadic_fee (q := 10) (w := 1) (b := 40) ht hu hg
      (by decide) hl (by cases thick <;> decide)
    cases thick <;> simp only [c, coeff, radius, Bool.false_eq_true, ↓reduceIte] at hr hh ⊢ <;> omega

private theorem add_step {n n' P start k r R f : Nat}
    (hstep : n ≤ 2^(6*R+f) * n')
    (h : n' ≤ P * 2^(start + 6*r + k*f)) :
    n ≤ P * 2^(start + 6*(r+R) + (k+1)*f) := by
  apply Nat.le_trans hstep
  apply Nat.le_trans (Nat.mul_le_mul_left _ h)
  rw [Nat.mul_left_comm, ← Nat.pow_add]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.add_mul k, Nat.one_mul]
  omega

/-- A run is read backwards by induction on its first excess. The two
    terminal tests share the same bound, including the direct block cost. -/
private theorem iteration {large thick : Bool} {t P : Nat} (ht : 3 ≤ t)
    (hlg : large = true → 2^120 ≤ t) (F : Nat → Nat → Prop)
    (step : ∀ n E, F n E → E ≤ t →
      (n ≤ P * 2^(t+(c large thick*(PosFracSignotopes.Block.cubeRootFloor t+1)-1)+terminalBits thick)) ∨
      (c large thick*(PosFracSignotopes.Block.cubeRootFloor t+1) ≤ E ∧
        ∃ n' E' R, F n' E' ∧ 100*E' ≤ 81*E ∧ 10*R*R*E ≤ C large*t ∧
        n ≤ 2^(6*R + fee large thick (ceilLog2 t)) * n'))
    {n E : Nat} (h : F n E) (he : E ≤ t) :
    n ≤ P * 2^(t + coeff large thick * PosFracSignotopes.Block.cubeRootFloor t) := by
  let u := PosFracSignotopes.Block.cubeRootFloor t
  let H := c large thick*(u+1)
  let U := radius large thick*(u+1)
  let f := fee large thick (ceilLog2 t)
  have hu : t < (u+1)*(u+1)*(u+1) := (PosFracSignotopes.Block.cubeRootFloor_spec t).2
  have hs : ∃ k r, Account H (100000*(C large*t)) U E k r ∧
      n ≤ P * 2^(t+(H-1)+terminalBits thick + 6*r + k*f) := by
    induction E using Nat.strongRecOn generalizing n with
    | ind E ih =>
      rcases step n E h he with hfin | ⟨hc, n', E', R, hn', he', hr, hcost⟩
      · refine ⟨0, 0, ⟨Nat.zero_le _, fun _ => rfl, by omega, by omega, by omega⟩, ?_⟩
        simpa only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero] using hfin
      · have hp : 0 < E := Nat.lt_of_lt_of_le (Nat.mul_pos
          (by cases large <;> cases thick <;> decide) (Nat.succ_pos _)) hc
        obtain ⟨k, r, acc, hsz⟩ := ih E' (by omega) hn' (by omega)
        exact ⟨k+1, r+R, acc.push (unit_bound hu) hc hp he' (scale_radius hr),
          add_step hcost hsz⟩
  obtain ⟨k, r, acc, hsz⟩ := hs
  have hb := budget ht hu hlg he acc
  apply Nat.le_trans hsz
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide)
  have hbits : terminalBits thick ≤ 7 := by cases thick <;> decide
  change t + (H-1) + terminalBits thick + 6*r + k*f ≤ t + coeff large thick*u
  change H + 7 + 6*r + k*f < coeff large thick*u at hb
  omega

end AECost

/-! ## Two secant vertices and common chains -/

namespace Anchors

open PosFracSignotopes.Thick.Shallow

private theorem total_scale {α : Type} (xs : List α) (k : Nat) (f : α → Nat) :
    total (fun x => k * f x) xs = k * total f xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => rw [total, total, ih, Nat.mul_add]

/-- Count incidences in the two orders, allowing the two sides to have different types. -/
private theorem popular {α β : Type} (A : List α) (B : List β)
    (hB : 0 < B.length) (k : Nat) (P : α → β → Prop)
    (h : ∀ x ∈ A, ∃ W : List β, W.Sublist B ∧ B.length ≤ k * W.length ∧ ∀ y ∈ W, P x y) :
    ∃ y ∈ B, ∃ X : List α, X.Sublist A ∧ A.length ≤ k * X.length ∧ ∀ x ∈ X, P x y := by
  classical
  let f := fun y x => decide (P x y)
  let d := fun y => A.countP (f y)
  obtain ⟨y, hy, hmax⟩ := extremalInList (fun a b => d a ≤ d b)
    (fun _ _ => Nat.le_total ..) (fun _ _ _ => Nat.le_trans) B (List.ne_nil_of_length_pos hB)
  refine ⟨y, hy, A.filter (f y), List.filter_sublist, ?_, fun x hx =>
    of_decide_eq_true (List.mem_filter.mp hx).2⟩
  have hl := total_mono A (fun _ => B.length) (fun x => k * B.countP (fun z => f z x)) (by
    intro x hx
    obtain ⟨W, hw, hlen, hp⟩ := h x hx
    rw [List.countP_eq_length_filter]
    exact Nat.le_trans hlen (Nat.mul_le_mul_left k
      (tgFilter hw (fun z => f z x) (fun z hz => decide_eq_true (hp z hz)))))
  rw [total_const, total_scale] at hl
  have hb := Nat.le_trans hl (Nat.mul_le_mul_left k (column_bound B A f (d y) hmax))
  rw [Nat.mul_comm A.length, Nat.mul_left_comm k B.length] at hb
  rw [← List.countP_eq_length_filter]
  exact Nat.le_of_mul_le_mul_left hb hB

private theorem pigeon {α : Type} (A : List α) (n : Nat) (hn : 0 < n)
    (code : α → Nat) (hb : ∀ x ∈ A, code x < n) :
    ∃ X : List α, X.Sublist A ∧ A.length ≤ n * X.length ∧
      ∀ x ∈ X, ∀ y ∈ X, code x = code y := by
  obtain ⟨z, _, X, hx, hl, he⟩ := popular A (List.range n) (by simpa) n
    (fun x z => code x = z) (by
      intro x hx
      exact ⟨[code x], List.singleton_sublist.mpr (List.mem_range.mpr (hb x hx)),
        by simp, by simp⟩)
  exact ⟨X, hx, hl, fun x h y hy => (he x h).trans (he y hy).symm⟩

private theorem mul_chain {m n r i j : Nat} (h : m ≤ i*n) (k : n ≤ j*r) :
    m ≤ i*j*r := by
  rw [Nat.mul_assoc]
  exact Nat.le_trans h (Nat.mul_le_mul_left i k)

private theorem positive {m n i : Nat} (h : 0 < m) (k : m ≤ i*n) : 0 < n := by
  by_cases hz : n = 0
  · rw [hz, Nat.mul_zero] at k
    omega
  · omega

variable {N : Nat} {sg : Signotope3 N} (T : CrossingOrder sg)
    {amb U V : List (Fin N)} {w a b t : Nat}

private def Same (T : CrossingOrder sg) (amb : List (Fin N)) (w : Nat) (x y z : Fin N) : Prop :=
  cupRank T amb w x (T.time x y) = cupRank T amb w x (T.time x z) ∧
  capRank T amb w x (T.time x y) = capRank T amb w x (T.time x z)

/-- On one row a single increasing integer code records both ranks. -/
private theorem interval (ht : 3 ≤ t) (ha : a < t) (hb : b < t)
    (hbox : RankBox T amb w a b) (V : List (Fin N)) {x : Fin N} (hx : x ∈ amb) :
    ∃ W : List (Fin N), W.Sublist V ∧ V.length ≤ 2*t*W.length ∧
      ∀ y ∈ W, ∀ z ∈ W, Same T amb w x y z := by
  let f := fun y => cupRank T amb w x (T.time x y) + (b - capRank T amb w x (T.time x y))
  obtain ⟨W, hw, hl, he⟩ := pigeon V (2*t) (by omega) f (by
    intro y _
    have := hbox _ hx (T.time x y)
    unfold f
    omega)
  refine ⟨W, hw, hl, ?_⟩
  intro y hy z hz
  have heq := he y hy z hz
  have := hbox _ hx (T.time x y)
  have := hbox _ hx (T.time x z)
  unfold f at heq
  unfold Same
  rcases Nat.le_total (T.time x y) (T.time x z) with h|h <;>
    have hc := cupRank_mono_time T (amb := amb) (w := w) (x := x) h <;>
    have hd := capRank_anti_time T (amb := amb) (w := w) (x := x) h <;>
    omega

private def Interior (T : CrossingOrder sg) (V : List (Fin N)) (k : Nat) (x p q : Fin N) : Prop :=
  ∃ Z : List (Fin N), Z.Sublist V ∧ V.length ≤ 4*k*Z.length ∧
    ∀ z ∈ Z, T.time x p ≤ T.time x z ∧ T.time x z ≤ T.time x q

/-- Half the columns can serve as first anchors. Otherwise a large
    constant interval among the rejected columns has an earliest member
    which should have been accepted. -/
private theorem anchors {k : Nat} (hvp : 0 < V.length)
    (h : ∀ x ∈ U, ∀ S : List (Fin N), ∃ W : List (Fin N), W.Sublist S ∧
        S.length ≤ k*W.length ∧ ∀ y ∈ W, ∀ z ∈ W, Same T amb w x y z) :
    ∃ p ∈ V, ∃ q ∈ V, ∃ X : List (Fin N), X.Sublist U ∧
      U.length ≤ 2*(4*k)*X.length ∧
      ∀ x ∈ X, Same T amb w x p q ∧ Interior T V k x p q := by
  classical
  let P := fun x p => ∃ W : List (Fin N), W.Sublist V ∧ V.length ≤ 2*k*W.length ∧
    ∀ z ∈ W, T.time x p ≤ T.time x z ∧ Same T amb w x p z
  obtain ⟨p, hp, A, hA, hlA, hP⟩ := popular U V hvp 2 P (by
    intro x hx
    let f := fun p => decide (P x p)
    let bad := V.filter fun p => !(f p)
    refine ⟨V.filter f,List.filter_sublist,?_,fun p hp => of_decide_eq_true (List.mem_filter.mp hp).2⟩
    have split : V.length = (V.filter f).length + bad.length := splitLength V f
    apply Nat.le_of_not_gt
    intro small
    obtain ⟨W,hw,hl,he⟩ := h x hx bad
    obtain ⟨p,hp,hm⟩ := extremalInList (fun z p => T.time x p ≤ T.time x z)
      (fun _ _ => Nat.le_total ..) (fun _ _ _ h g => Nat.le_trans g h)
      W (List.ne_nil_of_length_pos (positive (by omega) hl))
    have hgood : P x p := by
      refine ⟨W,hw.trans List.filter_sublist,?_,fun z hz => ⟨hm _ hz,he p hp z hz⟩⟩
      rw [Nat.mul_assoc]
      omega
    have hbad : !(f p) = true := (List.mem_filter.mp (hw.subset hp)).2
    rw [show f p = true from decide_eq_true hgood] at hbad
    contradiction)
  obtain ⟨q, hq, X, hX, hlX, hx⟩ := popular A V hvp (4*k)
    (fun x q => Same T amb w x p q ∧ Interior T V k x p q) (by
      intro x hx
      obtain ⟨W, hw, hl, he⟩ := hP x hx
      obtain ⟨_, _, hm⟩ := tgMedian W (T.time x) (positive hvp hl)
      obtain ⟨L, hL, hlL, hmL⟩ := hm true
      obtain ⟨R, hR, hlR, hmR⟩ := hm false
      refine ⟨R, hR.trans hw, ?_, fun q hq => ⟨(he q (hR.subset hq)).2, L,
        hL.trans hw, ?_, fun z hz =>
          ⟨(he z (hL.subset hz)).1, Nat.le_trans (hmL z hz) (hmR q hq)⟩⟩⟩
      · rw [show 4*k = 2*k*2 by omega]
        exact mul_chain hl hlR
      · rw [show 4*k = 2*k*2 by omega]
        exact mul_chain hl hlL)
  exact ⟨p, hp, q, hq, X, hX.trans hA, mul_chain hlA hlX, hx⟩

private def cut (T : CrossingOrder sg) (p x z : Fin N) : Bool :=
  decide (T.time p z ≤ T.time x p)

private def bucket (T : CrossingOrder sg) (V : List (Fin N)) (d : Nat) (p x : Fin N) : Nat :=
  (d * V.countP (cut T p x)) / V.length

private theorem bucket_le {d : Nat} (hvp : 0 < V.length) (p x : Fin N) :
    bucket T V d p x < d+1 := by
  unfold bucket
  have h := Nat.div_le_div_right (c := V.length)
    (Nat.mul_le_mul_left d (List.countP_le_length (l := V) (p := cut T p x)))
  rw [Nat.mul_div_cancel d hvp] at h
  exact Nat.lt_succ_of_le h

private theorem difference {α : Type} (A : List α) (p q : α → Bool)
    (h : ∀ x, p x = true → q x = true) :
    A.countP q = A.countP p + A.countP (fun x => !p x && q x) := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    have := h a
    cases e : p a <;> cases f : q a <;>
      simp [e, f, ih] at * <;> omega

private theorem cut_order {x y p z : Fin N} (hxp : x < p) (hxz : x < z)
    (hyp : y < p) (hyz : y < z) (he : cut T p x z = cut T p y z) :
    (T.time x p ≤ T.time x z ↔ T.time y p ≤ T.time y z) ∧
    (T.time x z ≤ T.time x p ↔ T.time y z ≤ T.time y p) := by
  by_cases h : p = z
  · subst z; simp
  simp only [cut, decide_eq_decide] at he
  rcases Fin.lt_or_lt_of_ne h with hpz|hzp
  · rcases sweep_order T hxp hpz with ⟨_,_,_⟩ | ⟨_,_,_⟩ <;>
      rcases sweep_order T hyp hpz with ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> omega
  · rw [T.symm p z] at he
    rcases sweep_order T hxz hzp with ⟨_,_,_⟩ | ⟨_,_,_⟩ <;>
      rcases sweep_order T hyz hzp with ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> omega

private theorem cut_order_right {x y p z : Fin N} (hpx : p < x) (hzx : z < x)
    (hpy : p < y) (hzy : z < y) (he : cut T p x z = cut T p y z) :
    (T.time x p ≤ T.time x z ↔ T.time y p ≤ T.time y z) ∧
    (T.time x z ≤ T.time x p ↔ T.time y z ≤ T.time y p) := by
  by_cases h : p = z
  · subst z; simp
  simp only [cut, decide_eq_decide] at he
  rw [T.symm x p, T.symm y p] at he
  rw [T.symm x p, T.symm y p, T.symm x z, T.symm y z]
  rcases Fin.lt_or_lt_of_ne h with hpz|hzp
  · rcases sweep_order T hpz hzx with ⟨_,_,_⟩ | ⟨_,_,_⟩ <;>
      rcases sweep_order T hpz hzy with ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> omega
  · rw [T.symm p z] at he
    rcases sweep_order T hzp hpx with ⟨_,_,_⟩ | ⟨_,_,_⟩ <;>
      rcases sweep_order T hzp hpy with ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> omega

private def Sides (U V : List (Fin N)) : Prop :=
  (∀ x ∈ U, ∀ y ∈ V, x < y) ∨ (∀ x ∈ U, ∀ y ∈ V, y < x)

private theorem Sides.sub (h : Sides U V) {A : List (Fin N)} (ha : A ⊆ U) : Sides A V := by
  rcases h with h|h
  · exact .inl (fun x hx => h x (ha hx))
  · exact .inr (fun x hx => h x (ha hx))

private theorem transfer (h : Sides U V) {x y p z : Fin N}
    (hx : x ∈ U) (hy : y ∈ U) (hp : p ∈ V) (hz : z ∈ V)
    (he : cut T p x z = cut T p y z) :
    (T.time x p ≤ T.time x z ↔ T.time y p ≤ T.time y z) ∧
    (T.time x z ≤ T.time x p ↔ T.time y z ≤ T.time y p) := by
  rcases h with h|h
  · exact cut_order T (h x hx p hp) (h x hx z hz) (h y hy p hp) (h y hy z hz) he
  · exact cut_order_right T (h x hx p hp) (h x hx z hz) (h y hy p hp) (h y hy z hz) he

/-- Two extreme cuts in a common bin disagree on fewer than a 1/d fraction of columns. -/
private theorem variation {d : Nat} {p : Fin N} (hup : 0 < U.length) (hvp : 0 < V.length)
    (he : ∀ x ∈ U, ∀ y ∈ U, bucket T V d p x = bucket T V d p y) :
    ∃ f : Fin N → Bool, d * V.countP f < V.length ∧
      ∀ z, f z = false → ∀ x ∈ U, ∀ y ∈ U, cut T p x z = cut T p y z := by
  obtain ⟨lo, hlo, hl⟩ := extremalInList (fun a b => T.time b p ≤ T.time a p)
    (fun _ _ => Nat.le_total ..) (fun _ _ _ h k => Nat.le_trans k h)
    U (List.ne_nil_of_length_pos hup)
  obtain ⟨hi, hhi, hh⟩ := extremalInList (fun a b => T.time a p ≤ T.time b p)
    (fun _ _ => Nat.le_total ..) (fun _ _ _ => Nat.le_trans)
    U (List.ne_nil_of_length_pos hup)
  refine ⟨fun z => !cut T p lo z && cut T p hi z, ?_, ?_⟩
  · have hb := he hi hhi lo hlo
    unfold bucket at hb
    have h₁ := Nat.lt_div_mul_add (a := d * V.countP (cut T p hi)) hvp
    rw [hb] at h₁
    have h₂ := Nat.div_mul_le_self (d * V.countP (cut T p lo)) V.length
    have h₃ := difference V (cut T p lo) (cut T p hi) (fun z hz =>
      decide_eq_true (Nat.le_trans (of_decide_eq_true hz) (hl hi hhi)))
    rw [h₃, Nat.mul_add] at h₁
    omega
  · intro z hz x hx y hy
    have := hl x hx
    have := hl y hy
    have := hh x hx
    have := hh y hy
    simp [cut] at hz ⊢
    omega

/-- Remove the columns whose comparison with either anchor varies in the
    chosen bins. The remaining comparisons transfer in either orientation. -/
private theorem middle {k : Nat} (hup : 0 < U.length) (hvp : 0 < V.length)
    (hsep : Sides U V)
    {p q : Fin N} (hp : p ∈ V) (hq : q ∈ V)
    (hP : ∀ x ∈ U, ∀ y ∈ U, bucket T V (16*k) p x = bucket T V (16*k) p y)
    (hQ : ∀ x ∈ U, ∀ y ∈ U, bucket T V (16*k) q x = bucket T V (16*k) q y)
    (hI : ∀ x ∈ U, Interior T V k x p q) :
    ∃ Y : List (Fin N), Y.Sublist V ∧ V.length ≤ 16*k*Y.length ∧
      ∀ x ∈ U, ∀ z ∈ Y, T.time x p ≤ T.time x z ∧ T.time x z ≤ T.time x q := by
  obtain ⟨f,hf,hfp⟩ := variation T hup hvp hP
  obtain ⟨g,hg,hgq⟩ := variation T hup hvp hQ
  obtain ⟨x₀,hx₀⟩ := List.length_pos_iff_exists_mem.mp hup
  obtain ⟨Z,hz,hlz,hz₀⟩ := hI x₀ hx₀
  let W := Z.filter (fun z => !(f z))
  have hw : W.Sublist Z := List.filter_sublist
  refine ⟨W.filter (fun z => !(g z)),List.filter_sublist.trans (hw.trans hz),?_,?_⟩
  · have h₁ : Z.length = (Z.filter f).length + W.length := splitLength Z f
    have h₂ := splitLength W g
    have h₃ := Nat.mul_le_mul_left (16*k) (hz.filter f).length_le
    have h₄ := Nat.mul_le_mul_left (16*k) ((hw.trans hz).filter g).length_le
    rw [List.countP_eq_length_filter] at hf hg
    have h₅ := congrArg (fun n => 16*k*n) h₁
    have h₆ := congrArg (fun n => 16*k*n) h₂
    simp only [Nat.mul_add,Nat.mul_assoc] at h₅ h₆ h₃ h₄ hf hg hlz ⊢
    omega
  · intro x hx z hzm
    obtain ⟨hwz,hgz⟩ := List.mem_filter.mp hzm
    obtain ⟨hmz,hfz⟩ := List.mem_filter.mp hwz
    have hv := hz.subset hmz
    obtain ⟨hlo,hhi⟩ := hz₀ z hmz
    exact ⟨(transfer T hsep hx₀ hx hp hv (hfp z (by simpa using hfz) x₀ hx₀ x hx)).1.mp hlo,
      (transfer T hsep hx₀ hx hq hv (hgq z (by simpa using hgz) x₀ hx₀ x hx)).2.mp hhi⟩

private theorem between {x p q z : Fin N} (he : Same T amb w x p q)
    (hl : T.time x p ≤ T.time x z) (hr : T.time x z ≤ T.time x q) :
    Same T amb w x z p := by
  unfold Same at *
  have hc := cupRank_mono_time T (amb := amb) (w := w) (x := x) hl
  have hd := capRank_anti_time T (amb := amb) (w := w) (x := x) hl
  have hc' := cupRank_mono_time T (amb := amb) (w := w) (x := x) hr
  have hd' := capRank_anti_time T (amb := amb) (w := w) (x := x) hr
  omega

private theorem factors {k : Nat} (hk : k = 2*t) (ht : 3 ≤ t) :
    2*(4*k)*(16*k+1)*(16*k+1)*t*t ≤ 64*k^2*(16*k+1)^2*(t*t) ∧
    16*k ≤ 64*k^2*(16*k+1)^2*(t*t) := by
  have h : 16*k ≤ 64*k^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul (by decide) (Nat.le_mul_of_pos_right k (by omega))
  constructor
  · rw [Nat.pow_two (16*k+1), ← Nat.mul_assoc _ t, ← Nat.mul_assoc _ (16*k+1)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (by omega))))
  · exact Nat.le_trans h (Nat.le_trans (Nat.le_mul_of_pos_right _
      (Nat.pow_pos (by omega))) (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))))

end Anchors

private theorem rc_two_anchor_loss {t : Nat} (ht : 3 ≤ t) :
    64*(2*t)^2*(32*t+1)^2*(t*t) ≤ (2*t)^15 := by
  let k := 2*t
  have h₁ : 6 ≤ k := by unfold k; omega
  have h₂ : 36 ≤ k*k := Nat.mul_le_mul h₁ h₁
  have h₃ : 32*t+1 ≤ k^3 := by
    have := Nat.mul_le_mul_right k h₂
    rw [Nat.pow_succ,Nat.pow_two]
    unfold k at *
    omega
  have h₄ : 64 ≤ k^3 := by omega
  have h₅ : t*t ≤ k^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  refine Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right (k^2) h₄)
    (Nat.pow_le_pow_left h₃ 2)) h₅) ?_
  rw [← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by omega) (by decide)

open Anchors in
/-- A common rank pair on a rectangle, with a corresponding mark on every row path. -/
private theorem two_anchor_color_lemma {N t w a b : Nat} {sg : Signotope3 N} (T : CrossingOrder sg)
    {amb U V : List (Fin N)} (ht : 3 ≤ t) (ha : a < t) (hb : b < t)
    (hbox : RankBox T amb w a b) (hu : U ⊆ amb) (_hv : V ⊆ amb)
    (huo : U.Pairwise (· < ·)) (hvo : V.Pairwise (· < ·))
    (hup : 0 < U.length) (hvp : 0 < V.length) (hsep : Sides U V) :
    ∃ (X Y : List (Fin N)) (i j : Nat), X ⊆ U ∧ Y ⊆ V ∧
      X.Pairwise (· < ·) ∧ Y.Pairwise (· < ·) ∧
      U.length ≤ 64*(2*t)^2*(32*t+1)^2*(t*t) * X.length ∧ V.length ≤ 64*(2*t)^2*(32*t+1)^2*(t*t) * Y.length ∧
      (∀ x ∈ X, ∀ y ∈ Y, cupRank T amb w x (T.time x y) = i ∧
        capRank T amb w x (T.time x y) = j) ∧
      (∀ x ∈ X, visitsVertex T amb w a b x i j) := by
  let k := 2*t
  obtain ⟨p, hp, q, hq, A, hA, hlA, hi⟩ := anchors T (U := U) (k := k) hvp
    (fun x hx S => interval T ht ha hb hbox S (hu hx))
  obtain ⟨B, hB, hlB, hP⟩ := pigeon A (16*k+1) (by omega)
    (bucket T V (16*k) p) (fun x _ => bucket_le T hvp p x)
  obtain ⟨C, hC, hlC, hQ⟩ := pigeon B (16*k+1) (by omega)
    (bucket T V (16*k) q) (fun x _ => bucket_le T hvp q x)
  have hCA := hC.trans hB
  have hCU := hCA.trans hA
  have hl := mul_chain (mul_chain hlA hlB) hlC
  obtain ⟨Y,hY,hlY,hmid⟩ := middle T (positive hup hl) hvp (hsep.sub hCU.subset) hp hq
    (fun x hx y hy => hP x (hC.subset hx) y (hC.subset hy)) hQ
    (fun x hx => (hi x (hCA.subset hx)).2)
  obtain ⟨D, hD, hlD, hc⟩ := pigeon C t (by omega)
    (fun x => cupRank T amb w x (T.time x p)) (fun x hx =>
      Nat.lt_of_le_of_lt (hbox x (hu (hCU.subset hx)) _).1 ha)
  obtain ⟨X, hX, hlX, hd⟩ := pigeon D t (by omega)
    (fun x => capRank T amb w x (T.time x p)) (fun x hx =>
      Nat.lt_of_le_of_lt (hbox x (hu (hCU.subset (hD.subset hx))) _).2 hb)
  have hlo := mul_chain (mul_chain hl hlD) hlX
  have hXC := hX.trans hD
  have hXU := hXC.trans hCU
  obtain ⟨x₀, hx₀⟩ := List.length_pos_iff_exists_mem.mp (positive hup hlo)
  have ⟨hfx, hfy⟩ := factors (k := k) rfl ht
  rw [show 16*k+1 = 32*t+1 by unfold k; omega] at hfx hfy hlo
  refine ⟨X, Y, cupRank T amb w x₀ (T.time x₀ p), capRank T amb w x₀ (T.time x₀ p),
    hXU.subset, hY.subset, huo.sublist hXU, hvo.sublist hY,
    Nat.le_trans hlo (Nat.mul_le_mul_right X.length hfx),
    Nat.le_trans hlY (Nat.mul_le_mul_right Y.length hfy), ?_, ?_⟩
  · intro x hx z hz
    have hi' := (hi x (hCA.subset (hXC.subset hx))).1
    obtain ⟨hl', hr'⟩ := hmid x (hXC.subset hx) z hz
    obtain ⟨hc', hd'⟩ := between T hi' hl' hr'
    exact ⟨hc'.trans (hc x (hX.subset hx) x₀ (hX.subset hx₀)), hd'.trans (hd x hx x₀ hx₀)⟩
  · intro x hx
    have h := visitsVertex_rank T hbox (hu (hXU.subset hx)) (T.time x p)
    rw [hc x (hX.subset hx) x₀ (hX.subset hx₀), hd x hx x₀ hx₀] at h
    exact h

namespace RCJoin

variable {N : Nat} {sg : Signotope3 N} {x y : Fin N} {C D : List (Fin N)}

/-- The two endpoint arcs determine all signs by the middle physical label. -/
private def Mid (sg : Signotope3 N) (v : Bool) (P S : List (Fin N)) : Prop :=
  ∀ b ∈ P, ∀ a ∈ S, ∀ c ∈ S, a < b → b < c → sg.chi a b c = v

private theorem chord {P Q S : List (Fin N)} {v : Bool}
    (hp : P ⊆ S) (hq : Q ⊆ S)
    (h : Mid sg v P S) (g : Mid sg (!v) Q S)
    {a b c : Fin N} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ Q)
    (hab : a < b) (hac : a ≠ c) (hbc : b ≠ c) : chiAlt sg a b c = v := by
  by_cases h1 : b < c
  · rw [chiAlt_of_lt sg hab h1]
    exact h b hb a (hp ha) c (hq hc) hab h1
  by_cases h2 : a < c
  · have h3 : c < b := by omega
    rw [chiAlt_swap23 sg hac (Fin.ne_of_lt hab) hbc.symm, chiAlt_of_lt sg h2 h3,
        g c hc a (hp ha) b (hp hb) h2 h3, Bool.not_not]
  have h3 : c < a := by omega
  rw [chiAlt_cyclic sg hac.symm hbc.symm (Fin.ne_of_lt hab), chiAlt_of_lt sg h3 hab]
  exact h a ha c (hq hc) b (hp hb) h3 hab

private theorem rise {L : List (Fin N)} (hl : L.Pairwise (· < ·))
    {i j : Nat} (h : i < j) (hj : j < L.length) :
    L[i]'(by omega) < L[j]'hj := List.pairwise_iff_getElem.mp hl i j (by omega) hj h

/-- Read the first list forwards and the second backwards. -/
private theorem cycle {S : List (Fin N)}
    (hp : C ⊆ S) (hq : D ⊆ S)
    (hc : C.Pairwise (· < ·)) (hd : D.Pairwise (· < ·))
    (hcd : ∀ a ∈ C, ∀ b ∈ D, a ≠ b)
    (h : Mid sg true C S) (g : Mid sg false D S) :
    IsCyclicConvex sg (C ++ D.reverse) := by
  have dr : D.reverse.Pairwise (fun a b => b < a) := List.pairwise_reverse.mpr hd
  have dmem : ∀ i, ∀ hi : i < D.reverse.length, D.reverse[i]'hi ∈ D :=
    fun _ hi => List.mem_reverse.mp (List.getElem_mem hi)
  have down : ∀ i j, ∀ (hij : i < j) (hj : j < D.reverse.length),
      D.reverse[j]'hj < D.reverse[i]'(by omega) :=
    fun i j hij hj => List.pairwise_iff_getElem.mp dr i j (by omega) hj hij
  refine ⟨List.nodup_append.mpr ⟨hc.imp (fun e => Fin.ne_of_lt e),
    dr.imp (fun e => (Fin.ne_of_lt e).symm), fun a ha b hb => hcd a ha b (List.mem_reverse.mp hb)⟩, ?_⟩
  intro i j k hij hjk hk
  rw [List.length_append] at hk
  by_cases kc : k < C.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
        List.getElem_append_left kc]
    have h1 := rise hc hij (by omega)
    have h2 := rise hc hjk kc
    rw [chiAlt_of_lt sg h1 h2]
    exact h _ (List.getElem_mem _) _ (hp (List.getElem_mem _)) _ (hp (List.getElem_mem _)) h1 h2
  rw [List.getElem_append_right (by omega : C.length ≤ k)]
  by_cases jc : j < C.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left jc]
    have ha := List.getElem_mem (l := C) (n := i) (by omega)
    have hb := List.getElem_mem jc
    have hz := dmem (k-C.length) (by omega)
    exact chord hp hq h g ha hb hz (rise hc hij jc) (hcd _ ha _ hz) (hcd _ hb _ hz)
  rw [List.getElem_append_right (by omega : C.length ≤ j)]
  have hz := dmem (k-C.length) (by omega)
  have ht := dmem (j-C.length) (by omega)
  have hzt := down (j-C.length) (k-C.length) (by omega) (by omega)
  by_cases ic : i < C.length
  · rw [List.getElem_append_left ic]
    have ha := List.getElem_mem ic
    have hat := hcd _ ha _ ht
    have haz := hcd _ ha _ hz
    have ht' := Fin.ne_of_lt hzt
    rw [← chiAlt_cyclic sg hat haz ht'.symm, chiAlt_swap12 sg ht' haz.symm hat.symm,
        chord hq hp g h hz ht ha hzt haz.symm hat.symm]
    rfl
  rw [List.getElem_append_right (by omega : C.length ≤ i)]
  have hu := dmem (i-C.length) (by omega)
  have htu := down (i-C.length) (j-C.length) (by omega) (by omega)
  have hzu := Fin.ne_of_lt (Fin.lt_trans hzt htu)
  rw [← chiAlt_cyclic sg (Fin.ne_of_lt htu).symm hzu.symm (Fin.ne_of_lt hzt).symm,
      chiAlt_swap12 sg (Fin.ne_of_lt hzt) hzu (Fin.ne_of_lt htu),
      chiAlt_of_lt sg hzt htu, g _ ht _ (hq hz) _ (hq hu) hzt htu]
  rfl

private theorem between {v : Bool}
    (h : IsConstChain sg v (x :: C ++ [y])) :
    C.Pairwise (· < ·) ∧ ∀ z ∈ C, x < z ∧ z < y := by
  obtain ⟨h₁, _, h₂⟩ := List.pairwise_append.mp h.1
  obtain ⟨h₃, h₄⟩ := List.pairwise_cons.mp h₁
  exact ⟨h₄, fun z hz => ⟨h₃ z hz, h₂ _ (List.mem_cons_of_mem x hz) _ List.mem_cons_self⟩⟩

private theorem middle {v : Bool} {S P : List (Fin N)}
    (hi : HasNoInteriorPoint sg S) (h : IsConstChain sg v P) (hp : P ⊆ S)
    (hx : S.head? = some x) (hy : S.getLast? = some y) (hxp : x ∈ P) (hyp : y ∈ P) :
    Mid sg v P S := by
  intro b hb a ha c hc hab hbc
  have hxa := PosFracSignotopes.Base.pairwise_head_le hi.1 hx ha
  have hcy := PosFracSignotopes.Base.pairwise_le_last hi.1 hy hc
  have hxb : x < b := by omega
  have hby : b < y := by omega
  rw [hi.2 b (hp hb) a ha c hc x (hp hxp) y (hp hyp) hab hbc hxb hby]
  exact ((isConstChain_iff_allTriplesConst sg v P).mp h).2 x hxp b hb y hyp hxb hby

private theorem arcs (hc : IsCup sg (x :: C ++ [y])) (hd : IsCap sg (x :: D ++ [y])) :
    IsCyclicConvex sg ((x :: C ++ [y]) ++ D.reverse) := by
  have hz : ∀ a ∈ x :: C ++ [y], ∀ b ∈ D, a ≠ b := by
    intro a ha b hb e
    subst b
    have ⟨hxa, hay⟩ := (between hd).2 _ hb
    have ha' : a ∈ x :: D ++ [y] := by simp [hb]
    rcases cup_cap_disjoint_interiors sg hc hd (hd := x) (tl := y)
        rfl (List.getLast?_eq_some_iff.mpr ⟨x :: C, rfl⟩) rfl
        (List.getLast?_eq_some_iff.mpr ⟨x :: D, rfl⟩) ha ha' with h | h <;> omega
  obtain ⟨hs, _, hm⟩ := sortFin_spec (C ++ D)
    (List.nodup_append.mpr ⟨(between hc).1.imp (fun e => Fin.ne_of_lt e),
      (between hd).1.imp (fun e => Fin.ne_of_lt e), fun a ha => hz _ (by simp [ha])⟩)
  let S := x :: sortFin (C ++ D) ++ [y]
  have hb : ∀ a ∈ sortFin (C ++ D), x < a ∧ a < y := by
    intro a ha
    rcases List.mem_append.mp ((hm a).mp ha) with h | h
    · exact (between hc).2 _ h
    · exact (between hd).2 _ h
  have hpw : S.Pairwise (· < ·) := by
    refine List.pairwise_append.mpr ⟨List.pairwise_cons.mpr ⟨fun a ha => (hb a ha).1, hs⟩,
      by simp, ?_⟩
    intro a ha b h
    obtain rfl := List.mem_singleton.mp h
    rcases List.mem_cons.mp ha with rfl | h
    · exact (List.pairwise_append.mp hc.1).2.2 _ List.mem_cons_self _ List.mem_cons_self
    · exact (hb _ h).2
  have he : ∀ z, z ∈ S ↔ z ∈ x :: C ++ [y] ∨ z ∈ x :: D ++ [y] := by
    intro z
    simp only [S, List.mem_append, List.mem_cons, hm]
    grind
  have hx : S.head? = some x := rfl
  have hy : S.getLast? = some y := List.getLast?_eq_some_iff.mpr ⟨x :: sortFin (C ++ D), rfl⟩
  have hi := isConvexCupCap_to_noInterior sg S ⟨hpw, Or.inr
    ⟨_, _, hc, hd, rfl, (List.getLast?_eq_some_iff.mpr ⟨x :: C, rfl⟩).trans hy.symm,
      rfl, (List.getLast?_eq_some_iff.mpr ⟨x :: D, rfl⟩).trans hy.symm, he⟩⟩
  have h₁ : x :: C ++ [y] ⊆ S := fun z hz => (he z).mpr (Or.inl hz)
  have h₂ : x :: D ++ [y] ⊆ S := fun z hz => (he z).mpr (Or.inr hz)
  have h₃ : D ⊆ x :: D ++ [y] := fun z hz => by simp [hz]
  exact cycle h₁ (h₃.trans h₂) hc.1 (between hd).1 hz
    (middle hi hc h₁ hx hy (by simp) (by simp))
    (fun b hb => middle hi hd h₂ hx hy (by simp) (by simp) b (h₃ hb))

/-- A cycle gives singleton parts in exactly its cyclic order. -/
private theorem singleton_cycle (h : IsCyclicConvex sg C) :
    HasThickConvexType sg C.length 1 := by
  refine ⟨C.map (fun z => [z]), List.length_map _, ⟨?_, ?_⟩, ?_⟩
  · intro P hp
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
    simp
  · apply List.pairwise_map.mpr
    apply h.1.imp
    intro a b hab
    simp only [List.mem_singleton, forall_eq]
    omega
  · intro xs ht
    suffices xs = C by rwa [this]
    clear h
    induction C generalizing xs with
    | nil => cases ht; rfl
    | cons a C ih =>
      cases ht with
      | cons ha ht => rw [List.mem_singleton.mp ha, ih _ ht]

private theorem split_ends {P : List (Fin N)} (hx : P.head? = some x)
    (hy : P.getLast? = some y) (hxy : x < y) : ∃ A, P = x :: A ++ [y] := by
  cases P with
  | nil => simp at hx
  | cons a P =>
    have ha : a = x := by simpa using hx
    subst a
    by_cases hp : P = []
    · simp [hp] at hy; omega
    rw [List.getLast?_cons_of_ne_nil hp] at hy
    obtain ⟨A, rfl⟩ := List.getLast?_eq_some_iff.mp hy
    exact ⟨A, rfl⟩

private theorem convex_cycle {S : List (Fin N)} (hs : IsConvexCupCap sg S) :
    HasThickConvexType sg S.length 1 := by
  by_cases h : 2 ≤ S.length
  · obtain ⟨a, b, ha, hb⟩ := PosFracSignotopes.Base.getLast_of_length_ge_two h
    have hab := PosFracSignotopes.Base.head_lt_last_of_length_ge_two hs.1 h ha hb
    rcases hs.2 with hsmall | ⟨cup, cap, hc, hd, hcx, hcy, hdx, hdy, he⟩
    · omega
    obtain ⟨A, rfl⟩ := split_ends (hcx.trans ha) (hcy.trans hb) hab
    obtain ⟨B, rfl⟩ := split_ends (hdx.trans ha) (hdy.trans hb) hab
    have harc := arcs hc hd
    let L := (a :: A ++ [b]) ++ B.reverse
    have eq : ∀ z, z ∈ S ↔ z ∈ L := by
      intro z
      rw [he]
      simp only [L, List.mem_append, List.mem_cons, List.mem_reverse]
      grind
    have hn : S.Nodup := hs.1.imp (fun g => Fin.ne_of_lt g)
    have e : S.length = L.length := Nat.le_antisymm
      (hn.length_le_of_subset (fun z hz => (eq z).mp hz))
      (harc.1.length_le_of_subset (fun z hz => (eq z).mpr hz))
    rw [e]
    exact singleton_cycle harc
  · apply singleton_cycle
    exact ⟨hs.1.imp (fun e => Fin.ne_of_lt e), by intros; omega⟩

variable {A B : List (List (Fin N))}

private theorem tr_append (h : IsTransversal A C) (g : IsTransversal B D) :
    IsTransversal (A ++ B) (C ++ D) := by
  induction h with
  | nil => exact g
  | cons hx _ ih => exact .cons hx ih

private theorem tr_split (h : IsTransversal (A ++ B) C) :
    ∃ L R, C = L ++ R ∧ IsTransversal A L ∧ IsTransversal B R := by
  induction A generalizing C with
  | nil => exact ⟨[], C, rfl, .nil, h⟩
  | cons P A ih =>
    cases h with
    | @cons _ _ x xs hx h =>
      obtain ⟨L, R, rfl, hl, hr⟩ := ih h
      exact ⟨x :: L, R, rfl, .cons hx hl, hr⟩

private theorem tr_reverse (h : IsTransversal A C) :
    IsTransversal A.reverse C.reverse := by
  induction h with
  | nil => exact .nil
  | cons hx _ ih =>
    rw [List.reverse_cons, List.reverse_cons]
    exact tr_append ih (.cons hx .nil)

private theorem tr_arc {v : Bool} (h : IsTransversal A C)
    (ha : SeparatedParts ([x] :: A ++ [[y]]) 1)
    (hc : ConsecParts sg v ([x] :: A ++ [[y]])) :
    IsConstChain sg v (x :: C ++ [y]) := by
  have ht : IsTransversal ([x] :: A ++ [[y]]) (x :: C ++ [y]) :=
    tr_append (.cons List.mem_cons_self h) (.cons List.mem_cons_self .nil)
  exact ⟨(transversal_sorted ht ha.2).1, transversal_consec ht hc⟩

private theorem join_cycle
    (ha : SeparatedParts ([x] :: A ++ [[y]]) 1)
    (hb : SeparatedParts ([x] :: B ++ [[y]]) 1)
    (hc : ConsecParts sg true ([x] :: A ++ [[y]]))
    (hd : ConsecParts sg false ([x] :: B ++ [[y]]))
    (h : IsTransversal (A ++ B.reverse) C) : IsCyclicConvex sg C := by
  obtain ⟨L, R, rfl, hl, hr⟩ := tr_split h
  have hr' := tr_reverse hr
  rw [List.reverse_reverse] at hr'
  have cyc := arcs (tr_arc hl ha hc) (tr_arc hr' hb hd)
  rw [List.reverse_reverse] at cyc
  have sub : L.Sublist (x :: L ++ [y]) := (List.sublist_append_left L [y]).cons x
  exact isCyclicConvex_sublist sg (sub.append (List.Sublist.refl _)) cyc

private theorem cup_cycle (h : IsCup sg C) : IsCyclicConvex sg C := by
  have hm : Mid sg true C C := by
    intro b hb a ha c hc hab hbc
    exact ((isCup_iff_all_pos sg C).mp h).2 a ha b hb c hc hab hbc
  simpa using cycle (C := C) (D := []) (fun _ ht => ht) (by simp) h.1 .nil
    (by simp) hm (by simp [Mid])

private theorem cap_cycle (h : IsCap sg C) : IsCyclicConvex sg C.reverse := by
  have hm : Mid sg false C C := by
    intro b hb a ha c hc hab hbc
    exact ((isCap_iff_all_neg sg C).mp h).2 a ha b hb c hc hab hbc
  simpa using cycle (C := []) (D := C) (by simp) (fun _ ht => ht) .nil h.1
    (by simp) (by simp [Mid]) hm

end RCJoin

open RCJoin in
private theorem rc_single_of_convex {N t : Nat} {sg : Signotope3 N} (h : HasConvexSet sg t) :
    HasThickConvexType sg t 1 := by
  obtain ⟨S, rfl, hs⟩ := h
  exact convex_cycle hs

private theorem rc_single {N t : Nat} {sg : Signotope3 N} (h : HasThickConvexType sg t 1) :
    HasConvexSet sg t :=
  hasThickConvexType_implies_convex_set sg (Nat.le_refl _) h

open RCJoin in
private theorem rc_avoid_cup {N t s w : Nat} {sg : Signotope3 N} (_hs : 1 ≤ s)
    (hw : s ≤ w) (h : ¬HasThickConvexType sg t s) : ¬HasThickCup sg t w := by
  rintro ⟨A, hA, ha, hc⟩
  apply h
  exact ⟨A, hA, ⟨fun P hp => ⟨(ha.1 P hp).1, Nat.le_trans hw (ha.1 P hp).2⟩,
    ha.2.imp (fun g => Or.inl g)⟩, fun _ ht => cup_cycle (hc _ ht)⟩

open RCJoin in
private theorem rc_avoid_cap {N t s w : Nat} {sg : Signotope3 N} (_hs : 1 ≤ s)
    (hw : s ≤ w) (h : ¬HasThickConvexType sg t s) : ¬HasThickCap sg t w := by
  rintro ⟨A, hA, ha, hd⟩
  apply h
  refine ⟨A.reverse, by simpa, ⟨?_, ?_⟩, ?_⟩
  · intro P hp
    have g := ha.1 P (List.mem_reverse.mp hp)
    exact ⟨g.1, Nat.le_trans hw g.2⟩
  · apply List.pairwise_reverse.mpr
    exact ha.2.imp (fun g => Or.inr (fun x hx y hy => g y hy x hx))
  · intro C ht
    have ht' := tr_reverse ht
    rw [List.reverse_reverse] at ht'
    simpa using cap_cycle (hd _ ht')

namespace RCJoin

variable {N n s : Nat} {A B Q : List (List (Fin N))} {P W : List (Fin N)}

/-- The ith chosen part stays inside the ith input part. -/
private inductive Trim : List (List (Fin N)) → List (List (Fin N)) → Prop where
  | nil : Trim [] []
  | cons {P W : List (Fin N)} {A Q : List (List (Fin N))} : W ⊆ P → Trim Q A → Trim (W :: Q) (P :: A)

private theorem Trim.length (h : Trim Q A) : Q.length = A.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

private theorem Trim.lift (h : Trim Q A) (ht : IsTransversal Q P) : IsTransversal A P := by
  induction h generalizing P with
  | nil => exact ht
  | cons hw _ ih =>
    cases ht with
    | cons hx ht => exact .cons (hw hx) (ih ht)

private theorem Trim.mem (h : Trim Q A) : ∀ W ∈ Q, ∃ P ∈ A, W ⊆ P := by
  induction h with
  | nil => simp
  | cons hw _ ih =>
    intro W hW
    rcases List.mem_cons.mp hW with rfl | hW
    · exact ⟨_, List.mem_cons_self, hw⟩
    · obtain ⟨P, hP, g⟩ := ih W hW
      exact ⟨P, List.mem_cons_of_mem _ hP, g⟩

private theorem Trim.forget {f : List (Fin N) → List (Fin N)} (hf : ∀ P, f P ⊆ P)
    (h : Trim Q (A.map f)) : Trim Q A := by
  induction A generalizing Q with
  | nil => exact h
  | cons P A ih =>
    cases h with
    | cons hw h => exact .cons (hw.trans (hf P)) (ih h)

private theorem Trim.insert (h : Trim Q (A ++ B)) (hw : W ⊆ P) :
    ∃ U V, Q = U ++ V ∧ Trim (U ++ W :: V) (A ++ P :: B) := by
  induction A generalizing Q with
  | nil => exact ⟨[], Q, rfl, .cons hw h⟩
  | cons R A ih =>
    cases h with
    | @cons _ X _ Q hx h =>
      obtain ⟨U, V, rfl, g⟩ := ih h
      exact ⟨X :: U, V, rfl, .cons hx g⟩

private def early (c : Nat) (a : Fin N) : Bool := decide (a.val < c)

/-- The first cutoff where any part reaches s. A single new label can
    contribute at most one to each part, even if the parts overlap. -/
private theorem cutoff (_hs : 1 ≤ s) (hn : A.length = n + 1)
    (hw : ∀ P ∈ A, P.Pairwise (· < ·) ∧ (n+1)*s ≤ P.length) :
    ∃ c, (∃ P ∈ A, s ≤ (P.filter (early c)).length) ∧
      ∀ P ∈ A, (P.filter (early c)).length ≤ s := by
  let f := fun c => ∃ P ∈ A, s ≤ (P.filter (early c)).length
  have hN : f N := by
    obtain ⟨P, hp⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < A.length)
    refine ⟨P, hp, ?_⟩
    rw [(List.filter_eq_self (l := P) (p := early N)).mpr (fun a _ => decide_eq_true a.isLt)]
    have h := (hw P hp).2
    rw [Nat.succ_mul] at h
    omega
  obtain ⟨c, hc, hl⟩ := exists_min_nat f ⟨_, hN⟩
  have hcN : c ≤ N := Nat.le_of_not_lt (fun e => hl _ e hN)
  refine ⟨c, hc, ?_⟩
  intro P hp
  cases c with
  | zero =>
    have e : P.filter (early 0) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro a _
      simp [early]
    rw [e]
    exact Nat.zero_le _
  | succ c =>
    have hlt : (P.filter (early c)).length < s :=
      Nat.lt_of_not_ge (fun he => hl c (Nat.lt_succ_self _) ⟨P, hp, he⟩)
    let a : Fin N := ⟨c, hcN⟩
    have hsub : P.filter (early (c + 1)) ⊆ a :: P.filter (early c) := by
      intro b hb
      obtain ⟨hbp, hbc⟩ := List.mem_filter.mp hb
      have hbc' : b.val < c+1 := of_decide_eq_true hbc
      by_cases e : b.val = c
      · exact List.mem_cons.mpr (Or.inl (Fin.ext e))
      · exact List.mem_cons_of_mem _ (List.mem_filter.mpr
          ⟨hbp, decide_eq_true (by omega : b.val < c)⟩)
    have nd : (P.filter (early (c + 1))).Nodup :=
      ((hw P hp).1.filter _).imp (fun e => Fin.ne_of_lt e)
    exact Nat.le_trans (nd.length_le_of_subset hsub) hlt

private theorem insert_sep (h : DisjointSeparatedParts (A ++ B) s)
    (hw : W.Pairwise (· < ·) ∧ s ≤ W.length)
    (hf : ∀ P ∈ A ++ B, ∀ x ∈ W, ∀ y ∈ P, x < y) :
    DisjointSeparatedParts (A ++ W :: B) s := by
  obtain ⟨ha, hb, hab⟩ := List.pairwise_append.mp h.2
  constructor
  · intro P hp
    rcases List.mem_append.mp hp with hp | hp
    · exact h.1 _ (List.mem_append.mpr (Or.inl hp))
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hw
    · exact h.1 _ (List.mem_append.mpr (Or.inr hp))
  · refine List.pairwise_append.mpr ⟨ha, List.pairwise_cons.mpr ⟨?_, hb⟩, ?_⟩
    · exact fun P hp => Or.inl (hf P (List.mem_append.mpr (Or.inr hp)))
    · intro P hp Q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Or.inr (fun x hx y hy => hf P (List.mem_append.mpr (Or.inl hp)) y hy x hx)
      · exact hab _ hp _ hq

/-- Recursively discard the scanned prefix from all other parts,
    reinserting the selected part at the original cyclic position. -/
private theorem thin (hs : 1 ≤ s) (hn : A.length = n)
    (hw : ∀ P ∈ A, P.Pairwise (· < ·) ∧ n*s ≤ P.length) :
    ∃ Q, Trim Q A ∧ DisjointSeparatedParts Q s := by
  induction n generalizing A with
  | zero =>
    have e := List.eq_nil_of_length_eq_zero hn
    subst A
    exact ⟨[], .nil, by simp [DisjointSeparatedParts]⟩
  | succ n ih =>
    obtain ⟨c, ⟨P, hp, hwidth⟩, hm⟩ := cutoff hs hn hw
    let W := P.filter (early c)
    have hW : W.Pairwise (· < ·) ∧ s ≤ W.length := ⟨(hw P hp).1.filter _, hwidth⟩
    obtain ⟨L, R, rfl⟩ := List.mem_iff_append.mp hp
    let late := fun X : List (Fin N) => X.filter (fun x => !(early c x))
    have hlen : ((L ++ R).map late).length = n := by
      simp only [List.length_map, List.length_append, List.length_cons] at *
      omega
    have hlate : ∀ X ∈ (L ++ R).map late, X.Pairwise (· < ·) ∧ n*s ≤ X.length := by
      intro X hx
      obtain ⟨T, ht, rfl⟩ := List.mem_map.mp hx
      have ht' : T ∈ L ++ P :: R := by
        simp only [List.mem_append, List.mem_cons] at *
        grind
      obtain ⟨ho, hg⟩ := hw T ht'
      refine ⟨ho.filter _, ?_⟩
      have hr := hm T ht'
      have eq := splitLength T (early c)
      rw [Nat.succ_mul] at hg
      unfold late
      omega
    obtain ⟨Q, htrim, hsep⟩ := ih hlen hlate
    have hf : ∀ T ∈ Q, ∀ x ∈ W, ∀ y ∈ T, x < y := by
      intro T ht x hx y hy
      obtain ⟨X, hX, hs⟩ := htrim.mem T ht
      obtain ⟨Z, _, rfl⟩ := List.mem_map.mp hX
      have h₁ : x.val < c := of_decide_eq_true (List.mem_filter.mp hx).2
      have h₂ := (List.mem_filter.mp (hs hy)).2
      simp [early] at h₂
      omega
    have hsub : Trim Q (L ++ R) := Trim.forget (fun _ => List.filter_sublist.subset) htrim
    obtain ⟨U, V, rfl, g⟩ := hsub.insert (W := W) (P := P) List.filter_sublist.subset
    exact ⟨_, g, insert_sep hsep hW hf⟩

private theorem tr_exists (hp : ∀ P ∈ A, 1 ≤ P.length) :
    ∃ C, IsTransversal A C := by
  induction A with
  | nil => exact ⟨_, .nil⟩
  | cons P A ih =>
    obtain ⟨a, ha⟩ := List.length_pos_iff_exists_mem.mp (hp P List.mem_cons_self)
    obtain ⟨C, hc⟩ := ih (fun _ h => hp _ (List.mem_cons_of_mem _ h))
    exact ⟨a :: C, .cons ha hc⟩

private theorem select {sg : Signotope3 N} {w t : Nat}
    (hs : 1 ≤ s) (hw : w = t*s ∨ (w = 1 ∧ s = 1))
    (ht : 3 ≤ t) (hn : t ≤ A.length)
    (hp : ∀ P ∈ A, P.Pairwise (· < ·) ∧ w ≤ P.length)
    (h : ∀ C, IsTransversal A C → IsCyclicConvex sg C) :
    HasThickConvexType sg t s := by
  have hw' : 1 ≤ w := by
    rcases hw with rfl | ⟨rfl, _⟩
    · exact Nat.mul_pos (by omega) hs
    · exact Nat.le_refl _
  have hpos : ∀ P ∈ A, 1 ≤ P.length := fun P hP => Nat.le_trans hw' (hp _ hP).2
  have hall : ∀ C, IsTransversal (A.take t) C → IsCyclicConvex sg C := by
    intro C hC
    obtain ⟨D, hD⟩ := tr_exists (A := A.drop t)
      (fun _ hP => hpos _ (List.mem_of_mem_drop hP))
    have g := tr_append hC hD
    rw [List.take_append_drop] at g
    exact isCyclicConvex_sublist sg (List.sublist_append_left C D) (h _ g)
  have hlen : (A.take t).length = t := by rw [List.length_take, Nat.min_eq_left hn]
  rcases hw with rfl | ⟨_, rfl⟩
  · obtain ⟨Q, hq, hsep⟩ := thin hs hlen (fun _ hP => hp _ (List.mem_of_mem_take hP))
    exact ⟨Q, hq.length.trans hlen, hsep, fun _ hc => hall _ (hq.lift hc)⟩
  · obtain ⟨C, hC⟩ := tr_exists (A := A.take t)
      (fun _ hP => hpos _ (List.mem_of_mem_take hP))
    have g := singleton_cycle (hall C hC)
    rwa [isTransversal_length hC, hlen] at g

end RCJoin

open RCJoin in
/-- The common convex cycle after deleting the two endpoints gives (13). -/
private theorem rc_join {N t s w : Nat} {sg : Signotope3 N} {x y : Fin N}
    {A B : List (List (Fin N))} (ht : 3 ≤ t) (hs : 1 ≤ s)
    (hw : w = t*s ∨ (w = 1 ∧ s = 1)) (havoid : ¬HasThickConvexType sg t s)
    (ha : SeparatedParts A w) (hb : SeparatedParts B w)
    (ha' : SeparatedParts ([x] :: A ++ [[y]]) 1)
    (hb' : SeparatedParts ([x] :: B ++ [[y]]) 1)
    (hc : ConsecParts sg true ([x] :: A ++ [[y]]))
    (hd : ConsecParts sg false ([x] :: B ++ [[y]])) : A.length + B.length < t := by
  apply Nat.lt_of_not_ge
  intro hle
  apply havoid
  apply select (A := A ++ B.reverse) hs hw ht (by simpa using hle)
  · intro P hp
    rcases List.mem_append.mp hp with g | g
    · exact ha.1 _ g
    · exact hb.1 _ (List.mem_reverse.mp g)
  · exact fun _ ht' => join_cycle ha' hb' hc hd ht'

namespace RankContraction

variable {N a b t s w i j r : Nat} {sg : Signotope3 N} {v : Bool}
  {amb X Y A B C : List (Fin N)} {x y z : Fin N}
  {ps qs rs : List (List (Fin N))}

private theorem head_shrink (hc : ConsecParts sg v (A :: ps)) (h : B ⊆ A) :
    ConsecParts sg v (B :: ps) := by
  match ps with
  | [] | [_] => trivial
  | P::Q::as => exact ⟨fun x hx => hc.1 x (h hx),hc.2⟩

private theorem last_shrink (hc : ConsecParts sg v (ps ++ [A])) (h : B ⊆ A) :
    ConsecParts sg v (ps ++ [B]) := by
  induction ps with
  | nil => trivial
  | cons P ps ih =>
    match ps with
    | [] => trivial
    | [_] => exact ⟨fun x hx y hy z hz => hc.1 x hx y hy z (h hz),trivial⟩
    | _::_::_ => exact ⟨hc.1,ih hc.2⟩

private theorem drop_head (hc : ConsecParts sg v (A :: ps)) : ConsecParts sg v ps := by
  match ps with
  | [] | [_] => trivial
  | _::_::_ => exact hc.2

private theorem drop_end (hc : ConsecParts sg v (ps ++ qs)) : ConsecParts sg v ps := by
  induction ps with
  | nil => trivial
  | cons A ps ih =>
    match ps with
    | [] | [_] => trivial
    | _::_::_ => exact ⟨hc.1,ih hc.2⟩

private theorem last_turn (hc : ConsecParts sg v (ps ++ [A,B,C])) :
    ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ C, sg.chi x y z = v := by
  induction ps with
  | nil => exact hc.1
  | cons P ps ih => exact ih (drop_head hc)

/-- A chain of full parts in a specified set of labels. -/
private structure Chain (sg : Signotope3 N) (v : Bool) (w : Nat)
    (X : List (Fin N)) (ps : List (List (Fin N))) : Prop where
  sep : SeparatedParts ps w
  inside : ∀ A ∈ ps, A ⊆ X
  turns : ConsecParts sg v ps

private theorem Chain.sub (h : Chain sg v w X ps) (hs : X ⊆ amb) : Chain sg v w amb ps :=
  ⟨h.sep, fun A hA => (h.inside A hA).trans hs,h.turns⟩

private theorem Chain.tail (h : Chain sg v w X (A::ps)) : Chain sg v w X ps :=
  ⟨rankSep_tail h.sep, fun P hp => h.inside P (List.mem_cons_of_mem _ hp),drop_head h.turns⟩

private theorem Chain.left (h : Chain sg v w X (ps ++ qs)) : Chain sg v w X ps :=
  ⟨⟨fun P hp => h.sep.1 P (List.mem_append_left _ hp), (List.pairwise_append.mp h.sep.2).1⟩,
    fun P hp => h.inside P (List.mem_append_left _ hp),drop_end h.turns⟩

private theorem Chain.right (h : Chain sg v w X (ps ++ qs)) : Chain sg v w X qs := by
  induction ps with
  | nil => exact h
  | cons _ _ ih => exact ih h.tail

private theorem Chain.first (h : Chain sg v w X (A::ps)) (hw : 1 ≤ w) : ∃ x, x ∈ A :=
  rankPart_nonempty hw h.sep List.mem_cons_self

private theorem Chain.label (h : Chain sg v w X (A::ps)) (hx : x ∈ A) : x ∈ X :=
  h.inside _ List.mem_cons_self hx

private theorem Chain.less (h : Chain sg v w X (A::B::ps)) (hx : x ∈ A) (hy : y ∈ B) : x < y :=
  rankSep_head h.sep hx hy

private theorem split_two {α : Type} {L : List α} {n : Nat} (hl : n+2 ≤ L.length) :
    ∃ ps A B qs, L = ps ++ A::B::qs ∧ ps.length = n := by
  have hd : 2 ≤ (L.drop n).length := by rw [List.length_drop]; omega
  match h : L.drop n with
  | [] | [_] => simp [h] at hd
  | A::B::qs =>
    exact ⟨L.take n,A,B,qs,by rw [← h,List.take_append_drop],
      by rw [List.length_take,Nat.min_eq_left (by omega)]⟩

variable (T : CrossingOrder sg)

private theorem Chain.stem (h : Chain sg v w amb (ps ++ [A,B])) (hx : x ∈ A) (hy : y ∈ B) :
    rankStem T v amb w ps.reverse x (T.time x y) := by
  have h' := h.right
  have h₀ : Chain sg v w amb (ps ++ [A]) := by
    apply Chain.left (qs := [B])
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h
  apply witness_rankStem
  rw [List.reverse_reverse]
  refine ⟨h'.label hx,h.left.sep,h.left.inside,?_,last_shrink h₀.turns
    (fun _ g => List.mem_singleton.mp g ▸ hx),?_⟩
  · intro P hp p hP
    exact (List.pairwise_append.mp h.sep.2).2.2 P hp A (by simp) p hP x hx
  · rintro rs P rfl p hp
    rw [List.append_assoc] at h
    have hl := h.right
    exact (rank_turn_iff T (hl.less hp hx) (hl.tail.less hx hy)).mp
      (last_turn (ps := rs) h.turns p hp x hx y hy)

private theorem Chain.le_rank (hw : 1 ≤ w) {k : Nat}
    (h : Chain sg v w amb ps)
    (hmax : ∀ x ∈ amb, ∀ θ, weakRank T v amb w x θ ≤ k) : ps.length ≤ k+1 := by
  by_cases hl : 2 ≤ ps.length
  · obtain ⟨rs,A,B,qs,e,he⟩ := split_two (n := ps.length-2) (L := ps) (by omega)
    have len := congrArg List.length e
    simp only [List.length_append,List.length_cons] at len
    have hz : qs = [] := List.length_eq_zero_iff.mp (by omega)
    subst qs
    rw [e] at h
    obtain ⟨y,hy⟩ := h.right.tail.first hw
    let θ := if v then T.maxT else 0
    have ht : rankStem T v amb w (A::rs.reverse) y θ := by
      obtain ⟨ha,hw'⟩ := h.right.sep.1 A List.mem_cons_self
      refine ⟨h.right.tail.label hy,ha,hw',fun u hu => ⟨h.right.less hu hy,?_,h.stem T hu hy⟩⟩
      cases v
      · exact Nat.zero_le _
      · exact T.time_le_maxT _ _
    have hk := Nat.le_trans (rankStem_le T hw ht) (hmax y (h.right.tail.label hy) θ)
    rw [List.length_cons,List.length_reverse] at hk
    omega
  · omega

/-- Only the edge at the join must work against every opposite label.
    All earlier turns are already certified by the chain. -/
private structure Good (sg : Signotope3 N) (v left : Bool) (w : Nat) (X Y : List (Fin N))
    (x : Fin N) (ps : List (List (Fin N))) : Prop where
  full : Chain sg v w X ps
  order : ∀ A ∈ ps, ∀ u ∈ A, if left then x < u else u < x
  crossing : ConsecParts sg v (if left then ([x]::ps) ++ [Y] else Y::(ps ++ [[x]]))

variable {left : Bool}

private theorem empty_good : Good sg v left w X Y x [] := by
  refine ⟨⟨by simp [SeparatedParts],by simp,trivial⟩,by simp,?_⟩
  cases left <;> trivial

private theorem Chain.short (h : Chain sg v w X ps)
    (hc : ¬HasThickCup sg t w) (hd : ¬HasThickCap sg t w) : ps.length < t := by
  apply Nat.lt_of_not_ge
  intro hl
  have h' : Chain sg v w X (ps.take t ++ ps.drop t) := by rwa [List.take_append_drop]
  have he : (ps.take t).length = t := by rw [List.length_take,Nat.min_eq_left hl]
  cases v
  · exact hd (he ▸ cap_transversal_of_consec h'.left.sep h'.left.turns)
  · exact hc (he ▸ cup_transversal_of_consec h'.left.sep h'.left.turns)

private noncomputable def goodLengths (sg : Signotope3 N) (v left : Bool) (t w : Nat)
    (X Y : List (Fin N)) (x : Fin N) : List Nat := by
  classical
  exact (List.range t).filter (fun n => decide (∃ ps, Good sg v left w X Y x ps ∧ ps.length = n))

private noncomputable def goodMax (sg : Signotope3 N) (v left : Bool) (t w : Nat)
    (X Y : List (Fin N)) (x : Fin N) : Nat :=
  (0 :: goodLengths sg v left t w X Y x).max (by simp)

open Classical in
private theorem good_attained (sg : Signotope3 N) (v left : Bool) (t w : Nat)
    (X Y : List (Fin N)) (x : Fin N) :
    ∃ ps, Good sg v left w X Y x ps ∧ ps.length = goodMax sg v left t w X Y x := by
  have h : goodMax sg v left t w X Y x ∈ 0 :: goodLengths sg v left t w X Y x :=
    List.max_mem _
  rcases List.mem_cons.mp h with e|h
  · exact ⟨[],empty_good,e.symm⟩
  · exact of_decide_eq_true (List.mem_filter.mp h).2

open Classical in
private theorem Good.bound (h : Good sg v left w X Y x ps)
    (hc : ¬HasThickCup sg t w) (hd : ¬HasThickCap sg t w) :
    ps.length ≤ goodMax sg v left t w X Y x := by
  apply List.le_max_of_mem
  exact List.mem_cons_of_mem _ (List.mem_filter.mpr
    ⟨List.mem_range.mpr (h.full.short hc hd),decide_eq_true ⟨ps,h,rfl⟩⟩)

private theorem good_values (hc : ¬HasThickCup sg t w) (hd : ¬HasThickCap sg t w)
    (v left : Bool) (X Y : List (Fin N)) (x : Fin N) :
    goodMax sg v left t w X Y x < t := by
  obtain ⟨ps,g,e⟩ := good_attained sg v left t w X Y x
  exact e ▸ g.full.short hc hd

private theorem glue (h : ConsecParts sg v (ps ++ [Y])) (g : ConsecParts sg v (X::qs))
    (hp : ∀ A ∈ ps, A ⊆ X) (hq : ∀ A ∈ qs, A ⊆ Y) : ConsecParts sg v (ps ++ qs) := by
  induction ps with
  | nil => exact drop_head g
  | cons A ps ih =>
    have s := hp A List.mem_cons_self
    have d := ih (drop_head h) (fun B hb => hp B (List.mem_cons_of_mem _ hb))
    match ps with
    | [] => exact head_shrink g s
    | [B] =>
      match qs with
      | [] => trivial
      | C::cs => exact ⟨fun a ha b hb c hc => h.1 a ha b hb c (hq _ List.mem_cons_self hc),d⟩
    | B::C::cs => exact ⟨h.1,d⟩

private theorem joined (hw : 1 ≤ w) (hx : x ∈ X) (hy : y ∈ Y)
    (hs : ∀ u ∈ X, ∀ z ∈ Y, u < z)
    (h : Good sg v true w X Y x ps) (g : Good sg v false w Y X y qs) :
    SeparatedParts (ps ++ qs) w ∧ SeparatedParts ([x] :: (ps ++ qs) ++ [[y]]) 1 ∧
      ConsecParts sg v ([x] :: (ps ++ qs) ++ [[y]]) := by
  have hx' : ∀ A ∈ [x]::ps, A ⊆ X := by
    intro A hA
    rcases List.mem_cons.mp hA with rfl | ha
    · exact fun _ hm => List.mem_singleton.mp hm ▸ hx
    exact h.full.inside A ha
  have hy' : ∀ A ∈ qs ++ [[y]], A ⊆ Y := by
    intro A hA
    rcases List.mem_append.mp hA with ha | ha
    · exact g.full.inside A ha
    rw [List.mem_singleton.mp ha]
    exact fun _ hm => List.mem_singleton.mp hm ▸ hy
  have s₁ := h.full.sep
  have s₂ := g.full.sep
  have cross : ∀ A ∈ [x]::ps, ∀ B ∈ qs ++ [[y]], ∀ u ∈ A, ∀ z ∈ B, u < z :=
    fun A ha B hb u hu z hz => hs u (hx' A ha hu) z (hy' B hb hz)
  have sw : SeparatedParts (ps ++ qs) w := by
    refine ⟨?_,List.pairwise_append.mpr ⟨s₁.2,s₂.2,fun A ha B hb =>
      cross A (List.mem_cons_of_mem _ ha) B (List.mem_append_left _ hb)⟩⟩
    intro A ha
    exact (List.mem_append.mp ha).elim (s₁.1 A) (s₂.1 A)
  have ec : ([x]::(ps ++ qs)) ++ [[y]] = ([x]::ps) ++ (qs ++ [[y]]) := by simp
  refine ⟨sw,⟨?_,?_⟩,?_⟩
  · intro A hA
    rcases List.mem_append.mp hA with hm | hm
    · rcases List.mem_cons.mp hm with rfl | hm
      · simp
      exact ⟨(sw.1 A hm).1,Nat.le_trans hw (sw.1 A hm).2⟩
    rw [List.mem_singleton.mp hm]
    simp
  · rw [ec]
    refine List.pairwise_append.mpr ⟨List.pairwise_cons.mpr ⟨?_,s₁.2⟩,
      List.pairwise_append.mpr ⟨s₂.2,by simp,?_⟩,cross⟩
    · intro A hA u hu z hz
      rw [List.mem_singleton.mp hu]
      exact h.order A hA z hz
    · intro A hA B hB u hu z hz
      rw [List.mem_singleton.mp hB] at hz
      rw [List.mem_singleton.mp hz]
      exact g.order A hA u hu
  · rw [ec]
    exact glue h.crossing g.crossing hx' hy'

private theorem join_sum (ht : 3 ≤ t) (hs : 1 ≤ s) (hw : 1 ≤ w)
    (width : w = t*s ∨ (w = 1 ∧ s = 1)) (avoid : ¬HasThickConvexType sg t s)
    (hx : x ∈ X) (hy : y ∈ Y) (hsep : ∀ u ∈ X, ∀ z ∈ Y, u < z) :
    goodMax sg true true t w X Y x + goodMax sg false true t w X Y x +
    goodMax sg true false t w Y X y + goodMax sg false false t w Y X y < t := by
  obtain ⟨p,hp,ep⟩ := good_attained sg true true t w X Y x
  obtain ⟨q,hq,eq⟩ := good_attained sg false true t w X Y x
  obtain ⟨u,hu,eu⟩ := good_attained sg true false t w Y X y
  obtain ⟨z,hz,ez⟩ := good_attained sg false false t w Y X y
  obtain ⟨s₁,s₁',c₁⟩ := joined hw hx hy hsep hp hu
  obtain ⟨s₂,s₂',c₂⟩ := joined hw hx hy hsep hq hz
  have hh := rc_join ht hs width avoid s₁ s₂ s₁' s₂' c₁ c₂
  simp only [List.length_append] at hh
  omega

variable {X₀ Y₀ : List (Fin N)} {α β γ δ : Nat}

private theorem left_edge (hw : 1 ≤ w)
    (hc : ¬HasThickCup sg t w) (hd : ¬HasThickCap sg t w) (hx : X₀ ⊆ X)
    (hg : ∀ x ∈ X₀, goodMax sg v true t w X Y x ≤ α)
    (h : Chain sg v w X₀ (ps ++ [A,B])) (hl : ps.length = α) :
    ∃ u ∈ A, ∃ z ∈ B, ∃ y ∈ Y, sg.chi u z y ≠ v := by
  apply Classical.byContradiction
  intro hn
  have turn : ∀ u ∈ A, ∀ z ∈ B, ∀ y ∈ Y, sg.chi u z y = v := by
    intro u hu z hz y hy
    exact Classical.byContradiction (fun e => hn ⟨u,hu,z,hz,y,hy,e⟩)
  have he : ConsecParts sg v ((ps ++ [A,B]) ++ [Y]) := by
    rw [List.append_assoc]
    exact rankConsec_push h.turns turn
  have hlen : (ps ++ [A,B]).length = α+2 := by simp [hl]
  generalize ps ++ [A,B] = L at h he hlen
  cases L with
  | nil => simp at hlen
  | cons P L =>
    obtain ⟨x,hx'⟩ := h.first hw
    have g : Good sg v true w X Y x L :=
      ⟨h.tail.sub hx,fun Q hQ u hu => (List.pairwise_cons.mp h.sep.2).1 Q hQ x hx' u hu,
       head_shrink (ps := L ++ [Y]) he (fun _ hm => List.mem_singleton.mp hm ▸ hx')⟩
    have := Nat.le_trans (g.bound hc hd) (hg _ (h.label hx'))
    simp only [List.length_cons] at hlen
    omega

private theorem right_edge (hw : 1 ≤ w)
    (hc : ¬HasThickCup sg t w) (hd : ¬HasThickCap sg t w) (hy : Y₀ ⊆ Y)
    (hg : ∀ y ∈ Y₀, goodMax sg v false t w Y X y ≤ γ)
    (h : Chain sg v w Y₀ (A::B::qs)) (hl : qs.length = γ) :
    ∃ x ∈ X, ∃ z ∈ A, ∃ u ∈ B, sg.chi x z u ≠ v := by
  apply Classical.byContradiction
  intro hn
  have turn : ∀ x ∈ X, ∀ z ∈ A, ∀ u ∈ B, sg.chi x z u = v := by
    intro x hx z hz u hu
    exact Classical.byContradiction (fun e => hn ⟨x,hx,z,hz,u,hu,e⟩)
  have he : ConsecParts sg v (X::A::B::qs) := ⟨turn,h.turns⟩
  have hlen : (A::B::qs).length = γ+2 := by simp [hl]
  obtain ⟨L,P,e⟩ := (List.eq_nil_or_concat (A::B::qs)).resolve_left (by simp)
  rw [List.concat_eq_append] at e
  rw [e] at h he hlen
  obtain ⟨y,hy'⟩ := h.right.first hw
  have g : Good sg v false w Y X y L :=
    ⟨h.left.sub hy,fun Q hQ u hu => (List.pairwise_append.mp h.sep.2).2.2 Q hQ P
       (by simp) u hu y hy',
     last_shrink (ps := X::L) he (fun _ hm => List.mem_singleton.mp hm ▸ hy')⟩
  have := Nat.le_trans (g.bound hc hd) (hg _ (h.right.label hy'))
  simp only [List.length_append,List.length_singleton] at hlen
  omega

/-- Finish at a singleton in the last part. Each preceding full part adds one edge. -/
private theorem finish_stem (hw : 1 ≤ w)
    (h : Chain sg v w amb (A::B::qs))
    (hin : ∀ u ∈ A, ∀ z ∈ B, rankStem T v amb w ps u (T.time u z))
    (hmax : ∀ x ∈ amb, ∀ θ, weakRank T v amb w x θ ≤ a) :
    ps.length + qs.length + 1 ≤ a := by
  induction qs generalizing A B ps with
  | nil =>
    obtain ⟨z,hz⟩ := h.tail.first hw
    let θ := if v then T.maxT else 0
    obtain ⟨ha,hw'⟩ := h.sep.1 A List.mem_cons_self
    have ht : rankStem T v amb w (A::ps) z θ := by
      refine ⟨h.tail.label hz,ha,hw',fun u hu => ⟨h.less hu hz,?_,hin u hu z hz⟩⟩
      cases v
      · exact Nat.zero_le _
      · exact T.time_le_maxT _ _
    exact Nat.le_trans (rankStem_le T hw ht) (hmax z (h.tail.label hz) θ)
  | cons C qs ih =>
    have hn : ∀ z ∈ B, ∀ y ∈ C, rankStem T v amb w (A::ps) z (T.time z y) := by
      intro z hz y hy
      obtain ⟨ha,hw'⟩ := h.sep.1 A List.mem_cons_self
      refine ⟨h.tail.label hz,ha,hw',fun u hu => ⟨h.less hu hz,?_,hin u hu z hz⟩⟩
      exact (rank_turn_iff T (h.less hu hz) (h.tail.less hz hy)).mp (h.turns.1 u hu z hz y hy)
    have := ih h.tail hn
    simp only [List.length_cons] at this ⊢
    omega

private theorem fail_time (hu : x < z) (hz : z < y) (he : sg.chi x z y ≠ v) :
    rankTimeLE v (T.time x y) (T.time x z) := by
  cases h : sg.chi x z y <;> cases v
  · exact (he h).elim
  · exact Nat.le_of_lt (T.neg_order hu hz h).2
  · exact Nat.le_of_lt (T.pos_order hu hz h).1
  · exact (he h).elim

/-- The length here counts edges. The sign parameter gives both inequalities. -/
private theorem cup_len_le_left (hw : 1 ≤ w)
    (hc : ¬HasThickCup sg t w) (hd : ¬HasThickCap sg t w)
    (hx : X₀ ⊆ X) (hs : X ⊆ amb) (hsep : ∀ x ∈ X, ∀ y ∈ Y, x < y)
    (hg : ∀ x ∈ X₀, goodMax sg v true t w X Y x ≤ α)
    (hcol : ∀ x ∈ X, ∀ y ∈ Y, weakRank T v amb w x (T.time x y) = i)
    (hi : i ≤ a) (hmax : ∀ x ∈ amb, ∀ θ, weakRank T v amb w x θ ≤ a)
    (h : Chain sg v w X₀ ps) :
    ps.length - 1 ≤ α + a - i + 2 := by
  by_cases hl : α+2 ≤ ps.length
  · obtain ⟨as,A,B,bs,rfl,he⟩ := split_two hl
    have hp : Chain sg v w X₀ (as ++ [A,B]) := by
      apply Chain.left (qs := bs)
      simpa using h
    obtain ⟨u,hu,z,hz,y,hy,hbad⟩ := left_edge hw hc hd hx hg hp he
    have ux := hx (h.right.label hu)
    have zx := hx (h.right.tail.label hz)
    have huz := h.right.less hu hz
    obtain ⟨stem,hin,hlen⟩ := weakRank_attained T (w := w) (v := v) (θ := T.time u y) (hs ux)
    rw [hcol u ux y hy] at hlen
    have hzstem := rankStem_replace T (hs zx) huz
      (rankStem_mono T hin (fail_time T huz (hsep z zx y hy) hbad))
    simp only [List.length_append,List.length_cons]
    match bs with
    | [] | [_] => simp; omega
    | C::D::rs =>
      have f := h.right.sub (hx.trans hs)
      have start : ∀ c ∈ C, ∀ d ∈ D, rankStem T v amb w stem c (T.time c d) := by
        intro c hC d hD
        have hzc := f.tail.less hz hC
        have hcd := f.tail.tail.less hC hD
        have t₁ := (rank_turn_iff T huz hzc).mp (f.turns.1 u hu z hz c hC)
        have t₂ := (rank_turn_iff T hzc hcd).mp (f.tail.turns.1 z hz c hC d hD)
        exact rankStem_mono T (rankStem_replace T (f.tail.tail.label hC) hzc
          (rankStem_mono T hzstem t₁)) t₂
      have := finish_stem T hw f.tail.tail start hmax
      simp only [List.length_cons]
      omega
  · omega

private theorem time_extreme (v : Bool) (f : Fin N → Nat) (hn : ∃ x, x ∈ A) :
    ∃ z ∈ A, ∀ u ∈ A, rankTimeLE v (f u) (f z) := by
  apply extremalInList (fun u z => rankTimeLE v (f u) (f z))
  · intro u z
    cases v <;> exact Nat.le_total _ _
  · exact fun _ _ _ => rankTimeLE_trans
  · obtain ⟨x,hx⟩ := hn
    exact fun e => by simp [e] at hx

private theorem time_swap {u z : Nat} (h : rankTimeLE v u z) : rankTimeLE (!v) z u := by
  cases v <;> exact h

private theorem before_last {u : Fin N} (hxu : x < u) (huz : u < z) (hzy : z < y)
    (h : sg.chi u z y = v) (g : sg.chi x z y ≠ v) : sg.chi x u z = !v := by
  have hn : sg.chi x u z ≠ v := by
    intro he
    exact g (sg.packet_all_eq hxu huz hzy v he h).2
  cases e : sg.chi x u z <;> cases v <;> first | rfl | exact (hn e).elim

/-- With the sign reversed, replace the endpoint x separately by every
    member of the penultimate part. The entire part then contributes one
    more edge at the same threshold. -/
private theorem extra_edge {V : List (Fin N)} {θ : Nat} (hw : 1 ≤ w)
    (hx : x ∈ amb) (hz : z ∈ amb) (hv : V ⊆ amb)
    (hs : V.Pairwise (· < ·)) (hl : w ≤ V.length)
    (hord : ∀ u ∈ V, x < u ∧ u < z)
    (hcol : ∀ u ∈ V, weakRank T (!v) amb w x (T.time x u) = j)
    (hturn : ∀ u ∈ V, sg.chi x u z = !v)
    (htime : ∀ u ∈ V, rankTimeLE v θ (T.time u z)) :
    j+1 ≤ weakRank T (!v) amb w z θ := by
  obtain ⟨p,hp,he⟩ := time_extreme v (T.time x) (List.length_pos_iff_exists_mem.mp
    (Nat.le_trans hw hl))
  obtain ⟨as,ha,hlen⟩ := weakRank_attained T (v := !v) (w := w) (θ := T.time x p) hx
  rw [hcol p hp] at hlen
  have h : rankStem T (!v) amb w (V::as) z θ := by
    refine ⟨hz,hs,hl,fun u hu => ?_⟩
    obtain ⟨hxu,huz⟩ := hord u hu
    have h₁ := rankStem_mono T ha (time_swap (he u hu))
    have h₂ := rankStem_replace T (hv hu) hxu h₁
    exact ⟨huz,time_swap (htime u hu),
      rankStem_mono T h₂ ((rank_turn_iff T hxu huz).mp (hturn u hu))⟩
  simpa only [List.length_cons,hlen] using rankStem_le T hw h

/-- Cut at the last oriented time from U to z. The original sign skips V,
    while the opposite sign uses V in full. -/
private theorem both_ranks {U V : List (Fin N)} (hw : 1 ≤ w)
    (h : Chain sg v w amb (ps ++ [U,V,A])) (hx : x ∈ amb) (hz : z ∈ A)
    (hxv : ∀ u ∈ V, x < u)
    (hcol : ∀ u ∈ V, weakRank T (!v) amb w x (T.time x u) = j)
    (hturn : ∀ u ∈ V, sg.chi x u z = !v) :
    ∃ θ, ps.length + 1 ≤ weakRank T v amb w z θ ∧ j+1 ≤ weakRank T (!v) amb w z θ := by
  have f := h.right
  obtain ⟨u,hu,he⟩ := time_extreme v (fun u => T.time u z) (f.first hw)
  obtain ⟨p,hp⟩ := f.tail.first hw
  have h₀ : Chain sg v w amb ((ps ++ [U]) ++ [V,A]) := by simpa using h
  have zm := f.tail.tail.label hz
  have hs := rankStem_replace T zm (f.tail.less hp hz) (h₀.stem T hp hz)
  simp only [List.reverse_append,List.reverse_singleton,List.cons_append,List.nil_append] at hs
  let θ := T.time u z
  refine ⟨θ,?_,?_⟩
  · have hnew : rankStem T v amb w (U::ps.reverse) z θ :=
      ⟨zm,hs.2.1,hs.2.2.1,fun q hq =>
        ⟨(hs.2.2.2 q hq).1,he q hq,(hs.2.2.2 q hq).2.2⟩⟩
    simpa only [List.length_cons,List.length_reverse] using rankStem_le T hw hnew
  · obtain ⟨hV,hwidth⟩ := f.tail.sep.1 V List.mem_cons_self
    apply extra_edge T hw hx zm (f.tail.inside V List.mem_cons_self) hV hwidth
      (fun q hq => ⟨hxv q hq,f.tail.less hq hz⟩) hcol hturn
    intro q hq
    have huq := f.less hu hq
    have hqz := f.tail.less hq hz
    have eq := f.turns.1 u hu q hq z hz
    cases v
    · exact Nat.le_of_lt (T.neg_order huq hqz eq).1
    · exact Nat.le_of_lt (T.pos_order huq hqz eq).2

/-- At the right secant the whole prefix fits, including its last full
    part. A failing turn reverses the order of the two times at z. -/
private theorem secant_rank {U V : List (Fin N)} (hw : 1 ≤ w)
    (h : Chain sg v w amb (ps ++ [U,V,A])) (hz : z ∈ A)
    (hxv : ∀ u ∈ V, x < u) (hturn : ∀ u ∈ V, sg.chi x u z = !v) :
    ps.length + 2 ≤ weakRank T v amb w z (T.time x z) := by
  have h₀ : Chain sg v w amb ((ps ++ [U]) ++ [V,A]) := by simpa using h
  have f := h₀.right
  obtain ⟨hV,hwidth⟩ := f.sep.1 V List.mem_cons_self
  have stem : rankStem T v amb w (V::(ps ++ [U]).reverse) z (T.time x z) := by
    refine ⟨f.tail.label hz,hV,hwidth,fun u hu => ⟨f.less hu hz,?_,h₀.stem T hu hz⟩⟩
    cases v
    · exact Nat.le_of_lt (T.pos_order (hxv u hu) (f.less hu hz) (hturn u hu)).2
    · exact Nat.le_of_lt (T.neg_order (hxv u hu) (f.less hu hz) (hturn u hu)).1
  simpa only [List.length_cons,List.length_reverse,List.length_append,List.length_nil,Nat.add_assoc]
    using rankStem_le T hw stem

variable {i' j' : Nat}

/-- The two rank tests bound the failing prefix by the smaller of the actual
    secant increment and the adaptive loss, with one extra edge allowed. -/
private theorem cup_len_le_right (hw : 1 ≤ w)
    (hc : ¬HasThickCup sg t w) (hd : ¬HasThickCap sg t w)
    (hy : Y₀ ⊆ Y) (hs : Y ⊆ amb) (hx : X ⊆ amb) (hsep : ∀ x ∈ X, ∀ y ∈ Y, x < y)
    (hg : ∀ y ∈ Y₀, goodMax sg v false t w Y X y ≤ γ)
    (hcol : ∀ x ∈ X, ∀ y ∈ Y, weakRank T (!v) amb w x (T.time x y) = j)
    (hright : ∀ x ∈ X, ∀ y ∈ Y, weakRank T v amb w y (T.time x y) = i')
    (hdom : ∀ z ∈ Y, ∀ θ, i+1 ≤ weakRank T v amb w z θ →
      j+1 ≤ weakRank T (!v) amb w z θ →
      (weakRank T v amb w z θ - i) + (weakRank T (!v) amb w z θ - j) ≤ r)
    (h : Chain sg v w Y₀ ps) :
    ps.length - 1 ≤ γ + i + min (i'-i) r + 2 := by
  by_cases hlen : γ+4 ≤ ps.length
  · obtain ⟨as,U,V,bs,he,hl⟩ := split_two (n := ps.length - γ - 4) (L := ps) (by omega)
    have hbs := congrArg List.length he
    simp only [List.length_append,List.length_cons] at hbs
    match bs with
    | [] | [_] => simp at hbs; omega
    | A::B::qs =>
      simp only [List.length_cons] at hbs
      rw [he] at h
      have f := h.right
      obtain ⟨x,hxm,z,hz,y,hy',hbad⟩ := right_edge hw hc hd hy hg f.tail.tail (by omega)
      have hzY := hy (f.tail.tail.label hz)
      have hp : Chain sg v w Y₀ (as ++ [U,V,A]) := by
        apply Chain.left (qs := B::qs)
        simpa using h
      have hV : V ⊆ Y := (f.tail.inside _ List.mem_cons_self).trans hy
      have hxv (u) (hu : u ∈ V) := hsep x hxm u (hV hu)
      have hturn (u) (hu : u ∈ V) := before_last (hxv u hu) (f.tail.less hu hz)
        (f.tail.tail.less hz hy') (f.tail.turns.1 u hu z hz y hy') hbad
      have hsec := secant_rank T hw (hp.sub (hy.trans hs)) hz hxv hturn
      rw [hright x hxm z hzY] at hsec
      obtain ⟨θ,h₁,h₂⟩ := both_ranks T hw (hp.sub (hy.trans hs)) (hx hxm) hz
        hxv (fun u hu => hcol x hxm u (hV hu)) hturn
      have hsmall : as.length + 1 ≤ i+r := by
        by_cases hlt : i+1 ≤ weakRank T v amb w z θ
        · have := hdom z hzY θ hlt h₂
          omega
        · omega
      have hk : as.length + 2 ≤ i + min (i'-i) r + 1 := by omega
      omega
  · omega

/-- Recompute the two ranks in a retained set. Removing the final
    singleton from a witness leaves a chain of full parts. -/
private theorem reset (hw : 1 ≤ w)
    (h : ∀ ps, Chain sg v w X ps → ps.length - 1 ≤ a)
    (x : Fin N) (hx : x ∈ X) (θ : Nat) : weakRank T v X w x θ ≤ a+1 := by
  obtain ⟨qs,hq,hl⟩ := weakRank_attained T (v := v) (w := w) (θ := θ) hx
  have hc : Chain sg v w X qs.reverse :=
    ⟨(rankStem_separated T hw hq).1,fun A ha =>
      rankStem_subsets T hw hq A (List.mem_reverse.mp ha), rankStem_consec T hw hq⟩
  have := h _ hc
  rw [List.length_reverse,hl] at this
  omega

private noncomputable def mass (X : List (Fin N)) (w : Nat) :=
  maxCupRank T X w + maxCapRank T X w

private theorem reset_sum (hw : 1 ≤ w)
    (h : ∀ ps, Chain sg true w X ps → ps.length - 1 ≤ a)
    (g : ∀ ps, Chain sg false w X ps → ps.length - 1 ≤ b) :
    mass T X w ≤ a+b+2 := by
  have box : RankBox T X w (a+1) (b+1) :=
    fun x hx θ => ⟨reset T hw h x hx θ,reset T hw g x hx θ⟩
  have := (rankBox_iff T).mp box
  unfold mass
  omega

private theorem good_class (ht : 3 ≤ t) (hc : ¬HasThickCup sg t w)
    (hd : ¬HasThickCap sg t w) (left : Bool) (X Y : List (Fin N)) (hp : 0 < X.length) :
    ∃ (x : Fin N) (Z : List (Fin N)), x ∈ X ∧ Z.Sublist X ∧ X.length ≤ t*t*Z.length ∧
      ∀ v, ∀ u ∈ Z, goodMax sg v left t w X Y u ≤ goodMax sg v left t w X Y x := by
  obtain ⟨U,hU,h₁,hu⟩ := Anchors.pigeon X t (by omega)
    (goodMax sg true left t w X Y) (fun x _ => good_values hc hd _ _ _ _ x)
  obtain ⟨V,hV,h₂,hv⟩ := Anchors.pigeon U t (by omega)
    (goodMax sg false left t w X Y) (fun x _ => good_values hc hd _ _ _ _ x)
  have hl := Anchors.mul_chain h₁ h₂
  obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp (Anchors.positive hp hl)
  refine ⟨x,V,(hV.trans hU).subset hx,hV.trans hU,hl,?_⟩
  intro v u h
  cases v
  · exact Nat.le_of_eq (hv u h x hx)
  · exact Nat.le_of_eq (hu u (hV.subset h) x (hV.subset hx))

private def NoDom (amb : List (Fin N)) (w a b r : Nat) (X Y : List (Fin N)) :=
  ∀ x ∈ X, ∀ y ∈ Y, ∀ u ≤ a+b, ∀ z ≤ a+b,
    let p := walkPath T amb w a b x u
    let q := walkPath T amb w a b y z
    p.1+1 ≤ q.1 → p.2+1 ≤ q.2 → (q.1-p.1) + (q.2-p.2) ≤ r

private theorem compare_ranks (box : RankBox T amb w a b) (dom : NoDom T amb w a b r X Y)
    (hY : Y ⊆ amb) (hx : x ∈ X) (hv : visitsVertex T amb w a b x i j) :
    ∀ z ∈ Y, ∀ θ, i+1 ≤ cupRank T amb w z θ → j+1 ≤ capRank T amb w z θ →
      (cupRank T amb w z θ-i) + (capRank T amb w z θ-j) ≤ r := by
  obtain ⟨u,hu,eq⟩ := hv
  intro z hz θ
  obtain ⟨k,hk,eg⟩ := visitsVertex_rank T box (hY hz) θ
  simpa only [eq,eg] using dom x hx z hz u hu k hk

/-- Both strictly positive increments are charged together by (G).
    If either vanishes only the other truncated increment remains. -/
private theorem one_loss (h : i+1 ≤ i' → j+1 ≤ j' → (i'-i) + (j'-j) ≤ r) :
    min (i'-i) r + min (j'-j) r ≤ r := by
  by_cases hi : i+1 ≤ i'
  · by_cases hj : j+1 ≤ j'
    · have := h hi hj
      omega
    · omega
  · omega

private theorem balance (ht : 3 ≤ t) (hs : 1 ≤ s) (hw : 1 ≤ w)
    (width : w = t*s ∨ (w = 1 ∧ s = 1)) (avoid : ¬HasThickConvexType sg t s)
    (hc : ¬HasThickCup sg t w) (hd : ¬HasThickCap sg t w)
    (box : RankBox T amb w a b) (dom : NoDom T amb w a b r X Y)
    (hX : X ⊆ amb) (hY : Y ⊆ amb)
    (hsep : ∀ x ∈ X, ∀ y ∈ Y, x < y)
    (col : ∀ x ∈ X, ∀ y ∈ Y, cupRank T amb w x (T.time x y) = i ∧
      capRank T amb w x (T.time x y) = j)
    (col' : ∀ x ∈ X, ∀ y ∈ Y, cupRank T amb w y (T.time x y) = i' ∧
      capRank T amb w y (T.time x y) = j')
    (visit : ∀ x ∈ X, visitsVertex T amb w a b x i j)
    (hp : 0 < X.length) (hq : 0 < Y.length) :
    ∃ X₀ Y₀, X₀.Sublist X ∧ Y₀.Sublist Y ∧ X.length ≤ t*t*X₀.length ∧
      Y.length ≤ t*t*Y₀.length ∧ mass T X₀ w + mass T Y₀ w ≤ t+(a+b)+r+11 := by
  obtain ⟨x,X₀,hx,h₁,h₂,hg⟩ := good_class ht hc hd true X Y hp
  obtain ⟨y,Y₀,hy,h₃,h₄,hf⟩ := good_class ht hc hd false Y X hq
  have hj := join_sum ht hs hw width avoid hx hy hsep
  have H := compare_ranks T box dom hY hx (visit x hx)
  have hij := box x (hX hx) (T.time x y)
  rw [(col x hx y hy).1,(col x hx y hy).2] at hij
  have htogether := H y hy (T.time x y)
  rw [(col' x hx y hy).1,(col' x hx y hy).2] at htogether
  have hmin := one_loss htogether
  have l₁ (ps) := cup_len_le_left T (ps := ps) hw hc hd h₁.subset hX hsep (hg true)
    (fun x hx y hy => (col x hx y hy).1) hij.1 (fun x hx θ => (box x hx θ).1)
  have l₂ (ps) := cup_len_le_left T (ps := ps) hw hc hd h₁.subset hX hsep (hg false)
    (fun x hx y hy => (col x hx y hy).2) hij.2 (fun x hx θ => (box x hx θ).2)
  have r₁ (ps) := cup_len_le_right T (ps := ps) (i := i) (r := r) hw hc hd h₃.subset hY hX hsep (hf true)
    (fun x hx y hy => (col x hx y hy).2) (fun x hx y hy => (col' x hx y hy).1) H
  have r₂ (ps) := cup_len_le_right T (ps := ps) (i := j) (r := r) hw hc hd h₃.subset hY hX hsep (hf false)
    (fun x hx y hy => (col x hx y hy).1) (fun x hx y hy => (col' x hx y hy).2)
    (fun z hz θ e d => Nat.le_trans (Nat.le_of_eq (Nat.add_comm _ _)) (H z hz θ d e))
  have L := reset_sum T hw (X := X₀) l₁ l₂
  have R := reset_sum T hw (X := Y₀) r₁ r₂
  exact ⟨X₀,Y₀,h₁,h₃,h₂,h₄,by omega⟩

private theorem tiny_mass (hw : 1 ≤ w) (hl : X.length ≤ 1) : mass T X w = 0 := by
  have H (v : Bool) (x : Fin N) (hx : x ∈ X) (θ : Nat) : weakRank T v X w x θ ≤ 0 := by
    obtain ⟨ps,hp,he⟩ := weakRank_attained T (v := v) (w := w) (θ := θ) hx
    cases ps with
    | nil => exact Nat.le_of_eq he.symm
    | cons A ps =>
      obtain ⟨u,hu⟩ := List.length_pos_iff_exists_mem.mp (Nat.le_trans hw hp.2.2.1)
      have hux := (hp.2.2.2 u hu).1
      have hm := rankStem_subsets T hw hp A List.mem_cons_self hu
      match X with
      | [] => simp at hx
      | [_] => rw [List.mem_singleton.mp hx,List.mem_singleton.mp hm] at hux; omega
      | _::_::_ => simp at hl
  have hbox : RankBox T X w 0 0 := fun x hx θ => ⟨H true x hx θ,H false x hx θ⟩
  have := (rankBox_iff T).mp hbox
  unfold mass
  omega

private theorem cut_middle {S : List (Fin N)} (hn : S.Nodup) (hl : 2 ≤ S.length) :
    ∃ U V, U ⊆ S ∧ V ⊆ S ∧ U.Pairwise (· < ·) ∧ V.Pairwise (· < ·) ∧
      (∀ x ∈ U, ∀ y ∈ V, x < y) ∧ S.length ≤ 3*U.length ∧ S.length ≤ 3*V.length := by
  obtain ⟨ho,he,hm⟩ := sortFin_spec S hn
  let k := S.length/2
  have hp := List.pairwise_append.mp (show ((sortFin S).take k ++ (sortFin S).drop k).Pairwise
    (· < ·) by rwa [List.take_append_drop])
  exact ⟨_,_,fun x hx => (hm x).mp (List.mem_of_mem_take hx),
    fun y hy => (hm y).mp (List.mem_of_mem_drop hy),hp.1,hp.2.1,hp.2.2,
    by rw [List.length_take,he]; unfold k; omega,
    by rw [List.length_drop,he]; unfold k; omega⟩

private theorem contract_min {m n E : Nat}
    (he : E = a+b-t) (hl : 1000 ≤ E)
    (h : m+n ≤ t+(a+b)+(3*E+4)/5+11) :
    100*(min m n - t) ≤ 81*E := by
  have : min m n - t ≤ (E + (3*E+4)/5 + 11)/2 := by omega
  omega

/-- Contract one common exit and flag class. The second extraction
    uses the transposed matrix, fixing the vertex on the right path. -/
private theorem contract_class {E : Nat} {S : List (Fin N)}
    (ht : 3 ≤ t) (hs : 1 ≤ s) (hw : 1 ≤ w)
    (width : w = t*s ∨ (w = 1 ∧ s = 1)) (avoid : ¬HasThickConvexType sg t s)
    (hc : ¬HasThickCup sg t w) (hd : ¬HasThickCap sg t w)
    (ha : a < t) (hb : b < t) (he : E = a+b-t) (hl : 1000 ≤ E)
    (box : RankBox T amb w a b) (sub : S ⊆ amb) (hn : S.Nodup)
    (dom : NoDom T amb w a b ((3*E+4)/5) S S) :
    ∃ Z : List (Fin N), Z.Pairwise (· < ·) ∧ 100*(mass T Z w-t) ≤ 81*E ∧
      S.length ≤ 3*((2*t)^30*(t*t))*Z.length := by
  by_cases hsmall : S.length ≤ 1
  · obtain ⟨ho,hh,_⟩ := sortFin_spec S hn
    refine ⟨sortFin S,ho,?_,?_⟩
    · rw [tiny_mass T hw (by omega)]
      omega
    · rw [hh]
      apply Nat.le_mul_of_pos_left
      exact Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos (by omega))
        (Nat.mul_pos (by omega) (by omega)))
  obtain ⟨U,V,u,v,uo,vo,sep,us,vs⟩ := cut_middle hn (by omega)
  have up : 0 < U.length := by omega
  have vp : 0 < V.length := by omega
  obtain ⟨A,B,i,j,au,bv,ao,bo,asize,bsize,col,visit⟩ :=
    two_anchor_color_lemma T ht ha hb box (u.trans sub) (v.trans sub) uo vo up vp (.inl sep)
  have ap := Anchors.positive up asize
  have bp := Anchors.positive vp bsize
  have ab : ∀ x ∈ A, ∀ y ∈ B, x < y := fun x hx y hy => sep x (au hx) y (bv hy)
  obtain ⟨Y,X,i',j',yb,xa,yo,xo,ysize,xsize,col',_⟩ :=
    two_anchor_color_lemma T ht ha hb box ((bv.trans v).trans sub) ((au.trans u).trans sub)
      bo ao bp ap (.inr (fun y hy x hx => ab x hx y hy))
  have loss : ∀ m n l : Nat, m ≤ 64*(2*t)^2*(32*t+1)^2*(t*t)*n →
      n ≤ 64*(2*t)^2*(32*t+1)^2*(t*t)*l → m ≤ (2*t)^30*l := by
    intro m n l h₁ h₂
    have h := Anchors.mul_chain (Nat.le_trans h₁ (Nat.mul_le_mul_right n (rc_two_anchor_loss ht)))
      (Nat.le_trans h₂ (Nat.mul_le_mul_right l (rc_two_anchor_loss ht)))
    rw [← Nat.pow_add] at h
    exact h
  have xs := loss _ _ _ asize xsize
  have ys := loss _ _ _ bsize ysize
  have Xs := (xa.trans au).trans u
  have Ys := (yb.trans bv).trans v
  obtain ⟨X₀,Y₀,hx,hy,lx,ly,hm⟩ := balance T ht hs hw width avoid hc hd box
    (r := (3*E+4)/5) (X := X) (Y := Y)
    (fun x hh y hg => dom x (Xs hh) y (Ys hg)) (Xs.trans sub) (Ys.trans sub)
    (fun x hh y hg => ab x (xa hh) y (yb hg))
    (fun x hh y hg => col x (xa hh) y (yb hg))
    (fun x hh y hg => by rw [T.symm x y]; exact col' y hg x hh) (fun x hh => visit x (xa hh))
    (Anchors.positive up xs) (Anchors.positive vp ys)
  have hmin := contract_min he hl hm
  rcases Nat.le_total (mass T X₀ w) (mass T Y₀ w) with h|h
  · rw [Nat.min_eq_left h] at hmin
    exact ⟨X₀,xo.sublist hx,hmin,Anchors.mul_chain us (Anchors.mul_chain xs lx)⟩
  · rw [Nat.min_eq_right h] at hmin
    exact ⟨Y₀,yo.sublist hy,hmin,Anchors.mul_chain vs (Anchors.mul_chain ys ly)⟩

/-! ## Terminal sizes and iteration on sorted lists -/

private theorem terminal_factor (ht : 3 ≤ t) :
    16 * G0_blk (t+1) w ≤ G0_blk t w * 2^7 := by
  have h : t+1 ≤ 2*t := by omega
  calc
    _ ≤ 16 * G0_blk (2*t) w := Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right w
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h) h))
    _ = _ := by
      unfold G0_blk
      rw [show 2^7 = 16*2*2*2 by decide]
      ac_rfl

/-- Apply the local alternative of the direct block bound. A boosted
    witness must lie in the current list, so its length is controlled by
    the current ranks, even after earlier labels were discarded. -/
private theorem thick_size (ht : 3 ≤ t) (hw : 1 ≤ w)
    (hc : ¬HasThickCup sg t w) (hd : ¬HasThickCap sg t w)
    (ho : amb.Pairwise (· < ·)) (box : RankBox T amb w a b) (ha : a < t) (hb : b < t) :
    amb.length ≤ G0_blk t w * 2^(a+b+7) := by
  have ht' : 3 ≤ t+1 := by omega
  have hc' : ¬HasThickCup sg (t+1) w := by
    rintro ⟨ps,he,hs,h⟩
    exact hc (shorten_thick (sg := sg) (v := true) hw ps (by omega) hs h)
  have hd' : ¬HasThickCap sg (t+1) w := by
    rintro ⟨ps,he,hs,h⟩
    exact hd (shorten_thick (sg := sg) (v := false) hw ps (by omega) hs h)
  have hp : 2 ≤ a+2 := by omega
  have hq : 2 ≤ b+2 := by omega
  have hg := direct_G_pos ht' hw
  have hpart := singleton_part ho (show 1 ≤ 2 * G0_blk (t+1) w by omega)
  rcases block_direct_alternative ht' hp hq (by omega) hw sg hc' hd' amb ho with
      h|⟨ps,he,hi,hs,hl,hall,_⟩|⟨ps,he,hi,hs,hl,hall,_⟩
  · have hchoose : C_es (a+2) (b+2) ≤ 2^(a+b) := by
      unfold C_es
      rw [show a+2+(b+2)-4 = a+b by omega]
      exact rc_choose_pow _ _
    apply Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) h)
    apply Nat.le_trans (Nat.mul_le_mul (terminal_factor ht) hchoose)
    rw [Nat.mul_assoc,← Nat.pow_add,Nat.add_comm 7]
    exact Nat.le_refl _
  · have wid := boost_width ht' hw hp (by rw [List.length_reverse,he]) hl
    have wid' : ∀ A ∈ ps, w ≤ A.length := fun A hA => wid A (List.mem_reverse.mpr hA)
    have chain : Chain sg true w amb ps :=
      ⟨⟨fun A hA => ⟨hs A hA,wid' A hA⟩,boost_sep hpart hi⟩,(rc_distinct hpart hi).1,
        chain_consec (fun A hA => List.ne_nil_of_length_pos (Nat.le_trans hw (wid' A hA))) hall⟩
    have := chain.le_rank T hw (fun x hx θ => (box x hx θ).1)
    omega
  · have wid := boost_width ht' hw hq he hl
    have chain : Chain sg false w amb ps :=
      ⟨⟨fun A hA => ⟨hs A hA,wid A hA⟩,boost_sep hpart hi⟩,(rc_distinct hpart hi).1,
        chain_consec (fun A hA => List.ne_nil_of_length_pos (Nat.le_trans hw (wid A hA))) hall⟩
    have := chain.le_rank T hw (fun x hx θ => (box x hx θ).2)
    omega

open AECost

variable {P E : Nat} {large thick : Bool}

private theorem path_estimates (ht : 3 ≤ t) (hw : 1 ≤ w)
    (hc : ¬HasThickCup sg t w) (hd : ¬HasThickCap sg t w)
    (ho : amb.Pairwise (· < ·)) (box : RankBox T amb w a b) (ha : a < t) (hb : b < t)
    (one : thick = false → w = 1) (pref : P = if thick then G0_blk t w else 1) :
    AEMarkBound amb (walkPath T amb w a b) P (if thick then 100 else 0) (if thick then 6 else 0) (a+b) ∧
    amb.length ≤ P * 2^(a+b+terminalBits thick) := by
  subst P
  cases thick
  · obtain rfl := one rfl
    obtain ⟨marks,hsize⟩ := rc_ord_marks T ho box (rc_walk_spec T box)
    exact ⟨marks, by simpa [terminalBits] using hsize⟩
  · exact ⟨rc_thick_marks T ht hw hc hd ho box ha hb,thick_size T ht hw hc hd ho box ha hb⟩

/-- Apply the adaptive class theorem on the current ambient list. All
    geometry and the two new maxima are computed on this same signotope. -/
private theorem step (ht : 3 ≤ t) (hlg : large = true → 2^120 ≤ t)
    (hs : 1 ≤ s) (hw : 1 ≤ w)
    (width : w = t*s ∨ (w = 1 ∧ s = 1)) (avoid : ¬HasThickConvexType sg t s)
    (hc : ¬HasThickCup sg t w) (hd : ¬HasThickCap sg t w)
    (one : thick = false → w = 1) (pref : P = if thick then G0_blk t w else 1)
    (hp : 1 ≤ P) (ho : amb.Pairwise (· < ·)) (he : E = mass T amb w - t) (het : E ≤ t) :
    amb.length ≤ P * 2^(t+(AEScale.c large thick*(PosFracSignotopes.Block.cubeRootFloor t+1)-1)+terminalBits thick) ∨
    (AEScale.c large thick*(PosFracSignotopes.Block.cubeRootFloor t+1) ≤ E ∧
      ∃ (Z : List (Fin N)) (R : Nat), Z.Pairwise (· < ·) ∧
        100*(mass T Z w-t) ≤ 81*E ∧ 10*R*R*E ≤ AEScale.C large*t ∧
        amb.length ≤ 2^(6*R+fee large thick (ceilLog2 t)) * Z.length) := by
  let a := maxCupRank T amb w
  let b := maxCapRank T amb w
  have ha' : a ≤ t-1 ∧ b ≤ t-1 :=
    (rankBox_iff T).mp (rankBox_of_avoid T hw hc hd)
  have ha : a < t := by omega
  have hb : b < t := by omega
  have box : RankBox T amb w a b := rankBox_max T
  have hE : E = a+b-t := he
  by_cases hsize : amb.length ≤ P * 2^t
  · exact .inl (Nat.le_trans hsize (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (by omega))))
  obtain ⟨marks,terminal⟩ := path_estimates T ht hw hc hd ho box ha hb one pref
  by_cases hcut : AEScale.c large thick*(PosFracSignotopes.Block.cubeRootFloor t+1) ≤ E
  · obtain ⟨hbig, R, hr, hh, hgap, _, hK, henergy, hflags⟩ :=
      AEScale.scale ht hlg het hcut
    have hm : a+b = t+E := by omega
    obtain ⟨K,hk,hle,hexit,_⟩ := least_exits (Nat.mul_pos
      (Nat.mul_pos (by decide) (by omega)) (by omega)) hK
    have henergy' : 17*(E+(AEScale.A thick+26+4)*K+128) < 40*E :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 17 (Nat.add_le_add_right
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ hle) _) _)) henergy
    have hn : amb.Nodup := ho.imp (fun e => Fin.ne_of_lt e)
    have hparams : AEParams (if thick then 100 else 0) (if thick then 6 else 0)
        (AEScale.A thick) := by
      cases thick
      · exact .inl ⟨rfl,rfl,rfl⟩
      · exact .inr ⟨rfl,rfl,rfl⟩
    have hl : 1 ≤ AEScale.L large thick := by cases large <;> cases thick <;> decide
    obtain ⟨S,sub,cost,dom⟩ := adaptive_exit_class amb (walkPath T amb w a b) t a b E P
      _ _ _ _ _ _ _ hn ht (by omega) hE (by omega) (by omega) hp
      (Nat.lt_of_not_ge hsize) hparams rfl hh hgap hk (by rwa [hm]) henergy' hl hflags
      (rc_walk_spec T box) marks
    obtain ⟨Z,hz,hcon,loss⟩ := contract_class T ht hs hw width avoid hc hd ha hb hE
      hbig box sub.subset (hn.sublist sub) dom
    refine .inr ⟨hcut,Z,R,hz,hcon,hr,?_⟩
    have h := Anchors.mul_chain cost loss
    apply Nat.le_trans h
    apply Nat.mul_le_mul_right
    apply Nat.le_trans (step_loss t K (AEScale.L large thick))
    apply Nat.pow_le_pow_right (by decide)
    unfold fee
    omega
  · left
    exact Nat.le_trans terminal (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (by omega)))

/-- The signotope and crossing order stay fixed through the iteration.
    Only the sorted list on which the two ranks are measured changes. -/
private theorem iterate (ht : 3 ≤ t) (hlg : large = true → 2^120 ≤ t) (hs : 1 ≤ s)
    (width : if thick then w = t*s else w = 1 ∧ s = 1)
    (pref : P = if thick then G0_blk t w else 1)
    (avoid : ¬HasThickConvexType sg t s) :
    N ≤ P * 2^(t + coeff large thick * PosFracSignotopes.Block.cubeRootFloor t) := by
  obtain ⟨T⟩ := exists_crossingOrder sg
  have hwidth : w = t*s ∨ (w = 1 ∧ s = 1) := by
    cases thick
    · exact .inr width
    · exact .inl width
  have one : thick = false → w = 1 := by
    rintro rfl
    exact width.1
  have sw : s ≤ w := by
    rcases hwidth with e|h
    · rw [e]
      exact Nat.le_mul_of_pos_left _ (by omega)
    · omega
  have hw := Nat.le_trans hs sw
  have hp : 1 ≤ P := by
    rw [pref]
    split
    · exact direct_G_pos ht hw
    · exact Nat.le_refl _
  have hc := rc_avoid_cup hs sw avoid
  have hd := rc_avoid_cap hs sw avoid
  let F := fun n E : Nat => ∃ X : List (Fin N), X.Pairwise (· < ·) ∧ X.length = n ∧
    E = mass T X w - t
  refine iteration (thick := thick) (E := mass T (List.finRange N) w - t) ht hlg F ?_ ?_ ?_
  · rintro n E ⟨X,ho,rfl,he⟩ het
    rcases step T ht hlg hs hw hwidth avoid hc hd one pref hp ho he het with
      h|⟨h,Z,R,hz,hc',hr,hl⟩
    · exact .inl h
    · exact .inr ⟨h,Z.length,mass T Z w-t,R,⟨Z,hz,rfl,rfl⟩,hc',hr,hl⟩
  · exact ⟨List.finRange N,List.pairwise_lt_finRange N,List.length_finRange,rfl⟩
  · have h := (rankBox_iff T).mp (rankBox_of_avoid T (amb := List.finRange N) hw hc hd)
    unfold mass
    omega

end RankContraction

/-! ## The four bounds and the fraction guarantee -/

private theorem thick_bound {large : Bool} {t s N : Nat} {sg : Signotope3 N}
    (ht : 3 ≤ t) (hlg : large = true → 2^120 ≤ t) (hs : 1 ≤ s)
    (h : ¬HasThickConvexType sg t s) :
    N ≤ 2^29*t^4*s*2^(t+AECost.coeff large true*PosFracSignotopes.Block.cubeRootFloor t) := by
  have H := RankContraction.iterate (thick := true) (w := t*s) (P := G0_blk t (t*s))
    ht hlg hs rfl rfl h
  have e : G0_blk t (t*s) = 2^29*t^4*s := by
    unfold G0_blk
    rw [Nat.pow_succ _ 3,Nat.pow_succ _ 2,Nat.pow_two]
    ac_rfl
  rwa [e] at H

private theorem ord_bound {large : Bool} {t : Nat} (ht : 3 ≤ t)
    (hlg : large = true → 2^120 ≤ t) :
    ESThresholdExists t ∧ esM t ≤ 2^(t+AECost.coeff large false*PosFracSignotopes.Block.cubeRootFloor t)+1 := by
  have hex := exists_esM t ht
  refine ⟨hex, Nat.le_of_not_gt fun hgt => ?_⟩
  obtain ⟨sg,hsg⟩ := esM_min hex hgt
  have hn : ¬HasThickConvexType sg t 1 := fun g => hsg (rc_single g)
  have H := RankContraction.iterate (thick := false) (w := 1) (P := 1)
    ht hlg (Nat.le_refl 1) ⟨rfl,rfl⟩ rfl hn
  rw [Nat.one_mul] at H
  exact Nat.not_succ_le_self _ H

theorem thick_all_proof : ThickAllStatement := by
  intro t s N ht hs sg h
  exact thick_bound (large := false) ht (by simp) hs h

theorem thick_large_proof : ThickLargeStatement := by
  refine ⟨2^120, ?_⟩
  intro t s N ht hs sg h
  exact thick_bound (large := true) (by omega) (fun _ => ht) hs h

theorem ord_all_proof : OrdAllStatement := by
  intro t ht
  exact ord_bound (large := false) ht (by simp)

theorem ord_large_proof : OrdLargeStatement := by
  refine ⟨2^120, ?_⟩
  intro t ht
  exact ord_bound (large := true) (by omega) (fun _ => ht)

private theorem fraction_factor (t e : Nat) :
    2*(2^29*t^4*2^e) ≤ 2^(e+30+4*ceilLog2 t) := by
  calc
    _ = 2^e*2^30*t^4 := by rw [show 2^30 = 2*2^29 by decide]; ac_rfl
    _ ≤ 2^e*2^30*(2^ceilLog2 t)^4 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (ceilLog2_spec t).1 _)
    _ = _ := by rw [Nat.pow_add 2 (e+30), Nat.pow_add 2 e, Nat.mul_comm 4, Nat.pow_mul]

private theorem round_up {N D : Nat} (hD : 0 < D) (h : 2*D < N) :
    ∃ s : Nat, 1 ≤ s ∧ N ≤ 2*D*s ∧ D*s < N := by
  let s := (N+2*D-1)/(2*D)
  have h₁ : N+2*D-1 ≤ s*(2*D)+2*D-1 :=
    (Nat.div_le_iff_le_mul (by omega : 0 < 2*D)).mp (Nat.le_refl s)
  rw [Nat.mul_comm s] at h₁
  have h₂ : 2*D*s ≤ N+2*D-1 := Nat.mul_div_le _ _
  rw [Nat.mul_assoc] at h₂
  refine ⟨s, (Nat.le_div_iff_mul_le (by omega : 0 < 2*D)).mpr ?_, by omega, by omega⟩
  omega

theorem alpha_uniform_proof : AlphaUniformStatement := by
  intro t N ht hN sg
  let e := t+1024*PosFracSignotopes.Block.cubeRootFloor t
  let D := 2^29*t^4*2^e
  have hD : 0 < D :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega)))
      (Nat.pow_pos (by decide))
  have hfrac : 2*D ≤ 2^(e+30+4*ceilLog2 t) := fraction_factor t e
  by_cases h : N ≤ 2*D
  · refine ⟨1, Nat.le_refl _, rc_single_of_convex ?_, by rw [Nat.mul_one]; exact Nat.le_trans h hfrac⟩
    let f := fun x : Fin (esM t) => Fin.castLE hN x
    have hf : ∀ {i j : Fin (esM t)}, i < j → f i < f j := fun hij => hij
    obtain ⟨S,hS,hconv⟩ := esM_spec (exists_esM t ht) (sg.restrict f hf)
    exact ⟨S.map f, by rw [List.length_map, hS],
      (isConvexCupCap_iff_isConvexSet4 _ _).mpr
        (PosFracSignotopes.Base.isConvexSet4_map_restrict sg f hf S
          ((isConvexCupCap_iff_isConvexSet4 _ _).mp hconv))⟩
  · obtain ⟨s, hs, h₁, h₂⟩ := round_up hD (Nat.lt_of_not_ge h)
    refine ⟨s, hs, ?_, Nat.le_trans h₁ (Nat.mul_le_mul_right _ hfrac)⟩
    apply Classical.byContradiction
    intro hn
    have hb := thick_all_proof t s N ht hs sg hn
    rw [Nat.mul_right_comm _ s] at hb
    exact Nat.not_le_of_lt h₂ hb

end PosFracSignotopes
