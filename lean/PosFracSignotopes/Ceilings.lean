module
public import PosFracSignotopes.Signotope
public import PosFracSignotopes.ThickDefs
public import PosFracSignotopes.OrdinaryAndLower
public import PosFracSignotopes.Targets
import all PosFracSignotopes.Signotope
import all PosFracSignotopes.ThickDefs
import all PosFracSignotopes.OrdinaryAndLower
import all PosFracSignotopes.Targets
public section
namespace PosFracSignotopes
open PosFracSignotopes.Base PosFracSignotopes.Thick

/-!
# Separated convex type ceilings

The constructions share a projection argument. Keep the original cyclic
indexing for transversals, and sort the parts only to identify the two
extreme pairs. If both extreme pairs use distinct blocks, any remaining
repetition is interior and breaks the convex four-label test.
-/

namespace Ceiling

/-! Ordinary avoidance and the four-label test. -/

theorem threshold_ge_three {t : Nat} (ht : 3 ≤ t) : 3 ≤ esM t := by
  have h := (lower_bound_M t ht).2
  have hp : 2 ^ 1 ≤ 2 ^ (t - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem extremal {t : Nat} (ht : 3 ≤ t) :
    ESThresholdExists t ∧ ∃ base : Signotope3 (esM t - 1), HasNoConvexSet base t := by
  have he := exists_esM t ht
  have := threshold_ge_three ht
  exact ⟨he, esM_min he (by omega)⟩

/-- These two equalities say exactly that the signs have the form (u,u,v,v). -/
theorem cyclic_four {N : Nat} {sg : Signotope3 N} {xs : List (Fin N)}
    (h : IsCyclicConvex sg xs) {a b c d : Fin N}
    (ha : a ∈ xs) (hb : b ∈ xs) (hc : c ∈ xs) (hd : d ∈ xs)
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    sg.chi a b c = sg.chi a b d ∧ sg.chi a c d = sg.chi b c d := by
  have H := (isConvexCupCap_iff_isConvexSet4 sg _).mp
    (isCyclicConvex_sort_isConvexCupCap sg xs h)
  have hm := (sortFin_spec xs h.1).2.2
  exact H.2 a ((hm a).mpr ha) b ((hm b).mpr hb) c ((hm c).mpr hc) d ((hm d).mpr hd)
    hab hbc hcd

theorem cyclic_packet {N : Nat} {sg : Signotope3 N} {xs : List (Fin N)}
    (h : IsCyclicConvex sg xs) {a b c d : Fin N}
    (ha : a ∈ xs) (hb : b ∈ xs) (hc : c ∈ xs) (hd : d ∈ xs)
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    (sg.chi a b c, sg.chi a b d, sg.chi a c d, sg.chi b c d) ∈
      [(true, true, true, true), (false, false, false, false),
       (true, true, false, false), (false, false, true, true)] := by
  obtain ⟨e, f⟩ := cyclic_four h ha hb hc hd hab hbc hcd
  rw [e, f]
  cases sg.chi a b d <;> cases sg.chi b c d <;> decide

/-- Sorting forgets the orientation of the given traversal. -/
theorem sorting_loses_orientation :
    ∃ (sg : Signotope3 3) (xs : List (Fin 3)),
      IsConvexCupCap sg (sortFin xs) ∧ ¬IsCyclicConvex sg xs := by
  let sg : Signotope3 3 := ⟨fun _ _ _ => false, fun _ _ _ _ _ _ _ => by decide⟩
  let xs : List (Fin 3) := [0, 1, 2]
  refine ⟨sg, xs, (isConvexCupCap_iff_isConvexSet4 sg _).mpr ⟨?_, ?_⟩, ?_⟩
  · exact (sortFin_spec xs (by decide)).1
  · intro _ _ _ _ _ _ _ _ _ _ _
    exact ⟨rfl, rfl⟩
  · intro h
    have hbad : false = true := h.2 0 1 2 (by decide) (by decide) (by decide)
    contradiction

/-- Convexity characterizes lists obtained by sorting *some* positive cycle.
The sign at an interior label is independent of the two bracketing labels.
Read the positive labels forwards and the other labels backwards. -/
theorem convex_iff_sorted_cycle {N : Nat} (sg : Signotope3 N) (S : List (Fin N)) :
    IsConvexCupCap sg S ↔ ∃ xs, IsCyclicConvex sg xs ∧ sortFin xs = S := by
  constructor
  · intro h
    obtain ⟨ord, same⟩ := (isConvexCupCap_iff_noInterior sg S).mp h
    let pos (b : Fin N) :=
      S.any fun a => S.any fun c => decide (a < b ∧ b < c ∧ sg.chi a b c = true)
    have middle {a b c} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (ab : a < b) (bc : b < c) :
        sg.chi a b c = pos b := by
      rw [Bool.eq_iff_iff]
      simp only [pos, List.any_eq_true, decide_eq_true_eq]
      constructor
      · exact fun s => ⟨a, ha, c, hc, ab, bc, s⟩
      · rintro ⟨x, hx, y, hy, xb, by', e⟩
        exact (same b hb a ha c hc x hx y hy ab bc xb by').trans e
    let neg := fun b => !(pos b)
    let xs := S.filter pos ++ (S.filter neg).reverse
    have perm : xs.Perm S :=
      ((List.reverse_perm _).append_left _).trans (List.filter_append_perm pos S)
    have nd : S.Nodup := List.nodup_iff_pairwise_ne.mpr (ord.imp (fun h => Fin.ne_of_lt h))
    have nx := perm.nodup_iff.mpr nd
    let R := fun a b => (a < b ∧ pos a = true) ∨ (b < a ∧ pos b = false)
    have rel : xs.Pairwise R := by
      refine List.pairwise_append.mpr ⟨(ord.filter pos).imp_of_mem ?_,
        List.pairwise_reverse.mpr ((ord.filter neg).imp_of_mem ?_), ?_⟩
      · intro a b ha _ hab
        exact .inl ⟨hab, (List.mem_filter.mp ha).2⟩
      · intro a b ha _ hab
        exact .inr ⟨hab, (Bool.not_eq_true' _).mp (List.mem_filter.mp ha).2⟩
      · intro a ha b hb
        have pa := (List.mem_filter.mp ha).2
        have pb : pos b = false :=
          (Bool.not_eq_true' _).mp (List.mem_filter.mp (List.mem_reverse.mp hb)).2
        have ne : a ≠ b := by intro e; rw [e, pb] at pa; contradiction
        by_cases ab : a < b
        · exact .inl ⟨ab, pa⟩
        · exact .inr ⟨by omega, pb⟩
    have triple {a b c} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
        (ab : R a b) (bc : R b c) (ac : R a c) : chiAlt sg a b c = true := by
      rcases ab with ⟨ab, pa⟩ | ⟨ba, pb⟩ <;> rcases bc with ⟨bc, qb⟩ | ⟨cb, qc⟩
      · rw [chiAlt_of_lt sg ab bc, middle ha hb hc ab bc, qb]
      · rcases ac with ⟨ac, _⟩ | ⟨ca, _⟩
        · simp [chiAlt, ab, show ¬b < c by omega, ac, middle ha hc hb ac cb, qc]
        · simp [chiAlt, ab, show ¬b < c by omega, show ¬a < c by omega, middle hc ha hb ca ab, pa]
      · rw [pb] at qb
        contradiction
      · simp [chiAlt, show ¬a < b by omega, show ¬a < c by omega, show ¬b < c by omega,
          middle hc hb ha cb ba, pb]
    refine ⟨xs, ⟨nx, ?_⟩, ?_⟩
    · intro i j k ij jk hk
      have step := List.pairwise_iff_getElem.mp rel
      exact triple (perm.subset (List.getElem_mem _)) (perm.subset (List.getElem_mem _))
        (perm.subset (List.getElem_mem _)) (step i j _ _ ij) (step j k _ _ jk)
        (step i k _ _ (by omega))
    · obtain ⟨hs, _, hm⟩ := sortFin_spec xs nx
      have ns := List.nodup_iff_pairwise_ne.mpr (hs.imp (fun h => Fin.ne_of_lt h))
      exact List.Perm.eq_of_pairwise (by intro a b _ _ ab ba; omega) hs ord
        (((List.perm_ext_iff_of_nodup ns nx).mpr hm).trans perm)
  · rintro ⟨xs, hx, rfl⟩
    exact isCyclicConvex_sort_isConvexCupCap sg xs hx

/-! Keep the cyclic indexing of the parts. Each part supplies two endpoints
whose distance certifies its width. We only need choices of these endpoints. -/

structure Ends {N : Nat} (sg : Signotope3 N) (t w : Nat) where
  lo : Fin t → Fin N
  hi : Fin t → Fin N
  wide : ∀ i, (lo i).val + w ≤ (hi i).val + 1
  sep : ∀ i j, i ≠ j → hi i < lo j ∨ hi j < lo i
  cycle : ∀ f : Fin t → Fin N, (∀ i, f i = lo i ∨ f i = hi i) →
    IsCyclicConvex sg (List.ofFn f)

private theorem transversal_ofFn {α : Type} (ps : List (List α))
    (f : Fin ps.length → α) (hf : ∀ i, f i ∈ ps.get i) :
    IsTransversal ps (List.ofFn f) := by
  induction ps with
  | nil => exact .nil
  | cons p ps ih =>
    rw [List.ofFn_succ]
    exact .cons (hf 0) (ih (fun i => f i.succ) (fun i => hf i.succ))

private theorem span {N : Nat} {P : List (Fin N)} (hp : P.Pairwise (· < ·))
    (i : Nat) (hi : i < P.length) :
    (P[0]'(by omega)).val + i ≤ (P[i]'hi).val := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    have := ih (by omega)
    have := List.pairwise_iff_getElem.mp hp i (i + 1) (by omega) hi (by omega)
    omega

theorem ends {N t w : Nat} {sg : Signotope3 N} (hw : 1 ≤ w)
    (h : HasThickConvexType sg t w) : Nonempty (Ends sg t w) := by
  obtain ⟨ps, hl, ⟨hp, hs⟩, hc⟩ := h
  subst t
  have parts (i : Fin ps.length) := hp (ps.get i) (List.get_mem ps i)
  have len (i : Fin ps.length) : w ≤ (ps.get i).length := (parts i).2
  let lo := fun i => (ps.get i)[0]'(by have := len i; omega)
  let hi := fun i => (ps.get i)[(ps.get i).length - 1]'(by have := len i; omega)
  have ml (i) : lo i ∈ ps.get i := List.getElem_mem _
  have mh (i) : hi i ∈ ps.get i := List.getElem_mem _
  refine ⟨lo, hi, ?_, ?_, ?_⟩
  · intro i
    have := len i
    have := span (parts i).1 ((ps.get i).length - 1) (by omega)
    unfold lo hi
    omega
  · intro i j hij
    have aux (a b : Fin ps.length) (hab : a < b) : hi a < lo b ∨ hi b < lo a := by
      rcases List.pairwise_iff_getElem.mp hs a.val b.val a.isLt b.isLt hab with h | h
      · exact .inl (h _ (mh a) _ (ml b))
      · exact .inr (h _ (ml a) _ (mh b))
    rcases (show i < j ∨ j < i by omega) with lt | gt
    · exact aux i j lt
    · exact (aux j i gt).symm
  · intro f hf
    apply hc _ (transversal_ofFn ps f ?_)
    intro i
    rcases hf i with H | H
    · rw [H]; exact ml i
    · rw [H]; exact mh i

/-- A strictly increasing projection of the selected labels that preserves
triple signs carries the sorted convex set to the ordinary base. -/
private theorem project {N m t : Nat} {sg : Signotope3 N} {base : Signotope3 m}
    (hbase : HasNoConvexSet base t) {f : Fin t → Fin N}
    (hcyc : IsCyclicConvex sg (List.ofFn f)) (B : Fin N → Fin m)
    (hinc : ∀ i j, f i < f j → B (f i) < B (f j))
    (hchi : ∀ i j k, B (f i) < B (f j) → B (f j) < B (f k) →
      sg.chi (f i) (f j) (f k) = base.chi (B (f i)) (B (f j)) (B (f k))) : False := by
  let S := sortFin (List.ofFn f)
  obtain ⟨hp, hl, hm⟩ := sortFin_spec (List.ofFn f) hcyc.1
  have index {x} (hx : x ∈ S) : ∃ i, f i = x :=
    List.mem_ofFn.mp ((hm x).mp hx)
  have reflect (i j) (h : B (f i) < B (f j)) : f i < f j := by
    by_cases e : f i = f j
    · rw [e] at h
      omega
    by_cases g : f j < f i
    · have := hinc j i g
      omega
    omega
  apply hbase
  refine ⟨S.map B, by rw [List.length_map, hl, List.length_ofFn],
    (isConvexCupCap_iff_isConvexSet4 base _).mpr ⟨?_, ?_⟩⟩
  · refine List.pairwise_map.mpr (hp.imp_of_mem ?_)
    intro a b ha hb
    obtain ⟨i, rfl⟩ := index ha
    obtain ⟨j, rfl⟩ := index hb
    exact hinc i j
  · intro a ha b hb c hc d hd ab bc cd
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hc
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hd
    obtain ⟨i, rfl⟩ := index hx
    obtain ⟨j, rfl⟩ := index hy
    obtain ⟨k, rfl⟩ := index hz
    obtain ⟨l, rfl⟩ := index hu
    rw [← hchi i j k ab bc, ← hchi i j l ab (by omega),
      ← hchi i k l (by omega) cd, ← hchi j k l bc cd]
    exact cyclic_four hcyc ((hm _).mp hx) ((hm _).mp hy) ((hm _).mp hz) ((hm _).mp hu)
      (reflect i j ab) (reflect j k bc) (reflect k l cd)

/-! Append a single positive last label. The first choice of every width-two
part already avoids that last label. -/

private def oldLabel {m : Nat} (hm : 0 < m) (x : Fin (m + 1)) : Fin m :=
  if h : x.val < m then ⟨x.val, h⟩ else ⟨0, hm⟩

private def appendLast {m : Nat} (hm : 0 < m) (base : Signotope3 m) : Signotope3 (m + 1) where
  chi a b c :=
    if c.val < m then base.chi (oldLabel hm a) (oldLabel hm b) (oldLabel hm c) else true
  packet_rule a b c d ab bc cd := by
    by_cases h : d.val < m
    · have hc : c.val < m := by omega
      simp only [h, hc, ↓reduceIte]
      apply base.packet_rule
      all_goals simp [oldLabel, show a.val < m by omega, show b.val < m by omega, hc, h]
      all_goals omega
    · simp only [h, ↓reduceIte]
      exact (show ∀ z, atMostOneChange z true true true by decide) _

private theorem hitting {m t : Nat} (hm : 0 < m) {base : Signotope3 m}
    (hbase : HasNoConvexSet base t) : ¬HasThickConvexType (appendLast hm base) t 2 := by
  intro h
  obtain ⟨E⟩ := ends (by decide) h
  have lt (i) : (E.lo i).val < m := by have := E.wide i; omega
  apply project hbase (E.cycle E.lo (fun _ => .inl rfl)) (oldLabel hm)
  · intro i j hij
    simpa [oldLabel, lt, Fin.lt_def] using hij
  · intro i j k _ _
    simp [appendLast, lt]

end Ceiling

open Ceiling

theorem ceiling_hitting_proof : CeilingHittingStatement := by
  intro t ht
  obtain ⟨he, base, hbase⟩ := extremal ht
  have := threshold_ge_three ht
  refine ⟨he, ?_⟩
  have h : ∃ sg : Signotope3 (esM t - 1 + 1), ¬HasThickConvexType sg t 2 :=
    ⟨_, hitting (by omega) hbase⟩
  rwa [Nat.sub_add_cancel (show 1 ≤ esM t by omega)] at h

namespace Ceiling

/-- Sort the parts by their first label. All later labels in an earlier part
still lie strictly before the first label in every subsequent part. -/
private theorem orderParts {N t : Nat} (lo hi : Fin t → Fin N) (hle : ∀ i, lo i ≤ hi i)
    (hsep : ∀ i j, i ≠ j → hi i < lo j ∨ hi j < lo i) :
    ∃ p : Fin t → Fin t, (∀ i, ∃ k, p k = i) ∧ ∀ i j, i < j → hi (p i) < lo (p j) := by
  let cmp := fun i j => decide (lo i ≤ lo j)
  let s := (List.finRange t).mergeSort cmp
  have perm : s.Perm (List.finRange t) := List.mergeSort_perm _ _
  have len : s.length = t := perm.length_eq.trans List.length_finRange
  have ord : s.Pairwise (fun i j => cmp i j = true) := by
    apply List.pairwise_mergeSort
    · simp only [cmp, decide_eq_true_eq]
      intro i j k hij hjk
      omega
    · simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]
      intro i j
      omega
  have nd : s.Nodup := perm.nodup_iff.mpr (List.nodup_finRange _)
  have pw : s.Pairwise (fun i j => hi i < lo j) := by
    refine (ord.and (List.nodup_iff_pairwise_ne.mp nd)).imp ?_
    intro i j h
    have h₁ : lo i ≤ lo j := of_decide_eq_true h.1
    have h₂ := hle j
    have h₃ := hsep i j h.2
    omega
  refine ⟨fun k => s[k.val]'(by omega), ?_, ?_⟩
  · intro i
    obtain ⟨k, hk, he⟩ := List.getElem_of_mem (perm.mem_iff.mpr (List.mem_finRange i))
    exact ⟨⟨k, by omega⟩, he⟩
  · intro i j hij
    exact List.pairwise_iff_getElem.mp pw i.val j.val _ _ hij

/-- Select the outer endpoints of the first two and last two parts.
Every repeated block in this transversal then has witnesses on both sides. -/
theorem selectEnds {N m t : Nat} (ht : 4 ≤ t) (lo hi : Fin t → Fin N)
    (hle : ∀ i, lo i ≤ hi i)
    (hsep : ∀ i j, i ≠ j → hi i < lo j ∨ hi j < lo i)
    (B : Fin N → Fin m) (hmono : ∀ {x y}, x < y → B x ≤ B y)
    (hgap : ∀ i j, hi i < lo j → B (lo i) < B (hi j)) :
    ∃ f : Fin t → Fin N, (∀ i, f i = lo i ∨ f i = hi i) ∧
      ∀ i j, f i < f j → B (f i) = B (f j) →
        ∃ l r : Fin t, B (f l) < B (f i) ∧ B (f j) < B (f r) := by
  obtain ⟨p, onto, ord⟩ := orderParts lo hi hle hsep
  let a : Fin t := ⟨0, by omega⟩
  let b : Fin t := ⟨1, by omega⟩
  let c : Fin t := ⟨t - 2, by omega⟩
  let d : Fin t := ⟨t - 1, by omega⟩
  have ha : a.val = 0 := rfl
  have hb : b.val = 1 := rfl
  have hc : c.val = t - 2 := rfl
  have hd : d.val = t - 1 := rfl
  have diff : ∀ {i j}, i < j → p i ≠ p j := by
    intro i j hij he
    have h := ord i j hij
    rw [he] at h
    have := hle (p j)
    omega
  let f := fun i => if i = p b ∨ i = p d then hi i else lo i
  have sel : ∀ i, f i = lo i ∨ f i = hi i := by
    intro i
    unfold f
    split <;> simp
  have inc : ∀ i j, i < j → f (p i) < f (p j) := by
    intro i j hij
    have := ord i j hij
    have := hle (p i)
    have := hle (p j)
    have := sel (p i)
    have := sel (p j)
    omega
  have left : B (f (p a)) < B (f (p b)) := by
    have hab : a < b := by omega
    have had : a < d := by omega
    simpa [f, diff hab, diff had] using hgap _ _ (ord a b hab)
  have right : B (f (p c)) < B (f (p d)) := by
    have hbc : b < c := by omega
    have hcd : c < d := by omega
    simpa [f, (diff hbc).symm, diff hcd] using hgap _ _ (ord c d hcd)
  refine ⟨f, sel, ?_⟩
  intro i j hij eq
  obtain ⟨u, rfl⟩ := onto i
  obtain ⟨v, rfl⟩ := onto j
  have uv : u < v := by
    by_cases he : u = v
    · subst v
      omega
    by_cases hv : v < u
    · have := inc v u hv
      omega
    omega
  refine ⟨p a, p d, ?_, ?_⟩
  · by_cases he : b = v
    · rw [he] at left
      omega
    have := hmono (inc b v (by omega))
    omega
  · by_cases he : c = u
    · rw [he] at right
      omega
    have := hmono (inc u c (by omega))
    omega

/-- A middle block repeated between two others has a common middle sign
and opposite outer signs. This contradicts the two convex packet equalities. -/
theorem interior_doubling {N m : Nat} {sg : Signotope3 N} {base : Signotope3 m}
    (B : Fin N → Fin m)
    (hchi : ∀ a b c, B a < B b → B b < B c →
      sg.chi a b c = base.chi (B a) (B b) (B c))
    (hop : ∀ a b c d, B a < B b → B b = B c → B c < B d →
      sg.chi a b c ≠ sg.chi b c d)
    {S : List (Fin N)} {a b c d : Fin N}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (ab : a < b) (bc : b < c) (cd : c < d)
    (u : B a < B b) (v : B b = B c) (z : B c < B d) : ¬IsConvexCupCap sg S := by
  intro h
  obtain ⟨e, g⟩ := ((isConvexCupCap_iff_isConvexSet4 sg _).mp h).2
    a ha b hb c hc d hd ab bc cd
  apply hop a b c d u v z
  rw [e, ← g, hchi a b d u (by omega), hchi a c d (by omega) z, v]

private theorem reflect_lt {N m : Nat} {B : Fin N → Fin m}
    (hmono : ∀ {x y}, x < y → B x ≤ B y) {x y} (h : B x < B y) : x < y := by
  by_cases e : x = y
  · rw [e] at h
    omega
  by_cases g : y < x
  · have := hmono g
    omega
  omega

/-- The only construction-specific step left is separating the outer
endpoints of any two physically ordered parts. -/
private theorem avoidEnds {N m t w : Nat} {sg : Signotope3 N} {base : Signotope3 m}
    (ht : 4 ≤ t) (hw : 1 ≤ w) (hbase : HasNoConvexSet base t)
    (B : Fin N → Fin m) (hmono : ∀ {x y}, x < y → B x ≤ B y)
    (hchi : ∀ a b c, B a < B b → B b < B c →
      sg.chi a b c = base.chi (B a) (B b) (B c))
    (hop : ∀ a b c d, B a < B b → B b = B c → B c < B d →
      sg.chi a b c ≠ sg.chi b c d)
    (E : Ends sg t w)
    (hgap : ∀ i j, E.hi i < E.lo j → B (E.lo i) < B (E.hi j)) : False := by
  have hle (i) : E.lo i ≤ E.hi i := by have := E.wide i; omega
  obtain ⟨f, hf, outer⟩ := selectEnds ht E.lo E.hi hle E.sep B hmono hgap
  have cyc := E.cycle f hf
  apply project hbase cyc B _ (fun i j k => hchi (f i) (f j) (f k))
  intro i j hij
  have le := hmono hij
  by_cases e : B (f i) = B (f j)
  · obtain ⟨l, r, hl, hr⟩ := outer i j hij e
    have mem (k) : f k ∈ sortFin (List.ofFn f) :=
      ((sortFin_spec _ cyc.1).2.2 _).mpr (List.mem_ofFn.mpr ⟨k, rfl⟩)
    exact False.elim (interior_doubling B hchi hop (mem l) (mem i) (mem j) (mem r)
      (reflect_lt hmono hl) hij (reflect_lt hmono hr) hl e hr
      (isCyclicConvex_sort_isConvexCupCap sg _ cyc))
  · omega

/-- In a uniform block the slot increases at every step between x and y. -/
private theorem uniformDistance {N m k : Nat} (B : Fin N → Fin m) (R : Fin N → Fin k)
    (h : ∀ {x y}, x < y → B x < B y ∨ (B x = B y ∧ R x < R y))
    (x y : Fin N) (hxy : x < y) (he : B x = B y) : y.val - x.val < k := by
  suffices ∀ n, ∀ z : Fin N, z.val = n → x < z → B x = B z →
      z.val - x.val ≤ (R z).val from
    Nat.lt_of_le_of_lt (this y.val y rfl hxy he) (R y).isLt
  intro n
  induction n with
  | zero => intro z hz hxz; omega
  | succ n ih =>
    intro z hz hxz hbxz
    by_cases hn : x.val < n
    · let u : Fin N := ⟨n, by omega⟩
      have hu : u.val = n := rfl
      have hxu := h (show x < u from hn)
      have huz := h (show u < z by omega)
      have hstep := ih u rfl hn (by omega)
      omega
    · have := h hxz
      omega

/-- The uniform substitution with positive internal signs and negative earlier pairs. -/
theorem uniform {m : Nat} (base : Signotope3 m) (k : Nat) :
    ∃ (sg : Signotope3 (k * m)) (B : Fin (k * m) → Fin m),
      (∀ {x y}, x < y → B x ≤ B y) ∧
      (∀ x y, x < y → B x = B y → y.val - x.val < k) ∧
      (∀ a b c, B a < B b → B b < B c → sg.chi a b c = base.chi (B a) (B b) (B c)) ∧
      (∀ a b c d, B a < B b → B b = B c → B c < B d → sg.chi a b c ≠ sg.chi b c d) := by
  let sz := fun _ : Fin m => k
  have hs : Block.size sz = k * m := by
    have hsum (xs : List (Fin m)) : (xs.map sz).sum = k * xs.length := by
      induction xs with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.mul_succ, sz, Nat.add_comm]
    simpa [Block.size] using hsum (List.finRange m)
  rw [← hs]
  let B := fun i => (Block.decode sz i).1
  refine ⟨substSignotope base sz (fun _ => Block.constant k true), B, ?_, ?_, ?_, ?_⟩
  · intro x y h
    exact Block.weak (Block.increasing h)
  · exact uniformDistance B (fun i => (Block.decode sz i).2) (fun h => Block.increasing h)
  · intro a b c hab hbc
    have hba : B b ≠ B a := by omega
    have hcb : B c ≠ B b := by omega
    simp only [substSignotope, Block.assemble, Block.triple, B, hba, hcb, ↓reduceDIte, ↓reduceIte]
  · intro a b c d hab hbc hcd
    have hba : B b ≠ B a := by omega
    have hcb : B c = B b := hbc.symm
    have hdb : B d ≠ B b := by omega
    simp [substSignotope, Block.assemble, Block.triple, B, hba, hcb, hdb]

end Ceiling

theorem ceiling_blowup_proof : CeilingBlowupStatement := by
  intro t w ht hw
  obtain ⟨he, base, hbase⟩ := extremal (t := t) (by omega)
  obtain ⟨sg, B, hm, dist, signs, opp⟩ := uniform base (2 * w - 1)
  refine ⟨he, sg, ?_⟩
  intro h
  obtain ⟨E⟩ := ends hw h
  apply avoidEnds ht hw hbase B hm signs opp E
  intro i j hij
  have := E.wide i
  have := E.wide j
  have lt : E.lo i < E.hi j := by omega
  have := hm lt
  by_cases e : B (E.lo i) = B (E.hi j)
  · have := dist _ _ lt e
    omega
  · omega

theorem ceiling_blowup_freq_proof : CeilingBlowupFreqStatement := by
  intro t p q ht hp _ hq N0
  let m := esM t - 1
  let w := N0 + 1
  have hm : 0 < m := by
    have := threshold_ge_three (t := t) (by omega)
    unfold m
    omega
  have hw : 1 ≤ w := Nat.succ_pos _
  obtain ⟨_, sg, hsg⟩ := ceiling_blowup_proof t w ht hw
  refine ⟨(2 * w - 1) * m, ?_, sg, ?_⟩
  · have := Nat.le_mul_of_pos_right (2 * w - 1) hm
    unfold w at *
    omega
  · intro s hs
    have hsw : s < w := by
      apply Nat.lt_of_not_ge
      intro h
      obtain ⟨ps, hlen, ⟨width, sep⟩, cyc⟩ := hs
      exact hsg ⟨ps, hlen, ⟨fun P hP => ⟨(width P hP).1,
        Nat.le_trans h (width P hP).2⟩, sep⟩, cyc⟩
    calc
      q * s ≤ 2 * m * p * s := Nat.mul_le_mul_right s (Nat.le_of_lt hq)
      _ = p * (2 * s * m) := by simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
      _ < p * ((2 * w - 1) * m) := Nat.mul_lt_mul_of_pos_left
        (Nat.mul_lt_mul_of_pos_right (by omega) hm) hp

namespace Ceiling

/-! The two-slot and five-slot substitutions share the same packet proof. -/

def block {k m : Nat} (hk : 0 < k) (x : Fin (k * m)) : Fin m :=
  ⟨x.val / k, (Nat.div_lt_iff_lt_mul hk).mpr (by rw [Nat.mul_comm m k]; exact x.isLt)⟩

theorem block_mono {k m : Nat} (hk : 0 < k) {x y : Fin (k * m)} (h : x < y) :
    block hk x ≤ block hk y :=
  Nat.div_le_div_right (Nat.le_of_lt h)

def slot {k m : Nat} (hk : 0 < k) (x : Fin (k * m)) : Fin k :=
  ⟨x.val % k, Nat.mod_lt _ hk⟩

theorem slot_lt {k m : Nat} (hk : 0 < k) {x y : Fin (k * m)} (h : x < y)
    (he : block hk x = block hk y) : slot hk x < slot hk y := by
  have he' : x.val / k = y.val / k := congrArg Fin.val he
  have hx := Nat.mod_add_div x.val k
  have hy := Nat.mod_add_div y.val k
  rw [he'] at hx
  change x.val % k < y.val % k
  omega

private def value (r : Fin 5) : Nat :=
  match r.val with
  | 0 => 0
  | 1 => 3
  | 2 => 2
  | 3 => 1
  | _ => 4

def sigma (a b : Fin 5) : Bool := decide (value a < value b)

theorem mixed {a b c d : Fin 5} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h1 : sigma a c = sigma a d) (h2 : sigma a c = sigma b c)
    (h3 : sigma a c = sigma b d) : False := by
  revert a b c d
  decide

private theorem packet_pairs (u v : Bool) : atMostOneChange u u v v := by
  cases u <;> cases v <;> decide

private theorem packet_mid (u v : Bool) : atMostOneChange (!u) v v u := by
  cases u <;> cases v <;> decide

private theorem packet_three (u v w : Bool) (h : u = w → v = u) :
    atMostOneChange u u v w ∧ atMostOneChange (!u) (!v) (!w) u := by
  revert h
  cases u <;> cases v <;> cases w <;> decide

private def sign {k m : Nat} (base : Signotope3 m) (cmp : Fin k → Fin k → Bool)
    (i j l : Fin m) (a b c : Fin k) : Bool :=
  if i = j then cmp a b else if j = l then !(cmp b c) else base.chi i j l

private theorem sign_packet {k m : Nat} (base : Signotope3 m) (cmp : Fin k → Fin k → Bool)
    (hc : ∀ a b c, cmp a b = cmp b c → cmp a c = cmp a b)
    (i j l r : Fin m) (a b c d : Fin k) (ij : i ≤ j) (jl : j ≤ l) (lr : l ≤ r) :
    atMostOneChange (sign base cmp i j l a b c) (sign base cmp i j r a b d)
      (sign base cmp i l r a c d) (sign base cmp j l r b c d) := by
  by_cases h : i = j
  · subst j
    by_cases h : i = l
    · subst l
      simpa [sign] using (packet_three _ _ _ (hc a b c)).1
    · simp only [sign, ite_eq_right h]
      exact packet_pairs _ _
  by_cases q : j = l
  · subst l
    by_cases e : j = r
    · subst r
      simpa [sign, h] using (packet_three _ _ _ (hc b c d)).2
    · simpa [sign, h, e] using packet_mid (cmp b c) (base.chi i j r)
  have il : i ≠ l := by omega
  by_cases e : l = r
  · subst r
    simpa [sign, h, q, il] using packet_pairs (base.chi i j l) (!(cmp c d))
  have jr : j ≠ r := by omega
  simpa [sign, h, q, il, e, jr] using base.packet_rule i j l r (by omega) (by omega) (by omega)

private def comparisonBlocks {k m : Nat} (hk : 0 < k) (base : Signotope3 m)
    (cmp : Fin k → Fin k → Bool) (hc : ∀ a b c, cmp a b = cmp b c → cmp a c = cmp a b) :
    Signotope3 (k * m) where
  chi x y z := sign base cmp (block hk x) (block hk y) (block hk z)
    (slot hk x) (slot hk y) (slot hk z)
  packet_rule _ _ _ _ ab bc cd := sign_packet base cmp hc _ _ _ _ _ _ _ _
    (block_mono hk ab) (block_mono hk bc) (block_mono hk cd)

def five {m : Nat} (base : Signotope3 m) : Signotope3 (5 * m) :=
  comparisonBlocks (by decide) base sigma (by decide)

def two {m : Nat} (base : Signotope3 m) : Signotope3 (2 * m) :=
  comparisonBlocks (by decide) base (fun _ _ => true) (by decide)

private theorem distinct_sign {k m : Nat} (hk : 0 < k) (base : Signotope3 m)
    (cmp : Fin k → Fin k → Bool) (hc : ∀ a b c, cmp a b = cmp b c → cmp a c = cmp a b)
    (a b c : Fin (k * m)) (hab : block hk a < block hk b) (hbc : block hk b < block hk c) :
    (comparisonBlocks hk base cmp hc).chi a b c =
      base.chi (block hk a) (block hk b) (block hk c) := by
  simp [comparisonBlocks, sign, Fin.ne_of_lt hab, Fin.ne_of_lt hbc]

end Ceiling

theorem ceiling_2M_all_proof : Ceiling2MAllStatement := by
  intro t ht
  obtain ⟨he, base, hbase⟩ := extremal ht
  refine ⟨he, two base, ?_⟩
  intro h
  obtain ⟨E⟩ := ends (by decide) h
  apply project hbase (E.cycle E.lo (fun _ => .inl rfl)) (block (k := 2) (by decide))
  · intro i j hij
    have ne : i ≠ j := by intro e; rw [e] at hij; omega
    have := E.sep i j ne
    have := E.wide i
    have := E.wide j
    simp only [block, Fin.lt_def]
    omega
  · intro i j k
    exact distinct_sign (by decide) base (fun _ _ => true) (by decide) _ _ _

namespace Ceiling

/-! A fixed triple of parts has a fixed sign, even when the positive
cyclic order of the parts differs from their physical order. -/

private theorem cyclic_triple {N t : Nat} {sg : Signotope3 N} {f : Fin t → Fin N}
    (hf : IsCyclicConvex sg (List.ofFn f)) {i j k : Fin t} (ij : i < j) (jk : j < k) :
    chiAlt sg (f i) (f j) (f k) = true := by
  have h := hf.2 i.val j.val k.val ij jk (by simp)
  simpa only [List.getElem_ofFn] using h

private theorem triple_fixed {N t : Nat} {sg : Signotope3 N} {f g : Fin t → Fin N}
    (hf : IsCyclicConvex sg (List.ofFn f)) (hg : IsCyclicConvex sg (List.ofFn g))
    {i j k : Fin t} (fi : f i < f j) (fj : f j < f k)
    (gi : g i < g j) (gj : g j < g k) :
    sg.chi (f i) (f j) (f k) = sg.chi (g i) (g j) (g k) := by
  have eq {a b c : Fin t} (ab : a < b) (bc : b < c) :=
    (cyclic_triple hf ab bc).trans (cyclic_triple hg ab bc).symm
  have ij : i ≠ j := by intro e; rw [e] at fi; omega
  have jk : j ≠ k := by intro e; rw [e] at fj; omega
  have ik : i ≠ k := by intro e; rw [e] at fi; omega
  have fk := Fin.lt_trans fi fj
  have gk := Fin.lt_trans gi gj
  have fi' : ¬f j < f i := by omega
  have fj' : ¬f k < f j := by omega
  have fk' : ¬f k < f i := by omega
  have gi' : ¬g j < g i := by omega
  have gj' : ¬g k < g j := by omega
  have gk' : ¬g k < g i := by omega
  rcases (show (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j) ∨
      (i < k ∧ k < j) ∨ (k < j ∧ j < i) ∨ (j < i ∧ i < k) by omega)
    with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · simpa [chiAlt, fi, fj, gi, gj] using eq a b
  · simpa [chiAlt, fj, fk', fi', gj, gk', gi'] using eq a b
  · simpa [chiAlt, fk', fj', fi, gk', gj', gi] using eq a b
  · simpa [chiAlt, fk, fj', fi, gk, gj', gi] using eq a b
  · simpa [chiAlt, fj', fk', fi', gj', gk', gi'] using eq a b
  · simpa [chiAlt, fi', fj, gi', gj] using eq a b

private def Ends.endpoint {N t w : Nat} {sg : Signotope3 N}
    (E : Ends sg t w) (i : Fin t) (x : Fin N) : Prop :=
  x = E.lo i ∨ x = E.hi i

private theorem Ends.realize {N t w : Nat} {sg : Signotope3 N} (E : Ends sg t w)
    {i j k : Fin t} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    {a b c : Fin N} (ha : E.endpoint i a) (hb : E.endpoint j b) (hc : E.endpoint k c) :
    ∃ f : Fin t → Fin N, IsCyclicConvex sg (List.ofFn f) ∧ f i = a ∧ f j = b ∧ f k = c := by
  let f := fun l => if l = i then a else if l = j then b else if l = k then c else E.lo l
  refine ⟨f, E.cycle f ?_, by simp [f], by simp [f, ij.symm], by simp [f, ik.symm, jk.symm]⟩
  intro l
  unfold f
  split
  · subst l; exact ha
  split
  · subst l; exact hb
  split
  · subst l; exact hc
  · exact .inl rfl

private theorem Ends.common {N t w : Nat} {sg : Signotope3 N} (E : Ends sg t w)
    {i j k : Fin t} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    {a b c x y z : Fin N}
    (ha : E.endpoint i a) (hb : E.endpoint j b) (hc : E.endpoint k c)
    (hx : E.endpoint i x) (hy : E.endpoint j y) (hz : E.endpoint k z)
    (ab : a < b) (bc : b < c) (xy : x < y) (yz : y < z) :
    sg.chi a b c = sg.chi x y z := by
  obtain ⟨f, hf, rfl, rfl, rfl⟩ := E.realize ij ik jk ha hb hc
  obtain ⟨g, hg, rfl, rfl, rfl⟩ := E.realize ij ik jk hx hy hz
  exact triple_fixed hf hg ab bc xy yz

private abbrev B5 {m : Nat} : Fin (5 * m) → Fin m := block (by decide)
private abbrev R5 {m : Nat} : Fin (5 * m) → Fin 5 := slot (by decide)

private theorem five_close {m : Nat} {a b : Fin (5 * m)} (h : B5 a = B5 b) :
    b.val < a.val + 5 := by
  have : a.val / 5 = b.val / 5 := congrArg Fin.val h
  omega

/-- If the two indicated pairs fit, any third pair has an outside endpoint. -/
private theorem outsider {m t : Nat} {base : Signotope3 m} (E : Ends (five base) t 2)
    (ht : 3 ≤ t) {i j : Fin t} (hij : E.hi i < E.lo j) (inside : B5 (E.lo i) = B5 (E.hi j)) :
    ∃ k, i ≠ k ∧ j ≠ k ∧ ∃ u, E.endpoint k u ∧ B5 u ≠ B5 (E.lo i) := by
  have third : ∃ k : Fin t, i ≠ k ∧ j ≠ k := by
    suffices ∃ n, n < t ∧ i.val ≠ n ∧ j.val ≠ n by
      obtain ⟨n, hn, hi, hj⟩ := this
      exact ⟨⟨n, hn⟩, fun e => hi (congrArg Fin.val e), fun e => hj (congrArg Fin.val e)⟩
    by_cases e : i.val ≠ 0 ∧ j.val ≠ 0
    · exact ⟨0, by omega, e⟩
    by_cases g : i.val ≠ 1 ∧ j.val ≠ 1
    · exact ⟨1, by omega, g⟩
    exact ⟨2, by omega, by omega, by omega⟩
  obtain ⟨k, ik, jk⟩ := third
  refine ⟨k, ik, jk, ?_⟩
  by_cases L : B5 (E.lo k) = B5 (E.lo i)
  · refine ⟨E.hi k, .inr rfl, ?_⟩
    intro H
    have := E.wide i
    have := E.wide j
    have := E.wide k
    have := E.sep i k ik
    have := E.sep j k jk
    have := five_close inside
    have := five_close (L.trans inside)
    have := five_close H.symm
    omega
  · exact ⟨E.lo k, .inl rfl, L⟩

private theorem five_chi {m : Nat} (base : Signotope3 m) (a b c : Fin (5 * m)) :
    (five base).chi a b c =
      if B5 a = B5 b then sigma (R5 a) (R5 b)
      else if B5 b = B5 c then !(sigma (R5 b) (R5 c))
      else base.chi (B5 a) (B5 b) (B5 c) := rfl

private theorem five_mono {m : Nat} {x y : Fin (5 * m)} (h : x < y) : B5 x ≤ B5 y :=
  block_mono (by decide) h

private theorem five_lt {m : Nat} {x y : Fin (5 * m)} (h : B5 x < B5 y) : x < y :=
  reflect_lt five_mono h

/-- Fixing an outside endpoint and varying both inside choices would force
all four cross-comparisons to agree, contradicting the finite cut test. -/
private theorem five_gap {m t : Nat} {base : Signotope3 m} (E : Ends (five base) t 2)
    (ht : 3 ≤ t) (i j : Fin t) (hij : E.hi i < E.lo j) : B5 (E.lo i) < B5 (E.hi j) := by
  have li : E.lo i < E.hi i := by have := E.wide i; omega
  have lj : E.lo j < E.hi j := by have := E.wide j; omega
  have ij : i ≠ j := by intro e; rw [e] at hij; omega
  have := five_mono li
  have := five_mono hij
  have := five_mono lj
  by_cases inside : B5 (E.lo i) = B5 (E.hi j)
  · exfalso
    have e₁ : B5 (E.lo i) = B5 (E.hi i) := by omega
    have e₂ : B5 (E.hi i) = B5 (E.lo j) := by omega
    have e₃ : B5 (E.lo j) = B5 (E.hi j) := by omega
    obtain ⟨k, ik, jk, u, hu, out⟩ := outsider E ht hij inside
    have fixed (x y) (hx : E.endpoint i x) (hy : E.endpoint j y) :
        sigma (R5 (E.lo i)) (R5 (E.lo j)) = sigma (R5 x) (R5 y) := by
      have X : B5 x = B5 (E.lo i) := by rcases hx with rfl | rfl <;> omega
      have Y : B5 y = B5 (E.lo i) := by rcases hy with rfl | rfl <;> omega
      have xy : x < y := by rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> omega
      have cross : B5 (E.lo i) = B5 (E.lo j) := e₁.trans e₂
      have same := X.trans Y.symm
      rcases (show B5 u < B5 (E.lo i) ∨ B5 (E.lo i) < B5 u by omega) with L | R
      · have ux : B5 u < B5 x := by omega
        have h := E.common ik.symm jk.symm ij hu (.inl rfl) (.inl rfl) hu hx hy
          (five_lt L) (by omega) (five_lt ux) xy
        simpa only [five_chi, ite_eq_right out, ite_eq_right (Fin.ne_of_lt ux),
          ite_eq_left cross, ite_eq_left same, Bool.not_inj_iff] using h
      · have ju : B5 (E.lo j) < B5 u := by omega
        have yu : B5 y < B5 u := by omega
        have h := E.common ij ik jk (.inl rfl) (.inl rfl) hu hx hy hu
          (by omega) (five_lt ju) xy (five_lt yu)
        simpa only [five_chi, ite_eq_left cross, ite_eq_left same] using h
    exact mixed (slot_lt (by decide) li e₁) (slot_lt (by decide) hij e₂)
      (slot_lt (by decide) lj e₃) (fixed _ _ (.inl rfl) (.inr rfl))
      (fixed _ _ (.inr rfl) (.inl rfl)) (fixed _ _ (.inr rfl) (.inr rfl))
  · omega

end Ceiling

theorem ceiling_5M_proof : Ceiling5MStatement := by
  intro t ht
  have ht' : 3 ≤ t := by omega
  obtain ⟨he, base, hbase⟩ := extremal ht'
  refine ⟨he, five base, ?_⟩
  intro h
  obtain ⟨E⟩ := ends (by decide) h
  refine avoidEnds ht (by decide) hbase B5 five_mono ?_ ?_ E (five_gap E ht')
  · exact distinct_sign (by decide) base sigma (by decide)
  · intro a b c d ab bc _
    simp only [five_chi, ite_eq_right (Fin.ne_of_lt ab), ite_eq_left bc]
    cases sigma (R5 b) (R5 c) <;> decide

end PosFracSignotopes

