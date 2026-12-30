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
public import PosFracSignotopes.Ceilings
public import PosFracSignotopes.AdaptiveExits
public import PosFracSignotopes.Contraction
import all PosFracSignotopes.Signotope
import all PosFracSignotopes.ThickDefs
import all PosFracSignotopes.Targets

public section

namespace PosFracSignotopes

open PosFracSignotopes.Base PosFracSignotopes.Thick

/-- Eventual (`limsup`) ceiling for `t ≥ 4`: for every rational `p / q > 1 / (2 * (M(t) - 1))`,
    every sufficiently large `N ≥ N0` admits a signotope where every separated common convex
    `t`-type has width `s` satisfying `q * s < p * N`. -/
def CeilingBlowupLimsupStatement : Prop :=
  ∀ t p q : Nat, 4 ≤ t → 1 ≤ p → 1 ≤ q → q < 2 * (esM t - 1) * p →
    ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N →
      ∃ sg : Signotope3 N, ∀ s : Nat, HasThickConvexType sg t s → q * s < p * N

private def restrictSignotope {M N : Nat} (h : N ≤ M) (sg : Signotope3 M) : Signotope3 N where
  chi i j k := sg.chi (Fin.castLE h i) (Fin.castLE h j) (Fin.castLE h k)
  packet_rule _ _ _ _ hab hbc hcd := sg.packet_rule _ _ _ _ hab hbc hcd

private theorem chiAlt_restrict {M N : Nat} (h : N ≤ M) (sg : Signotope3 M) (a b c : Fin N) :
    chiAlt (restrictSignotope h sg) a b c =
      chiAlt sg (Fin.castLE h a) (Fin.castLE h b) (Fin.castLE h c) := by
  unfold chiAlt restrictSignotope
  simp only [Fin.lt_def, Fin.val_castLE]

private theorem nodup_map_castLE {M N : Nat} (h : N ≤ M) {xs : List (Fin N)} (hnd : xs.Nodup) :
    (xs.map (Fin.castLE h)).Nodup := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons a as ih =>
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnd.2⟩
      intro hm
      rw [List.mem_map] at hm
      obtain ⟨b, hb, hab⟩ := hm
      have heq : b = a := Fin.ext (by simpa using congrArg Fin.val hab)
      exact hnd.1 (heq ▸ hb)

private theorem isCyclicConvex_restrict {M N : Nat} (h : N ≤ M) (sg : Signotope3 M)
    {xs : List (Fin N)} (hc : IsCyclicConvex (restrictSignotope h sg) xs) :
    IsCyclicConvex sg (xs.map (Fin.castLE h)) := by
  refine ⟨nodup_map_castLE h hc.1, ?_⟩
  intro i j k hij hjk hk
  have hk' : k < xs.length := by simpa using hk
  have h1 := hc.2 i j k hij hjk hk'
  simpa [List.getElem_map, chiAlt_restrict] using h1

private theorem isTransversal_map_iff {α β : Type} (f : α → β) {ps : List (List α)} {ys : List β} :
    IsTransversal (ps.map (List.map f)) ys ↔ ∃ xs, IsTransversal ps xs ∧ ys = xs.map f := by
  induction ps generalizing ys with
  | nil =>
      constructor
      · intro h; cases h; exact ⟨[], IsTransversal.nil, rfl⟩
      · rintro ⟨xs, hx, rfl⟩; cases hx; exact IsTransversal.nil
  | cons P ps ih =>
      constructor
      · intro h
        cases h with
        | cons hx hrest =>
            rw [List.mem_map] at hx
            obtain ⟨x, hxP, rfl⟩ := hx
            obtain ⟨xs, hxs, rfl⟩ := (ih (ys := _)).mp hrest
            exact ⟨x :: xs, IsTransversal.cons hxP hxs, rfl⟩
      · rintro ⟨xs, hxs, rfl⟩
        cases hxs with
        | cons hxP hrest =>
            exact IsTransversal.cons (List.mem_map_of_mem hxP) ((ih).mpr ⟨_, hrest, rfl⟩)

private theorem hasThickConvexType_of_restrict {M N t w : Nat} (h : N ≤ M) (sg : Signotope3 M)
    (ht : HasThickConvexType (restrictSignotope h sg) t w) :
    HasThickConvexType sg t w := by
  obtain ⟨parts, hlen, hsep, hcyc⟩ := ht
  refine ⟨parts.map (List.map (Fin.castLE h)), by simpa using hlen, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro P hP
      rw [List.mem_map] at hP
      obtain ⟨Q, hQ, rfl⟩ := hP
      have ⟨hQpw, hQlen⟩ := hsep.1 Q hQ
      exact ⟨List.pairwise_map.mpr hQpw, by simpa using hQlen⟩
    · rw [List.pairwise_map]
      refine List.Pairwise.imp ?_ hsep.2
      intro P Q hPQ
      rcases hPQ with hlt | hgt
      · left
        intro x hx y hy
        rw [List.mem_map] at hx hy
        obtain ⟨x', hx', rfl⟩ := hx
        obtain ⟨y', hy', rfl⟩ := hy
        exact hlt x' hx' y' hy'
      · right
        intro x hx y hy
        rw [List.mem_map] at hx hy
        obtain ⟨x', hx', rfl⟩ := hx
        obtain ⟨y', hy', rfl⟩ := hy
        exact hgt x' hx' y' hy'
  · intro ys hys
    obtain ⟨xs, hxs, rfl⟩ := (isTransversal_map_iff (Fin.castLE h)).mp hys
    exact isCyclicConvex_restrict h sg (hcyc xs hxs)

/-- Unconditional eventual (`limsup`) ceiling for `t ≥ 4`: `limsup g(N)/N ≤ 1 / (2 * (M(t) - 1))`. -/
theorem ceiling_blowup_limsup_proof : CeilingBlowupLimsupStatement := by
  intro t p q ht hp hq hratio
  have hlb := lower_bound_M t (by omega)
  have hm_ge1 : 1 ≤ esM t - 1 := by
    have hpow : 4 ≤ 2 ^ (t - 2) := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 2 ≤ t - 2)
      simpa using this
    have := hlb.2
    omega
  let m := esM t - 1
  have hm_pos : 0 < 2 * m := by change 0 < 2 * (esM t - 1); omega
  refine ⟨q * (2 * m), ?_⟩
  intro N hN
  let d := (N + 2 * m - 1) / (2 * m)
  let w := d + 1
  have hw1 : 1 ≤ w := Nat.succ_pos d
  have hN_le : N ≤ (2 * w - 1) * m := by
    have hrem : 2 * m * d + (N + 2 * m - 1) % (2 * m) = N + 2 * m - 1 :=
      Nat.div_add_mod (N + 2 * m - 1) (2 * m)
    have hmod : (N + 2 * m - 1) % (2 * m) < 2 * m := Nat.mod_lt _ hm_pos
    have hdiv : N ≤ 2 * m * d := by omega
    have h1 : 2 * w - 1 = 2 * d + 1 := by dsimp only [w]; omega
    rw [h1, Nat.add_mul, Nat.one_mul]
    have heq : 2 * d * m = 2 * m * d := by ac_rfl
    omega
  obtain ⟨_, sgM, hno⟩ := ceiling_blowup_proof t w ht hw1
  refine ⟨restrictSignotope hN_le sgM, ?_⟩
  intro s hs
  have hs_lt : s < w := by
    rcases Nat.lt_or_ge s w with hlt | hge
    · exact hlt
    · exfalso
      apply hno
      obtain ⟨parts, hlen, hsep, hcyc⟩ := hasThickConvexType_of_restrict hN_le sgM hs
      exact ⟨parts, hlen, ⟨fun P hP => ⟨(hsep.1 P hP).1, Nat.le_trans hge (hsep.1 P hP).2⟩, hsep.2⟩,
             hcyc⟩
  have h2m_w : 2 * m * d ≤ N + 2 * m - 1 := Nat.mul_div_le (N + 2 * m - 1) (2 * m)
  have hmul_q : 2 * m * (q * s) ≤ q * (N + 2 * m - 1) := by
    have hs_le : s ≤ d := by dsimp only [w] at hs_lt; omega
    calc 2 * m * (q * s)
        ≤ 2 * m * (q * d) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs_le)
      _ = q * (2 * m * d) := by simp [Nat.mul_left_comm]
      _ ≤ q * (N + 2 * m - 1) := Nat.mul_le_mul_left _ h2m_w
  have hgap : q * (N + 2 * m - 1) < 2 * m * (p * N) := by
    have h1 : q * (N + 2 * m - 1) < q * N + q * (2 * m) := by
      rw [← Nat.mul_add]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have h2 : q * N + q * (2 * m) ≤ q * N + N := Nat.add_le_add_left hN _
    have h3 : q + 1 ≤ 2 * m * p := by
      change q < 2 * m * p at hratio
      omega
    have h4 : (q + 1) * N ≤ (2 * m * p) * N := Nat.mul_le_mul_right N h3
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at h4
    omega
  have htot : 2 * m * (q * s) < 2 * m * (p * N) := Nat.lt_of_le_of_lt hmul_q hgap
  exact Nat.lt_of_mul_lt_mul_left htot

end PosFracSignotopes
