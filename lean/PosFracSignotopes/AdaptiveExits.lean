module
public import PosFracSignotopes.ThickDefs
public import PosFracSignotopes.Params
public import PosFracSignotopes.Targets
import all PosFracSignotopes.ThickDefs
import all PosFracSignotopes.Params
public section
namespace PosFracSignotopes
open PosFracSignotopes.Thick PosFracSignotopes.Block

/-!
# Adaptive energy and height exits

A list of right endpoints represents a sequence of consecutive intervals.
The initial time is a separate argument. A full partition ends at m, while
a sequence in (D) may stop early. The mark bound counts list entries, so
all estimates also apply before imposing distinctness of the labels.

The proofs use finite sums and rational inequalities. In (C) a rational
geometric weight replaces the exponential. In (D) the triangle estimate
is written for squared lengths to avoid adjoining square roots.
-/

structure AEWalkSpec {α : Type} (a b : Nat) (labels : List α)
    (walk : α → Nat → Nat × Nat) : Prop where
  start_eq : ∀ x ∈ labels, walk x 0 = (0, b)
  end_eq : ∀ x ∈ labels, walk x (a + b) = (a, 0)
  step_unit : ∀ x ∈ labels, ∀ u < a + b,
    walk x (u + 1) = ((walk x u).1 + 1, (walk x u).2) ∨
    (walk x (u + 1) = ((walk x u).1, (walk x u).2 - 1) ∧ 1 ≤ (walk x u).2)
  pad_const : ∀ x ∈ labels, ∀ u ≥ a + b, walk x u = (a, 0)

/-- Signed height relative to the starting vertex. -/
@[expose] def aeHeight {α : Type} (b : Nat) (walk : α → Nat → Nat × Nat) (u : Nat) (x : α) : Int :=
  ((walk x u).1 : Int) + (walk x u).2 - b

@[expose] def aeCell (H : Nat → Int) (u v : Nat) : Rat :=
  ((H v - H u : Int) : Rat)^2 / ((v-u : Nat) : Rat)

/-- Sum of squared increments divided by the corresponding gap lengths. -/
@[expose] def aeEnergy (H : Nat → Int) (u : Nat) : List Nat → Rat
  | [] => 0
  | v::vs => aeCell H u v + aeEnergy H v vs

/-- Strictly increasing right endpoints above u, all at most m. -/
@[expose] def aeValid (m u : Nat) : List Nat → Prop
  | [] => u ≤ m
  | v::vs => u < v ∧ aeValid m v vs

/-- Ordinary and thick choices of the mark exponent, shift and cell cost. -/
@[expose] def AEParams (A0 shift A : Nat) : Prop :=
  (A0 = 0 ∧ shift = 0 ∧ A = 4) ∨ (A0 = 100 ∧ shift = 6 ∧ A = 114)

/-- Least r such that m ≤ K l 2^r when all three inputs are positive. -/
@[expose] def aeRatio (m K l : Nat) : Nat := ceilLog2 ((m + K*l - 1) / (K*l))

@[expose] def aeCharge (m K u : Nat) : List Nat → Nat
  | [] => 0
  | v::vs => aeRatio m K (v-u) + aeCharge m K v vs

/-- The simultaneous conclusion of (D) for one height function. -/
@[expose] def AEGood (m E a0 K : Nat) (H : Nat → Int) : Prop :=
  ∀ us : List Nat, aeValid m 0 us → 1 ≤ us.length → us.length ≤ K →
    aeEnergy H 0 us ≤ (17/10 : Rat) * ((E + a0*K + 4*aeCharge m K 0 us + 128 : Nat) : Rat)

theorem aeRatio_spec {m K l : Nat} (hm : 0 < m) (hk : 0 < K) (hl : 0 < l) :
    m ≤ K*l*2^aeRatio m K l ∧ (0 < aeRatio m K l → K*l*2^(aeRatio m K l - 1) < m) := by
  have hd := Nat.mul_pos hk hl
  let c := (m + K*l - 1) / (K*l)
  obtain ⟨hu, hv⟩ := ceilLog2_spec c
  change m ≤ K*l*2^ceilLog2 c ∧ (0 < ceilLog2 c → K*l*2^(ceilLog2 c - 1) < m)
  constructor
  · have hh := (Nat.div_le_iff_le_mul hd).mp hu
    rw [Nat.mul_comm (K*l)]
    omega
  · intro h
    have hc : 2 ≤ c := by
      by_cases hz : c = 0
      · rw [hz] at h
        exact False.elim ((by unfold ceilLog2; rw [ceilLog2Aux]; simp : ¬ 0 < ceilLog2 0) h)
      by_cases ho : c = 1
      · rw [ho] at h
        exact False.elim ((by unfold ceilLog2; rw [ceilLog2Aux]; simp : ¬ 0 < ceilLog2 1) h)
      have hh := Nat.zero_le c; omega
    have hn := (Nat.le_div_iff_mul_le hd).mp (show 2^(ceilLog2 c - 1) + 1 ≤ c from hv hc)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ (K*l)] at hn
    omega

section
variable {α : Type} {a b : Nat} {labels : List α} {walk : α → Nat → Nat × Nat}

theorem ae_time (hw : AEWalkSpec a b labels walk) {x : α} (hx : x ∈ labels)
    {u : Nat} (hu : u ≤ a+b) :
    (walk x u).1 + b = u + (walk x u).2 ∧ (walk x u).2 ≤ b := by
  induction u with
  | zero => simp [hw.start_eq x hx]
  | succ u ih =>
    specialize ih (by omega)
    rcases hw.step_unit x hx u hu with h | ⟨h, _⟩ <;> rw [h] <;> simp only <;> omega

theorem ae_lip (hw : AEWalkSpec a b labels walk) {x : α} (hx : x ∈ labels)
    {u v : Nat} (hu : u ≤ v) (hv : v ≤ a+b) :
    (aeHeight b walk v x - aeHeight b walk u x).natAbs ≤ v-u := by
  induction v with
  | zero => have : u = 0 := by omega
            simp [this]
  | succ v ih =>
    by_cases he : u = v+1
    · simp [he]
    specialize ih (by omega) (by omega)
    unfold aeHeight at *
    rcases hw.step_unit x hx v hv with h | ⟨h, _⟩ <;> rw [h] <;> simp only <;> omega

theorem ae_parity (hw : AEWalkSpec a b labels walk) {x : α} (hx : x ∈ labels)
    {u v : Nat} (hu : u ≤ v) (hv : v ≤ a+b) :
    ((↑(v-u : Nat) : Int) + (aeHeight b walk v x - aeHeight b walk u x)) % 2 = 0 := by
  have := ae_time hw hx hv
  have := ae_time hw hx (Nat.le_trans hu hv)
  unfold aeHeight
  omega

end

/-! ## Fixed partitions and the moment estimate (C) -/

/-- Iterate over the signed increments. At the last cell the remaining list
is the fibre of the entire tuple, and its budget includes every binomial. -/
@[expose] def aeMarkCells {α : Type} (walk : α → Nat → Nat × Nat) (shift : Nat) :
    Nat → List Nat → List α → Nat → Prop
  | _, [], xs, C => xs.length ≤ C
  | u, v :: vs, xs, C =>
    ∀ z : Int, z.natAbs ≤ v-u → ((↑(v-u : Nat) : Int) + z) % 2 = 0 →
      aeMarkCells walk shift v vs
        (xs.filter (fun x => decide (aeHeight 0 walk v x - aeHeight 0 walk u x = z)))
        (C * choose (v-u+shift) (((↑(v-u+shift : Nat) : Int) + z).toNat / 2))

/-- Uniform bound on all partition mark fibres. The constant height
offset cancels from the increments, so the definition uses offset zero. -/
@[expose] def AEMarkBound {α : Type} (labels : List α) (walk : α → Nat → Nat × Nat)
    (P A0 shift m : Nat) : Prop :=
  ∀ us : List Nat, aeValid m 0 us → us.getLast? = some m →
    aeMarkCells walk shift 0 us labels (P * 2 ^ (A0 * us.length))

namespace Moment

/-
For a common multiple D of the shifted lengths n, choose c = 1 + 7/(16D).
The weight at displacement z is c^((D/n) z²). All exponents are natural.
Summation by parts on signs gives the required moment without taking limits.
-/

private theorem rpow_add (a : Rat) (m n : Nat) : a ^ (m+n) = a^m * a^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [← Nat.add_assoc, Rat.pow_succ, ih, Rat.pow_succ a n, Rat.mul_assoc]

private theorem rpow_mul (a : Rat) (m n : Nat) : a ^ (m*n) = (a^m)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, rpow_add, ih, Rat.pow_succ]

private theorem r_nonneg {a : Rat} (ha : 0 ≤ a) (n : Nat) : 0 ≤ a^n := by
  induction n with
  | zero => rw [Rat.pow_zero]; decide
  | succ n ih => rw [Rat.pow_succ]; exact Rat.mul_nonneg ih ha

private theorem rpow_ge {a : Rat} (ha : 1 ≤ a) (n : Nat) : 1 ≤ a^n := by
  induction n with
  | zero => rw [Rat.pow_zero]; exact Rat.le_refl
  | succ n ih =>
    rw [Rat.pow_succ]
    have := Rat.mul_le_mul_of_nonneg_left ha (c := a^n) (by grind)
    grind

private theorem rpow_mono {a : Rat} (ha : 1 ≤ a) {m n : Nat} (h : m ≤ n) :
    a^m ≤ a^n := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
  rw [hk, rpow_add]
  have := Rat.mul_le_mul_of_nonneg_left (rpow_ge ha k) (r_nonneg (a := a) (by grind) m)
  simpa using this

private theorem rpow_base {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) (n : Nat) :
    a^n ≤ b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Rat.pow_succ, Rat.pow_succ b]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih ha)
      (Rat.mul_le_mul_of_nonneg_left hab (r_nonneg (Rat.le_trans ha hab) n))

/-- Symmetric bound for the increment of a geometric progression. -/
private theorem rpow_diff {a : Rat} (ha : 1 ≤ a) (m : Nat) :
    2*(a^m - 1) ≤ (m : Rat)*(a-1)*(a^m + 1) := by
  induction m with
  | zero => simp; grind
  | succ m ih =>
    rw [Rat.pow_succ, Rat.natCast_add, show ((1:Nat):Rat) = 1 by rfl]
    have hp := rpow_ge ha m
    have h₁ := Rat.mul_le_mul_of_nonneg_right ih (c := a+1) (by grind)
    have h₂ := Rat.mul_nonneg (a := a^m-1) (b := a-1) (by grind) (by grind)
    have h₃ := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := m)) (show 0 ≤ a-1 by grind)) h₂
    have h₄ := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ a-1 by grind) (show 0 ≤ a-1 by grind)) (show 0 ≤ a^m by grind)
    grind

/-- Unnormalised sum over the outcomes of n independent signs. -/
private def signs : Nat → (Int → Rat) → Rat
  | 0, f => f 0
  | n+1, f => signs n (fun z => f (z+1) + f (z-1))

private theorem signs_mono (n : Nat) {f g : Int → Rat} (h : ∀ z, f z ≤ g z) :
    signs n f ≤ signs n g := by
  induction n generalizing f g with
  | zero => exact h 0
  | succ n ih =>
    rw [signs, signs]
    apply ih
    intro z
    have := h (z+1)
    have := h (z-1)
    grind

private theorem signs_congr (n : Nat) {f g : Int → Rat} (h : ∀ z, f z = g z) :
    signs n f = signs n g := by rw [funext h]

private theorem signs_add (n : Nat) (f g : Int → Rat) :
    signs n (fun z => f z + g z) = signs n f + signs n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [signs, signs.eq_2 f n, signs.eq_2 g n, ← ih]
    apply signs_congr
    intro z
    grind

private theorem signs_sub (n : Nat) (f g : Int → Rat) :
    signs n (fun z => f z - g z) = signs n f - signs n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [signs, signs.eq_2 f n, signs.eq_2 g n, ← ih]
    apply signs_congr
    intro z
    grind

private theorem signs_mul (n : Nat) (c : Rat) (f : Int → Rat) :
    signs n (fun z => c * f z) = c * signs n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [signs, signs.eq_2 f n, ← ih]
    apply signs_congr
    intro z
    grind

private theorem signs_const (n : Nat) (c : Rat) :
    signs n (fun _ => c) = 2^n * c := by
  induction n generalizing c with
  | zero => simp [signs]
  | succ n ih => rw [signs, ih, Rat.pow_succ]; grind

/-- Exchange the distinguished sign with each of the n other signs. -/
private theorem stein (n : Nat) (f : Int → Rat) :
    signs (n+1) (fun z => (z : Rat) * f z) =
      ((n+1 : Nat) : Rat) * signs n (fun z => f (z+1) - f (z-1)) := by
  induction n generalizing f with
  | zero =>
    simp only [signs]
    rw [Rat.intCast_add, Rat.intCast_sub]
    grind
  | succ n ih =>
    let g := fun z : Int => f (z+1) + f (z-1)
    let k := fun z : Int => f (z+1) - f (z-1)
    rw [signs]
    have ht : signs n (fun z => g (z+1) - g (z-1)) = signs (n+1) k := by
      rw [signs]
      apply signs_congr
      intro z
      unfold g k
      rw [show z+1-1 = z-1+1 by omega]
      grind
    calc
      _ = signs (n+1) (fun z => (z : Rat) * g z + k z) := by
        apply signs_congr
        intro z
        unfold g k
        rw [Rat.intCast_add, Rat.intCast_sub]
        grind
      _ = _ := by
        rw [signs_add, ih, ht, Rat.natCast_add (n+1) 1]
        change ((↑(n+1 : Nat) : Rat) * signs (n+1) k + signs (n+1) k) =
          ((↑(n+1 : Nat) : Rat) + (↑(1:Nat) : Rat)) * signs (n+1) k
        grind

private def wt (a : Rat) (d : Nat) (z : Int) : Rat := a^(d * (z.natAbs * z.natAbs))

private def ft (a : Rat) (d : Nat) (z : Int) : Rat := (wt a d z - 1) / (z : Rat)

private theorem wt_ge {a : Rat} (ha : 1 ≤ a) (d : Nat) (z : Int) :
    1 ≤ wt a d z := rpow_ge ha _

private theorem wt_neg (a : Rat) (d : Nat) (z : Int) : wt a d (-z) = wt a d z := by
  simp [wt]

private theorem ft_neg (a : Rat) (d : Nat) (z : Int) : ft a d (-z) = -ft a d z := by
  unfold ft
  rw [wt_neg, Rat.intCast_neg, Rat.div_def, Rat.div_def, ← Rat.mul_neg]
  congr 1
  rw [Rat.inv_def, Rat.inv_def, Rat.neg_num, Rat.neg_den, Rat.divInt_neg', Rat.neg_divInt]

private theorem ft_mul (a : Rat) (d : Nat) (z : Int) :
    (z : Rat)*ft a d z = wt a d z - 1 := by
  by_cases h : z = 0
  · subst z
    simp [wt]
    grind
  · rw [ft, Rat.mul_comm, Rat.div_mul_cancel]
    intro he
    apply h
    exact Rat.intCast_inj.mp (by simpa using he)

private theorem ft_ge {a : Rat} (ha : 1 ≤ a) (d x : Nat) : 0 ≤ ft a d x := by
  cases x with
  | zero => simp [ft, Rat.div_def]
  | succ x =>
    have hp : 0 < (↑(↑(x+1 : Nat) : Int) : Rat) := Rat.intCast_pos.mpr (by omega)
    apply Rat.le_of_mul_le_mul_left _ hp
    rw [Rat.mul_zero, ft_mul]
    exact (Rat.le_iff_sub_nonneg _ _).mp (wt_ge ha d _)

private theorem w_edge {a : Rat} (ha : 1 ≤ a) (d x : Nat) :
    2*(wt a d ((x : Int)+2) - wt a d x) ≤
      4*((x : Rat)+1)*d*(a-1)*(wt a d ((x : Int)+2) + wt a d x) := by
  let m := 4*(x+1)*d
  let p := d*(x*x)
  have h₁ := Rat.mul_le_mul_of_nonneg_right (rpow_diff ha m)
    (r_nonneg (a := a) (by grind) p)
  have h₂ : wt a d ((x : Int)+2) = a^m * a^p := by
    unfold wt
    rw [show ((x : Int)+2).natAbs = x + 2 by omega, ← rpow_add]
    congr 1
    unfold m p
    grind
  have h₃ : wt a d x = a^p := by simp [wt, p]
  have h₄ : (m : Rat) = 4*((x : Rat)+1)*d := by
    unfold m
    rw [Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_add]
    rfl
  rw [h₄] at h₁
  rw [h₂, h₃]
  grind

private theorem ft_edge {a : Rat} (ha : 1 ≤ a) (d n : Nat)
    (hd : 16*(n : Rat)*d*(a-1) = 7) (x : Nat) :
    8*(n : Rat)*(ft a d ((x : Int)+2) - ft a d x) ≤
      7*(wt a d ((x : Int)+2) + wt a d x) := by
  have he := Rat.mul_le_mul_of_nonneg_left (w_edge ha d x)
    (c := 4*(n : Rat)) (by grind)
  have ht := congrArg (fun r : Rat => r*((x : Rat)+1)*(wt a d ((x : Int)+2) + wt a d x)) hd
  have h₁ := wt_ge ha d ((x : Int)+2)
  have h₂ := wt_ge ha d x
  have h₃ := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (ft_ge ha d x)
  have h₄ := congrArg (fun r : Rat => (n : Rat)*r) (ft_mul a d ((x : Int)+2))
  have h₅ := congrArg (fun r : Rat => (n : Rat)*r) (ft_mul a d x)
  rw [Rat.intCast_add, Rat.intCast_natCast, Rat.intCast_ofNat] at h₄
  rw [Rat.intCast_natCast] at h₅
  apply Rat.le_of_mul_le_mul_left (c := (x : Rat)+2) _ (by grind)
  grind

private theorem ft_zero {a : Rat} (ha : 1 ≤ a) (d n : Nat)
    (hd : 16*(n : Rat)*d*(a-1) = 7) :
    8*(n : Rat)*(ft a d 1 - ft a d (-1)) ≤ 7*(wt a d 1 + wt a d (-1)) := by
  rw [ft_neg, wt_neg]
  have hm := ft_mul a d 1
  have hw := wt_ge ha d 1
  have hw1 : wt a d 1 = a^d := by simp [wt]
  have he := Rat.mul_le_mul_of_nonneg_left (rpow_diff ha d)
    (c := 16*(n : Rat)) (by grind)
  have ht := congrArg (fun r : Rat => r*(a^d + 1)) hd
  rw [Rat.intCast_ofNat, Rat.one_mul] at hm
  rw [hm, hw1]
  grind

/-- With f(z) = (w(z)-1)/z and f(0) = 0, the centred difference
is bounded by the sum of the two endpoint weights times 7/(8n). -/
private theorem ft_all {a : Rat} (ha : 1 ≤ a) (d n : Nat)
    (hd : 16*(n : Rat)*d*(a-1) = 7) (z : Int) :
    8*(n : Rat)*(ft a d (z+1) - ft a d (z-1)) ≤ 7*(wt a d (z+1) + wt a d (z-1)) := by
  by_cases hz : z = 0
  · subst z; exact ft_zero ha d n hd
  by_cases h : 1 ≤ z
  · let x := (z-1).toNat
    rw [show z+1 = (x : Int)+2 by unfold x; omega, show z-1 = (x : Int) by unfold x; omega]
    exact ft_edge ha d n hd x
  · let x := (-z-1).toNat
    rw [show z+1 = -(x : Int) by unfold x; omega, show z-1 = -((x : Int)+2) by unfold x; omega,
      ft_neg, ft_neg, wt_neg, wt_neg]
    have := ft_edge ha d n hd x
    grind

/-- Thus the sum of w-1 is at most 7/8 of the sum of w. -/
private theorem signs_wt {a : Rat} (ha : 1 ≤ a) (d n : Nat) (hn : 0 < n)
    (hd : 16*(n : Rat)*d*(a-1) = 7) :
    signs n (wt a d) ≤ 8 * 2^n := by
  cases n with
  | zero => omega
  | succ n =>
    have h := signs_mono n (ft_all ha d (n+1) hd)
    rw [signs_mul, signs_mul] at h
    have h₁ := stein n (ft a d)
    simp only [ft_mul] at h₁
    rw [signs_sub, signs_const] at h₁
    change 8 * (↑(n+1 : Nat) : Rat) * signs n (fun z => ft a d (z+1) - ft a d (z-1))
      ≤ 7 * signs (n+1) (wt a d) at h
    grind

private theorem signs_ge (n : Nat) {g : Int → Rat} (hg : ∀ z, 0 ≤ g z) :
    0 ≤ signs n g := by
  have h := signs_mono n (f := fun _ => 0) hg
  simpa [signs_const] using h

private theorem signs_basis (n k : Nat) (c : Rat) (hc : 0 ≤ c) :
    (choose n k : Rat) * c ≤ signs n (fun z => if z = 2*(k : Int)-n then c else 0) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [choose, signs]
    | succ k =>
      rw [choose, show ((0:Nat):Rat) = 0 by rfl, Rat.zero_mul]
      apply signs_ge
      intro z
      split <;> grind
  | succ n ih =>
    cases k with
    | zero =>
      rw [show choose (n+1) 0 = choose n 0 by simp [choose_zero_right], signs]
      apply Rat.le_trans (ih 0)
      apply signs_mono
      intro z
      split <;> split <;> split <;> grind
    | succ k =>
      rw [choose, Rat.natCast_add, Rat.add_mul, signs]
      have h₁ := ih k
      have h₂ := ih (k+1)
      apply Rat.le_trans (b := signs n (fun z => if z = 2*(k : Int)-n then c else 0)
          + signs n (fun z => if z = 2*(↑(k+1 : Nat) : Int)-n then c else 0))
      · grind
      rw [← signs_add]
      apply signs_mono
      intro z
      split <;> split <;> split <;> split <;> grind

variable {α : Type}

private def weigh (f : α → Rat) : List α → Rat
  | [] => 0
  | x::xs => f x + weigh f xs

private theorem weigh_split (f : α → Rat) (p : α → Bool) (xs : List α) :
    weigh f xs = weigh f (xs.filter p) + weigh f (xs.filter (fun x => !(p x))) := by
  induction xs with
  | nil => simp [weigh]; grind
  | cons x xs ih =>
    cases h : p x <;> simp only [List.filter_cons, h, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte, weigh] <;> grind

private theorem weigh_mul (f : α → Rat) (c : Rat) (xs : List α) :
    weigh (fun x => c * f x) xs = c * weigh f xs := by
  induction xs with
  | nil => simp [weigh]
  | cons x xs ih => rw [weigh, weigh, ih, Rat.mul_add]

private theorem weigh_congr (f g : α → Rat) (xs : List α) (h : ∀ x ∈ xs, f x = g x) :
    weigh f xs = weigh g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [weigh, weigh, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

/-- Split by displacement and insert each fibre into the sign sum.
The list of candidate displacements may contain repeats. -/
private theorem transfer (Z : α → Int) (f : α → Rat) (n : Nat)
    (vals : List Int) (xs : List α) (g : Int → Rat)
    (hs : ∀ x ∈ xs, Z x ∈ vals)
    (hg : ∀ z, 0 ≤ g z)
    (hf : ∀ x ∈ xs,
      let z := Z x
      (↑n + z) % 2 = 0 ∧ z.natAbs ≤ n ∧
      weigh f (xs.filter (fun y => decide (Z y = z))) ≤
        (choose n ((↑n + z).toNat / 2) : Rat)*g z) :
    weigh f xs ≤ signs n g := by
  induction vals generalizing xs g with
  | nil =>
    cases xs with
    | nil => exact signs_ge n hg
    | cons x xs =>
      have := hs x (by simp)
      simp at this
  | cons z zs ih =>
    let p := fun x => decide (Z x = z)
    let gd := fun w => if w = z then g z else 0
    let gr := fun w => if w = z then 0 else g w
    have eg : signs n g = signs n gd + signs n gr := by
      rw [← signs_add]
      apply signs_congr
      intro w
      unfold gd gr
      split <;> grind
    have hd : weigh f (xs.filter p) ≤ signs n gd := by
      by_cases hex : ∃ x ∈ xs, Z x = z
      · obtain ⟨x,hx,hz⟩ := hex
        have hb := hf x hx
        dsimp only at hb
        rw [hz] at hb
        obtain ⟨he,hv,hb⟩ := hb
        apply Rat.le_trans hb
        have h := signs_basis n ((↑n + z).toNat / 2) (g z) (hg z)
        rw [show 2*(↑((↑n + z).toNat / 2) : Int)-n = z by omega] at h
        exact h
      · have hem : xs.filter p = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro x hx
          obtain ⟨hx,hp⟩ := List.mem_filter.mp hx
          exact hex ⟨x,hx,of_decide_eq_true hp⟩
        rw [hem, weigh]
        apply signs_ge
        intro w
        unfold gd
        split <;> grind
    have hr : weigh f (xs.filter (fun x => !(p x))) ≤ signs n gr := by
      apply ih
      · intro x hx
        obtain ⟨hx, hp⟩ := List.mem_filter.mp hx
        have := hs x hx
        simp [p] at hp
        simpa [hp] using this
      · intro w
        unfold gr
        split <;> grind
      · intro x hx
        obtain ⟨hx,hp⟩ := List.mem_filter.mp hx
        simp [p] at hp
        have h := hf x hx
        dsimp only at h ⊢
        rw [show gr (Z x) = g (Z x) by simp [gr, hp], List.filter_filter]
        have eq : (fun y => decide (Z y = Z x) && !(p y)) = (fun y => decide (Z y = Z x)) := by
          funext y
          by_cases hy : Z y = Z x <;> simp [hy,p,hp]
        rw [eq]
        exact h
    rw [weigh_split f p xs, eg]
    grind

private def denom (s u : Nat) : List Nat → Nat
  | [] => 1
  | v::vs => (v-u+s)*denom s v vs

private theorem denom_pos {m u : Nat} (s : Nat) {us : List Nat} (hv : aeValid m u us) :
    0 < denom s u us := by
  induction us generalizing u with
  | nil => exact Nat.zero_lt_one
  | cons v vs ih =>
    obtain ⟨hu, hv⟩ := hv
    exact Nat.mul_pos (by omega : 0 < v-u+s) (ih hv)

private theorem valid_start {m u : Nat} {us : List Nat} (hv : aeValid m u us) : u ≤ m := by
  induction us generalizing u with
  | nil => exact hv
  | cons v vs ih => exact Nat.le_trans (Nat.le_of_lt hv.1) (ih hv.2)

private def exponent (D s : Nat) (H : Nat → Int) (u : Nat) : List Nat → Nat
  | [] => 0
  | v::vs =>
    D / (v-u+s) * ((H v - H u).natAbs * (H v - H u).natAbs) + D*s + exponent D s H v vs

/-- Charge at most D times the shift in addition to the shifted square. -/
private theorem shift_cost {s D l : Nat} (z : Int) (hl : 0 < l) (hz : z.natAbs ≤ l)
    (hd : l+s ∣ D) :
    (D : Rat) * ((z : Rat)^2 / l) ≤ (↑(D / (l+s) * (z.natAbs * z.natAbs) + D*s : Nat) : Rat) := by
  let d := D / (l+s)
  have hd' : (l+s)*d = D := Nat.mul_div_cancel' hd
  have h₁ : D*(z.natAbs*z.natAbs) ≤ (d*(z.natAbs*z.natAbs)+D*s)*l := by
    have h₂ : z.natAbs*z.natAbs ≤ (l+s)*l := Nat.mul_le_mul (by omega) hz
    have h₃ := Nat.mul_le_mul_left (d*s) h₂
    rw [← hd']
    grind
  have h₂ := Rat.natCast_le_natCast.mpr h₁
  simp only [Rat.natCast_mul, Rat.natCast_add] at h₂
  have hz' : (z : Rat)^2 = (z.natAbs : Rat) * z.natAbs := by
    by_cases h : 0 ≤ z
    · rw [show z = (z.natAbs : Int) by omega]
      simp only [Rat.intCast_natCast, Int.natAbs_natCast]
      grind
    · rw [show z = -(z.natAbs : Int) by omega]
      simp only [Rat.intCast_neg, Rat.intCast_natCast, Int.natAbs_neg, Int.natAbs_natCast]
      grind
  have hp := Rat.natCast_pos.mpr hl
  apply Rat.le_of_mul_le_mul_right _ hp
  rw [Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt hp), hz']
  simp only [Rat.natCast_mul, Rat.natCast_add]
  exact h₂

private theorem exp_ge {s D a b : Nat} {walk : α → Nat → Nat × Nat} {labels : List α}
    (hw : AEWalkSpec a b labels walk) {x : α} (hx : x ∈ labels)
    {u : Nat} {us : List Nat} (hv : aeValid (a+b) u us) (hd : denom s u us ∣ D) :
    (D : Rat) * aeEnergy (fun i => aeHeight b walk i x) u us ≤
      (↑(exponent D s (fun i => aeHeight b walk i x) u us) : Rat) := by
  induction us generalizing u with
  | nil => simp [aeEnergy, exponent]
  | cons v vs ih =>
    obtain ⟨hu, hv⟩ := hv
    rw [denom] at hd
    have h₀ : v-u+s ∣ D := Nat.dvd_trans (Nat.dvd_mul_right _ _) hd
    have h₁ := ae_lip hw hx (Nat.le_of_lt hu) (valid_start hv)
    have h₂ := shift_cost _ (by omega) h₁ h₀
    have h₃ := ih hv (Nat.dvd_trans (Nat.dvd_mul_left _ _) hd)
    rw [aeEnergy, aeCell, exponent, Rat.natCast_add, Rat.mul_add]
    exact Rat.le_trans (Rat.add_le_add_right.mpr h₂) (Rat.add_le_add_left.mpr h₃)

private def fits (s r : Nat) : Prop := (s = 0 ∧ r = 4) ∨ (s = 6 ∧ r = 14)

private theorem cell_bound {s r D l : Nat} {c : Rat} (hc : 1 ≤ c)
    (hd : 16*(D : Rat)*(c-1) = 7) (hu : c^(D*6) ≤ 16) (hf : fits s r)
    (hl : 0 < l) (hD : l+s ∣ D) :
    c^(D*s)*signs (l+s) (wt c (D / (l+s))) ≤ 2^(l+r) := by
  have hd' : 16*(↑(l+s : Nat) : Rat)*↑(D/(l+s) : Nat)*(c-1) = 7 := by
    rw [Rat.mul_assoc 16, ← Rat.natCast_mul, Nat.mul_div_cancel' hD, hd]
  have h₁ := signs_wt hc _ _ (by omega) hd'
  have h₂ := Rat.mul_le_mul_of_nonneg_left h₁ (r_nonneg (a := c) (by grind) (D*s))
  apply Rat.le_trans h₂
  rw [rpow_add 2 l s, rpow_add 2 l r]
  have hp := r_nonneg (a := 2) (by grind) l
  rcases hf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simp
    grind
  · have h₃ := Rat.mul_le_mul_of_nonneg_right hu hp
    grind

private theorem weigh_one (xs : List α) : weigh (fun _ => 1) xs = (xs.length : Rat) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [weigh, ih, List.length_cons, Rat.natCast_add]; grind

/-- Iterate the single-cell estimate, carrying the remaining mark budget. -/
private theorem weigh_bound {a b s r D : Nat} {walk : α → Nat → Nat × Nat}
    {labels : List α} {c : Rat}
    (hw : AEWalkSpec a b labels walk) (hc : 1 ≤ c) (hd : 16*(D : Rat)*(c-1) = 7)
    (hu : c^(D*6) ≤ 16) (hf : fits s r) {u : Nat} {us : List Nat}
    (hv : aeValid (a+b) u us) (hD : denom s u us ∣ D)
    {xs : List α} {C : Nat} (hxs : xs ⊆ labels) (hm : aeMarkCells walk s u us xs C) :
    weigh (fun x => c^exponent D s (fun i => aeHeight b walk i x) u us) xs ≤
      (C : Rat)*2^(a+b-u + r*us.length) := by
  induction us generalizing u xs C with
  | nil =>
    simp only [exponent, Rat.pow_zero, weigh_one]
    have h₀ : (xs.length : Rat) ≤ ↑C := Rat.natCast_le_natCast.mpr hm
    have h₁ := Rat.mul_le_mul_of_nonneg_left
      (rpow_ge (a := 2) (by grind) (a+b-u + r*(([] : List Nat).length))) (Rat.natCast_nonneg (a := C))
    grind
  | cons v vs ih =>
    obtain ⟨huv, hv⟩ := hv
    have hm' := valid_start hv
    rw [denom] at hD
    have h₀ : v-u+s ∣ D := Nat.dvd_trans (Nat.dvd_mul_right _ _) hD
    let Z := fun x => aeHeight b walk v x - aeHeight b walk u x
    let n := v-u+s
    let d := D/n
    let W := wt c d
    let T : Rat := 2^(a+b-v + r*vs.length)
    let G := fun z => (C : Rat)*T*c^(D*s)*W z
    have pc : 0 ≤ c := by grind
    have pt : 0 ≤ T := r_nonneg (by grind) _
    have pq := r_nonneg pc (D*s)
    have pg : ∀ z, 0 ≤ G z := by
      intro z
      exact Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg pt) pq)
        (r_nonneg pc _)
    apply Rat.le_trans (b := signs n G)
    · apply transfer Z _ n (xs.map Z) xs G (fun x hx => List.mem_map_of_mem hx) pg
      intro x hx
      dsimp only
      have hz : (Z x).natAbs ≤ v-u := ae_lip hw (hxs hx) (Nat.le_of_lt huv) hm'
      have he : ((↑(v-u : Nat) : Int) + Z x) % 2 = 0 :=
        ae_parity hw (hxs hx) (Nat.le_of_lt huv) hm'
      have he' : ((n : Int) + Z x) % 2 = 0 := by
        unfold n
        rcases hf with ⟨hs,_⟩ | ⟨hs,_⟩ <;> omega
      refine ⟨he', by unfold n; omega, ?_⟩
      let ys := xs.filter (fun y => decide (Z y = Z x))
      let Q := choose n (((n : Int) + Z x).toNat/2)
      let F := fun y => c^(exponent D s (fun i => aeHeight b walk i y) v vs)
      have hz' : ∀ y, aeHeight 0 walk v y - aeHeight 0 walk u y = Z y := by
        intro y
        unfold Z aeHeight
        omega
      have hk : aeMarkCells walk s v vs ys (C*Q) := by
        have h := hm (Z x) hz he
        simp only [hz'] at h
        exact h
      have hy : ys ⊆ labels := fun _ hy => hxs (List.mem_filter.mp hy).1
      have ht : weigh F ys ≤ (↑(C*Q : Nat) : Rat)*T :=
        ih hv (Nat.dvd_trans (Nat.dvd_mul_left _ _) hD) hy hk
      have ew : weigh (fun y => c^exponent D s (fun i => aeHeight b walk i y) u (v::vs)) ys =
          weigh (fun y => W (Z x)*c^(D*s)*F y) ys := by
        apply weigh_congr
        intro y hy'
        have heq : Z y = Z x := of_decide_eq_true (List.mem_filter.mp hy').2
        rw [exponent, rpow_add, rpow_add, ← heq]
        rfl
      rw [ew, weigh_mul]
      have hw' : 0 ≤ W (Z x) := r_nonneg pc _
      apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left ht (Rat.mul_nonneg hw' pq))
      rw [Rat.natCast_mul]
      change W (Z x) * c^(D*s) * (↑C * ↑Q * T) ≤ ↑Q * (↑C*T*c^(D*s)*W (Z x))
      grind
    · unfold G
      rw [signs_mul]
      have hb : c^(D*s) * signs n W ≤ 2^(v-u+r) :=
        cell_bound hc hd hu hf (by omega) h₀
      have ht := Rat.mul_le_mul_of_nonneg_left hb (Rat.mul_nonneg (Rat.natCast_nonneg (a := C)) pt)
      rw [Rat.mul_assoc (↑C*T), List.length_cons, Nat.mul_succ]
      apply Rat.le_trans ht
      unfold T
      rw [Rat.mul_assoc, ← rpow_add, show a+b-v+r*vs.length + (v-u+r) =
        a+b-u+(r*vs.length+r) by omega]
      exact Rat.le_refl

private theorem rise {a : Rat} (ha : 1 ≤ a) (m : Nat) :
    1 + (m : Rat)*(a-1) ≤ a^m := by
  induction m with
  | zero => simp; grind
  | succ m ih =>
    rw [Rat.pow_succ, Rat.natCast_add, show ((1:Nat):Rat) = 1 by rfl]
    have h₁ := Rat.mul_nonneg (Rat.le_iff_sub_nonneg _ _ |>.mp (rpow_ge ha m))
      (Rat.le_iff_sub_nonneg _ _ |>.mp ha)
    grind

private theorem sq_lo {a b : Rat} (c : Rat) {n : Nat} (hb : 0 ≤ b)
    (h : b ≤ a^n) (hc : c ≤ b*b) : c ≤ a^(n+n) := by
  rw [rpow_add]
  exact Rat.le_trans hc (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h hb)
    (Rat.mul_le_mul_of_nonneg_right h (Rat.le_trans hb h)))

private theorem sq_hi {a b : Rat} (c : Rat) {n : Nat} (ha : 0 ≤ a)
    (h : a^n ≤ b) (hc : b*b ≤ c) : a^(n+n) ≤ c := by
  rw [rpow_add]
  exact Rat.le_trans (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h (r_nonneg ha n))
    (Rat.mul_le_mul_of_nonneg_right h (Rat.le_trans (r_nonneg ha n) h))) hc

private theorem low_const {a : Rat} (h : 519/512 ≤ a) : 32 ≤ a^256 := by
  have h₁ := sq_lo (102753/100000) (a := a) (n := 1) (b := 519/512) (by grind)
      (by rw [Rat.pow_one]; exact h) (by grind)
  have h₂ := sq_lo (105581/100000) (by grind) h₁ (by grind)
  have h₃ := sq_lo (111473/100000) (by grind) h₂ (by grind)
  have h₄ := sq_lo (124262/100000) (by grind) h₃ (by grind)
  have h₅ := sq_lo (154410/100000) (by grind) h₄ (by grind)
  have h₆ := sq_lo (238424/100000) (by grind) h₅ (by grind)
  have h₇ := sq_lo (568460/100000) (by grind) h₆ (by grind)
  have h₈ := sq_lo 32 (by grind) h₇ (by grind)
  exact h₈

private theorem high_const {a : Rat} (ha : 0 ≤ a) (h : a ≤ 1031/1017) : a^192 ≤ 16 := by
  have h₁ := sq_hi (5139/5000) (n := 1) (b := 1031/1017) ha
      (by rw [Rat.pow_one]; exact h) (by grind)
  have h₂ := sq_hi (2641/2500) ha h₁ (by grind)
  have h₃ := sq_hi (279/250) ha h₂ (by grind)
  have h₄ := sq_hi (2491/2000) ha h₃ (by grind)
  have h₅ := sq_hi (15513/10000) ha h₄ (by grind)
  have h₆' := sq_hi (12033/5000) ha h₅ (by grind)
  have h₆ : a^64 ≤ 12033/5000 := h₆'
  have h₇ := rpow_base (r_nonneg ha _) h₆ 3
  rw [show 192 = 64*3 by rfl, rpow_mul]
  exact Rat.le_trans h₇ (by grind)

private theorem common_base (m : Nat) (hm : 0 < m) :
    ∃ c : Rat, 1 ≤ c ∧ 16*(↑(32*m : Nat) : Rat)*(c-1) = 7 ∧
      c^((32*m)*6) ≤ 16 ∧ 32 ≤ c^((32*m)*8) := by
  let c : Rat := 1 + 7 / (512 * m)
  have hp := Rat.natCast_pos.mpr hm
  have h₀ : 0 < 512 * (m : Rat) := by grind
  have h₁ := Rat.div_mul_cancel (a := 7) (Rat.ne_of_gt h₀)
  have hc : 1 ≤ c := by
    apply Rat.le_of_mul_le_mul_right _ h₀
    unfold c
    grind
  have h₂ : (m : Rat)*(c-1) = 7/512 := by
    unfold c
    grind
  refine ⟨c,hc,?_,?_,?_⟩
  · rw [Rat.natCast_mul, show ((32:Nat) : Rat) = 32 by rfl]
    grind
  · rw [show (32*m)*6 = m*192 by omega, rpow_mul]
    apply high_const (r_nonneg (by grind) _)
    have h := rpow_diff hc m
    rw [h₂] at h
    grind
  · rw [show (32*m)*8 = m*256 by omega, rpow_mul]
    apply low_const
    have h := rise hc m
    grind

private theorem weigh_filter (xs : List α) (p : α → Bool) (f : α → Rat) (c : Rat)
    (hf : ∀ x ∈ xs, 0 ≤ f x) (hp : ∀ x ∈ xs, p x → c ≤ f x) :
    ((xs.filter p).length : Rat)*c ≤ weigh f xs := by
  induction xs with
  | nil => simp [weigh]
  | cons x xs ih =>
    have h := ih (fun y hy => hf y (by simp [hy])) (fun y hy => hp y (by simp [hy]))
    rw [weigh, List.filter_cons]
    split
    · rename_i hpx
      have hx := hp x (by simp) hpx
      rw [List.length_cons, Rat.natCast_add, show ((1:Nat):Rat) = 1 by rfl]
      grind
    · have hx := hf x (by simp)
      grind

private theorem threshold {D e n : Nat} {c B T : Rat}
    (hc : 1 ≤ c) (hl : 32 ≤ c^(D*8))
    (hn : 8 * (n : Rat) ≤ 5 * B) (ht : B ≤ T) (he : (D : Rat)*T ≤ e) :
    (2 : Rat)^n ≤ c^e := by
  have h₁ := Rat.mul_le_mul_of_nonneg_left hn (Rat.natCast_nonneg (a := D))
  have h₂ := Rat.mul_le_mul_of_nonneg_left ht (Rat.natCast_nonneg (a := D))
  have h₃ : D*8*n ≤ e*5 := by
    apply Rat.natCast_le_natCast.mp
    simp only [Rat.natCast_mul]
    grind
  have h₄ := rpow_mono hc h₃
  rw [rpow_mul, rpow_mul c e] at h₄
  have h₅ : ((2 : Rat)^n)^5 ≤ (c^e)^5 := by
    rw [← rpow_mul, Nat.mul_comm, rpow_mul, show (2 : Rat)^5 = 32 by grind]
    exact Rat.le_trans (rpow_base (by grind) hl n) h₄
  have h₆ := rpow_ge (a := 2) (by grind) n
  have h₇ := rpow_ge hc e
  apply Rat.le_of_mul_le_mul_left (c := (c^e)^4) _ (by
    have := rpow_ge h₇ 4
    grind)
  rcases Rat.le_total (a := (2 : Rat)^n) (b := c^e) with h | h
  · exact Rat.mul_le_mul_of_nonneg_left h (r_nonneg (by grind) _)
  · have hr := Rat.mul_le_mul_of_nonneg_right (rpow_base (by grind) h 4)
      (show 0 ≤ (2 : Rat)^n by grind)
    rw [Rat.pow_succ _ 4, Rat.pow_succ _ 4] at h₅
    exact Rat.le_trans hr h₅

end Moment
open Moment in
/-- A fixed partition and any integral binary exponent allowed by its energy threshold. -/
theorem eqC_moment_bound {α : Type} {a b P A0 shift A : Nat}
    {labels : List α} {walk : α → Nat → Nat × Nat}
    (hw : AEWalkSpec a b labels walk)
    (hm : AEMarkBound labels walk P A0 shift (a+b)) (hp : AEParams A0 shift A)
    (us : List Nat) (hv : aeValid (a+b) 0 us) (hend : us.getLast? = some (a+b))
    (B : Rat) (_hB : 0 ≤ B) (n : Nat) (hn : 8 * (n : Rat) ≤ 5 * B) :
    (labels.filter (fun x => decide (B ≤ aeEnergy (fun u => aeHeight b walk u x) 0 us))).length *
      2^n ≤ P * 2^(a+b + A * us.length) := by
  obtain ⟨r,hf,hr⟩ : ∃ r, fits shift r ∧ A = A0+r := by
    rcases hp with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact ⟨4, Or.inl ⟨rfl,rfl⟩, rfl⟩
    · exact ⟨14, Or.inr ⟨rfl,rfl⟩, rfl⟩
  let D := 32*denom shift 0 us
  have hD : denom shift 0 us ∣ D := Nat.dvd_mul_left _ _
  obtain ⟨c,hc,hd,hu,hl⟩ := common_base _ (denom_pos shift hv)
  have h := weigh_bound hw hc hd hu hf hv hD (List.Subset.refl labels) (hm us hv hend)
  apply Rat.natCast_le_natCast.mp
  rw [Rat.natCast_mul, Rat.natCast_pow, show ((2:Nat):Rat) = 2 by rfl]
  apply Rat.le_trans _ (Rat.le_trans h _)
  · apply weigh_filter
    · exact fun _ _ => r_nonneg (by grind) _
    · intro x hx hpx
      exact threshold hc hl hn (of_decide_eq_true hpx) (exp_ge hw hx hv hD)
  · rw [Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_pow,
      show ((2:Nat):Rat) = 2 by rfl, Rat.mul_assoc, ← rpow_add, hr, Nat.add_mul]
    rw [show A0 * us.length + (a+b-0+r*us.length) = a+b+(A0*us.length+r*us.length) by omega]
    exact Rat.le_refl

/-! ## Successive grids for (D) -/

/-- Both adjacent charges control the precision of a rounded endpoint. -/
def aeBits (m K j u v : Nat) (vs : List Nat) : Nat :=
  max (aeRatio m K (v-u))
    (match vs with | [] => 0 | w::_ => aeRatio m K (w-v)) + 16 + 4*j

def aeRound (m D v : Nat) : Nat :=
  (m * (v * D / m) + D - 1) / D

def aeGrid (m K j u : Nat) : List Nat → List Nat
  | [] => []
  | v::vs => aeRound m (K * 2 ^ aeBits m K j u v vs) v :: aeGrid m K j v vs

/-- Sum of cell energies along the movements of corresponding endpoints. -/
def aeMotion (H : Nat → Int) : List Nat → List Nat → Rat
  | v::vs, w::ws => aeCell H v w + aeMotion H vs ws
  | _, _ => 0

def aeInterleave (m u : Nat) : List Nat → List Nat → Prop
  | [], [] => u ≤ m
  | v::vs, w::ws => u < v ∧ v ≤ w ∧ aeInterleave m w vs ws
  | _, _ => False

theorem aeRound_spec {m D v : Nat} (hm : 0 < m) (hd : 0 < D) :
    aeRound m D v ≤ v ∧ (v - aeRound m D v) * D < m := by
  have h := Nat.mul_div_le (v * D) m
  have h1 : aeRound m D v ≤ v := by
    unfold aeRound
    apply (Nat.div_le_iff_le_mul hd).mpr
    omega
  have h2 : m * (v*D/m) ≤ aeRound m D v * D := by
    have h3 : (m * (v*D/m) + D - 1) / D ≤ aeRound m D v := Nat.le_refl _
    have := (Nat.div_le_iff_le_mul hd).mp h3
    omega
  have h4 := Nat.lt_mul_div_succ (v*D) hm
  rw [Nat.mul_add, Nat.mul_one] at h4
  refine ⟨h1, ?_⟩
  rw [Nat.sub_mul]
  omega

theorem aeRound_mono {m D v f : Nat} (hm : 0 < m) (hd : 0 < D) (hf : 0 < f) :
    aeRound m D v ≤ aeRound m (D*f) v := by
  have hp := Nat.mul_pos hd hf
  have h1 : m * (v*(D*f)/m) ≤ aeRound m (D*f) v * (D*f) := by
    have h3 : (m * (v*(D*f)/m) + D*f - 1) / (D*f) ≤ aeRound m (D*f) v := Nat.le_refl _
    have := (Nat.div_le_iff_le_mul hp).mp h3
    omega
  have h2 : (v * D / m)*f ≤ v*(D*f)/m := by
    apply (Nat.le_div_iff_mul_le hm).mpr
    rw [← Nat.mul_assoc v D f, Nat.mul_right_comm]
    exact Nat.mul_le_mul_right f (Nat.div_mul_le_self _ _)
  have h3 := Nat.le_trans (Nat.mul_le_mul_left m h2) h1
  rw [← Nat.mul_assoc, ← Nat.mul_assoc] at h3
  have := Nat.le_of_mul_le_mul_right h3 hf
  unfold aeRound
  apply (Nat.div_le_iff_le_mul hd).mpr
  unfold aeRound at this
  omega

theorem aeGrid_length (m K j u : Nat) (us : List Nat) :
    (aeGrid m K j u us).length = us.length := by
  induction us generalizing u with
  | nil => rfl
  | cons v vs ih => simp only [aeGrid, List.length_cons, ih]

private theorem ct_round_error {m K l r j v : Nat} (hm : 0 < m)
    (hk : 0 < K) (hl : 0 < l) (hr : aeRatio m K l ≤ r) :
    (v - aeRound m (K * 2^(r + 16 + 4*j)) v)*2^(16+4*j) < l := by
  have h1 := (aeRound_spec (v:=v) hm
    (Nat.mul_pos hk (Nat.pow_pos (by decide : 0 < 2) (n:=r+16+4*j)))).2
  have h2 := (aeRatio_spec hm hk hl).1
  have h3 := Nat.le_trans h2 (Nat.mul_le_mul_left (K*l)
    (Nat.pow_le_pow_right (n:=2) (by decide) hr))
  have h4 := Nat.lt_of_lt_of_le h1 h3
  apply Nat.lt_of_mul_lt_mul_left (a:=K * 2^r)
  rw [Nat.add_assoc, Nat.pow_add] at h4
  rw [show K * l * 2 ^ r = K * 2 ^ r * l by grind] at h4
  rw [Nat.add_assoc, Nat.pow_add]
  rw [Nat.mul_left_comm, Nat.mul_assoc]
  exact h4

private theorem ct_point {m K j u v : Nat} {vs : List Nat}
    (hm : 0 < m) (hk : 0 < K) (hu : u < v) (hv : aeValid m v vs) :
    let w := aeRound m (K * 2 ^ aeBits m K j u v vs) v
    u < w ∧ w ≤ v ∧ (v - w) * 2^(16+4*j) < v-u ∧
      (∀ t ts, vs = t::ts → (v-w) * 2^(16+4*j) < t-v) ∧
      w ≤ aeRound m (K * 2 ^ aeBits m K (j+1) u v vs) v := by
  intro w
  have hl : (v-w) * 2^(16+4*j) < v-u :=
    ct_round_error hm hk (by omega) (Nat.le_max_left _ _)
  have hw : v-w ≤ (v-w) * 2^(16+4*j) := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  refine ⟨by omega, (aeRound_spec hm (Nat.mul_pos hk (Nat.pow_pos (by decide)))).1,
    hl, ?_, ?_⟩
  · intro t ts he
    subst vs
    have ht : v < t := hv.1
    exact ct_round_error hm hk (by omega) (Nat.le_max_right _ _)
  · have he : aeBits m K (j+1) u v vs = aeBits m K j u v vs + 4 := by
      unfold aeBits
      omega
    rw [he, Nat.pow_add, ← Nat.mul_assoc]
    exact aeRound_mono hm (Nat.mul_pos hk (Nat.pow_pos (by decide))) (by decide)

theorem aeGrid_valid {m K j : Nat} {us : List Nat} (hm : 0 < m) (hk : 0 < K)
    (hv : aeValid m 0 us) : aeValid m 0 (aeGrid m K j 0 us) := by
  suffices ∀ u p : Nat, p ≤ u → aeValid m u us → aeValid m p (aeGrid m K j u us) from
    this 0 0 (Nat.le_refl _) hv
  clear hv
  induction us with
  | nil =>
    intro u p hp hu
    exact Nat.le_trans hp hu
  | cons v vs ih =>
    intro u p hp hu
    obtain ⟨h1,h2,_⟩ := ct_point (j:=j) hm hk hu.1 hu.2
    rw [aeGrid, aeValid]
    exact ⟨Nat.lt_of_le_of_lt hp h1, ih v _ h2 hu.2⟩

theorem aeGrid_pair {m K j : Nat} {us : List Nat} (hm : 0 < m) (hk : 0 < K)
    (hv : aeValid m 0 us) :
    aeInterleave m 0 (aeGrid m K j 0 us) (aeGrid m K (j+1) 0 us) := by
  suffices ∀ u p : Nat, p ≤ u → aeValid m u us →
      aeInterleave m p (aeGrid m K j u us) (aeGrid m K (j+1) u us) from
    this 0 0 (Nat.le_refl _) hv
  clear hv
  induction us with
  | nil =>
    intro u p hp hu
    exact Nat.le_trans hp hu
  | cons v vs ih =>
    intro u p hp hu
    obtain ⟨h1,_,_,_,h3⟩ := ct_point (j:=j) hm hk hu.1 hu.2
    have h2 := (ct_point (j:=j+1) hm hk hu.1 hu.2).2.1
    rw [aeGrid, aeGrid, aeInterleave]
    exact ⟨Nat.lt_of_le_of_lt hp h1, h3, ih v _ h2 hu.2⟩
private theorem ct_sq (x : Rat) : 0 ≤ x*x := by
  rcases Rat.le_total (a:=0) (b:=x) with h|h
  · exact Rat.mul_nonneg h h
  · have h' := Rat.mul_nonneg (a:=-x) (b:=-x) (by grind) (by grind)
    grind

/-- Squared triangle inequality at radii a and r. The two endpoint
    motions enter with opposite signs. -/
private theorem ct_triangle {a r : Rat} (ha : 0 ≤ a) (hr : 0 ≤ r) (x y z : Rat) :
    a*r*(x+y-z)^2 ≤ r*(a+r)*x^2 + 2*a*(a+r)*(y^2+z^2) := by
  have h := ct_sq (r*x-a*(y-z))
  have h' := Rat.mul_nonneg (Rat.mul_nonneg ha (b:=a+r) (by grind)) (ct_sq (y+z))
  grind

private theorem ct_inv {l : Nat} (hl : 0 < l) : 0 ≤ ((l : Rat)⁻¹) :=
  Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr hl))

private theorem ct_ratio {l r c q : Nat} {z : Rat} (hl : 0 < l) (hz : r = 0 → z = 0)
    (hh : c*r ≤ q*l) :
    (c:Rat) * (z^2 / l) ≤ (q:Rat) * (z^2 / r) := by
  by_cases hr : r = 0
  · rw [hz hr, Rat.div_def, Rat.div_def]
    grind
  have h0 := Rat.natCast_le_natCast.mpr hh
  rw [Rat.natCast_mul, Rat.natCast_mul] at h0
  have h1 := Rat.mul_le_mul_of_nonneg_right h0
    (Rat.mul_nonneg (ct_sq z) (Rat.mul_nonneg (ct_inv hl) (ct_inv (Nat.pos_of_ne_zero hr))))
  rw [Rat.div_def, Rat.div_def]
  have he1 := Rat.mul_inv_cancel (l:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr hl))
  have he2 := Rat.mul_inv_cancel (r:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hr)))
  grind

private theorem ct_cell_nonneg (H : Nat → Int) (u v : Nat) : 0 ≤ aeCell H u v := by
  unfold aeCell
  rw [Rat.div_def]
  by_cases h : v-u = 0
  · rw [h, Rat.natCast_ofNat, Rat.inv_zero]
    grind
  · apply Rat.mul_nonneg _ (ct_inv (Nat.pos_of_ne_zero h))
    have := ct_sq (((H v-H u : Int) : Rat))
    grind

/-- Evaluate rounded increments against the original interval lengths. -/
private def ct_adj (H : Nat → Int) (u p : Nat) : List Nat → List Nat → Rat
  | v::vs, w::ws => ((H w - H p : Int) : Rat)^2 / ((v-u : Nat) : Rat) + ct_adj H v w vs ws
  | _, _ => 0

private theorem ct_adj_true (H : Nat → Int) (u : Nat) (us : List Nat) :
    ct_adj H u u us us = aeEnergy H u us := by
  induction us generalizing u with
  | nil => rfl
  | cons v vs ih => rw [ct_adj, aeEnergy, ih, aeCell]

private theorem ct_initial {m K u p : Nat} {us : List Nat} {H : Nat → Int}
    (hm : 0 < m) (hk : 0 < K) (hv : aeValid m u us) (hp : p ≤ u)
    (he : ∀ t ts, us = t::ts → (u-p)*65536 < t-u) :
    65536*ct_adj H u p us (aeGrid m K 0 u us) ≤ 65537*aeEnergy H p (aeGrid m K 0 u us) := by
  induction us generalizing u p with
  | nil => simp only [aeGrid, ct_adj, aeEnergy]; grind
  | cons v vs ih =>
    have hu : u < v := hv.1
    obtain ⟨h1,h2,_,h3,_⟩ := ct_point (j:=0) hm hk hu hv.2
    let w := aeRound m (K * 2 ^ aeBits m K 0 u v vs) v
    have h4 := ih (u:=v) (p:=w) hv.2 h2 h3
    have h5 := he v vs rfl
    have h6 : 65536*(w-p) ≤ 65537*(v-u) := by unfold w; omega
    have h7 : 0 < w-p := by unfold w; omega
    have h8 := ct_ratio (z:=((H w - H p : Int):Rat)) (by omega) (by omega) h6
    rw [Rat.natCast_ofNat, Rat.natCast_ofNat] at h8
    rw [aeGrid, ct_adj, aeEnergy, aeCell]
    unfold w at *
    grind

private theorem ct_move {p p' j l : Nat} {H : Nat → Int} (hl : 0 < l) (h : p ≤ p')
    (he : (p'-p)*2^(16+4*j) ≤ l) :
    65536*((4^j : Nat) : Rat)^2 * ((((H p' - H p : Int) : Rat)^2) / l) ≤ aeCell H p p' := by
  have hx : (65536 * (4^j)^2)*(p'-p) ≤ 1*l := by
    rw [Nat.mul_comm _ (p'-p), Nat.one_mul]
    apply Nat.le_trans _ he
    apply Nat.mul_le_mul_left
    rw [← Nat.pow_mul, show 4 = 2^2 by rfl, ← Nat.pow_mul]
    change 2^16 * 2^(2*(j*2)) ≤ _
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hr := ct_ratio (z:=((H p' - H p : Int):Rat)) hl (by
    intro hz
    have h0 : p' = p := by omega
    simp [h0]) hx
  rw [Rat.natCast_mul, Rat.natCast_ofNat, Rat.natCast_pow, Rat.natCast_ofNat, Rat.one_mul] at hr
  exact hr

private theorem ct_local {p p' w w' j l : Nat} {H : Nat → Int} {a r : Rat}
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hl : 0 < l) (hp : p ≤ p') (hw : w ≤ w')
    (he : (p'-p)*2^(16+4*j) ≤ l) (hf : (w'-w)*2^(16+4*j) ≤ l) :
    let D : Rat := 65536*((4^j : Nat) : Rat)^2
    D*a*r * (((H w' - H p' : Int) : Rat)^2 / l) ≤
      D*r*(a+r) * (((H w - H p : Int) : Rat)^2 / l) +
      2*a*(a+r)*(aeCell H p p' + aeCell H w w') := by
  intro D
  have hd : 0 ≤ D := Rat.mul_nonneg (by grind) (Rat.pow_nonneg Rat.natCast_nonneg)
  have hab : 0 ≤ 2*a*(a+r) := Rat.mul_nonneg (by grind) (by grind)
  have h := ct_triangle ha hr ((H w - H p : Int) : Rat)
    ((H w' - H w : Int) : Rat) ((H p' - H p : Int) : Rat)
  have h1 : ((H w - H p : Int) : Rat) + ((H w' - H w : Int) : Rat) -
      ((H p' - H p : Int) : Rat) = ((H w' - H p' : Int) : Rat) := by
    simp only [Rat.intCast_sub]
    grind
  rw [h1] at h
  have h2 := Rat.mul_le_mul_of_nonneg_right h (Rat.mul_nonneg hd (ct_inv hl))
  have h3 := Rat.mul_le_mul_of_nonneg_left (ct_move (H:=H) hl hp he) hab
  have h4 := Rat.mul_le_mul_of_nonneg_left (ct_move (H:=H) hl hw hf) hab
  rw [Rat.div_def] at h3 h4
  rw [Rat.div_def, Rat.div_def]
  unfold D at *
  grind

private theorem ct_increment {m K j u p p' : Nat} {us : List Nat} {H : Nat → Int}
    {a r : Rat} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hm : 0 < m) (hk : 0 < K) (hv : aeValid m u us) (hp : p ≤ p')
    (he : ∀ t ts, us = t::ts → (p'-p)*2^(16+4*j) ≤ t-u) :
    let D : Rat := 65536*((4^j : Nat) : Rat)^2
    let ws := aeGrid m K j u us
    let ws' := aeGrid m K (j+1) u us
    D*a*r*ct_adj H u p' us ws' ≤ D*r*(a+r)*ct_adj H u p us ws +
      2*a*(a+r)*(aeCell H p p' + aeMotion H ws ws' + aeMotion H ws ws') := by
  induction us generalizing u p p' with
  | nil =>
    simp only [aeGrid, ct_adj, aeMotion]
    have ht : 0 ≤ 2*a*(a+r) := Rat.mul_nonneg (by grind) (by grind)
    have h := Rat.mul_nonneg ht (ct_cell_nonneg H p p')
    grind
  | cons v vs ih =>
    have hu : u < v := hv.1
    obtain ⟨_,_,h1,h2,hw⟩ := ct_point (j:=j) hm hk hu hv.2
    have hw' := (ct_point (j:=j+1) hm hk hu hv.2).2.1
    let w := aeRound m (K * 2 ^ aeBits m K j u v vs) v
    let w' := aeRound m (K * 2 ^ aeBits m K (j+1) u v vs) v
    have hm' := Nat.mul_le_mul_right (2^(16+4*j)) (Nat.sub_le_sub_right hw' w)
    have ho : (w'-w)*2^(16+4*j) ≤ v-u := Nat.le_trans hm' (Nat.le_of_lt h1)
    have h3 := ct_local (H:=H) ha hr (by omega) hp hw (he v vs rfl) ho
    have h4 := ih (u:=v) (p:=w) (p':=w') hv.2 hw
      (fun t ts h => Nat.le_trans hm' (Nat.le_of_lt (h2 t ts h)))
    simp only [aeGrid, ct_adj, aeMotion]
    unfold w w' at h4
    grind

private theorem ct_grid_eventual {m K j u : Nat} {us : List Nat}
    (hm : 0 < m) (hk : 0 < K) (hv : aeValid m u us) (hj : m ≤ j) :
    aeGrid m K j u us = us := by
  induction us generalizing u with
  | nil => rfl
  | cons v vs ih =>
    have hl : m ≤ K * 2 ^ aeBits m K j u v vs := by
      have h1 : j ≤ aeBits m K j u v vs := by unfold aeBits; omega
      have h2 := Nat.lt_two_pow_self (n:=aeBits m K j u v vs)
      exact Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ hk)
    have h3 := aeRound_spec (v:=v) hm (Nat.lt_of_lt_of_le hm hl)
    have h4 : aeRound m (K * 2 ^ aeBits m K j u v vs) v = v := by
      by_cases he : 0 < v - aeRound m (K * 2 ^ aeBits m K j u v vs) v
      · have := Nat.le_mul_of_pos_left (K * 2 ^ aeBits m K j u v vs) he
        omega
      omega
    rw [aeGrid, h4, ih hv.2]

private def ct_delta (j : Nat) : Rat := (j+2 : Rat) / (128*((4^j : Nat) : Rat))

private def ct_radius : Nat → Rat
  | 0 => 65537/65536
  | j+1 => ct_radius j + ct_delta j

private theorem ct_delta_spec (j : Nat) :
    0 < ct_delta j ∧ ct_delta j * (128*((4^j : Nat) : Rat)) = (j:Rat) + 2 := by
  have hp := Rat.natCast_pos.mpr (Nat.pow_pos (by decide : 0 < 4) (n:=j))
  have hq : 0 < 128*((4^j : Nat) : Rat) := by grind
  have he : ct_delta j * (128*((4^j : Nat) : Rat)) = (j:Rat) + 2 :=
    Rat.div_mul_cancel (Rat.ne_of_gt hq)
  have hj := Rat.natCast_nonneg (a:=j)
  refine ⟨?_, he⟩
  apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt hq)
  grind

/-- The tail after j terms of the series (i+2)/4^i is
    (12*j+28)/(9*4^j). The identity is kept in multiplied form. -/
private theorem ct_series (j : Nat) :
    0 < ct_radius j ∧
    (ct_radius j - (65537/65536 + (28/9)/128)) * (1152*((4^j : Nat) : Rat)) +
      12*(j:Rat) + 28 = 0 := by
  induction j with
  | zero =>
    rw [ct_radius, Nat.pow_zero, Rat.natCast_ofNat, Rat.natCast_ofNat]
    grind
  | succ j ih =>
    obtain ⟨hd, he⟩ := ct_delta_spec j
    rw [ct_radius, Nat.pow_succ, Rat.natCast_mul, Rat.natCast_add]
    grind

private theorem ct_step {a r D M A A' B : Rat}
    (ha : 0 < a) (hr : 0 < r) (hd : 0 < D)
    (hA : A ≤ a^2 * B) (hM : 4*M ≤ D*r^2*B)
    (hi : D*a*r*A' ≤ D*r*(a+r)*A + 2*a*(a+r)*(M+M)) :
    A' ≤ (a+r)^2 * B := by
  have h1 := Rat.mul_le_mul_of_nonneg_left hA
    (Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt hd) (Rat.le_of_lt hr)) (b:=a+r) (by grind))
  have h2 := Rat.mul_le_mul_of_nonneg_left hM
    (Rat.mul_nonneg (Rat.le_of_lt ha) (b:=a+r) (by grind))
  apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos (Rat.mul_pos hd ha) hr)
  grind

private theorem ct_motion_bound (j : Nat) {N : Nat} {M : Rat}
    (hm : M ≤ (8/5 : Rat)*((j+2)*N : Nat)) :
    4*M ≤ (65536*((4^j : Nat) : Rat)^2) * ct_delta j^2 * ((8/5 : Rat)*N) := by
  have hj := Rat.natCast_nonneg (a:=j)
  have hn := Rat.natCast_nonneg (a:=N)
  have h1 := Rat.mul_nonneg (a:=(j:Rat)+2) (b:=(j:Rat)+1) (by grind) (by grind)
  have h2 := Rat.mul_nonneg h1 hn
  have he := congrArg (fun q : Rat => q^2*N) (ct_delta_spec j).2
  rw [Rat.natCast_mul, Rat.natCast_add] at hm
  grind

/-- Squared Euclidean triangle estimate at each stage, using the common
    original denominators and paying for each of the two endpoint motions. -/
theorem ae_chain {m K : Nat} {us : List Nat} {H : Nat → Int} {N : Nat}
    (hm : 0 < m) (hk : 0 < K) (hv : aeValid m 0 us)
    (h0 : aeEnergy H 0 (aeGrid m K 0 0 us) ≤ (8/5 : Rat)*N)
    (hs : ∀ j : Nat, aeMotion H (aeGrid m K j 0 us) (aeGrid m K (j+1) 0 us) ≤
      (8/5 : Rat)*((j+2)*N : Nat)) :
    aeEnergy H 0 us ≤ (17/10 : Rat)*N := by
  let B : Rat := (8/5 : Rat)*N
  have hb : 0 ≤ B := Rat.mul_nonneg (by grind) Rat.natCast_nonneg
  have hh (j : Nat) : ct_adj H 0 0 us (aeGrid m K j 0 us) ≤ ct_radius j^2 * B := by
    induction j with
    | zero =>
      have hi := ct_initial (H:=H) hm hk hv (Nat.le_refl _) (by
        intro t ts he
        subst us
        have ht : 0 < t := hv.1
        omega)
      rw [ct_radius]
      unfold B at *
      grind
    | succ j ih =>
      have ha := (ct_series j).1
      have hr := (ct_delta_spec j).1
      have hg := ct_increment (p:=0) (H:=H) (j:=j) (Rat.le_of_lt ha) (Rat.le_of_lt hr)
        hm hk hv (Nat.le_refl _) (by intro t ts _; simp)
      have hz : aeCell H 0 0 = 0 := by unfold aeCell; rw [Rat.div_def]; simp
      simp only [hz, Rat.zero_add] at hg
      have hd := Rat.natCast_pos.mpr (Nat.pow_pos (by decide : 0 < 4) (n:=j))
      have hd' : 0 < 65536*((4^j : Nat) : Rat)^2 := by
        have := Rat.mul_pos hd hd
        grind
      rw [ct_radius]
      exact ct_step ha hr hd' ih (ct_motion_bound j (hs j)) hg
  specialize hh m
  rw [ct_grid_eventual hm hk hv (Nat.le_refl m), ct_adj_true] at hh
  let c : Rat := 65537/65536 + (28/9)/128
  obtain ⟨hr, he⟩ := ct_series m
  have hle : ct_radius m ≤ c := by
    have hp := Rat.natCast_pos.mpr (Nat.pow_pos (by decide : 0 < 4) (n:=m))
    have hn := Rat.natCast_nonneg (a:=m)
    apply Rat.le_of_mul_le_mul_right _ hp
    unfold c
    grind
  have hm1 := Rat.mul_nonneg (a:=c-ct_radius m) (b:=c+ct_radius m) (by grind) (by grind)
  have hm2 := Rat.mul_nonneg hm1 hb
  have hconst : (8/5 : Rat)*c^2 < 17/10 := by unfold c; grind
  have hfinal := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hconst)
    (Rat.natCast_nonneg (a:=N))
  unfold B at *
  grind

/-! ## Common code fields and the union bound for (D) -/

namespace HeightExits

/-- Unary fields terminated by a one, read least significant bit first. -/
def unary : Nat → Nat → Nat
  | 0, n => 2*n+1
  | c+1, n => 2*unary c n

theorem unary_pos (c n : Nat) : 0 < unary c n := by
  induction c <;> rw [unary] <;> omega

theorem unary_inj {c d p q : Nat} (e : unary c p = unary d q) :
    c = d ∧ p = q := by
  induction c generalizing d with
  | zero => cases d <;> rw [unary, unary] at e <;> omega
  | succ c ih =>
    cases d with
    | zero => rw [unary, unary] at e; omega
    | succ d =>
      rw [unary, unary] at e
      have := ih (d := d) (by omega)
      omega

theorem unary_bound (c : Nat) {n L : Nat} (hn : n < 2^L) :
    unary c n < 2^(L+1+c) := by
  induction c with
  | zero => rw [Nat.add_zero, Nat.pow_succ, unary]; omega
  | succ c ih => rw [Nat.add_succ _ c, Nat.pow_succ, unary]; omega

def base (m K u : Nat) := u*K / m
def fine (m K r u : Nat) := u*K*2^r / m

theorem fine_div (m K r u : Nat) :
    fine m K r u / 2^r = base m K u := by
  unfold base fine
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm m, ← Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel _ (Nat.pow_pos (by decide : 0 < 2))]

theorem base_mono (m K : Nat) {u v : Nat} (h : u ≤ v) :
    base m K u ≤ base m K v :=
  Nat.div_le_div_right (Nat.mul_le_mul_right _ h)

theorem base_le (K : Nat) (hm : 0 < m) (hu : u ≤ m) :
    base m K u ≤ K := by
  have h := base_mono m K hu
  unfold base at *
  rwa [Nat.mul_div_cancel_left _ hm] at h

end HeightExits

namespace AEAdaptive
variable {α : Type}

/-- Number of entries satisfying a predicate, counted with multiplicity. -/
@[expose] noncomputable def card (xs : List α) (p : α → Prop) : Nat := by
  classical
  exact (xs.filter fun x => decide (p x)).length

theorem card_eq (xs : List α) (p : α → Prop) [DecidablePred p] :
    card xs p = (xs.filter fun x => decide (p x)).length := by
  unfold card
  congr 1
  apply List.filter_congr
  intro x _
  by_cases h : p x <;> simp [h]

theorem card_mono {xs : List α} {p q : α → Prop}
    (h : ∀ x ∈ xs, p x → q x) : card xs p ≤ card xs q := by
  classical
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a xs ih =>
    specialize ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have h' := h a (by simp)
    unfold card at *
    by_cases hp : p a
    · simpa [hp, h' hp] using ih
    · by_cases hq : q a <;> simp [hp, hq] <;> omega

theorem card_union {xs : List α} {p q r : α → Prop}
    (h : ∀ x ∈ xs, p x → q x ∨ r x) : card xs p ≤ card xs q + card xs r := by
  classical
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a xs ih =>
    specialize ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have h' := h a (by simp)
    unfold card at *
    by_cases hp : p a <;> by_cases hq : q a <;> by_cases hr : r a <;>
      simp [hp, hq, hr] at h' ⊢ <;> omega

theorem card_zero {xs : List α} {p : α → Prop} (h : ∀ x ∈ xs, ¬ p x) :
    card xs p = 0 := by
  classical
  unfold card
  have hf : (xs.filter fun x => decide (p x)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x
    simp only [List.mem_filter, decide_eq_true_eq]
    exact fun hh => h x hh.1 hh.2
  rw [hf]; rfl

theorem finite_union (xs : List α) (p : Nat → α → Prop) (n M c : Nat)
    (h : ∀ i < n, card xs (p i) * c ≤ M) :
    card xs (fun x => ∃ i < n, p i x) * c ≤ n*M := by
  induction n with
  | zero =>
    rw [card_zero (by intros; simp), Nat.zero_mul, Nat.zero_mul]
    exact Nat.le_refl _
  | succ n ih =>
    have hu : card xs (fun x => ∃ i < n+1, p i x) ≤
        card xs (fun x => ∃ i < n, p i x) + card xs (p n) := by
      apply card_union
      rintro x _ ⟨i, hi, hx⟩
      by_cases he : i = n
      · exact Or.inr (he ▸ hx)
      exact Or.inl ⟨i, by omega, hx⟩
    apply Nat.le_trans (Nat.mul_le_mul_right c hu)
    rw [Nat.add_mul, Nat.succ_mul]
    exact Nat.add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))

end AEAdaptive

namespace AEAdaptive
open HeightExits

variable {m K j u v w : Nat} {us vs : List Nat}

theorem valid_start (hv : aeValid m u us) : u ≤ m := by
  induction us generalizing u with
  | nil => exact hv
  | cons v vs ih =>
    rw [aeValid] at hv
    exact Nat.le_trans (Nat.le_of_lt hv.1) (ih hv.2)

def firstR (m K u : Nat) : List Nat → Nat
  | [] => 0
  | v::_ => aeRatio m K (v-u)

theorem bits_eq (m K j u v : Nat) (vs : List Nat) :
    aeBits m K j u v vs =
      max (firstR m K u (v::vs)) (firstR m K v vs) + 16 + 4*j := by
  cases vs <;> rfl

/-- The charge total is fixed within each union bound. Once it is exhausted,
    all remaining charge fields can be omitted, including the final zero. -/
def putR (m K u : Nat) (us : List Nat) (payload : Nat) : Nat :=
  if aeCharge m K u us = 0 then payload else unary (firstR m K u us) payload

def widthR (m K u : Nat) (us : List Nat) : Nat :=
  if aeCharge m K u us = 0 then 0 else 1 + firstR m K u us

theorem putR_bound {n L : Nat} (hn : n < 2^L) :
    putR m K u us n < 2^(L + widthR m K u us) := by
  unfold putR widthR
  split
  · exact hn
  · rw [← Nat.add_assoc]
    exact unary_bound _ hn

theorem first_le (m K u : Nat) (us : List Nat) :
    firstR m K u us ≤ aeCharge m K u us := by
  cases us <;> simp [firstR, aeCharge]

theorem putR_inj {n n' : Nat}
    (hs : aeCharge m K u us = aeCharge m K v vs)
    (hc : putR m K u us n = putR m K v vs n') :
    firstR m K u us = firstR m K v vs ∧ n = n' := by
  unfold putR at hc
  rw [hs] at hc
  split at hc
  · have := first_le m K u us
    have := first_le m K v vs
    exact ⟨by omega, hc⟩
  · exact unary_inj hc

/-- The next gap charge precedes the offset of the current point, so
    both charges are available when reading its fixed-width field. -/
def pointCode (m K j u : Nat) : List Nat → Nat
  | [] => 0
  | v::vs =>
    let d := aeBits m K j u v vs
    unary (base m K v - base m K u)
      (putR m K v vs (2^d * pointCode m K j v vs + fine m K d v % 2^d))

def gridCode (m K j : Nat) (us : List Nat) : Nat :=
  putR m K 0 us (pointCode m K j 0 us)

theorem pair_lt {d n p q : Nat} (hn : n < q) (hp : p < d) : d*n + p < d*q := by
  have h := Nat.mul_le_mul_left d (show n+1 ≤ q from hn)
  rw [Nat.mul_succ] at h
  omega

theorem pair_eq {d n p q r : Nat} (hp : p < d) (hr : r < d)
    (h : d*n + p = d*q + r) : n = q ∧ p = r := by
  have h' := congrArg (· % d) h
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hr] at h'
  exact ⟨Nat.mul_left_cancel (by omega : 0 < d) (by omega), h'⟩

def cost (m K j u : Nat) : List Nat → Nat
  | [] => 0
  | v::vs =>
    cost m K j v vs + aeBits m K j u v vs + widthR m K v vs + 1 +
      (base m K v - base m K u)

theorem point_lt (m K j u : Nat) (us : List Nat) :
    pointCode m K j u us < 2^cost m K j u us := by
  induction us generalizing u with
  | nil => exact Nat.pow_pos (by decide : 0 < 2)
  | cons v vs ih =>
    rw [pointCode, cost]
    apply unary_bound
    apply putR_bound
    rw [Nat.add_comm (cost _ _ _ _ _), Nat.pow_add]
    exact pair_lt (ih v) (Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2)))

theorem cost_le (hm : 0 < m) (hv : aeValid m u us) (K j : Nat) :
    cost m K j u us + base m K u + firstR m K u us + widthR m K u us ≤
      K + (18+4*j)*us.length + 3*aeCharge m K u us := by
  induction us generalizing u with
  | nil =>
    simp [cost, firstR, aeCharge, widthR]
    exact base_le K hm hv
  | cons v vs ih =>
    rw [aeValid] at hv
    have h := ih hv.2
    have h' := base_mono m K (Nat.le_of_lt hv.1)
    have hw : widthR m K u (v::vs) ≤ 1 + aeRatio m K (v-u) := by unfold widthR; rw [firstR]; split <;> omega
    rw [cost, bits_eq, List.length_cons, Nat.mul_succ, aeCharge, firstR]
    omega

/-- Unary differences of base cells use at most K+k bits. The charges
    use at most S+k bits and the offsets use at most 2S+(16+4j)k bits.
    An empty tail is recognized by zero, so k need not be specified. -/
def gridBudget (K j S : Nat) : Nat := (19+4*j)*K + 3*S

theorem grid_lt (hm : 0 < m) (hv : aeValid m 0 us) (hlen : us.length ≤ K) (j : Nat) :
    gridCode m K j us < 2^gridBudget K j (aeCharge m K 0 us) := by
  have h := cost_le hm hv K j
  have h' := Nat.mul_le_mul_left (18+4*j) hlen
  unfold gridCode gridBudget
  apply Nat.lt_of_lt_of_le (putR_bound (point_lt _ _ _ _ _))
  apply Nat.pow_le_pow_right (by decide)
  rw [show 19+4*j = (18+4*j)+1 by omega, Nat.add_mul, Nat.one_mul]
  omega

theorem fine_down (m K v d e : Nat) (h : e ≤ d) :
    fine m K d v / 2^(d-e) = fine m K e v := by
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le h
  subst d
  unfold fine
  rw [Nat.add_sub_cancel_left, Nat.pow_add, ← Nat.mul_assoc, Nat.div_div_eq_div_mul,
    Nat.mul_comm m, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (Nat.pow_pos (by decide : 0 < 2))]

theorem readPoints {u' i : Nat} (hi : i ≤ j) (hv : aeValid m u us) (hw : aeValid m u' vs)
    (hb : base m K u = base m K u') (hr : firstR m K u us = firstR m K u' vs)
    (hs : aeCharge m K u us = aeCharge m K u' vs)
    (hc : pointCode m K j u us = pointCode m K j u' vs) :
    aeGrid m K i u us = aeGrid m K i u' vs := by
  induction us generalizing u u' vs with
  | nil =>
    cases vs with
    | nil => rfl
    | cons w ws =>
      rw [pointCode, pointCode] at hc
      exact False.elim ((Nat.ne_of_gt (unary_pos _ _)) hc.symm)
  | cons v ts ih =>
    cases vs with
    | nil =>
      rw [pointCode, pointCode] at hc
      exact False.elim ((Nat.ne_of_gt (unary_pos _ _)) hc)
    | cons w ws =>
      rw [aeValid] at hv hw
      rw [pointCode, pointCode] at hc
      obtain ⟨hb', hrest⟩ := unary_inj hc
      have hm1 := base_mono m K (Nat.le_of_lt hv.1)
      have hm2 := base_mono m K (Nat.le_of_lt hw.1)
      have he : base m K v = base m K w := by omega
      have hs' : aeCharge m K v ts = aeCharge m K w ws := by
        rw [aeCharge, aeCharge] at hs
        rw [firstR, firstR] at hr
        omega
      obtain ⟨hr', hpack⟩ := putR_inj hs' hrest
      have hbit (z : Nat) : aeBits m K z u v ts = aeBits m K z u' w ws := by
        rw [bits_eq, bits_eq, hr, hr']
      rw [← hbit j] at hpack
      obtain ⟨ht, hl⟩ := pair_eq (Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2)))
        (Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2))) hpack
      let d := aeBits m K j u v ts
      have hf : fine m K d v = fine m K d w := by
        have e1 := Nat.mod_add_div (fine m K d v) (2^d)
        have e2 := Nat.mod_add_div (fine m K d w) (2^d)
        rw [fine_div, he] at e1
        rw [fine_div] at e2
        exact e1.symm.trans ((congrArg (· + 2^d * base m K w) hl).trans e2)
      have hd : aeBits m K i u v ts ≤ d := by unfold d aeBits; omega
      have heq := congrArg (· / 2^(d-aeBits m K i u v ts)) hf
      rw [fine_down _ _ _ _ _ hd, fine_down _ _ _ _ _ hd] at heq
      rw [aeGrid, aeGrid, ← hbit i, ih hv.2 hw.2 he hr' hs' ht]
      unfold fine at heq
      unfold aeRound
      rw [← Nat.mul_assoc v, ← Nat.mul_assoc w, heq]

theorem readGrid {i : Nat} (hi : i ≤ j) (hv : aeValid m 0 us) (hw : aeValid m 0 vs)
    (hs : aeCharge m K 0 us = aeCharge m K 0 vs)
    (hc : gridCode m K j us = gridCode m K j vs) :
    aeGrid m K i 0 us = aeGrid m K i 0 vs :=
  readPoints hi hv hw rfl (putR_inj hs hc).1 hs (putR_inj hs hc).2

/-- Only finitely many witnesses are needed, even when the index is unbounded. -/
theorem finite_witnesses {α : Type} (xs : List α) (p : Nat → α → Prop) :
    ∃ n : Nat, ∀ x ∈ xs, (∃ i, p i x) → ∃ i < n, p i x := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons a xs ih =>
    obtain ⟨n, hn⟩ := ih
    by_cases ha : ∃ i, p i a
    · obtain ⟨i, hi⟩ := ha
      refine ⟨n+i+1, ?_⟩
      intro x hx he
      rcases List.mem_cons.mp hx with rfl | h
      · exact ⟨i, by omega, hi⟩
      obtain ⟨k, hk, hp⟩ := hn x h he
      exact ⟨k, by omega, hp⟩
    · refine ⟨n, ?_⟩
      intro x hx he
      rcases List.mem_cons.mp hx with rfl | h
      · exact False.elim (ha he)
      exact hn x h he

/-- Sum the geometric exceptional bounds using only integer arithmetic. -/
theorem geometric {α : Type} (xs : List α) (p : Nat → α → Prop) (M c : Nat)
    (h : ∀ i, card xs (p i) * (c*2^(i+1)) ≤ M) :
    card xs (fun x => ∃ i, p i x) * c ≤ M := by
  obtain ⟨n, hn⟩ := finite_witnesses xs p
  apply Nat.le_trans (Nat.mul_le_mul_right c (card_mono hn))
  clear hn
  induction n generalizing p c with
  | zero =>
    rw [card_zero (by intros; simp), Nat.zero_mul]
    exact Nat.zero_le _
  | succ n ih =>
    have hu : card xs (fun x => ∃ i < n+1, p i x) ≤
        card xs (p 0) + card xs (fun x => ∃ i < n, p (i+1) x) := by
      apply card_union
      rintro x _ ⟨i, hi, hx⟩
      cases i with
      | zero => exact Or.inl hx
      | succ i => exact Or.inr ⟨i, by omega, hx⟩
    have h0 := h 0
    have h1 := ih (fun i => p (i+1)) (c*2) (by
      intro i
      rw [Nat.mul_assoc c, Nat.mul_comm 2, ← Nat.pow_succ]
      exact h (i+1))
    rw [Nat.pow_one, ← Nat.mul_assoc] at h0
    rw [← Nat.mul_assoc] at h1
    apply Nat.le_trans (Nat.mul_le_mul_right c hu)
    rw [Nat.add_mul]
    omega

/-- Complete the list of cuts by adjoining the endpoint only if necessary. -/
theorem complete (hv : aeValid m u us) :
    ∃ ts, aeValid m u ts ∧ (u::ts).getLast? = some m ∧ ts.length ≤ us.length+1 ∧
      ∀ H, aeEnergy H u us ≤ aeEnergy H u ts := by
  induction us generalizing u with
  | nil =>
    by_cases he : u = m
    · subst u
      exact ⟨[], hv, rfl, by simp, fun _ => Rat.le_refl⟩
    · have hu : u ≤ m := hv
      refine ⟨[m], ⟨by omega, Nat.le_refl _⟩, rfl, by simp, ?_⟩
      intro H
      simpa [aeEnergy, Rat.add_zero] using ct_cell_nonneg H u m
  | cons v vs ih =>
    obtain ⟨ts, ht, hl, hn, hb⟩ := ih hv.2
    refine ⟨v::ts, ⟨hv.1,ht⟩, by rw [List.getLast?_cons_cons, hl],
      by simp only [List.length_cons]; omega, ?_⟩
    intro H
    rw [aeEnergy, aeEnergy]
    exact Rat.add_le_add_left.mpr (hb H)

/-- Equal consecutive grid values contribute zero, and need only one cut. -/
theorem merge (hv : aeInterleave m u us vs) :
    ∃ ts, aeValid m u ts ∧ (u::ts).getLast? = some m ∧ ts.length ≤ 2*us.length+1 ∧
      ∀ H, aeMotion H us vs ≤ aeEnergy H u ts := by
  induction us generalizing u vs with
  | nil =>
    cases vs with
    | nil => exact complete (us:=[]) hv
    | cons => contradiction
  | cons v tail ih =>
    cases vs with
    | nil => contradiction
    | cons w ws =>
      obtain ⟨ts, ht, hl, hn, hb⟩ := ih hv.2.2
      by_cases he : v = w
      · subst w
        refine ⟨v::ts, ⟨hv.1,ht⟩, by rw [List.getLast?_cons_cons, hl],
          by simp only [List.length_cons]; omega, ?_⟩
        intro H
        have hzero : aeCell H v v = 0 := by unfold aeCell; rw [Rat.div_def]; simp
        rw [aeMotion, hzero, Rat.zero_add, aeEnergy]
        have h := ct_cell_nonneg H u v
        specialize hb H
        grind
      · have hlt := Nat.lt_of_le_of_ne hv.2.1 he
        refine ⟨v::w::ts, ⟨hv.1, hlt, ht⟩,
          by rw [List.getLast?_cons_cons, List.getLast?_cons_cons, hl],
          by simp only [List.length_cons]; omega, ?_⟩
        intro H
        rw [aeMotion, aeEnergy, aeEnergy]
        have h := ct_cell_nonneg H u v
        specialize hb H
        grind

def stage (m K : Nat) (us : List Nat) (H : Nat → Int) : Nat → Rat
  | 0 => aeEnergy H 0 (aeGrid m K 0 0 us)
  | i+1 => aeMotion H (aeGrid m K i 0 us) (aeGrid m K (i+1) 0 us)

def cells (K : Nat) : Nat → Nat
  | 0 => K+1
  | _+1 => 2*K+1

theorem stage_eq (hv : aeValid m 0 us) (hw : aeValid m 0 vs)
    (hs : aeCharge m K 0 us = aeCharge m K 0 vs)
    (hc : gridCode m K j us = gridCode m K j vs) (H : Nat → Int) :
    stage m K us H j = stage m K vs H j := by
  cases j with
  | zero => rw [stage, stage, readGrid (Nat.le_refl _) hv hw hs hc]
  | succ i => rw [stage, stage, readGrid (Nat.le_succ i) hv hw hs hc, readGrid (Nat.le_refl _) hv hw hs hc]

theorem stage_partition (hm : 0 < m) (hk : 0 < K) (hv : aeValid m 0 us)
    (hlen : us.length ≤ K) (j : Nat) :
    ∃ ts, aeValid m 0 ts ∧ ts.getLast? = some m ∧ ts.length ≤ cells K j ∧
      ∀ H, stage m K us H j ≤ aeEnergy H 0 ts := by
  have endpt : ∀ ts : List Nat, (0::ts).getLast? = some m → ts.getLast? = some m := by
    intro ts he
    cases ts with
    | nil => simp at he; omega
    | cons => exact he
  cases j with
  | zero =>
    obtain ⟨ts, ht, he, hn, hb⟩ := complete (aeGrid_valid (j:=0) hm hk hv)
    rw [aeGrid_length] at hn
    exact ⟨ts, ht, endpt _ he, by rw [cells]; omega, hb⟩
  | succ i =>
    obtain ⟨ts, ht, he, hn, hb⟩ := merge (aeGrid_pair (j:=i) hm hk hv)
    rw [aeGrid_length] at hn
    exact ⟨ts, ht, endpt _ he, by rw [cells]; omega, hb⟩

def level (E a0 K S j : Nat) : Nat :=
  (j+1)*(E+a0*K+4*S+128)

/-- The coding cost, cell cost and tail exponent leave at least
    7K + S + 14 + j bits for the union over charges and stages. -/
theorem budget {A A0 shift t E a0 S : Nat}
    (hp : AEParams A0 shift A) (ha : a0 = A+26) (hme : m = t+E) :
    gridBudget K j S + (m + A*cells K j) + (7*K+S+14+j) ≤
      t + level E a0 K S j := by
  subst m a0
  have hA : A = 4 ∨ A = 114 := hp.elim (fun h => Or.inl h.2.2) (fun h => Or.inr h.2.2)
  rcases hA with rfl | rfl <;> cases j <;>
    simp only [cells, gridBudget, level, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one,
      Nat.zero_mul, Nat.mul_zero, Nat.mul_assoc] <;>
    try omega
  all_goals
    rename_i i
    have h4 : i * (4*S) = 4*(i*S) := by rw [Nat.mul_left_comm]
    have h128 : i*128 = 128*i := Nat.mul_comm _ _
    simp only [Nat.mul_left_comm i 26, h4, h128]
    omega

theorem rescale {N P d r o n b : Nat} (hc : N * 2^n ≤ 2^d * (P * 2^r))
    (he : d+r+o ≤ b+n) : N * 2^o ≤ P * 2^b := by
  apply Nat.le_of_mul_le_mul_right (c:=2^n) _ (Nat.pow_pos (by decide))
  rw [Nat.mul_right_comm N]
  apply Nat.le_trans (Nat.mul_le_mul_right _ hc)
  rw [Nat.mul_left_comm (2^d) P, ← Nat.pow_add, Nat.mul_assoc, ← Nat.pow_add,
    Nat.mul_assoc, ← Nat.pow_add]
  exact Nat.mul_le_mul_left P (Nat.pow_le_pow_right (by decide) he)

variable {α : Type} {a b P t E A0 shift A a0 : Nat}
  {labels : List α} {walk : α → Nat → Nat × Nat}

def overload (b m K S j n z : Nat) (walk : α → Nat → Nat × Nat) (x : α) : Prop :=
  ∃ us, aeValid m 0 us ∧ us.length ≤ K ∧ aeCharge m K 0 us = S ∧ gridCode m K j us = z ∧
    (8/5 : Rat)*n ≤ stage m K us (fun u => aeHeight b walk u x) j

theorem one_grid (hw : AEWalkSpec a b labels walk)
    (hmarks : AEMarkBound labels walk P A0 shift (a+b)) (hp : AEParams A0 shift A)
    (hm : 0 < a+b) (hk : 0 < K) (S j n z : Nat) :
    card labels (overload b (a+b) K S j n z walk) * 2^n ≤ P*2^(a+b + A*cells K j) := by
  by_cases hit : ∃ x ∈ labels, overload b (a+b) K S j n z walk x
  · obtain ⟨_, _, us, hv, hl, hs, hz, _⟩ := hit
    obtain ⟨ts, ht, he, hlen, hb⟩ := stage_partition hm hk hv hl j
    let B : Rat := (8/5 : Rat)*n
    have hB : 0 ≤ B := Rat.mul_nonneg (by grind) Rat.natCast_nonneg
    have hc := eqC_moment_bound hw hmarks hp ts ht he B hB n (by unfold B; grind)
    have hle : card labels (overload b (a+b) K S j n z walk) ≤
        card labels (fun x => B ≤ aeEnergy (fun u => aeHeight b walk u x) 0 ts) := by
      apply card_mono
      rintro x _ ⟨vs, hv', _, hs', hz', hq⟩
      rw [stage_eq hv' hv (hs'.trans hs.symm) (hz'.trans hz.symm)] at hq
      exact Rat.le_trans hq (hb _)
    rw [card_eq labels (fun x => B ≤ aeEnergy (fun u => aeHeight b walk u x) 0 ts)] at hle
    exact Nat.le_trans (Nat.mul_le_mul_right _ hle) (Nat.le_trans hc
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ hlen) _))))
  · rw [card_zero (fun x hx h => hit ⟨x,hx,h⟩), Nat.zero_mul]
    exact Nat.zero_le _

def groupEvent (b m K E a0 S j : Nat) (walk : α → Nat → Nat × Nat) (x : α) : Prop :=
  ∃ z < 2^gridBudget K j S, overload b m K S j (level E a0 K S j) z walk x

theorem group_bound (hw : AEWalkSpec a b labels walk)
    (hmarks : AEMarkBound labels walk P A0 shift (a+b)) (hp : AEParams A0 shift A)
    (ha : a0 = A+26) (hme : a+b = t+E) (hm : 0 < a+b) (hk : 0 < K) (S j : Nat) :
    card labels (groupEvent b (a+b) K E a0 S j walk) * 2^(S+1+(j+1)) ≤ P*2^(t-3) := by
  let n := level E a0 K S j
  have hu := finite_union labels (fun z => overload b (a+b) K S j n z walk)
    (2^gridBudget K j S) (P*2^(a+b + A*cells K j)) (2^n)
    (fun z _ => one_grid hw hmarks hp hm hk S j n z)
  apply rescale hu
  have := budget (K:=K) (S:=S) (j:=j) hp ha hme
  omega

theorem good_of_clear (hm : 0 < a+b) (hk : 0 < K) {x : α}
    (h : ¬ ∃ S j, groupEvent b (a+b) K E a0 S j walk x) :
    AEGood (a+b) E a0 K (fun u => aeHeight b walk u x) := by
  intro us hv _ hl
  let S := aeCharge (a+b) K 0 us
  have hs (j : Nat) : stage (a+b) K us (fun u => aeHeight b walk u x) j ≤
      (8/5 : Rat) * level E a0 K S j := by
    rcases Rat.le_total (a:=stage (a+b) K us (fun u => aeHeight b walk u x) j)
        (b:=(8/5 : Rat) * level E a0 K S j) with hb | hb
    · exact hb
    · exact False.elim (h ⟨S, j, _, grid_lt hm hv hl j, us, hv, hl, rfl, rfl, hb⟩)
  apply ae_chain hm hk hv
  · simpa only [stage, level, Nat.zero_add, Nat.one_mul] using hs 0
  · exact fun j => hs (j+1)

end AEAdaptive

open AEAdaptive

/-- A single exceptional set works simultaneously for all admissible lists
    of times, including those that stop before the end of the walk. -/
theorem eqD_adaptive_energy {α : Type} {a b t E P A0 shift A a0 K : Nat}
    {labels : List α} {walk : α → Nat → Nat × Nat}
    (hw : AEWalkSpec a b labels walk)
    (hmarks : AEMarkBound labels walk P A0 shift (a+b)) (hp : AEParams A0 shift A)
    (ha : a0 = A+26) (hme : a+b = t+E) (he : 0 < E) (hk : 1 ≤ K) :
    card labels (fun x => ¬ AEGood (a+b) E a0 K (fun u => aeHeight b walk u x)) ≤
      P*2^(t-3) := by
  have hm : 0 < a+b := by omega
  let p := fun S j => groupEvent b (a+b) K E a0 S j walk
  have h : card labels (fun x => ∃ S j, p S j x) * 1 ≤ P*2^(t-3) := by
    apply geometric labels (fun S x => ∃ j, p S j x)
    intro S
    apply geometric labels (p S)
    intro j
    rw [Nat.one_mul, ← Nat.pow_add]
    exact group_bound hw hmarks hp ha hme hm hk S j
  rw [Nat.mul_one] at h
  apply Nat.le_trans _ h
  apply card_mono
  intro x _ hx
  exact Classical.byContradiction fun hh => hx (good_of_clear hm hk hh)

/-! ## Recording successive height exits -/

namespace HeightExits

/-- The terminal interval carries no further exit. -/
def Chain (m h : Nat) (f : Nat → Int) (u : Nat) : List Nat → Prop
  | [] => u ≤ m ∧ ∀ t, u ≤ t → t ≤ m → (f t - f u).natAbs < h
  | v :: vs => u < v ∧ (f v - f u).natAbs = h ∧
      (∀ t, u ≤ t → t < v → (f t - f u).natAbs < h) ∧ Chain m h f v vs

def Hits (m h : Nat) (f : Nat → Int) (u : Nat) : List Nat → Prop
  | [] => u ≤ m
  | v :: vs => u < v ∧ (f v - f u).natAbs = h ∧ Hits m h f v vs

variable {m h K u v : Nat} {f g : Nat → Int} {us vs : List Nat}

theorem first_hit {p : Nat → Prop} (n : Nat) (he : ∃ t ≤ n, p t) :
    ∃ t ≤ n, p t ∧ ∀ s < t, ¬p s := by
  induction n with
  | zero =>
    obtain ⟨t, ht, hp⟩ := he
    exact ⟨t, ht, hp, fun s hs => by omega⟩
  | succ n ih =>
    by_cases he' : ∃ t ≤ n, p t
    · obtain ⟨t, ht, hp, hs⟩ := ih he'
      exact ⟨t, by omega, hp, hs⟩
    · obtain ⟨t, ht, hp⟩ := he
      exact ⟨t, ht, hp, fun s hs hp' => he' ⟨s, by omega, hp'⟩⟩

theorem make_chain (hh : 0 < h)
    (hstep : ∀ i < m, (f (i+1) - f i).natAbs ≤ 1)
    (hu : u ≤ m) (fuel : Nat) (hf : m-u ≤ fuel) :
    ∃ us : List Nat, Chain m h f u us := by
  induction fuel generalizing u with
  | zero =>
    refine ⟨[], hu, ?_⟩
    intro t ht ht'
    have : t = u := by omega
    subst t
    omega
  | succ fuel ih =>
    by_cases he : ∃ t ≤ m, u ≤ t ∧ h ≤ (f t - f u).natAbs
    · obtain ⟨v, hv, ⟨huv, hit⟩, hmin⟩ := first_hit m he
      have hlt : u < v := by
        by_cases e : u = v
        · subst v
          omega
        · omega
      have hprev : ∀ t, u ≤ t → t < v → (f t - f u).natAbs < h :=
        fun t hut htv => Nat.lt_of_not_le fun hn => hmin t htv ⟨hut,hn⟩
      have hp := hprev (v-1) (by omega) (by omega)
      have hs := hstep (v-1) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ v)] at hs
      obtain ⟨vs, hv'⟩ := ih hv (by omega)
      exact ⟨v :: vs, hlt, by omega, hprev, hv'⟩
    · exact ⟨[], hu, fun t hut ht => Nat.lt_of_not_le fun hn => he ⟨t,ht,hut,hn⟩⟩

theorem Chain.hits (hc : Chain m h f u us) : Hits m h f u us := by
  induction us generalizing u with
  | nil => exact hc.1
  | cons v vs ih => exact ⟨hc.1, hc.2.1, ih hc.2.2.2⟩

theorem Hits.start (hc : Hits m h f u us) : u ≤ m := by
  induction us generalizing u with
  | nil => exact hc
  | cons v vs ih => exact Nat.le_trans (Nat.le_of_lt hc.1) (ih hc.2.2)

theorem Hits.take (hc : Hits m h f u us) (n : Nat) : Hits m h f u (us.take n) := by
  induction us generalizing n u with
  | nil => simpa only [List.take_nil] using hc
  | cons v vs ih =>
    cases n with
    | zero => exact hc.start
    | succ n => exact ⟨hc.1, hc.2.1, ih hc.2.2 n⟩

theorem Hits.valid (hc : Hits m h f u us) : aeValid m u us := by
  induction us generalizing u with
  | nil => exact hc
  | cons v vs ih => exact ⟨hc.1, ih hc.2.2⟩

/-- The code stores successive differences of base cells. Each exit adds
    unary fields for this difference and the charge, a within-cell offset,
    and one sign bit. Zero is reserved for the end of the list. -/
def encode (m K : Nat) (f : Nat → Int) (u : Nat) : List Nat → Nat
  | [] => 0
  | v :: vs =>
    let r := aeRatio m K (v-u)
    let s := if f u < f v then 1 else 0
    unary (base m K v - base m K u)
      (unary r ((2*encode m K f v vs + s)*2^r + fine m K r v % 2^r))

theorem encode_pos (m K : Nat) (f : Nat → Int) (u v : Nat) (vs : List Nat) :
    0 < encode m K f u (v :: vs) := by
  rw [encode]
  exact unary_pos _ _

theorem pack_bound {n L s r p : Nat} (hn : n < 2^L) (hs : s ≤ 1) (hp : p < 2^r) :
    (2*n+s)*2^r+p < 2^(L+1+r) := by
  rw [Nat.pow_add, Nat.pow_succ]
  have e := Nat.mul_le_mul_right (2^r) (show 2*n+s+1 ≤ 2^L*2 by omega)
  rw [Nat.succ_mul] at e
  omega

theorem encode_bound (hm : 0 < m) (hc : Hits m h f u us) (K : Nat) :
    encode m K f u us <
      2^(K - base m K u + 3*us.length + 2*aeCharge m K u us) := by
  induction us generalizing u with
  | nil => rw [encode]; exact Nat.pow_pos (by decide)
  | cons v vs ih =>
    have huv := base_mono m K (Nat.le_of_lt hc.1)
    have hv := base_le K hm (Hits.start hc.2.2)
    have hu := ih hc.2.2
    have hsign : (if f u < f v then 1 else 0 : Nat) ≤ 1 := by split <;> omega
    have hp := Nat.mod_lt (fine m K (aeRatio m K (v-u)) v)
      (Nat.pow_pos (n := aeRatio m K (v-u)) (by decide : 0 < 2))
    have e := unary_bound (base m K v - base m K u)
      (unary_bound (aeRatio m K (v-u)) (pack_bound hu hsign hp))
    rw [encode, List.length_cons, aeCharge]
    exact Nat.lt_of_lt_of_le e (Nat.pow_le_pow_right (by decide) (by omega))

theorem fine_mono (m K r : Nat) {u v : Nat} (h : u ≤ v) :
    fine m K r u ≤ fine m K r v :=
  Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h))

theorem fine_strict (hm : 0 < m) (hk : 0 < K) (huv : u < v) :
    fine m K (aeRatio m K (v-u)) u < fine m K (aeRatio m K (v-u)) v := by
  let r := aeRatio m K (v-u)
  have e : m ≤ K*(v-u)*2^r := (aeRatio_spec hm hk (by omega : 0 < v-u)).1
  rw [Nat.mul_comm K (v-u), Nat.sub_mul, Nat.sub_mul] at e
  apply (Nat.le_div_iff_mul_le hm).mpr
  rw [Nat.succ_mul]
  have hle : fine m K r u * m ≤ u*K*2^r := Nat.div_mul_le_self _ _
  change fine m K r u * m + m ≤ v*K*2^r
  omega

theorem unpack {x y s t p q n : Nat} (hp : p < n) (hq : q < n)
    (hs : s ≤ 1) (ht : t ≤ 1)
    (e : (2*x+s)*n+p = (2*y+t)*n+q) :
    x = y ∧ s = t ∧ p = q := by
  have h : 0 < n := by omega
  have a := congrArg (fun i => i / n) e
  rw [Nat.mul_comm _ n, Nat.mul_add_div h, Nat.div_eq_of_lt hp,
      Nat.mul_comm _ n, Nat.mul_add_div h, Nat.div_eq_of_lt hq] at a
  have he : 2*x+s = 2*y+t := by omega
  rw [he] at e
  omega

theorem decode {p q : Nat} (hm : 0 < m) (hk : 0 < K)
    (hc : Chain m h f u (p::us)) (hd : Chain m h g v (q::vs))
    (eb : base m K u = base m K v) (ef : f u = g v)
    (ee : encode m K f u (p::us) = encode m K g v (q::vs)) :
    base m K p = base m K q ∧ f p = g q ∧
    encode m K f p us = encode m K g q vs ∧ v < p ∧ u < q := by
  rw [encode, encode] at ee
  obtain ⟨ec, ee'⟩ := unary_inj ee
  obtain ⟨er, ep⟩ := unary_inj ee'
  have hu := base_mono m K (Nat.le_of_lt hc.1)
  have hv := base_mono m K (Nat.le_of_lt hd.1)
  have eb' : base m K p = base m K q := by omega
  rw [er] at ep
  have hp : (if f u < f p then 1 else 0 : Nat) ≤ 1 := by split <;> omega
  have hq : (if g v < g q then 1 else 0 : Nat) ≤ 1 := by split <;> omega
  have hpos := Nat.pow_pos (n := aeRatio m K (q-v)) (by decide : 0 < 2)
  obtain ⟨ecod, es, em⟩ := unpack (Nat.mod_lt _ hpos) (Nat.mod_lt _ hpos) hp hq ep
  refine ⟨eb', ?_, ecod, ?_⟩
  · have h₁ := hc.2.1
    have h₂ := hd.2.1
    split at es <;> split at es <;> omega
  · let r := aeRatio m K (q-v)
    have e : fine m K r p = fine m K r q := by
      have et := Nat.div_add_mod (fine m K r p) (2^r)
      rw [fine_div, eb', ← fine_div m K r q, em, Nat.div_add_mod] at et
      exact et.symm
    have h₁ := fine_strict hm hk hc.1
    rw [er] at h₁
    have h₂ := fine_strict hm hk hd.1
    constructor
    · apply Nat.lt_of_not_ge
      intro hn
      have hh := fine_mono m K r hn
      rw [e] at hh
      exact Nat.not_le_of_gt h₂ hh
    · apply Nat.lt_of_not_ge
      intro hn
      have hh := fine_mono m K r hn
      rw [← e] at hh
      exact Nat.not_le_of_gt h₁ hh

theorem after_left (hm : 0 < m) (hk : 0 < K)
    (hc : Chain m h f u us) (hd : Chain m h g v vs)
    (eb : base m K u = base m K v) (ef : f u = g v)
    (ee : encode m K f u us = encode m K g v vs)
    {t : Nat} (hu : u ≤ t) (ht : t ≤ m) (htv : t ≤ v) :
    (f t - f u).natAbs < h := by
  cases us with
  | nil => exact hc.2 t hu ht
  | cons p us =>
    cases vs with
    | nil =>
      change encode m K f u (p::us) = 0 at ee
      exact False.elim (Nat.ne_of_gt (encode_pos _ _ _ _ _ _) ee)
    | cons q vs =>
      have h₁ := (decode hm hk hc hd eb ef ee).2.2.2.1
      exact hc.2.2.1 t hu (by omega)

theorem near (hm : 0 < m) (hk : 0 < K)
    (hc : Chain m h f u us) (hd : Chain m h g v vs)
    (eb : base m K u = base m K v) (ef : f u = g v)
    (ee : encode m K f u us = encode m K g v vs)
    {t : Nat} (hu : u ≤ t) (hv : v ≤ t) (ht : t ≤ m) :
    g t - f t ≤ (3 : Int) * h := by
  induction us generalizing u v vs with
  | nil =>
    cases vs with
    | nil =>
      have h₁ := hc.2 t hu ht
      have h₂ := hd.2 t hv ht
      omega
    | cons q vs =>
      rw [encode] at ee
      exact False.elim (Nat.ne_of_gt (encode_pos _ _ _ _ _ _) ee.symm)
  | cons p us ih =>
    cases vs with
    | nil =>
      change encode m K f u (p::us) = 0 at ee
      exact False.elim (Nat.ne_of_gt (encode_pos _ _ _ _ _ _) ee)
    | cons q vs =>
      obtain ⟨eb', ef', ee', _, _⟩ := decode hm hk hc hd eb ef ee
      have hc' := hc.2.2.2
      have hd' := hd.2.2.2
      by_cases hp : p ≤ t
      · by_cases hq : q ≤ t
        · exact ih hc' hd' eb' ef' ee' hp hq
        · have h₁ := after_left hm hk hc' hd' eb' ef' ee' hp ht (by omega)
          have h₂ := hd.2.2.1 t hv (by omega)
          have h₃ := hc.2.1
          omega
      · have h₁ := hc.2.2.1 t hu (by omega)
        by_cases hq : q ≤ t
        · have h₂ := after_left hm hk hd' hc' eb'.symm ef'.symm ee'.symm hq ht (by omega)
          have h₃ := hd.2.1
          omega
        · have h₂ := hd.2.2.1 t hv (by omega)
          omega

/-- Supporting line for the reciprocal at total length divided by K.
    This avoids both square roots and a division by K. -/
theorem one_reciprocal (m h K l : Rat) (hl : 0 < l) :
    2*h*h*K*m ≤ m*m*(h^2/l)+h*h*K*K*l := by
  have he := Rat.div_mul_cancel (a := h^2) (Rat.ne_of_gt hl)
  have hsq : 0 ≤ (h*m - h*K*l)*(h*m - h*K*l) := by
    by_cases hb : 0 ≤ h*m - h*K*l
    · exact Rat.mul_nonneg hb hb
    · have hh : 0 ≤ h*K*l - h*m := by grind
      have := Rat.mul_nonneg hh hh
      grind
  apply Rat.le_of_mul_le_mul_right _ hl
  rw [Rat.add_mul, Rat.mul_assoc (m*m), he]
  grind

theorem charge_le (hm : 0 < m) (hk : 0 < K) {l : Nat} (hl : 0 < l) :
    K*l*aeRatio m K l ≤ m := by
  by_cases hr : 0 < aeRatio m K l
  · have hpow := Nat.lt_pow_self (n := aeRatio m K l - 1) (by decide : 1 < 2)
    have hrat : aeRatio m K l ≤ 2^(aeRatio m K l - 1) := by omega
    exact Nat.le_trans (Nat.mul_le_mul_left _ hrat)
      (Nat.le_of_lt ((aeRatio_spec hm hk hl).2 hr))
  · rw [Nat.eq_zero_of_not_pos hr, Nat.mul_zero]; omega

theorem one_charge (m h K r l : Rat) (hl : 0 < l) (hr : K*l*r ≤ m) :
    h*h*K*r ≤ m*(h^2/l) := by
  have he := Rat.div_mul_cancel (a := h^2) (Rat.ne_of_gt hl)
  have hsq : 0 ≤ h*h := by
    by_cases hb : 0 ≤ h
    · exact Rat.mul_nonneg hb hb
    · have hh : 0 ≤ -h := by grind
      have := Rat.mul_nonneg hh hh
      grind
  apply Rat.le_of_mul_le_mul_right _ hl
  rw [Rat.mul_assoc m, he]
  have := Rat.mul_le_mul_of_nonneg_left hr hsq
  grind

theorem cell_hit (he : (f v - f u).natAbs = h) :
    aeCell f u v = (h : Rat)^2 / ((v-u : Nat) : Rat) := by
  unfold aeCell
  have hsign : f v - f u = h ∨ f v - f u = -(h : Int) := by omega
  rcases hsign with hs | hs
  · rw [hs, Rat.intCast_natCast]
  · rw [hs, Rat.intCast_neg, Rat.intCast_natCast]
    have hsq : (-(h : Rat))^2 = (h : Rat)^2 := by grind
    rw [hsq]

theorem Hits.cauchy (hc : Hits m h f u us) (K : Nat) :
    (2:Rat)*h*h*K*m*us.length ≤
      (m:Rat)*m*aeEnergy f u us + (h:Rat)*h*K*K*((m-u : Nat) : Rat) := by
  induction us generalizing u with
  | nil =>
    rw [List.length_nil, aeEnergy]
    have hn : 0 ≤ ((h*h*K*K*(m-u) : Nat) : Rat) := Rat.natCast_nonneg
    simp only [Rat.natCast_mul] at hn
    grind
  | cons v vs ih =>
    have hlt := hc.1
    have hv := Hits.start hc.2.2
    have he := ih hc.2.2
    have hl : 0 < ((v-u : Nat) : Rat) := Rat.natCast_pos.mpr (by omega)
    have ho := one_reciprocal m h K _ hl
    have hs : ((m-u : Nat) : Rat) = ((v-u : Nat) : Rat) + ((m-v : Nat) : Rat) := by
      rw [← Rat.natCast_add, show v-u + (m-v) = m-u by omega]
    rw [List.length_cons, Rat.natCast_add, aeEnergy, cell_hit hc.2.1, hs]
    grind

theorem Hits.cost (hc : Hits m h f u us) (hm : 0 < m) (hk : 0 < K) :
    (h:Rat)*h*K*aeCharge m K u us ≤ (m:Rat)*aeEnergy f u us := by
  induction us generalizing u with
  | nil => rw [aeCharge, aeEnergy]; grind
  | cons v vs ih =>
    have hlt := hc.1
    have he := ih hc.2.2
    have hl : 0 < ((v-u : Nat) : Rat) := Rat.natCast_pos.mpr (by omega)
    have hr := Rat.natCast_le_natCast.mpr (charge_le hm hk (by omega : 0 < v-u))
    rw [Rat.natCast_mul, Rat.natCast_mul] at hr
    have ho := one_charge m h K _ _ hl hr
    rw [aeCharge, Rat.natCast_add, aeEnergy, cell_hit hc.2.1]
    grind

variable {a0 E : Nat}

theorem max_charge (hm : 0 < m) (hk : 0 < K) (hK : 4*m*E ≤ h*h*K*K)
    (hE : 17*(E+(a0+4)*K+128) < 40*E)
    {s : Nat} {z : Rat}
    (hlo : (h:Rat)*h*K*s ≤ (m:Rat)*z)
    (hhi : z ≤ (17/10 : Rat) * ((E+a0*K+4*s+128 : Nat) : Rat)) :
    s < K := by
  have hupper : 10*(h*h*K*s) ≤ m * (17*(E+a0*K+4*s+128)) := by
    apply Rat.natCast_le_natCast.mp
    rw [Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul,
      Rat.natCast_mul, Rat.natCast_mul]
    have he := Rat.mul_le_mul_of_nonneg_left hhi (Rat.natCast_nonneg (a := m))
    grind
  have hineq : 40*E*s ≤ 17*(E+a0*K+4*s+128)*K := by
    apply Nat.le_of_mul_le_mul_left _ hm
    have h₁ := Nat.mul_le_mul_right K hupper
    have h₂ := Nat.mul_le_mul_right (10*s) hK
    grind
  apply Nat.lt_of_not_ge
  intro hge
  have hh := Nat.mul_lt_mul_of_pos_right hE (Nat.lt_of_lt_of_le hk hge)
  have hN := Nat.mul_le_mul_left (17*(E+a0*K+128)) hge
  grind

theorem no_full (hm : 0 < m) (hK : 4*m*E ≤ h*h*K*K)
    (hE : 17*(E+(a0+4)*K+128) < 40*E)
    {s : Nat} {z : Rat} (hs : s < K)
    (hlo : (2:Rat)*h*h*K*m*K ≤ (m:Rat)*m*z+(h:Rat)*h*K*K*m)
    (hhi : z ≤ (17/10 : Rat) * ((E+a0*K+4*s+128 : Nat) : Rat)) :
    False := by
  have hupper : 10*(h*h*K*m*K) ≤ m*m*(17*(E+a0*K+4*s+128)) := by
    apply Rat.natCast_le_natCast.mp
    have he := Rat.mul_le_mul_of_nonneg_left hhi
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := m)) (Rat.natCast_nonneg (a := m)))
    simp only [Rat.natCast_mul, Rat.natCast_ofNat]
    grind
  have hineq : 40*E ≤ 17*(E+a0*K+4*s+128) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hm hm)
    have h₁ := Nat.mul_le_mul_right (10*m) hK
    grind
  rw [Nat.add_mul] at hE
  omega

theorem limits (hm : 0 < m) (hk : 0 < K) (hK : 4*m*E ≤ h*h*K*K)
    (hE : 17*(E+(a0+4)*K+128) < 40*E)
    (hg : AEGood m E a0 K f) (hc : Hits m h f 0 us) :
    us.length < K ∧ aeCharge m K 0 us < K := by
  have hlen : us.length < K := by
    apply Nat.lt_of_not_ge
    intro hge
    have hl : (us.take K).length = K := by rw [List.length_take, Nat.min_eq_left hge]
    have hd := hc.take K
    have hi := hg _ hd.valid (by omega) (by omega)
    have hs := max_charge hm hk hK hE (hd.cost hm hk) hi
    have he := hd.cauchy K
    rw [hl, Nat.sub_zero] at he
    exact no_full hm hK hE hs he hi
  refine ⟨hlen, ?_⟩
  by_cases hn : 1 ≤ us.length
  · exact max_charge hm hk hK hE (hc.cost hm hk) (hg _ hc.valid hn (by omega))
  · cases us with
    | nil => exact hk
    | cons v vs => rw [List.length_cons] at hn; omega

end HeightExits

/-- The exit code contains signs and rounded exit times. A common code
    keeps the two height functions within three exit thresholds. -/
theorem ae_exit_code {α : Type} {a b E a0 h K : Nat}
    {labels : List α} {walk : α → Nat → Nat × Nat}
    (hw : AEWalkSpec a b labels walk) (hm : 0 < a+b) (hk : 0 < K) (hh : 0 < h)
    (hK : 4*(a+b)*E ≤ h*h*K*K) (hE : 17*(E+(a0+4)*K+128) < 40*E) :
    ∃ code : α → Nat, ∀ x ∈ labels, AEGood (a+b) E a0 K (fun u => aeHeight b walk u x) →
      code x < 2^(6*K+1) ∧ ∀ y ∈ labels, AEGood (a+b) E a0 K (fun u => aeHeight b walk u y) →
        code x = code y → ∀ u ≤ a+b, aeHeight b walk u y - aeHeight b walk u x ≤ (3:Int)*h := by
  classical
  let f := fun x u => aeHeight b walk u x
  have he : ∀ x, ∃ us, x ∈ labels → HeightExits.Chain (a+b) h (f x) 0 us := by
    intro x
    by_cases hx : x ∈ labels
    · have hstep : ∀ i < a+b, (f x (i+1) - f x i).natAbs ≤ 1 := by
        intro i hi
        have h₁ := ae_lip hw hx (Nat.le_succ i) hi
        exact Nat.le_trans h₁ (by omega)
      obtain ⟨us, hc⟩ := HeightExits.make_chain hh hstep (Nat.zero_le _) (a+b) (by omega)
      exact ⟨us, fun _ => hc⟩
    · exact ⟨[], fun hx' => False.elim (hx hx')⟩
  let path := fun x => Classical.choose (he x)
  have chain (x) (hx : x ∈ labels) : HeightExits.Chain (a+b) h (f x) 0 (path x) :=
    Classical.choose_spec (he x) hx
  refine ⟨fun x => HeightExits.encode (a+b) K (f x) 0 (path x), ?_⟩
  intro x hx hg
  have hc := chain x hx
  constructor
  · obtain ⟨hk', hs⟩ := HeightExits.limits hm hk hK hE hg hc.hits
    exact Nat.lt_of_lt_of_le (HeightExits.encode_bound hm hc.hits K)
      (Nat.pow_le_pow_right (by decide) (by omega))
  · intro y hy _ ee u hu
    have hef : f x 0 = f y 0 := by
      simp only [f, aeHeight, hw.start_eq x hx, hw.start_eq y hy]
    exact HeightExits.near hm hk hc (chain y hy) rfl hef ee (Nat.zero_le _) (Nat.zero_le _) hu

/-! ## Steep intervals, their count (F), and strict comparison (G) -/

namespace AEFlags

variable {α : Type} {a b m h R L t : Nat} {labels : List α}
  {walk : α → Nat → Nat × Nat} {x y : α} {f g : Nat → Int}

@[expose] def Flag (m R h : Nat) (g : Nat → Int) (u v : Nat) : Prop :=
  u < v ∧ v ≤ m ∧ v-u ≤ R ∧ R-3*h ≤ (g v - g u).natAbs

@[expose] def Agreement (m R h : Nat) (f g : Nat → Int) : Prop :=
  ∀ u v, Flag m R h g u v → ∃ s, u < s ∧ s ≤ v ∧ f s = g s

theorem strict_segment (hR : 3*h < R)
    (hf : ∀ u v, u ≤ v → v ≤ m → (f v - f u).natAbs ≤ v-u)
    (hg : ∀ u v, u ≤ v → v ≤ m → (g v - g u).natAbs ≤ v-u)
    (hag : Agreement m R h f g)
    {u v : Nat} (hu : u ≤ m) (hv : v ≤ m) (hnear : g u - f u ≤ (3:Int)*h)
    (hleft : (u:Int) - v + 2 ≤ g v - f u)
    (hright : (v:Int) - u + 2 ≤ g v - f u) :
    g v - f u ≤ R := by
  apply Int.le_of_not_gt
  intro hbig
  have hne : u ≠ v := by
    intro e
    subst v
    omega
  by_cases huv : u ≤ v
  · let w := min (u+R) v
    have huw : u < w := by unfold w; omega
    have hwv : w ≤ v := by unfold w; omega
    have hstep := hg w v hwv hv
    have hflag : Flag m R h g u w := by
      unfold Flag
      unfold w at *
      omega
    obtain ⟨s, hs, hs', he⟩ := hag _ _ hflag
    have h₁ := hf u s (by omega) (by omega)
    have h₂ := hg s v (by omega) hv
    omega
  · let w := max (u-R) v
    have hwu : w < u := by unfold w; omega
    have hvw : v ≤ w := by unfold w; omega
    have hstep := hg v w hvw (by omega)
    have hflag : Flag m R h g w u := by
      unfold Flag
      unfold w at *
      omega
    obtain ⟨s, hs, hs', he⟩ := hag _ _ hflag
    have h₁ := hf s u hs' hu
    have h₂ := hg v s (by omega) (by omega)
    omega

theorem strict_walk (hw : AEWalkSpec a b labels walk) (hR : 3*h < R)
    (hx : x ∈ labels) (hy : y ∈ labels)
    (hnear : ∀ u ≤ a+b, aeHeight b walk u y - aeHeight b walk u x ≤ (3:Int)*h)
    (hag : Agreement (a+b) R h (fun u => aeHeight b walk u x) (fun u => aeHeight b walk u y))
    {u v : Nat} (hu : u ≤ a+b) (hv : v ≤ a+b)
    (hd : (walk x u).1 + 1 ≤ (walk y v).1)
    (he : (walk x u).2 + 1 ≤ (walk y v).2) :
    ((walk y v).1 - (walk x u).1) + ((walk y v).2 - (walk x u).2) ≤ R := by
  have ht := ae_time hw hx hu
  have ht' := ae_time hw hy hv
  have hh := strict_segment hR
    (fun _ _ => ae_lip hw hx) (fun _ _ => ae_lip hw hy)
    hag hu hv (hnear u hu) (by unfold aeHeight; omega) (by unfold aeHeight; omega)
  unfold aeHeight at hh
  omega

variable {p u v : Nat} {zs ws : List (Nat × Nat)}

/-- Successive witnesses occupy disjoint, right-closed step intervals. -/
@[expose] def Ordered (m R h : Nat) (f : Nat → Int) (p : Nat) : List (Nat × Nat) → Prop
  | [] => p ≤ m
  | (u,v)::zs => p ≤ u ∧ Flag m R h f u v ∧ Ordered m R h f v zs

@[expose] def Covers (m R h : Nat) (f : Nat → Int) (p : Nat) (zs : List (Nat × Nat)) : Prop :=
  ∀ u v, p ≤ u → Flag m R h f u v → ∃ z ∈ zs, u < z.2 ∧ z.2 ≤ v

/-- Stop at the L-th witness or when every interval has been hit. -/
theorem greedy (m R h : Nat) (f : Nat → Int) (hp : p ≤ m) (L : Nat) :
    ∃ zs, Ordered m R h f p zs ∧ zs.length ≤ L ∧
      (zs.length < L → Covers m R h f p zs) := by
  induction L generalizing p with
  | zero => exact ⟨[], hp, Nat.le_refl _, fun hlt => False.elim (Nat.not_lt_zero _ hlt)⟩
  | succ L ih =>
    by_cases he : ∃ v ≤ m, ∃ u, p ≤ u ∧ Flag m R h f u v
    · obtain ⟨v,hv,⟨u,hpu,hfl⟩,hmin⟩ := HeightExits.first_hit m he
      obtain ⟨zs, ho, hl, hc⟩ := ih hv
      refine ⟨(u,v)::zs, ⟨hpu,hfl,ho⟩, Nat.succ_le_succ hl, ?_⟩
      intro hlen s t hps hst
      have hvt : v ≤ t := Nat.le_of_not_gt fun hlt => hmin t hlt ⟨s,hps,hst⟩
      by_cases hsv : s < v
      · exact ⟨(u,v), .head _, hsv, hvt⟩
      · rw [List.length_cons] at hlen
        obtain ⟨z,hz,hz'⟩ := hc (by omega) s t (by omega) hst
        exact ⟨z, .tail _ hz, hz'⟩
    · exact ⟨[], hp, Nat.zero_le _, fun _ u v hpu hfl =>
        False.elim (he ⟨v,hfl.2.1,u,hpu,hfl⟩)⟩

theorem Ordered.member (ho : Ordered m R h f p zs) {z : Nat × Nat} (hz : z ∈ zs) :
    Flag m R h f z.1 z.2 := by
  induction zs generalizing p with
  | nil => contradiction
  | cons w zs ih =>
    obtain ⟨u,v⟩ := w
    rcases List.mem_cons.mp hz with he | hz
    · subst z; exact ho.2.1
    · exact ih ho.2.2 hz

/-- Reinsert the gaps and boundary steps, omitting empty cells. -/
def partition (m p : Nat) : List (Nat × Nat) → List Nat
  | [] => if p < m then [m] else []
  | (u,v)::zs => if p < u then u::v::partition m v zs else v::partition m v zs

theorem Ordered.partition_valid (ho : Ordered m R h f p zs) :
    aeValid m p (partition m p zs) ∧
    (partition m p zs).length ≤ 2*zs.length + 1 ∧
    (p :: partition m p zs).getLast? = some m := by
  induction zs generalizing p with
  | nil =>
    change p ≤ m at ho
    rw [partition]
    split
    · rename_i hlt
      exact ⟨⟨hlt, Nat.le_refl _⟩, by simp, rfl⟩
    · have : p = m := by omega
      subst p
      exact ⟨Nat.le_refl _, by simp, rfl⟩
  | cons w zs ih =>
    obtain ⟨u,v⟩ := w
    obtain ⟨hv,hlen,he⟩ := ih ho.2.2
    have hpu := ho.1
    have huv := ho.2.1.1
    rw [partition, List.length_cons]
    split
    · rename_i hlt
      exact ⟨⟨hlt,huv,hv⟩, by simp only [List.length_cons]; omega, he⟩
    · exact ⟨⟨by omega,hv⟩, by simp only [List.length_cons]; omega, he⟩

theorem Ordered.partition_end (ho : Ordered m R h f 0 zs) (hm : 0 < m) :
    (partition m 0 zs).getLast? = some m := by
  have he := ho.partition_valid.2.2
  cases h : partition m 0 zs with
  | nil =>
    rw [h] at he
    change some 0 = some m at he
    simp only [Option.some.injEq] at he
    omega
  | cons u vs =>
    rw [h] at he
    exact he

theorem cell_mul (f : Nat → Int) (huv : u < v) :
    aeCell f u v * ((v-u : Nat) : Rat) =
      (((f v - f u).natAbs * (f v - f u).natAbs : Nat) : Rat) := by
  have hpos : 0 < ((v-u : Nat) : Rat) := Rat.natCast_pos.mpr (by omega)
  rw [HeightExits.cell_hit (h := (f v - f u).natAbs) rfl,
    Rat.div_mul_cancel (Rat.ne_of_gt hpos), Rat.natCast_mul]
  grind

theorem cell_nonneg (f : Nat → Int) (huv : u < v) : 0 ≤ aeCell f u v := by
  have hpos : 0 < ((v-u : Nat) : Rat) := Rat.natCast_pos.mpr (by omega)
  apply Rat.le_of_mul_le_mul_right _ hpos
  rw [Rat.zero_mul, cell_mul f huv]
  exact Rat.natCast_nonneg

theorem Flag.lower (hf : Flag m R h f u v) :
    (((R-3*h)*(R-3*h) : Nat) : Rat) ≤ aeCell f u v * (R : Rat) := by
  have h₁ := Rat.natCast_le_natCast.mpr (Nat.mul_le_mul hf.2.2.2 hf.2.2.2)
  have h₂ := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr hf.2.2.1)
    (cell_nonneg f hf.1)
  rw [cell_mul f hf.1] at h₂
  exact Rat.le_trans h₁ h₂

theorem Ordered.energy (ho : Ordered m R h f p zs) :
    ((zs.length*(R-3*h)*(R-3*h) : Nat) : Rat) ≤
      aeEnergy f p (partition m p zs) * (R : Rat) := by
  induction zs generalizing p with
  | nil =>
    rw [partition, List.length_nil, Nat.zero_mul, Nat.zero_mul]
    split
    · rename_i hlt
      rw [aeEnergy, aeEnergy, Rat.add_zero]
      exact Rat.mul_nonneg (cell_nonneg _ hlt) Rat.natCast_nonneg
    · rw [aeEnergy, Rat.zero_mul]; exact Rat.le_refl
  | cons w zs ih =>
    obtain ⟨u,v⟩ := w
    have hpu := ho.1
    have hu := Flag.lower ho.2.1
    have he := ih ho.2.2
    rw [List.length_cons, Nat.succ_mul, Nat.add_mul, Rat.natCast_add, partition]
    split
    · rename_i hlt
      have hp := Rat.mul_nonneg (cell_nonneg f hlt) (Rat.natCast_nonneg (a := R))
      rw [aeEnergy, aeEnergy]
      grind
    · have e : p = u := by omega
      subst p
      rw [aeEnergy]
      grind

def threshold (R h L : Nat) : Rat := ((L*(R-3*h)*(R-3*h) : Nat) : Rat) / (R : Rat)

theorem threshold_mul (hR : 3*h < R) (L : Nat) :
    threshold R h L * (R : Rat) = ((L*(R-3*h)*(R-3*h) : Nat) : Rat) :=
  Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr (by omega)))

theorem threshold_nonneg (hR : 3*h < R) (L : Nat) : 0 ≤ threshold R h L := by
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr (by omega : 0 < R))
  rw [Rat.zero_mul, threshold_mul hR]
  exact Rat.natCast_nonneg

theorem threshold_cost (hR : 3*h < R) {n : Nat}
    (hf : 8*R*n ≤ 5*L*(R-3*h)*(R-3*h)) : 8*(n:Rat) ≤ 5*threshold R h L := by
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr (by omega : 0 < R))
  rw [Rat.mul_assoc 5, threshold_mul hR]
  have he := Rat.natCast_le_natCast.mpr hf
  simp only [Rat.natCast_mul, Rat.natCast_ofNat] at he ⊢
  grind

theorem Ordered.threshold_le (ho : Ordered m R h f p zs) (hR : 3*h < R) (hl : zs.length = L) :
    threshold R h L ≤ aeEnergy f p (partition m p zs) := by
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr (by omega : 0 < R))
  rw [threshold_mul hR, ← hl]
  exact ho.energy

/-- Use the positive step as the low-order digit. Padding by zero
    then needs no extra field for the number of flags. -/
def pack (d : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (s,v)::zs => d * (d * pack d zs + s) + v

def Fits (d : Nat) (zs : List (Nat × Nat)) : Prop :=
  ∀ z ∈ zs, z.1 < d ∧ 0 < z.2 ∧ z.2 < d

variable {d : Nat}

theorem pack_bound (hz : Fits d zs) :
    pack d zs < d^(2*zs.length) := by
  induction zs with
  | nil => exact Nat.zero_lt_one
  | cons z zs ih =>
    obtain ⟨s,v⟩ := z
    have hi := ih (fun w hw => hz w (.tail _ hw))
    obtain ⟨hs,_,hv⟩ := hz (s,v) (.head _)
    have he := AEAdaptive.pair_lt (AEAdaptive.pair_lt hi hs) hv
    rw [pack, List.length_cons, Nat.mul_succ, Nat.pow_succ, Nat.pow_succ,
      Nat.mul_comm (d^(2*zs.length)), Nat.mul_comm _ d]
    exact he

theorem pack_ne {z : Nat × Nat} (hz : Fits d (z::zs)) : pack d (z::zs) ≠ 0 := by
  obtain ⟨s,v⟩ := z
  have hv : 0 < v := (hz (s,v) (.head _)).2.1
  rw [pack]
  omega

theorem pack_inj (hz : Fits d zs) (hw : Fits d ws) (he : pack d zs = pack d ws) :
    zs = ws := by
  induction zs generalizing ws with
  | nil =>
    cases ws with
    | nil => rfl
    | cons w ws => exact False.elim (pack_ne hw he.symm)
  | cons z zs ih =>
    cases ws with
    | nil => exact False.elim (pack_ne hz he)
    | cons w ws =>
      obtain ⟨s,v⟩ := z
      obtain ⟨t,w⟩ := w
      obtain ⟨hs,_,hv⟩ := hz (s,v) (.head _)
      obtain ⟨ht,_,hw'⟩ := hw (t,w) (.head _)
      rw [pack, pack] at he
      obtain ⟨h₁, h₂⟩ := AEAdaptive.pair_eq hv hw' he
      obtain ⟨h₃, h₄⟩ := AEAdaptive.pair_eq hs ht h₁
      have h₅ := ih (fun z hz' => hz z (.tail _ hz')) (fun w hw' => hw w (.tail _ hw')) h₃
      change v = w at h₂
      change s = t at h₄
      rw [h₂, h₄, h₅]

theorem Ordered.fits (ho : Ordered m R h f p zs) :
    Fits (m+1) zs := by
  intro z hz
  obtain ⟨huv, hv, _⟩ := ho.member hz
  omega

@[expose] def record (m : Nat) (f : Nat → Int) (zs : List (Nat × Nat)) :=
  zs.map (fun z => ((f z.2 + (m:Int)).toNat, z.2))

def Bounded (m : Nat) (f : Nat → Int) : Prop := ∀ s ≤ m, (f s).natAbs ≤ m

theorem walk_bounded (hw : AEWalkSpec a b labels walk) (hx : x ∈ labels) :
    Bounded (a+b) (fun u => aeHeight b walk u x) := by
  intro s hs
  have hl := ae_lip hw hx (Nat.zero_le s) hs
  have hz : aeHeight b walk 0 x = 0 := by simp [aeHeight, hw.start_eq x hx]
  rw [hz, Int.sub_zero, Nat.sub_zero] at hl
  exact Nat.le_trans hl hs

theorem Ordered.record_fits (ho : Ordered m R h f p zs) (hmt : m ≤ 2*t) (hb : Bounded m f) :
    Fits (2^(ceilLog2 t + 3)) (record m f zs) := by
  intro w hw
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
  obtain ⟨huv, hv, _⟩ := ho.member hz
  have he := (ceilLog2_spec t).1
  have hh := hb z.2 hv
  simp only [Nat.pow_add, show (2:Nat)^3 = 8 by decide]
  have hp := Nat.pow_pos (n := ceilLog2 t) (by decide : 0 < 2)
  omega

theorem agreement (hf : Bounded m f) (hg : Bounded m g) (hc : Covers m R h g 0 ws)
    (he : record m f zs = record m g ws) :
    Agreement m R h f g := by
  intro u v hfl
  obtain ⟨z,hz,hu,hv⟩ := hc u v (Nat.zero_le _) hfl
  have hzm := Nat.le_trans hv hfl.2.1
  refine ⟨z.2, hu, hv, ?_⟩
  have he' : ((g z.2 + (m:Int)).toNat, z.2) ∈ record m f zs := by
    rw [he]
    exact List.mem_map.mpr ⟨z,hz,rfl⟩
  obtain ⟨w,_,hw⟩ := List.mem_map.mp he'
  simp only [Prod.mk.injEq] at hw
  have h₁ := hw.1
  rw [hw.2] at h₁
  have h₂ := hf z.2 hzm
  have h₃ := hg z.2 hzm
  omega

end AEFlags

open AEFlags in
/-- Equation (F) with any admissible integral binary exponent. This counts
    all labels with L disjoint witnesses. There are m+1 possible
    values for each endpoint, even when a witness touches the boundary. -/
theorem eqF_flag_bound {α : Type} {a b P A0 shift A R h L : Nat}
    {labels : List α} {walk : α → Nat → Nat × Nat}
    (hw : AEWalkSpec a b labels walk) (hm : 0 < a+b)
    (hpar : AEParams A0 shift A) (hmark : AEMarkBound labels walk P A0 shift (a+b))
    (hR : 3*h < R) (n : Nat) (hn : 8*R*n ≤ 5*L*(R-3*h)*(R-3*h)) :
    card labels (fun x => ∃ zs, Ordered (a+b) R h (fun u => aeHeight b walk u x) 0 zs ∧
      zs.length = L) * 2^n ≤ (a+b+1)^(2*L) * (P * 2^(a+b+A*(2*L+1))) := by
  let d := a+b+1
  let witnesses := fun x zs => Ordered (a+b) R h (fun u => aeHeight b walk u x) 0 zs
  let fiber := fun i x => ∃ zs, witnesses x zs ∧ zs.length = L ∧ pack d zs = i
  have hfib : ∀ i < d^(2*L),
      card labels (fiber i) * 2^n ≤ P * 2^(a+b+A*(2*L+1)) := by
    intro i _
    by_cases hex : ∃ x ∈ labels, fiber i x
    · obtain ⟨x,_,zs,hx,hlx,hix⟩ := hex
      unfold witnesses at hx
      let us := partition (a+b) 0 zs
      have huv : aeValid (a+b) 0 us := hx.partition_valid.1
      have hue : us.getLast? = some (a+b) := hx.partition_end hm
      have hul : us.length ≤ 2*L+1 := by
        rw [← hlx]
        exact hx.partition_valid.2.1
      have hc := eqC_moment_bound hw hmark hpar us huv hue (threshold R h L)
        (threshold_nonneg hR L) n (threshold_cost hR hn)
      have hmono : card labels (fiber i) ≤ card labels
          (fun y => threshold R h L ≤ aeEnergy (fun u => aeHeight b walk u y) 0 us) := by
        apply card_mono
        rintro y _ ⟨ws,hy,hly,hiy⟩
        unfold witnesses at hy
        have hxy := pack_inj hx.fits hy.fits (hix.trans hiy.symm)
        unfold us
        rw [hxy]
        exact hy.threshold_le hR hly
      apply Nat.le_trans (Nat.mul_le_mul_right _ hmono)
      rw [card_eq]
      apply Nat.le_trans hc
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ hul) _))
    · rw [card_zero (fun x hx h => hex ⟨x,hx,h⟩), Nat.zero_mul]
      exact Nat.zero_le _
  apply Nat.le_trans _ (finite_union labels fiber (d^(2*L)) _ _ hfib)
  apply Nat.mul_le_mul_right
  apply card_mono
  rintro x _ ⟨zs, hx, hl⟩
  exact ⟨pack d zs, hl ▸ pack_bound hx.fits, zs, hx, hl, rfl⟩

namespace AEFlags
variable {α : Type} {a b h R L t : Nat} {labels : List α}
  {walk : α → Nat → Nat × Nat}

/-- Equation (F), with the threshold exponent chosen to cancel both
    the cell cost and all possible pairs of witness endpoints. -/
theorem count_bad {E P A0 shift A : Nat}
    (hw : AEWalkSpec a b labels walk) (hm : 0 < a+b) (ht : 3 ≤ t)
    (he : E = a+b-t) (hte : t ≤ a+b) (hmt : a+b ≤ 2*t)
    (hR : 3*h < R)
    (hF : 8*R*(E + A*(2*L+1) + 2*L*ceilLog2 (2*t+1) + 3) ≤ 5*L*(R-3*h)*(R-3*h))
    (hpar : AEParams A0 shift A) (hmark : AEMarkBound labels walk P A0 shift (a+b))
    (path : α → List (Nat × Nat))
    (ho : ∀ x, Ordered (a+b) R h (fun u => aeHeight b walk u x) 0 (path x))
    (hlen : ∀ x, (path x).length ≤ L) :
    card labels (fun x => ¬ (path x).length < L) ≤ P*2^(t-3) := by
  let d := ceilLog2 (2*t+1)
  let n := E + A*(2*L+1) + 2*L*d + 3
  have hb := eqF_flag_bound hw hm hpar hmark hR n hF
  have hbad : card labels (fun x => ¬ (path x).length < L) ≤
      card labels (fun x => ∃ zs, Ordered (a+b) R h (fun u => aeHeight b walk u x) 0 zs ∧
        zs.length = L) := by
    apply card_mono
    intro x _ hx
    have hl := hlen x
    exact ⟨path x, ho x, by omega⟩
  have hbase : a+b+1 ≤ 2^d :=
    Nat.le_trans (Nat.succ_le_succ hmt) (ceilLog2_spec (2*t+1)).1
  have hcodes := Nat.pow_le_pow_left hbase (2*L)
  rw [← Nat.pow_mul, Nat.mul_comm d] at hcodes
  have hu := Nat.le_trans hb (Nat.mul_le_mul_right _ hcodes)
  have heq : 2^(2*L*d) * (P * 2^(a+b+A*(2*L+1))) = (P*2^(t-3))*2^n := by
    rw [Nat.mul_left_comm, Nat.mul_assoc P, ← Nat.pow_add, ← Nat.pow_add]
    have en : 2*L*d+(a+b+A*(2*L+1)) = t-3+n := by unfold n; omega
    rw [en]
  rw [heq] at hu
  exact Nat.le_trans hbad (Nat.le_of_mul_le_mul_right hu (Nat.pow_pos (by decide)))

end AEFlags

open AEFlags in
/-- Equation (G) from equal flag records and the uniform height bound.
    The recorded steps of the second walk hit every flagged interval. -/
theorem eqG_strict_comparison {α : Type} {a b h R : Nat}
    {labels : List α} {walk : α → Nat → Nat × Nat} {x y : α} {zs ws : List (Nat × Nat)}
    (hw : AEWalkSpec a b labels walk) (hR : 3*h < R) (hx : x ∈ labels) (hy : y ∈ labels)
    (hnear : ∀ u ≤ a+b, aeHeight b walk u y - aeHeight b walk u x ≤ (3:Int)*h)
    (hc : Covers (a+b) R h (fun u => aeHeight b walk u y) 0 ws)
    (heq : record (a+b) (fun u => aeHeight b walk u x) zs =
      record (a+b) (fun u => aeHeight b walk u y) ws)
    {u v : Nat} (hu : u ≤ a+b) (hv : v ≤ a+b)
    (hd : (walk x u).1 + 1 ≤ (walk y v).1)
    (he : (walk x u).2 + 1 ≤ (walk y v).2) :
    ((walk y v).1 - (walk x u).1) + ((walk y v).2 - (walk x u).2) ≤ R :=
  strict_walk hw hR hx hy hnear (agreement (walk_bounded hw hx) (walk_bounded hw hy) hc heq)
    hu hv hd he

/-- Discard the labels with L disjoint witnesses and encode all remaining
    steps and exact heights. Equal records turn uniform closeness into (G). -/
theorem ae_flag_code {α : Type} {a b t E P A0 shift A h R L : Nat}
    {labels : List α} {walk : α → Nat → Nat × Nat}
    (hw : AEWalkSpec a b labels walk) (hm : 0 < a+b) (ht : 3 ≤ t)
    (he : E = a+b-t) (hte : t ≤ a+b) (hmt : a+b ≤ 2*t)
    (hR : 3*h < R) (_hl : 1 ≤ L)
    (hF : 8*R*(E + A*(2*L+1) + 2*L*ceilLog2 (2*t+1) + 3) ≤ 5*L*(R-3*h)*(R-3*h))
    (hpar : AEParams A0 shift A) (hmark : AEMarkBound labels walk P A0 shift (a+b)) :
    ∃ good : α → Prop, ∃ code : α → Nat,
      AEAdaptive.card labels (fun x => ¬good x) ≤ P*2^(t-3) ∧
      ∀ x ∈ labels, good x → code x < 2^(2*L*(ceilLog2 t+3)) ∧
      ∀ y ∈ labels, good y → code x = code y →
        (∀ u ≤ a+b, aeHeight b walk u y - aeHeight b walk u x ≤ (3:Int)*h) →
        ∀ u ≤ a+b, ∀ v ≤ a+b, (walk x u).1 + 1 ≤ (walk y v).1 →
          (walk x u).2 + 1 ≤ (walk y v).2 →
          ((walk y v).1 - (walk x u).1) + ((walk y v).2 - (walk x u).2) ≤ R := by
  let f := fun x u => aeHeight b walk u x
  have hexis (x : α) := AEFlags.greedy (a+b) R h (f x) (Nat.zero_le _) L
  let path := fun x => Classical.choose (hexis x)
  have spec (x : α) := Classical.choose_spec (hexis x)
  have ho (x : α) : AEFlags.Ordered (a+b) R h (f x) 0 (path x) := (spec x).1
  have hlen (x : α) : (path x).length ≤ L := (spec x).2.1
  let d := ceilLog2 t + 3
  let good := fun x => (path x).length < L
  let code := fun x => AEFlags.pack (2^d) (AEFlags.record (a+b) (f x) (path x))
  refine ⟨good, code, ?_, ?_⟩
  · exact AEFlags.count_bad hw hm ht he hte hmt hR hF hpar hmark path ho hlen
  intro x hx _
  have bx := AEFlags.walk_bounded hw hx
  have fx := (ho x).record_fits hmt bx
  constructor
  · apply Nat.lt_of_lt_of_le (AEFlags.pack_bound fx)
    rw [← Nat.pow_mul, Nat.mul_comm (ceilLog2 t + 3)]
    apply Nat.pow_le_pow_right (by decide)
    rw [AEFlags.record, List.length_map]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hlen x))
  · intro y hy hgood heq hnear u hu v hv hd he'
    have by' := AEFlags.walk_bounded hw hy
    have fy := (ho y).record_fits hmt by'
    have hrec := AEFlags.pack_inj fx fy heq
    have hc : AEFlags.Covers (a+b) R h (f y) 0 (path y) := (spec y).2.2 hgood
    exact eqG_strict_comparison hw hR hx hy hnear hc hrec hu hv hd he'

namespace AEAdaptive

variable {α : Type}

theorem card_all (xs : List α) {p : α → Prop} (h : ∀ x ∈ xs, p x) :
    card xs p = xs.length := by
  classical
  unfold card
  rw [List.filter_eq_self.mpr (fun x hx => decide_eq_true (h x hx))]

/-- Choose a largest fibre without constructing an enumeration of the labels. -/
theorem large_fibre (xs : List α) (f : α → Nat) (n : Nat)
    (hf : ∀ x ∈ xs, f x < n) :
    ∃ S : List α, S.Sublist xs ∧ xs.length ≤ n*S.length ∧
      ∀ x ∈ S, ∀ y ∈ S, f x = f y := by
  by_cases hz : xs.length = 0
  · exact ⟨[], List.nil_sublist _, by omega, by simp⟩
  have hn : 0 < n := by
    cases xs with
    | nil => simp at hz
    | cons x xs => exact Nat.lt_of_le_of_lt (Nat.zero_le _) (hf x (by simp))
  let p := fun i x => f x = i
  have hit : ∃ i < n, xs.length ≤ n * card xs (p i) := by
    apply Classical.byContradiction
    intro h
    have hu := finite_union xs p n ((xs.length-1)/n) 1 (by
      intro i hi
      rw [Nat.mul_one, Nat.le_div_iff_mul_le hn, Nat.mul_comm]
      have hlt : ¬ xs.length ≤ n * card xs (p i) := fun he => h ⟨i, hi, he⟩
      omega)
    rw [card_all xs (fun x hx => ⟨f x, hf x hx, rfl⟩), Nat.mul_one] at hu
    have := Nat.mul_div_le (xs.length-1) n
    omega
  obtain ⟨i, _, hi⟩ := hit
  let S := xs.filter fun x => decide (f x = i)
  have hm (x : α) (hx : x ∈ S) : f x = i :=
    of_decide_eq_true (List.mem_filter.mp hx).2
  rw [card_eq xs (fun x => f x = i)] at hi
  exact ⟨S, List.filter_sublist, hi, fun x hx y hy => (hm x hx).trans (hm y hy).symm⟩

theorem survivors (xs : List α) (p q : α → Prop) {P t : Nat} (ht : 3 ≤ t)
    (hsize : P*2^t < xs.length) (hp : card xs (fun x => ¬ p x) ≤ P*2^(t-3))
    (hq : card xs (fun x => ¬ q x) ≤ P*2^(t-3)) :
    ∃ ys : List α, ys.Sublist xs ∧ xs.length ≤ 2*ys.length ∧ ∀ x ∈ ys, p x ∧ q x := by
  classical
  let keep := fun x => p x ∧ q x
  have hbad : card xs (fun x => ¬ keep x) ≤
      card xs (fun x => ¬ p x) + card xs (fun x => ¬ q x) := by
    apply card_union
    intro x _ h
    by_cases hpx : p x
    · exact Or.inr (fun hqx => h ⟨hpx, hqx⟩)
    exact Or.inl hpx
  have hu : card xs (fun _ => True) ≤ card xs keep + card xs (fun x => ¬ keep x) :=
    card_union (fun x _ _ => Classical.em (keep x))
  rw [card_all xs (fun _ _ => True.intro)] at hu
  have he : P*2^t = P*2^(t-3)*8 := by
    rw [Nat.mul_assoc, show 8 = 2^3 by rfl, ← Nat.pow_add, Nat.sub_add_cancel ht]
  rw [he] at hsize
  refine ⟨xs.filter fun x => decide (keep x), List.filter_sublist, ?_, ?_⟩
  · rw [← card_eq xs keep]
    omega
  · exact fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2

end AEAdaptive

/-- Large equal-record class. The energy and flag exceptions are both
    removed before selecting the common exit and flag record. -/
theorem adaptive_exit_class {α : Type} (labels : List α) (walk : α → Nat → Nat × Nat)
    (t a b E P A0 shift A a0 h L K : Nat) (_hnd : labels.Nodup)
    (ht : 3 ≤ t) (hte : t ≤ a+b) (he : E = a+b-t) (hepos : 1 ≤ E)
    (hmt : a+b ≤ 2*t) (_hP : 1 ≤ P) (hsize : P*2^t < labels.length)
    (hp : AEParams A0 shift A) (ha : a0 = A+26)
    (hh : 1 ≤ h) (hR : 3*h < (3*E+4)/5) (hk : 1 ≤ K)
    (hK : 4*(a+b)*E ≤ h*h*K*K)
    (hE : 17*(E+(a0+4)*K+128) < 40*E)
    (hl : 1 ≤ L)
    (hF : let R := (3*E+4)/5
          8*R*(E + A*(2*L+1) + 2*L*ceilLog2 (2*t+1) + 3) ≤ 5*L*(R-3*h)*(R-3*h))
    (hw : AEWalkSpec a b labels walk) (hmarks : AEMarkBound labels walk P A0 shift (a+b)) :
    ∃ S : List α, S.Sublist labels ∧
      labels.length ≤ 2*2^(6*K+1 + 2*L*(ceilLog2 t+3))*S.length ∧
      ∀ x ∈ S, ∀ y ∈ S, ∀ u ≤ a+b, ∀ v ≤ a+b,
        (walk x u).1 + 1 ≤ (walk y v).1 → (walk x u).2 + 1 ≤ (walk y v).2 →
        ((walk y v).1 - (walk x u).1) + ((walk y v).2 - (walk x u).2) ≤ (3*E+4)/5 := by
  have hm : 0 < a+b := by omega
  have hme : a+b = t+E := by omega
  have hd := eqD_adaptive_energy hw hmarks hp ha hme hepos hk
  obtain ⟨exitCode, hex⟩ := ae_exit_code hw hm hk hh hK hE
  obtain ⟨good, flagCode, hf, hflag⟩ := ae_flag_code hw hm ht he hte hmt hR hl hF hp hmarks
  let energyOK := fun x => AEGood (a+b) E a0 K (fun u => aeHeight b walk u x)
  obtain ⟨ys, hsub, hhalf, hy⟩ := survivors labels energyOK good ht hsize hd hf
  let D := 2^(2*L*(ceilLog2 t+3))
  let code := fun x => D*exitCode x + flagCode x
  have bound (x) (hx : x ∈ ys) : code x < 2^(6*K+1 + 2*L*(ceilLog2 t+3)) := by
    have hx' := hsub.subset hx
    obtain ⟨h1, h2⟩ := hy x hx
    rw [Nat.pow_add, Nat.mul_comm]
    exact pair_lt (hex x hx' h1).1 (hflag x hx' h2).1
  obtain ⟨S, hs, hcount, hsame⟩ := large_fibre ys code _ bound
  refine ⟨S, hs.trans hsub, ?_, ?_⟩
  · rw [Nat.mul_assoc]
    exact Nat.le_trans hhalf (Nat.mul_le_mul_left 2 hcount)
  intro x hx y hy'
  obtain ⟨hx1, hx2⟩ := hy x (hs.subset hx)
  obtain ⟨hy1, hy2⟩ := hy y (hs.subset hy')
  have hxl := hsub.subset (hs.subset hx)
  have hyl := hsub.subset (hs.subset hy')
  obtain ⟨hxc, hfc⟩ := pair_eq (hflag x hxl hx2).1 (hflag y hyl hy2).1 (hsame x hx y hy')
  exact (hflag x hxl hx2).2 y hyl hy2 hfc ((hex x hxl hx1).2 y hyl hy1 hxc)

end PosFracSignotopes
