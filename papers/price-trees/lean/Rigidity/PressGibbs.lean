import Rigidity.PressCosts
import Rigidity.PressGradient

/-! A one-sided common quotient estimate. Conditioning the left reference
law on its common class avoids square roots and only requires an atom
bound for that one law. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y]
  {μ a b : X → ℝ} {Q A B D : X → X → Prop}

theorem pressBlock_pos (hμ : ∀ x, 0 ≤ μ x) (hq : Equivalence Q)
    {x : X} (hx : μ x ≠ 0) : 0 < blockMass μ Q x := by
  refine sum_pos' (fun y _ => ?_) ⟨x,mem_univ _,?_⟩
  · split
    · exact hμ _
    exact le_rfl
  simpa [hq.refl] using lt_of_le_of_ne (hμ x) (Ne.symm hx)

theorem pressBlock_nonneg (hμ : ∀ x, 0 ≤ μ x) (Q : X → X → Prop) (x : X) :
    0 ≤ blockMass μ Q x := by
  refine sum_nonneg fun y _ => ?_
  split
  · exact hμ _
  exact le_rfl

theorem pressBlock_mono (hμ : ∀ x, 0 ≤ μ x) (h : ∀ x y, A x y → Q x y) (x : X) :
    blockMass μ A x ≤ blockMass μ Q x := by
  refine sum_le_sum fun y _ => ?_
  by_cases hy : A x y
  · simp [hy,h _ _ hy]
  simp only [ite_eq_right hy]
  split
  · exact hμ _
  exact le_rfl

private theorem pressKraft (hμ : ∀ x, 0 ≤ μ x) (hq : Equivalence Q) (R : X → Prop)
    (h : ∀ u, R u → ∀ v, R v → Q u v) :
    (∑ x, if R x then μ x / blockMass μ Q x else 0) ≤ 1 := by
  by_cases e : ∃ u, R u ∧ μ u ≠ 0
  · obtain ⟨u,hu,hp⟩ := e
    have pos := pressBlock_pos hμ hq hp
    rw [←div_self pos.ne']
    conv_rhs => lhs; unfold blockMass
    conv_rhs => rw [div_eq_mul_inv,sum_mul]; simp only [←div_eq_mul_inv]
    refine sum_le_sum fun x _ => ?_
    by_cases hr : R x
    · have he := h u hu x hr
      rw [ite_eq_left hr,ite_eq_left he,blockMassEq μ Q hq he]
    rw [ite_eq_right hr]
    exact div_nonneg (by split; exact hμ _; exact le_rfl) pos.le
  push Not at e
  have eq (x) : (if R x then μ x / blockMass μ Q x else 0) = 0 := by
    split
    next h => simp [e x h]
    rfl
  simp [eq]

def pressMixed (ν : Y → ℝ) (R : X → Y → Prop) (x : X) :=
  ∑ y, if R x y then ν y else 0

theorem pressLogBound (hμ : ∀ x, 0 ≤ μ x) (hq : Equivalence Q)
    (R : X → Y → Prop) {ν : Y → ℝ} (hν : ∀ y, 0 ≤ ν y)
    (h : ∀ y u, R u y → ∀ v, R v y → Q u v)
    (hp : ∀ x, μ x ≠ 0 → 0 < pressMixed ν R x) :
    (∑ x, μ x) - (∑ y, ν y) ≤
      ∑ x, μ x * (log (blockMass μ Q x) - log (pressMixed ν R x)) := by
  have g : ∑ x, μ x / blockMass μ Q x * pressMixed ν R x ≤ ∑ y, ν y := by
    simp only [pressMixed,mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun y _ => ?_
    have t := mul_le_of_le_one_left (hν y) (pressKraft hμ hq (fun x => R x y) (h y))
    simpa [sum_mul,mul_ite,ite_mul] using t
  apply le_trans (sub_le_sub_left g _)
  rw [←sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : μ x = 0
  · simp [hx]
  have p := pressBlock_pos hμ hq hx
  have le := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (hp x hx) p)) (hμ x)
  rw [log_div (hp _ hx).ne' p.ne', mul_sub,mul_sub,←mul_div_assoc,mul_one] at le
  rw [div_mul_eq_mul_div]
  linarith

def pressKL (μ a : X → ℝ) (Q : X → X → Prop) :=
  ∑ x, μ x * (log (blockMass μ Q x) - log (blockMass a Q x))

theorem pressKL_nonneg (hμ : μ ∈ probVectors X) (ha : a ∈ probVectors X)
    (hq : Equivalence Q) (hp : ∀ x, μ x ≠ 0 → 0 < blockMass a Q x) :
    0 ≤ pressKL μ a Q := by
  have h := pressLogBound hμ.1 hq Q ha.1
    (fun y u hu v hv => hq.trans hu (hq.symm hv)) hp
  rw [hμ.2,ha.2,sub_self] at h
  exact h


theorem pressGibbsEvent (hμ : μ ∈ probVectors X) (hq : Equivalence Q)
    (R : X → Y → Prop) {ν : Y → ℝ} (hν : ∀ y, 0 ≤ ν y) (ht : ∑ y, ν y ≤ 1)
    (h : ∀ y u, R u y → ∀ v, R v y → Q u v)
    (hp : ∀ x, μ x ≠ 0 → 0 < pressMixed ν R x)
    (o : X) (E : ℝ) (he : ∀ y u, R u y → (R o y ↔ Q o u)) :
    pressG E * pressMixed ν R o ≤
      (7/5) * (∑ x, μ x * (log (blockMass μ Q x) - log (pressMixed ν R x)))
         + E * blockMass μ Q o := by
  let d := exp (-(E/(7/5)))
  let w : Y → ℝ := fun y => (if R o y then d else 1) * ν y
  have dp : 0 < d := exp_pos _
  have hw (y) : 0 ≤ w y := mul_nonneg (by split; exact dp.le; exact zero_le_one) (hν _)
  have tw : ∑ y, w y = (∑ y, ν y) - (1-d)*pressMixed ν R o := by
    rw [pressMixed,mul_sum,←sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    unfold w
    split <;> ring
  have ew (x) : pressMixed w R x = (if Q o x then d else 1)*pressMixed ν R x := by
    rw [pressMixed,pressMixed,mul_sum]
    refine sum_congr rfl fun y _ => ?_
    by_cases e : R x y
    · simp [e,w,he y x e]
    simp [e]
  have pw (x) (hx : μ x ≠ 0) : 0 < pressMixed w R x := by
    rw [ew]
    exact mul_pos (by split; exact dp; exact zero_lt_one) (hp _ hx)
  have eq (x) : μ x * (log (blockMass μ Q x) - log (pressMixed w R x)) =
      μ x * (log (blockMass μ Q x) - log (pressMixed ν R x)) +
        (E/(7/5))*(if Q o x then μ x else 0) := by
    by_cases hx : μ x = 0
    · simp [hx]
    rw [ew,log_mul (by split; exact dp.ne'; exact one_ne_zero) (hp x hx).ne']
    split <;> simp [d]
    ring
  have h' := pressLogBound hμ.1 hq R hw h pw
  simp only [eq,sum_add_distrib,←mul_sum,hμ.2,tw] at h'
  change 1 - ((∑ y, ν y) - (1-d)*pressMixed ν R o) ≤
    (∑ x, μ x * (log (blockMass μ Q x) - log (pressMixed ν R x))) +
      E/(7/5)*blockMass μ Q o at h'
  change 7/5*(1-d)*_ ≤ _
  linarith

def pressCouple (a b : X → ℝ) (D : X → X → Prop) (ρ : X → X) (y : X × X) :=
  b y.1 * (blockMass a D (ρ y.1))⁻¹ * (if D (ρ y.1) y.2 then a y.2 else 0)

theorem pressCouple_nonneg (ha : a ∈ probVectors X) (hb : b ∈ probVectors X)
    (D : X → X → Prop) (ρ : X → X) (y : X × X) :
    0 ≤ pressCouple a b D ρ y :=
  mul_nonneg (mul_nonneg (hb.1 _) (inv_nonneg.mpr (pressBlock_nonneg ha.1 _ _)))
    (by split; exact ha.1 _; exact le_rfl)

theorem pressCouple_total (a : X → ℝ) (hb : b ∈ probVectors X)
    (D : X → X → Prop) (ρ : X → X) :
    ∑ y, pressCouple a b D ρ y ≤ 1 := by
  rw [Fintype.sum_prod_type,←hb.2]
  refine sum_le_sum fun z _ => ?_
  unfold pressCouple
  simp only [←mul_sum]
  change b z * (blockMass a D (ρ z))⁻¹ * blockMass a D (ρ z) ≤ b z
  rcases eq_or_ne (blockMass a D (ρ z)) 0 with e|e
  · simp [e,hb.1]
  rw [mul_assoc,inv_mul_cancel₀ e,mul_one]

def pressCross (B A : X → X → Prop) (x : X) (y : X × X) := B x y.1 ∧ A x y.2

theorem pressCouple_value (a b : X → ℝ)
    (hd : Equivalence D) (hA : ∀ x y, A x y → D x y)
    (ρ : X → X) (x : X) (hx : ∀ z, B x z → D x (ρ z)) :
    pressMixed (pressCouple a b D ρ) (pressCross B A) x =
    blockMass b B x * (blockMass a D x)⁻¹ * blockMass a A x := by
  rw [pressMixed,Fintype.sum_prod_type]
  conv_rhs => lhs; lhs; unfold blockMass
  rw [sum_mul,sum_mul]
  refine sum_congr rfl fun z _ => ?_
  conv_rhs => rhs; unfold blockMass
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases e : B x z ∧ A x y
  · have h := hd.trans (hd.symm (hx z e.1)) (hA _ _ e.2)
    simp [pressCross,pressCouple,h,e.1,e.2,blockMassEq a D hd (hx z e.1)]
  simp only [pressCross]
  rcases not_and_or.mp e with n|n <;> simp [n]


/-- Only the first reference law needs a common-class atom estimate.
The second partition has to refine the common class only on the actual
support augmented by the distinguished zero letter. -/
theorem pressGibbs_common (hμ : μ ∈ probVectors X)
    (ha : a ∈ probVectors X) (hb : b ∈ probVectors X)
    (hA : Equivalence A) (hB : Equivalence B) (hD : Equivalence D)
    (pa : ∀ x, μ x ≠ 0 → 0 < blockMass a A x)
    (pb : ∀ x, μ x ≠ 0 → 0 < blockMass b B x)
    (o : X) (E : ℝ)
    (hAD : ∀ x y, A x y → D x y)
    (hBD : ∀ x, μ x ≠ 0 ∨ x = o → ∀ y, μ y ≠ 0 ∨ y = o → B x y → D x y) :
    pressG E * (blockMass a A o * blockMass b B o / blockMass a D o) ≤
    (7/5) * (pressKL μ a A + pressKL μ b B +
      (partitionEntropy μ A + partitionEntropy μ B - partitionEntropy μ D -
        partitionEntropy μ (joint A B))) + E * blockMass μ (joint A B) o := by
  have r (z) : ∃ u, ∀ x, μ x ≠ 0 ∨ x = o → B x z → D x u := by
    by_cases h : ∃ u, (μ u ≠ 0 ∨ u = o) ∧ B u z
    · obtain ⟨u,hu,hz⟩ := h
      exact ⟨u,fun x hx e => hBD x hx u hu (hB.trans e (hB.symm hz))⟩
    exact ⟨o,fun x hx e => (h ⟨x,hx,e⟩).elim⟩
  choose ρ hρ using r
  let ν := pressCouple a b D ρ
  let R := pressCross B A
  have hq := jointEquiv A B hA hB
  have eq (x) (hx : μ x ≠ 0 ∨ x = o) :
      pressMixed ν R x = blockMass b B x * (blockMass a D x)⁻¹ * blockMass a A x :=
    pressCouple_value a b hD hAD ρ x (fun z hz => hρ z x hx hz)
  have pd (x) (hx : μ x ≠ 0) := (pa x hx).trans_le (pressBlock_mono ha.1 hAD x)
  have hp (x) (hx : μ x ≠ 0) : 0 < pressMixed ν R x := by
    rw [eq _ (Or.inl hx)]
    exact mul_pos (mul_pos (pb _ hx) (inv_pos.mpr (pd _ hx))) (pa _ hx)
  have g := pressGibbsEvent hμ hq R (pressCouple_nonneg ha hb D ρ)
    (pressCouple_total a hb D ρ)
    (fun _ _ h _ e => ⟨hA.trans h.2 (hA.symm e.2),hB.trans h.1 (hB.symm e.1)⟩)
    hp o E (fun _ _ h =>
      ⟨fun e => ⟨hA.trans e.2 (hA.symm h.2),hB.trans e.1 (hB.symm h.1)⟩,
       fun e => ⟨hB.trans e.2 h.1,hA.trans e.1 h.2⟩⟩)
  rw [eq _ (Or.inr rfl),mul_right_comm,mul_comm (blockMass b B o),←div_eq_mul_inv] at g
  apply g.trans
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans (le_add_of_nonneg_right (pressKL_nonneg hμ ha hD pd))
  unfold pressKL partitionEntropy
  simp only [←sum_add_distrib,←sum_neg_distrib,←sum_sub_distrib]
  refine le_of_eq (sum_congr rfl fun x _ => ?_)
  by_cases hx : μ x = 0
  · simp [hx]
  rw [eq _ (Or.inl hx),log_mul (mul_pos (pb _ hx)
    (inv_pos.mpr (pd _ hx))).ne' (pa _ hx).ne',
    log_mul (pb _ hx).ne' (inv_pos.mpr (pd _ hx)).ne',log_inv]
  ring

end
end Rigidity
