import DefectStop

namespace Defect
open Finset Real Filter
open scoped Classical
noncomputable section
variable {B R n m p : ℕ} {J U S P : Finset ℕ} {Z Y σ ε : ℝ}

def w (σ : ℝ) (p : ℕ) := (1:ℝ)/(p:ℝ)^σ

lemma estimate {W : ℕ} (pos : ∀ p ∈ U, 0 < p) (top : (prodP U:ℝ) ≤ Y)
    (sp : 0 ≤ σ) :
    (W:ℝ)^U.card ≤ Y^σ * ∏ p ∈ U, ((W:ℝ)*w σ p) := by
  have n : 0 < prodP U := prod_pos pos
  have p : 0 < (prodP U:ℝ) := Nat.cast_pos.mpr n
  have b := rpow_le_rpow p.le top sp
  have e : ∏ p ∈ U, w σ p = 1/(prodP U:ℝ)^σ := by
    unfold w prodP
    rw [prod_div_distrib,prod_const_one,Real.finsetProd_rpow U (fun p => (p:ℝ))
      (by intros;positivity),← Nat.cast_prod]
  rw [prod_mul_distrib,prod_const,e]
  exact le_trans (le_of_eq (show (W:ℝ)^U.card = (prodP U:ℝ)^σ *
      ((W:ℝ)^U.card * (1/(prodP U:ℝ)^σ)) by field_simp))
    (mul_le_mul_of_nonneg_right b (by positivity))

lemma allocation (rp : 0 < R) (zp : 1 ≤ Z) (pr : ∀ p ∈ P, p.Prime ∧ (p:ℝ) ≤ Z)
    (S : Finset ℕ) (B : ℕ) (sp : 0 ≤ σ) :
    ((winners P S B R).card:ℝ) ≤
      (Z*√R)^σ * exp ((S.card:ℝ)*∑ p ∈ P, w σ p) := by
  have l := Nat.cast_le (α:=ℝ) |>.mpr (tally rp zp pr S B)
  rw [Nat.cast_sum] at l
  simp only [Nat.cast_pow] at l
  let A := P.powerset.filter (fun U => R ≤ (prodP U)^2 ∧ (prodP U:ℝ) ≤ Z*√R)
  have v : 0 < Z := zero_lt_one.trans_le zp
  have q (U) (h : U ∈ A) := estimate (W:=S.card)
    (fun p hp => (pr p (mem_powerset.mp (mem_filter.mp h).1 hp)).1.pos) (mem_filter.mp h).2.2 sp
  apply (l.trans (sum_le_sum q)).trans
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (sum_le_sum_of_subset_of_nonneg (show A ⊆ P.powerset from filter_subset ..)
    (fun U _ _ => prod_nonneg fun _ _ => by unfold w;positivity)).trans
  rw [←prod_one_add, mul_sum, Real.exp_sum]
  apply prod_le_prod₀ (by intros;unfold w;positivity)
  intro p _
  rw [add_comm]
  exact add_one_le_exp _

lemma tail (sp : 1 < σ) (ep : 0 < ε) :
    ∃ N : ℕ, ∀ P : Finset ℕ, (∀ p ∈ P, N < p) → ∑ p ∈ P, w σ p ≤ ε := by
  have su : Summable (w σ) := Real.summable_one_div_nat_rpow.mpr sp
  have pick : ∀ᶠ F : Finset ℕ in atTop, (∑' q, w σ q)-ε < ∑ q ∈ F, w σ q :=
    (tendsto_order.mp su.hasSum).1 _ (sub_lt_self _ ep)
  obtain ⟨F,h⟩ := pick.exists
  refine ⟨F.sup id,?_⟩
  intro P big
  have dis : Disjoint P F := disjoint_left.mpr fun p hp hf =>
    (big p hp).not_ge (le_sup (f:=id) hf)
  have b := su.sum_le_tsum (P ∪ F) fun p _ => by unfold w;positivity
  rw [sum_union dis] at b
  linarith only [h,b]

#print axioms allocation
#print axioms tail
end
end Defect
