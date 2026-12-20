import PriceSum

/-! A power saving for all odd exceptions is equivalent to exponential growth of the least blocking product. -/
namespace ShiftGap.Price
open Finset Real Branch Filter Early
open scoped Classical Topology
noncomputable section

variable {s Q A F : Finset ℕ} {n m X T L B q j r d : ℕ} {ε δ β C : ℝ}

open PairBound Law.Far


def grows (δ : ℝ) := ∀ᶠ L : ℕ in atTop, size L δ ≤ (least L:ℝ)
def saving := ∃ β : ℝ, β < 1 ∧ globalCount failure β

lemma large (dp : 0 < δ) (K : ℝ) : ∀ᶠ L : ℕ in atTop, K ≤ size L δ :=
  ((tendsto_rpow_atTop dp).comp
    (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num))).eventually
      (eventually_ge_atTop K)

lemma add (L : ℕ) (a b : ℝ) : size L (a+b) = size L a * size L b :=
  Real.rpow_add (by positivity) _ _

lemma twice (L : ℕ) (a : ℝ) : size L (2*a) = size L a ^ 2 := by
  rw [two_mul,add,sq]

lemma necessary (h : decay δ) (small : 2*ε < δ) : grows ε := by
  obtain ⟨C,cp,cl⟩ := h
  filter_upwards [cl,large (sub_pos.mpr small) (2*C)] with L b z
  have pos := Price.pos L
  have pp := size_pos L δ
  have g := (div_le_div_iff₀ (by positivity) pp).mp ((lower L).trans b)
  rw [one_mul,show δ=δ-2*ε+2*ε by ring,add,twice] at g
  have eq := (mul_le_mul_of_nonneg_right z (sq_nonneg (size L ε))).trans g
  have t : size L ε^2 ≤ (least L:ℝ)^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*C by positivity)
    exact eq.trans_eq (by ring)
  exact le_of_sq_le_sq t (by positivity)

lemma sufficient (h : grows δ) (ep : 0 < ε) (small : ε < δ) : decay ε := by
  have dp := ep.trans small
  have sp : 0 < ε/δ := div_pos ep dp
  obtain ⟨C,cp,u⟩ := upper (show 0 < 1-ε/δ by
    linarith [(div_lt_one dp).mpr small]) (by linarith)
  refine ⟨C,cp,?_⟩
  filter_upwards [h] with L xl
  have p := size_pos L ε
  have w := rpow_le_rpow (size_pos L δ).le xl sp.le
  have eq : (size L δ)^(ε/δ) = size L ε := by
    unfold size
    rw [← rpow_mul (by positivity),mul_div_cancel₀ _ dp.ne']
  rw [eq] at w
  have v := u L
  rw [sub_sub_cancel] at v
  exact v.trans (div_le_div_of_nonneg_left cp.le p w)

lemma weaker (h : globalCount failure β) (lt : β ≤ δ) : globalCount failure δ := by
  obtain ⟨C,cp,u⟩ := h
  refine ⟨C,cp,?_⟩
  intro X xp S a b
  exact (u X xp S a b).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ X by exact_mod_cast xp) lt) cp.le)

theorem test :
    saving ↔ ∃ δ : ℝ, 0 < δ ∧ grows δ := by
  constructor
  · rintro ⟨β,bp,h⟩
    let a := max β (2/3)
    have lo : 28/43 < a := lt_of_lt_of_le (by norm_num : (28:ℝ)/43 < 2/3) (le_max_right ..)
    have hi : a < 1 := max_lt bp (by norm_num)
    have b := (criterion lo).mp (weaker h (le_max_left ..))
    exact ⟨(1-a)/3,by linarith,necessary b (by linarith)⟩
  rintro ⟨δ,dp,h⟩
  let e := min (δ/2) (1/3)
  have high : e ≤ 1/3 := min_le_right ..
  have sp : e < δ := (min_le_left ..).trans_lt (by linarith)
  have ep : 0 < e := lt_min (by linarith) (by norm_num)
  refine ⟨1-e,by linarith,(criterion (by linarith : (28:ℝ)/43 < 1-e)).mpr ?_⟩
  rw [sub_sub_cancel]
  exact sufficient h ep sp

end
end ShiftGap.Price
