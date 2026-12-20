import RepresentationProgression

namespace Representation
open Finset Real Filter Spread Spread.Binary ShiftGap ShiftGap.Rankin ShiftGap.Orders PairBound
open scoped Classical
noncomputable section
variable {q r m k j B D L n a b R T X : ℕ} {δ η ε C : ℝ} {S : Finset ℕ} {w : List ℕ}

/-! The limiting local law is independent of the tolerance. A comparison
on a common progression gives a uniform bound in n and in k. -/

lemma enlarge (h : cycle B T) (le : D ≤ B) : cycle D T :=
  ⟨h.1,fun q pr odd l => h.2 q pr odd (l.trans le)⟩

lemma monotone_model (h : cycle B T) (g : cycle D L) (le : D ≤ B) (k n : ℕ) :
    model B T k n ≤ model D L k n := by
  rw [independent g (enlarge h le),model_eq,model_eq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro w _
  by_cases ok : safe B n w
  · have e : safe D n w := fun p hp odd l => ok p hp odd (l.trans le)
    rw [yes ok,yes e]
  rw [no ok]
  exact nn _

lemma limit_upper (h : cycle B T) (k n : ℕ) :
    limitModel k n ≤ model B T k n := by
  unfold limitModel
  refine csInf_le ⟨0,?_⟩ ⟨B,T,h,rfl⟩
  rintro _ ⟨D,L,g,rfl⟩
  exact (model_range g.1 D k n).1

lemma standard_rate (t : Tail r B δ) (many : r ≤ m) (dp : 0 < δ)
    (per : cycle B T) : globalCount (deviate B T (m+1) δ) (2/3) := by
  rw [show (2:ℝ)/3 = 423/709+(2/3-423/709) by ring]
  exact deviations t many dp per (by norm_num)

lemma compare_models (t : Tail r B δ) (v : Tail r D δ) (many : r ≤ m) (dp : 0 < δ)
    (per : cycle B T) (g : cycle D L) (odd : Odd n) :
    model B T (m+1) n - model D L (m+1) n ≤ 24*δ := by
  let a := 2*(modulus B * modulus D)
  have ap : 0 < a := Nat.mul_pos (by decide) (Nat.mul_pos (modulus_pos B) (modulus_pos D))
  obtain ⟨i,both⟩ := escapes (count_union (standard_rate t many dp per)
    (standard_rate v many dp g)) n ap
  have op : Odd (n+a*i) := odd.add_even ((even_two.mul_right _).mul_right _)
  have h : |actual (m+1) (n+a*i)-model B T (m+1) (n+a*i)| ≤ 12*δ :=
    le_of_not_gt fun z => both (.inl ⟨op,z⟩)
  have j : |actual (m+1) (n+a*i)-model D L (m+1) (n+a*i)| ≤ 12*δ :=
    le_of_not_gt fun z => both (.inr ⟨op,z⟩)
  rw [model_repeat (show modulus B ∣ a from dvd_mul_of_dvd_right (dvd_mul_right ..) _) n i,
      model_repeat (show modulus D ∣ a from dvd_mul_of_dvd_right (dvd_mul_left ..) _) n i]
  linarith [(abs_sub_le_iff.mp h).2,(abs_sub_le_iff.mp j).1]

theorem tail_error (all : ∀ b ≥ D, Tail r b δ) (many : r ≤ m)
    (dp : 0 < δ) (le : D ≤ B) (per : cycle B T) (odd : Odd n) :
    |model B T (m+1) n - limitModel (m+1) n| ≤ 24*δ := by
  rw [abs_of_nonneg (sub_nonneg.mpr (limit_upper per _ _)),sub_le_comm]
  unfold limitModel
  refine le_csInf ⟨_,B,T,per,rfl⟩ ?_
  rintro _ ⟨b,u,g,rfl⟩
  by_cases ge : D ≤ b
  · linarith only [compare_models (all B le) (all b ge) many dp per g odd]
  linarith only [monotone_model per g (by omega) (m+1) n,dp]

end
end Representation
