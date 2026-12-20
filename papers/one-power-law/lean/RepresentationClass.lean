import RepresentationCeiling

namespace Representation
open Finset Real Filter Spread Spread.Binary ShiftGap ShiftGap.Rankin ShiftGap.Orders PairBound
open scoped Classical
noncomputable section
variable {q r m k j B D L n a b R T X : ℕ} {δ η ε C : ℝ} {S : Finset ℕ} {w : List ℕ}

/-! A low progression for every positive k. The high side uses
the representation theorem and retains its exceptional set. -/
open scoped Topology

lemma class_mean (C : ℝ) (D : ℕ) (ep : 0 < ε) :
    ∃ B ≥ D, |C*expected B - C*(8/π^2)| < ε := by
  obtain ⟨B,le,near⟩ := ((eventually_ge_atTop D).and
    (Metric.tendsto_nhds.mp (expected_limit.const_mul C) ε ep)).exists
  exact ⟨B,le,by rwa [Real.dist_eq] at near⟩

theorem low_class (per : cycle D L) (kp : 0 < k) (odd : Odd a) :
    lowOn k (modulus D) a ((model D L k a / expected D)*(8/π^2)) := by
  intro η hp
  have dp : 0 < η/2 := by positivity
  obtain ⟨B,le,near⟩ := class_mean (model D L k a / expected D) D dp
  obtain ⟨b,bo,congr,low⟩ := (normalized_band le odd per (common_cycle B) k).1
  obtain ⟨N,up⟩ := pointwise_upper (common_cycle B) kp dp
  have mp := modulus_pos B
  have dv : modulus D ∣ 2*modulus B := dvd_mul_of_dvd_right (modulus_dvd le) _
  have c : b + 2*modulus B*N ≡ b [MOD modulus D] := by
    symm
    rw [Nat.modEq_iff_dvd' (Nat.le_add_right ..),Nat.add_sub_cancel_left]
    exact dvd_mul_of_dvd_left dv _
  refine ⟨_,modulus B,bo.add_even ((even_two.mul_right _).mul_right _),mp,
    modulus_dvd le,c.trans congr,fun j => ?_⟩
  rw [add_assoc,← Nat.mul_add]
  have gt : N ≤ b+2*modulus B*(N+j) :=
    (Nat.le_add_right N j).trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans
      (Nat.le_add_left ..))
  refine (up _ gt).trans ?_
  rw [← model_repeat (dvd_mul_left (modulus B) 2)]
  linarith only [low,(abs_lt.mp near).2]

lemma negligible_mono {f g : ℕ → Prop} (hf : negligible f)
    (s : ∀ n, g n → f n) : negligible g := by
  intro ε ep
  obtain ⟨C,cp,c⟩ := hf ε ep
  exact ⟨C,cp,fun X xp => le_trans (Nat.cast_le.mpr (card_le_card
    (fun n hn => mem_filter.mpr ⟨(mem_filter.mp hn).1,s n (mem_filter.mp hn).2⟩))) (c X xp)⟩

theorem high_classes : ∃ K : ℕ, 0 < K ∧ ∀ k ≥ K, ∀ D L : ℕ, cycle D L →
    ∀ a : ℕ, Odd a → highOn k (modulus D) a ((model D L k a / expected D)*(8/π^2)) := by
  obtain ⟨K,pk,est⟩ := answer.2
  refine ⟨K,pk,?_⟩
  intro k big D L per a odd η hp
  have dp : 0 < η/2 := by positivity
  obtain ⟨J,j⟩ := est k big _ dp
  obtain ⟨B,h,near⟩ := class_mean (model D L k a / expected D) (max D J) dp
  have le := (le_max_left ..).trans h
  obtain ⟨b,bo,congr,up⟩ := (normalized_band le odd per (common_cycle B) k).2
  refine ⟨b,modulus B,bo,modulus_pos B,modulus_dvd le,congr,
    negligible_mono (j B ((le_max_right ..).trans h) _ (common_cycle B)) ?_⟩
  rintro n ⟨nb,lo⟩
  have op : Odd n := Nat.odd_iff.mpr
    (Eq.trans (Nat.ModEq.of_dvd (dvd_mul_right ..) nb : n ≡ b [MOD 2]) (Nat.odd_iff.mp bo))
  refine ⟨op,?_⟩
  rw [periodic (Nat.ModEq.of_dvd (dvd_mul_left ..) nb)]
  exact lt_of_lt_of_le (by linarith only [up,(abs_lt.mp near).1,lo]) (neg_le_abs _)

end
end Representation
