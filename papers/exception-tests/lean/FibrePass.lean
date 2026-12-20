import FibreCut

/-! Transfer a saving on the sample to the density of long runs, preserving every slightly smaller exponent below one sixteenth. -/
namespace ShiftGap.Price.Fibre
open Finset Real Branch Filter Early PairBound
open scoped Classical Topology
noncomputable section

variable {s t u Q A F : Finset ℕ} {n m X T L B q p j a b r d c i k : ℕ} {ε δ β C : ℝ} {S : ℕ → Prop}

lemma weight (r : rich S) (h : globalCount (target S c) β) (lt : β+δ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, mass c L (cutoff L) ≤ C/size L δ := by
  obtain ⟨C,cp,b⟩ := h
  refine ⟨72*C,by positivity,?_⟩
  filter_upwards [incidence r (show 0 < (1-(β+δ))/3 by linarith),
    eventually_ge_atTop 48] with L main big
  have m := main (cutoff L) (inside big) c
  have v := b (2^L) (by positivity) (losses S c L)
    (fun n hn => (mem_Ioc.mp (mem_filter.mp hn).1).2) (fun n hn => (mem_filter.mp hn).2)
  rw [Nat.cast_pow,Nat.cast_ofNat] at v
  change ((losses S c L).card:ℝ) ≤ C*size L β at v
  rw [show 1-3*((1-(β+δ))/3) = δ+β by ring,add,← mul_assoc] at m
  apply (le_div_iff₀ (size_pos ..)).mpr
  apply le_of_mul_le_mul_right _ (size_pos L β)
  exact m.trans ((mul_le_mul_of_nonneg_left v (by norm_num : (0:ℝ) ≤ 72)).trans_eq
    (mul_assoc ..).symm)

lemma shift (h : ∀ᶠ L : ℕ in atTop, α (L+6) ≤ C/size L δ) (cp : 0 < C) :
    decay δ := by
  have e := size_pos 6 δ
  obtain ⟨K,hK⟩ := eventually_atTop.mp h
  refine ⟨C*size 6 δ,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (K+6)] with L low
  have g := hK (L-6) (by omega)
  have w : L-6+6=L := by omega
  rw [w] at g
  apply g.trans_eq
  have a : size L δ = size (L-6) δ * size 6 δ := by
    conv => lhs; rw [← w]
    rw [size,size,size,pow_add,Real.mul_rpow (by positivity) (by positivity)]
  rw [a]
  exact (mul_div_mul_right _ _ e.ne').symm

theorem pass (hc : c.Coprime 36) (r : rich S) (h : globalCount (target S c) β)
    (dp : 0 < δ) (ds : δ < 1/16) (lt : β+δ < 1) : decay δ := by
  obtain ⟨C,cp,m⟩ := weight r h lt
  obtain ⟨K,kp,v⟩ := drop hc dp ds
  apply shift (C:=432*C+K) _ (by positivity)
  filter_upwards [m] with L le
  exact (v L).trans ((add_le_add_left (mul_le_mul_of_nonneg_left le
    (by norm_num : (0:ℝ) ≤ 432)) _).trans_eq (by ring))

end
end ShiftGap.Price.Fibre
