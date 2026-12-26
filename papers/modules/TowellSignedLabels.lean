import TowellRotate

/-! A finite record contains every label as soon as all positive
differences n-h lie below the prime cutoff. -/
namespace TowellSigned
open TowellSignedStatement Finset Filter
open TowellAllStatement (pool)
open scoped Classical Topology
noncomputable section

variable {P : Finset ℕ} {H : Finset ℤ} {h : ℤ} {b c N p t n X T : ℕ} {F : Score}

theorem complete_labels : TowellSignedStatement.complete := by
  intro X n H valid p h
  simp only [observed,mem_filter,mem_product,TowellComparison.pool_mem,
    Int.modEq_iff_dvd,Nat.cast_pow]
  constructor
  · rintro ⟨⟨⟨_,pr,gt⟩,hh⟩,dv⟩
    exact ⟨pr,gt,hh,dv⟩
  rintro ⟨pr,gt,hh,dv⟩
  obtain ⟨pos,cap⟩ := valid h hh
  have px := (Int.le_of_dvd (by omega : 0 < (n:ℤ)-h)
    ((dvd_pow_self (p:ℤ) (by decide : 2 ≠ 0)).trans dv)).trans cap
  exact ⟨⟨⟨by exact_mod_cast px,pr,gt⟩,hh⟩,dv⟩

lemma stable (room : ∀ i < N, allowed X (b+2*i) H) (xt : X ≤ T) (F : Score) :
    sample (pool T) H b N F = sample (pool X) H b N F := by
  apply sum_congr rfl
  intro i hi
  have good := room i (mem_range.mp hi)
  have next : allowed T (b+2*i) H := fun h hh =>
    ⟨(good h hh).1,(good h hh).2.trans (by exact_mod_cast xt)⟩
  congr 1
  ext ⟨p,h⟩
  rw [complete_labels T _ H next,complete_labels X _ H good]

lemma to_all (room : ∀ i < N, allowed X (b+2*i) H) (ok : ∀ s, |F s| ≤ 1) {E : ℝ}
    (step : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p) →
      |sample P H b N F - N * model P H F| ≤ E) :
    |sample (pool X) H b N F - N * expectation H F| ≤ E := by
  apply le_of_tendsto ((tendsto_const_nhds (x:=sample (pool X) H b N F)).sub
    ((signed_limit H F ok).1.const_mul (N:ℝ))).abs
  filter_upwards [eventually_ge_atTop X] with T xt
  have v := step (pool T) (fun _ m => (TowellComparison.pool_mem.mp m).2)
  rw [stable room xt] at v
  exact v

lemma offset_space (valid : allowed X b H) :
    enough (2*X) H ∧ ∀ h ∈ moved (2*X) H, h < b+2*X := by
  have big : enough (2*X) H := by
    intro h hh
    have := (valid _ hh).2
    omega
  refine ⟨big,fun h hh => ?_⟩
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hh
  have := (valid _ hz).1
  have := shift_eq big hz
  omega

lemma moved_size {γ D : ℝ} (gp : 1 < γ) (dp : 0 < D)
    (size : (H.card:ℝ) ≤ D*(Nat.log 2 X:ℝ)^γ) :
    ((moved (2*X) H).card:ℝ) ≤ D*(Nat.log 2 (3*X):ℝ)^γ := by
  exact (Nat.cast_le.mpr card_image_le).trans (size.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity)
      (Nat.cast_le.mpr (Nat.log_mono_right (by omega))) (by linarith)) dp.le))

end
end TowellSigned
