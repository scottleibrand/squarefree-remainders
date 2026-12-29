import Rigidity.SpectralCompute

namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {T : Bool → C(X,X)} {r : Bool → C(X,ℝ)}
  {s d b : ℝ}

def spectralEnvelope (T : Bool → C(X,X)) (r : Bool → C(X,ℝ)) (s : ℝ) (f : C(X,ℝ)) :=
  sSup (Set.range (fun x => spectralStep T r s f x / f x))

variable [CompactSpace X] [Nonempty X]

theorem spectral_max (T : Bool → C(X,X)) (hr : ∀ i x, 5/2 ≤ r i x) (s : ℝ) (n : ℕ) :
    (∃ x, spectralMax T r s n = spectralPower T r s n x) ∧
      ∀ x, spectralPower T r s n x ≤ spectralMax T r s n := by
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (spectral_power_cont T hr s n).continuousOn
  have he : IsGreatest (Set.range (spectralPower T r s n)) (spectralPower T r s n x) :=
    ⟨⟨x,rfl⟩,by rintro _ ⟨y,rfl⟩; exact hx (Set.mem_univ y)⟩
  rw [spectralMax,he.csSup_eq]
  exact ⟨⟨x,rfl⟩,fun y => hx (Set.mem_univ y)⟩

theorem spectral_price (T : Bool → C(X,X)) (hr : ∀ i x, 5/2 ≤ r i x) (s : ℝ)
    {f : C(X,ℝ)} (hf : ∀ x, 0 < f x) :
    (∃ x, spectralEnvelope T r s f = spectralStep T r s f x / f x) ∧
      ∀ x, spectralStep T r s f x ≤ spectralEnvelope T r s f * f x := by
  let g := fun x => spectralStep T r s f x / f x
  have hc : Continuous g :=
    (spectral_step_cont hr f.continuous).div f.continuous fun x => (hf x).ne'
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  have he : IsGreatest (Set.range g) (g x) :=
    ⟨⟨x,rfl⟩,by rintro _ ⟨y,rfl⟩; exact hx (Set.mem_univ y)⟩
  have eq : spectralEnvelope T r s f = g x := he.csSup_eq
  rw [eq]
  exact ⟨⟨x,rfl⟩,fun y => (div_le_iff₀ (hf y)).mp (hx (Set.mem_univ y))⟩

omit [CompactSpace X] in
theorem spectral_rate_pos (hr : ∀ i x, 5/2 ≤ r i x)
    {f : C(X,ℝ)} (hf : ∀ x, 0 < f x) (h : ∀ x, spectralStep T r s f x ≤ b*f x) :
    0 < b := by
  let x := Classical.arbitrary X
  exact pos_of_mul_pos_left ((spectral_step_pos hr hf x).trans_le (h x)) (hf x).le

omit [CompactSpace X] in
theorem spectral_upper (hr : ∀ i x, 5/2 ≤ r i x)
    {f : C(X,ℝ)} (hf : ∀ x, 0 < f x) (h : ∀ x, spectralStep T r s f x ≤ b*f x) :
    spectralDual T r s ≤ b := by
  refine csInf_le ⟨0,?_⟩ ⟨f,hf,h⟩
  rintro _ ⟨g,hg,hb⟩
  exact (spectral_rate_pos hr hg hb).le

theorem spectral_lower (hr : ∀ i x, 5/2 ≤ r i x)
    (h : ∀ b' : ℝ, ∀ f : C(X,ℝ), (∀ x, 0 < f x) →
      (∀ x, spectralStep T r s f x ≤ b'*f x) → b ≤ b') :
    b ≤ spectralDual T r s := by
  let f := ContinuousMap.const X (1:ℝ)
  have hf : ∀ x, 0 < f x := fun _ => zero_lt_one
  refine le_csInf ⟨_,f,hf,(spectral_price T hr s hf).2⟩ ?_
  rintro y ⟨g,hg,hy⟩
  exact h y g hg hy

theorem spectral_collatz (T : Bool → C(X,X)) (hr : ∀ i x, 5/2 ≤ r i x) (s : ℝ) :
    spectralDual T r s = sInf {z | ∃ f : C(X,ℝ), (∀ x, 0 < f x) ∧ z = spectralEnvelope T r s f} := by
  let f := ContinuousMap.const X (1:ℝ)
  have hf : ∀ x, 0 < f x := fun _ => zero_lt_one
  apply le_antisymm
  · refine le_csInf ⟨_,f,hf,rfl⟩ ?_
    rintro y ⟨g,hg,rfl⟩
    exact spectral_upper hr hg (spectral_price T hr s hg).2
  refine spectral_lower hr fun b g hg hb => ?_
  have hp {f : C(X,ℝ)} (h : ∀ x, 0 < f x) : 0 < spectralEnvelope T r s f :=
    spectral_rate_pos hr h (spectral_price T hr s h).2
  refine le_trans (csInf_le ⟨0,?_⟩ ⟨g,hg,rfl⟩) ?_
  · rintro _ ⟨y,hy,rfl⟩
    exact (hp hy).le
  obtain ⟨x,hx⟩ := (spectral_price T hr s hg).1
  rw [hx]
  exact (div_le_iff₀ (hg x)).mpr (hb x)


theorem spectral_iterate (hr : ∀ i x, 5/2 ≤ r i x)
    {f : C(X,ℝ)} (hf : ∀ x, 0 < f x) (h : ∀ x, spectralStep T r s f x ≤ b*f x) :
    ∃ C : ℝ, 0 < C ∧ ∀ n x, spectralPower T r s n x ≤ C*b^n := by
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty f.continuous.continuousOn
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty f.continuous.continuousOn
  have hb := spectral_rate_pos hr hf h
  have ht (n : ℕ) (x : X) : f y * spectralPower T r s n x ≤ b^n * f x := by
    induction n generalizing x with
    | zero =>
      rw [spectralPower,mul_one,pow_zero,one_mul]
      exact hy (Set.mem_univ x)
    | succ n ih =>
      rw [pow_succ,mul_assoc]
      apply le_trans _ (mul_le_mul_of_nonneg_left (h x) (pow_nonneg hb.le n))
      simp only [spectralPower,spectralStep,mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [mul_left_comm,mul_left_comm (b^n)]
      exact mul_le_mul_of_nonneg_left (ih _) (rpow_nonneg (by linarith [hr i x]) _)
  refine ⟨f z / f y,div_pos (hf _) (hf _),fun n x => ?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ (hf y),mul_comm,mul_comm (f z)]
  exact (ht n x).trans (mul_le_mul_of_nonneg_left (hz (Set.mem_univ x)) (pow_nonneg hb.le n))

theorem spectral_dual_le_root (T : Bool → C(X,X)) (hr : ∀ i x, 5/2 ≤ r i x)
    (s : ℝ) {n : ℕ} (hn : 0 < n) :
    spectralDual T r s ≤ (spectralMax T r s n)^((n:ℝ)⁻¹) := by
  have hm := spectral_max T hr s n
  have hp : 0 < spectralMax T r s n :=
    (spectral_power_pos T hr s n (Classical.arbitrary X)).trans_le (hm.2 _)
  obtain ⟨f,hf,h⟩ := spectral_trial hr (rpow_pos_of_pos hp ((n:ℝ)⁻¹)) hn
    (T:=T) (s:=s) (by rw [rpow_inv_natCast_pow hp.le hn.ne']; exact hm.2)
  exact spectral_upper hr hf h

end
end Rigidity
