import SpreadLaw

/-! Additive convolution preserves the multiplicative symmetries of a
law, and cannot increase the maximum mass modulo p. -/
namespace Spread
open Finset
open scoped Classical Pointwise
noncomputable section
variable {R : Type*} [CommRing R] [Fintype R]
  {f g : R → ℝ} {H : Finset R} {N K : ℝ}

def invariant (H : Finset R) (f : R → ℝ) := ∀ a ∈ H, ∀ x, f (a*x) = f x

lemma invariant.mix (hf : invariant H f) (hg : invariant H g)
    (unit : ∀ a ∈ H, IsUnit a) : invariant H (Spread.mix f g) := by
  intro a ha z
  symm
  obtain ⟨u,rfl⟩ := unit a ha
  apply Fintype.sum_equiv (Units.mulLeft u)
  intro x
  change f x * g (z-x) = f (↑u*x)*g (↑u*z - ↑u*x)
  rw [hf _ ha,← mul_sub,hg _ ha]

lemma invariant.walk (hf : invariant H f) (unit : ∀ a ∈ H, IsUnit a)
    {m : ℕ} (mp : 0 < m) : invariant H (Spread.walk f m) := by
  induction m, mp using Nat.le_induction with
  | base => rwa [walk_one]
  | succ m _ ih => exact hf.mix ih unit

def heavy (f : R → ℝ) (u : ℝ) := univ.filter (fun x => u ≤ f x)
omit [CommRing R] in
lemma heavy_mem {x : R} {u : ℝ} : x ∈ heavy f u ↔ u ≤ f x := by simp [heavy]

lemma invariant.heavy {u : ℝ} (h : invariant H f) (a : R) (ha : a ∈ H) :
    scale a (Spread.heavy f u) ⊆ Spread.heavy f u := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  rw [heavy_mem,h _ ha]
  exact heavy_mem.mp hy

omit [CommRing R] in
lemma heavy_cost {T : Finset R} {u : ℝ} (h : T ⊆ heavy f u) :
    size T * u ≤ ∑ x ∈ T, f x := by
  rw [← sum_scale]
  exact sum_le_sum (fun _ hx => heavy_mem.mp (h hx))

omit [CommRing R] in
lemma heavy_size (kp : 0 < K) (np : 0 < N) (h : Prob f) :
    size (heavy f (1/(K*N))) ≤ K*N := by
  have le := (heavy_cost (f:=f) (u:=1/(K*N)) (Subset.refl _)).trans (h.part _)
  field_simp at le
  exact le

variable {p : ℕ} [Fact p.Prime] {w v : Sq p → ℝ} {t : ℝ}

def fibre (w : Sq p → ℝ) (r : ZMod p) := ∑ z with red p z = r, w z

lemma fibre_shift (v : Sq p → ℝ) (x : Sq p) (r : ZMod p) :
    ∑ z with red p z = r, v (z-x) = fibre v (r-red p x) := by
  rw [fibre,sum_filter,sum_filter]
  apply Fintype.sum_equiv (Equiv.subRight x)
  intro z
  change _ = if red p (z-x) = r-red p x then v (z-x) else 0
  rw [map_sub]
  simp

lemma fibre_mix (hw : Prob w) (hi : ∀ r, fibre v r ≤ t) (r : ZMod p) :
    fibre (mix w v) r ≤ t := by
  unfold fibre mix
  rw [sum_comm]
  calc
    _ ≤ ∑ x, w x * t := by
      apply sum_le_sum
      intro x _
      rw [← mul_sum,fibre_shift]
      exact mul_le_mul_of_nonneg_left (hi _) (hw.pos _)
    _ = _ := by rw [← sum_mul,hw.mass,one_mul]

lemma fibre_walk (hw : Prob w) (hi : ∀ r, fibre w r ≤ t) {m : ℕ} (mp : 0 < m) :
    ∀ r, fibre (walk w m) r ≤ t := by
  induction m, mp using Nat.le_induction with
  | base => rwa [walk_one]
  | succ m _ ih => exact fibre_mix hw ih

lemma fibre_cap (hw : Prob w) (hi : ∀ r, fibre w r ≤ t) (z : Sq p) : w z ≤ t := by
  exact (single_le_sum (f:=w) (fun _ _ => hw.pos _)
    (mem_filter.mpr ⟨mem_univ z,rfl⟩ : z ∈ univ.filter (fun y => red p y = red p z))).trans
    (hi _)

lemma heavy_fibre (kp : 0 < K) (np : 0 < N) (hw : Prob w)
    (hi : ∀ r, fibre w r ≤ 1/t) (r : ZMod p) :
    size ((heavy w (1/(K*N))).filter (fun y => red p y = r)) ≤ K*N/t := by
  let U := (heavy w (1/(K*N))).filter (fun y => red p y = r)
  have le : size U * (1/(K*N)) ≤ 1/t := (heavy_cost (filter_subset _ _)).trans
    ((sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ _))
      (fun _ _ _ => hw.pos _)).trans (hi r))
  rwa [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),div_mul_eq_mul_div,one_mul] at le

end
end Spread
