import SlopeSmallLines

/-! Pass from one-dimensional rows to a full layer by deleting one
chosen exponent in all possible ways. Each affordable set of k exponents
and each successful set is counted exactly k times. -/
namespace Slope
open Finset BinaryLayer Spread
open scoped Classical
noncomputable section
variable {R : ℕ → Prop}
namespace SmallRows
variable {h l K n : ℕ} {a δ : ℝ}

lemma count {F : Finset (Finset ℕ)} (sub : F ⊆ layer h (l+1)) :
    ∑ s ∈ layer h l, size (extensions F s) = size F * ((l:ℝ)+1) := by
  have e (s) : size (extensions F s) = ∑ t ∈ F, flag (s ⊆ t) := (flag_sum ..).symm
  simp_rw [e]
  rw [sum_comm]
  refine (sum_congr rfl (g:=fun _ => ((l:ℝ)+1)) ?_).trans (sum_scale ..)
  intro t ht
  obtain ⟨incl,len⟩ := layer_mem.mp (sub ht)
  have u : (layer h l).filter (· ⊆ t) = powersetCard l t := by
    ext s
    rw [mem_filter,layer_mem,mem_powersetCard]
    exact ⟨fun ⟨⟨_,m⟩,st⟩ => ⟨st,m⟩,fun ⟨st,m⟩ => ⟨⟨st.trans incl,m⟩,st⟩⟩
  rw [flag_sum,u,size,card_powersetCard,len,
    Nat.choose_symm_of_eq_add (show l+1=l+1 from rfl),Nat.choose_one_right]
  push_cast
  rfl

lemma cost (big : 2*(l+1) ≤ h) (lo : 2^h ≤ n) :
    size (layer h l) * (h:ℝ) ≤ 4 * size (viable h (l+1) n) * ((l:ℝ)+1) := by
  have floor := plenty (k:=l+1) (c:=2) (by omega : 0 < h) lo (by omega)
  have u : h.choose l * h ≤ 4 * (viable h (l+1) n).card * (l+1) := by
    calc
      _ ≤ h.choose l * (2*(h-l)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2*(h.choose (l+1)*(l+1)) := by rw [Nat.choose_succ_right_eq]; ring
      _ ≤ 2*(2*(viable h (l+1) n).card*(l+1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ floor)
      _ = _ := by ring
  rw [size,layer_card,size]
  exact_mod_cast u

end SmallRows
open SmallRows

/-- A simultaneous lower bound on every small layer. The error term
is independent of the number K of layers under consideration. -/
theorem small_uniform {a δ : ℝ} {h k K n : ℕ} (ap : 0 < a) (al : a ≤ 1)
    (dp : 0 < δ) (kh : 1 ≤ k) (kk : k ≤ K) (big : 2*k ≤ h)
    (dk : (K:ℝ) ≤ δ*h) (odd : Odd n) (lo : 2^h ≤ n) (ok : prepared R a δ h K n) :
    (a - 4*δ) * size (viable h k n) ≤ size (marked R h k n) := by
  cases k with
  | zero => omega
  | succ l =>
    have v : viable h (l+1) n ⊆ layer h (l+1) := filter_subset ..
    have g : marked R h (l+1) n ⊆ layer h (l+1) := (filter_subset ..).trans v
    have sum := sum_le_sum (s:=layer h l)
      (fun s hs => SmallRows.row ap al (by omega : l ≤ K) dk odd ok (s:=s) hs)
    rw [← mul_sum,sum_add_distrib,SmallRows.count v,SmallRows.count g,sum_scale] at sum
    have bill := mul_le_mul_of_nonneg_left (SmallRows.cost big lo) dp.le
    apply le_of_mul_le_mul_right _ (show 0 < (l:ℝ)+1 by positivity)
    linarith only [sum,bill]

theorem small {a δ : ℝ} {h k K n : ℕ} (ap : 0 < a) (al : a ≤ 1)
    (dp : 0 < δ) (kh : 1 ≤ k) (kk : k ≤ K) (big : 4*K ≤ h)
    (dk : (K:ℝ) ≤ δ*h) (odd : Odd n) (lo : 2^h ≤ n) (ok : prepared R a δ h K n) :
    (a - 8*δ*(K+1)) * size (viable h k n) ≤ size (marked R h k n) := by
  refine le_trans ?_ (small_uniform ap al dp kh kk (by omega) dk odd lo ok)
  apply mul_le_mul_of_nonneg_right _ (size_nonneg _)
  linarith only [dp,mul_nonneg dp.le (Nat.cast_nonneg (α:=ℝ) K)]

#print axioms small_uniform
#print axioms small
end
end Slope
