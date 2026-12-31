import AiryParameters

/-! The generalized spectral theorem and the original slowly changing case
in terms of physical charges, variances and separate marginal laws. -/
noncomputable section
open Real Set MeasureTheory
namespace AiryODE
variable {X : Type*} [MeasurableSpace X] {ρ : Measure ℝ}
  [ρ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ρ]
  {m : Model ρ X} {α A u v M V τ T K : ℝ}

namespace Jump

def tv (j : ℕ → Jump m α A u v M) (n : ℕ) :=
  ∑ i ∈ Finset.range (n-1),
    |dilation (j (i+1)).a (j (i+1)).d - dilation (j i).a (j i).d|

def exponent (j : ℕ → Jump m α A u v M) (n : ℕ) (H : ℝ) :=
  (∑ i ∈ Finset.range n, (-z)*root3 ((j i).a * (j i).d^2/2))/H^2

def bounds (ha : 0 < α) (hu : 0 < u) (I J : Region) (τ C : ℝ)
    {H : ℝ} (hH : 0 < H) (j : ℕ → Jump m α A u v M) (n : ℕ) : Prop :=
  let e := fun i => (j i).entry ha hu
  let U := Entry.operator e (inv_pos.mpr hH) n
  let B := Entry.pairing e H⁻¹ n I J
  0 < ‖U‖ ∧ |log ‖U‖ + exponent j n H| ≤ C ∧
    (τ*H^2 ≤ n → 0 < B ∧ |log B - log H + exponent j n H| ≤ C)
end Jump

/-- Bounded error, with no regularity of the laws beyond the moments in
Jump. The total variation is only on the dilation (2d/a)^(1/3). -/
theorem spectral (m : Model ρ X) (ha : 0 < α) (haA : α ≤ A)
    (hu : 0 < u) (huv : u ≤ v) (hm : 0 ≤ M) (hv : 0 ≤ V)
    (I J : Region) (ht : 0 < τ) (hT : 0 ≤ T) :
    ∃ C H₀ : ℝ, 0 < C ∧ 0 < H₀ ∧
    ∀ {H : ℝ} (hH : 0 < H) (_ : H₀ ≤ H) (j : ℕ → Jump m α A u v M) (n : ℕ),
      n ≤ T*H^3 → Jump.tv j n ≤ V → Jump.bounds ha hu I J τ C hH j n := by
  have ap := ha.trans_le haA
  obtain ⟨C,D,N,hc,hd,hn,q⟩ := marginal_log m (dilation_pos ap hu)
    (dilation_mono ha haA hu huv) ap hm ha hv I J ht
  refine ⟨C+D*T,N,by positivity,hn,?_⟩
  intro H hH hN j n time var
  have t := (div_le_iff₀ (by positivity : 0 < H^3)).mpr time
  have a : C+D*(n/H^3) ≤ C+D*T := add_le_add le_rfl (mul_le_mul_of_nonneg_left t hd.le)
  have w := q hH hN (fun i => (j i).entry ha hu) n (fun i _ => (j i).variance.1) var
  exact ⟨w.1,w.2.1.trans a,fun h => ⟨(w.2.2 h).1,(w.2.2 h).2.trans a⟩⟩

/-- The earlier simultaneous O(H⁻³) bounds on successive changes in a and d
suffice. The constants remain uniform in the array, its length and H. -/
theorem slow_spectral (m : Model ρ X) (ha : 0 < α) (haA : α ≤ A)
    (hu : 0 < u) (huv : u ≤ v) (hm : 0 ≤ M) (hk : 0 ≤ K)
    (I J : Region) (ht : 0 < τ) (hT : 0 ≤ T) :
    ∃ C H₀ : ℝ, 0 < C ∧ 0 < H₀ ∧
    ∀ {H : ℝ} (hH : 0 < H) (_ : H₀ ≤ H) (j : ℕ → Jump m α A u v M) (n : ℕ),
      n ≤ T*H^3 → Jump.slow j n (K/H^3) → Jump.bounds ha hu I J τ C hH j n := by
  have a := speedCost_pos ha (hu.trans_le huv) (dilation_pos (ha.trans_le haA) hu)
  obtain ⟨C,N,hc,hn,q⟩ := spectral m ha haA hu huv hm
    (show 0 ≤ speedCost α v (dilation A u)*K*T by positivity) I J ht hT
  refine ⟨C,N,hc,hn,?_⟩
  intro H hH hN j n time speed
  exact q hH hN j n time (Jump.slow_variation ha hu haA huv j n hH hk
    ((div_le_iff₀ (by positivity : 0 < H^3)).mpr time) speed)

#print axioms spectral
#print axioms slow_spectral
end AiryODE
