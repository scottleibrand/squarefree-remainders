import ProbeHits

/-! One error estimate for every short list of even shifts in a binary band.
At the bottom end equality with the largest shift is harmless. -/
namespace Probe
open Finset Filter Real
open TowellAllStatement (pool)
open TowellStatement (sample observed)
open scoped Classical Topology
noncomputable section
variable {P S : Finset ℕ} {n s W K L X k i b N : ℕ} {ε β C γ : ℝ}

def valid (S : Finset ℕ) (L : ℕ) :=
  S.card ≤ L ∧ ∀ a ∈ S, a ≤ 2^L ∧ Even a

def governs (C β : ℝ) (X : ℕ) :=
  ∀ L : ℕ, 1 ≤ L → 2^(L+1) ≤ X → ∀ S, valid S L →
    |band (blocked S) L - (2:ℝ)^(L-1)*risk (pool X) S| ≤ C*(X:ℝ)^β

theorem uniform (ep : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, governs C (28/43+ε) X := by
  obtain ⟨γ,gp,h⟩ := TowellStatement.result ε ep
  obtain ⟨C,cp,step⟩ := h 1 (by norm_num)
  refine ⟨C,cp,?_⟩
  filter_upwards [step] with X law
  intro L lp top S v
  have x : L+1 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide) top
  have sz : (S.card:ℝ) ≤ 1*(Nat.log 2 X:ℝ)^γ := by
    rw [one_mul]
    have t : (1:ℝ) ≤ Nat.log 2 X := by exact_mod_cast (show 1 ≤ Nat.log 2 X by omega)
    exact (Nat.cast_le.mpr (v.1.trans ((Nat.le_succ L).trans x))).trans
      ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le t gp.le))
  have odd : Odd (2^L+1) := by simpa using odd_at lp 0
  have hi : 2^L+1+2*2^(L-1) ≤ X+2 := by rw [pow_succ] at top;have := times lp;omega
  have a := law (pool X) S (2^L+1) (2^(L-1)) (score (pool X) S)
    (fun _ m => (TowellComparison.pool_mem.mp m).2) sz odd
    (fun _ m => (v.2 _ m).1.trans_lt (by omega)) hi (by intro s;unfold score;split <;> norm_num)
  rw [sample_eq lp top v.2,Nat.cast_pow,Nat.cast_ofNat] at a
  exact a

lemma powers_valid (W : ℕ) : valid (powers W) W := by
  refine ⟨card_image_le.trans (by simp),fun s m => ?_⟩
  obtain ⟨e,l,rfl⟩ := mem_image.mp m
  obtain ⟨p,h⟩ := mem_Ioc.mp l
  exact ⟨Nat.pow_le_pow_right (by decide) h,even_iff_two_dvd.mpr
    (dvd_pow_self _ p.ne')⟩

theorem compare (h : governs C β X) (wp : 1 ≤ W) (top : 2^(W+K+1) ≤ X)
    (v : valid S (W+K)) (eq : risk (pool X) S = risk (pool X) (powers W)) :
    band (blocked S) (W+K) ≤ 2^K * band (blocked (powers W)) W +
      ((2:ℝ)^K+1)*(C*(X:ℝ)^β) := by
  have t : 2^(W+1) ≤ X := le_trans (Nat.pow_le_pow_right (by decide) (by omega)) top
  have b := (abs_le.mp (h _ wp t _ (powers_valid W))).1
  have a := (abs_le.mp (h _ (by omega : 1 ≤ W+K) top _ v)).2
  rw [eq,show W+K-1=K+(W-1) by omega,pow_add] at a
  linarith only [a,mul_le_mul_of_nonneg_left b (by positivity : (0:ℝ) ≤ 2^K)]

#print axioms uniform
#print axioms compare

end
end Probe
