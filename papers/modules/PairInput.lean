import PairInputCompare
import TowellInterval

/-! Odd-input labelled comparison, conditional on the positive
counting input. Padding by the parity probe costs two shifts and
discarding the first two samples costs at most four. These theorems
do not establish any new positive counting estimate. -/
namespace PairInput
open TowellStatement TowellComparison Finset PairBound.Law PairBound.Correlation Filter
open scoped Classical
noncomputable section

variable {t y : ℕ} {β : ℝ}

theorem odd_law (bn : 0 ≤ β)
    (compare : ∀ ε : ℝ, 0 < ε → ∃ γ : ℝ, 1 < γ ∧ Compare 1 γ (β+ε)) :
    Labelled β := by
  intro ε ep
  obtain ⟨γ,gp,law⟩ := compare ε ep
  refine ⟨γ,gp,?_⟩
  intro D dp
  obtain ⟨C,cp,h⟩ := law (D+2) (by positivity)
  refine ⟨C+4,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 2] with X step xp
  intro P H b N F primes size odd lo hi ok
  have pr : Primes P := fun p hp => (primes p hp).1
  have absent : 2 ∉ P := fun m => (primes 2 m).2.false
  have x1 : 1 ≤ (X:ℝ)^(β+ε) :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ X by omega)) (by positivity)
  have c0 : 0 ≤ C*(X:ℝ)^(β+ε) := by positivity
  cases N with
  | zero =>
    simp only [sample,range_zero,sum_empty,Nat.cast_zero,zero_mul,sub_zero,abs_zero]
    positivity
  | succ N =>
    apply (discard pr ok H b N).trans
    cases N with
    | zero =>
      simp only [sample,range_zero,sum_empty,Nat.cast_zero,zero_mul,sub_zero,abs_zero]
      rw [add_mul]
      linarith
    | succ N =>
      apply (add_le_add (discard pr ok H (b+2) N) le_rfl).trans
      have cut := padded_shifts lo
      have v := step (insert 2 P) (probes H) (b+3) (2*N) (test P H F) (padded_primes pr)
        (fun a ha => by rw [pow_one];have := cut a ha;omega) (pad_bound H gp xp size)
        cut (by omega) (by omega) (test_bound _ _ ok)
      rw [pairs P H F odd N,parity_model absent (Subset.refl _) pr H F,
        show (↑(2*N:ℕ):ℝ) * (model P H F / 2) = N * model P H F by push_cast;ring] at v
      apply (add_le_add (add_le_add v le_rfl) le_rfl).trans
      rw [add_mul]
      linarith

theorem labelled (tp : 0 < t) (gap : 3*t ≤ 2*y)
    (ratio : ((y:ℝ)+t)*β = y) (input : Positive β) : Labelled β := by
  have yp : 0 < y := by omega
  apply odd_law _ (PairInput.compare tp gap ratio input)
  by_contra! h
  have no := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (y:ℝ)+t by positivity) h.le
  rw [ratio] at no
  exact (Nat.cast_pos.mpr yp).not_ge no

theorem at_32_51 (h : Positive (32/51)) : Labelled (32/51) :=
  labelled (t:=19) (y:=32) (by decide) (by decide) (by norm_num) h

theorem at_7_11 (h : Positive (7/11)) : Labelled (7/11) :=
  labelled (t:=4) (y:=7) (by decide) (by decide) (by norm_num) h

theorem baseline : Labelled (28/43) :=
  odd_law (by norm_num) fun _ ep => Far.uniform ep

#print axioms labelled
#print axioms at_32_51
#print axioms at_7_11
#print axioms baseline
end
end PairInput
