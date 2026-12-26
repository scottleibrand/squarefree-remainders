import RosterStatement
import TowellConclusion

/-! Transfer any bounded nonnegative score to a collection of actual
odd inputs on which that score equals one. The score and prime set
can vary with every application of the estimate. -/
namespace Roster
open Finset Filter TowellStatement RosterStatement
open scoped Classical
noncomputable section
variable {P S V : Finset ℕ} {F : Score} {X b : ℕ}

lemma model_nn (P S : Finset ℕ) (nn : ∀ s, 0 ≤ F s) : 0 ≤ model P S F := by
  induction P using induction_on_max generalizing F with
  | empty =>
    rw [TowellComparison.model_empty]
    exact nn _
  | insert p P top ih =>
    rw [TowellComparison.model_step top]
    exact div_nonneg (sum_nonneg fun t _ =>
      ih (fun s => nn (s ∪ row S p t))) (by positivity)

lemma sample_cover (nn : ∀ s, 0 ≤ F s) (odd : Odd b)
    (hit : ∀ n ∈ V, b ≤ n ∧ n ≤ X ∧ Odd n ∧ F (observed P S n) = 1) :
    (V.card:ℝ) ≤ sample P S b ((X+2-b)/2) F := by
  have back (n : ℕ) (hn : n ∈ V) : b + 2*((n-b)/2) = n := by
    obtain ⟨lo,_,o,_⟩ := hit n hn
    have i := Nat.odd_iff.mp o
    have j := Nat.odd_iff.mp odd
    omega
  rw [show (V.card:ℝ) = ∑ _ ∈ V, (1:ℝ) by simp,sample]
  apply sum_le_sum_of_injOn (fun n => (n-b)/2)
  · intro n hn m hm eq
    dsimp only at eq
    exact (back n hn).symm.trans (by rw [eq,back m hm])
  · intro i hi
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
    obtain ⟨lo,up,_⟩ := hit n hn
    exact mem_range.mpr (by omega)
  · intro n hn
    rw [back n hn,(hit n hn).2.2.2]
  exact fun _ _ _ => nn _

theorem sample_upper {ε : ℝ} (ep : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p) →
      ∀ S : Finset ℕ, S.card ≤ Nat.log 2 X →
      ∀ F : Score, (∀ s, 0 ≤ F s ∧ F s ≤ 1) → ∀ V : Finset ℕ,
      (∀ n ∈ V, n ≤ X ∧ Odd n ∧ (∀ s ∈ S, s < n) ∧ F (observed P S n) = 1) →
      (V.card:ℝ) ≤ (X:ℝ)*model P S F + C*(X:ℝ)^(28/43+ε) := by
  obtain ⟨γ,gp,h⟩ := TowellStatement.result ε ep
  obtain ⟨C,cp,step⟩ := h 1 (by norm_num)
  refine ⟨C,cp,?_⟩
  filter_upwards [step,eventually_ge_atTop 2] with X law xp
  intro P pr S size F ok V hit
  have nn (s : Labels) : 0 ≤ F s := (ok s).1
  have cost := model_nn P S nn
  by_cases full : V.Nonempty
  · let b := V.min' full
    let N := (X+2-b)/2
    obtain ⟨bt,odd,lo,_⟩ := hit b (min'_mem V full)
    have high : b+2*N ≤ X+2 := by unfold N;omega
    have length : N ≤ X := by unfold N;omega
    have lp : 1 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide) (by simpa using xp)
    have sz : (S.card:ℝ) ≤ 1*(Nat.log 2 X:ℝ)^γ := by
      rw [one_mul]
      exact (Nat.cast_le.mpr size).trans ((Real.rpow_one _).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast lp) gp.le))
    have cmp := (abs_le.mp (law P S b N F pr sz odd lo high
      (fun s => (abs_of_nonneg (nn s)).trans_le (ok s).2))).2
    have small : (V.card:ℝ) ≤ sample P S b N F :=
      sample_cover nn odd fun n hn => ⟨min'_le _ n hn,(hit n hn).1,
        (hit n hn).2.1,(hit n hn).2.2.2⟩
    have larger : (N:ℝ)*model P S F ≤ X*model P S F :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr length) cost
    linarith only [small,cmp,larger]
  rw [not_nonempty_iff_eq_empty.mp full,card_empty,Nat.cast_zero]
  positivity

theorem sample_cost {ε : ℝ} (ep : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p) →
      ∀ S : Finset ℕ, S.card ≤ Nat.log 2 X → ∀ M : ℝ, ∀ V : Finset ℕ,
      (∀ n ∈ V, n ≤ X ∧ Odd n ∧ (∀ s ∈ S, s < n) ∧ M < weight (seen P S n)) →
      (V.card:ℝ) ≤ (X:ℝ)*model P S (costly M) + C*(X:ℝ)^(28/43+ε) := by
  obtain ⟨C,cp,step⟩ := sample_upper ep
  refine ⟨C,cp,?_⟩
  filter_upwards [step] with X law
  intro P pr S size M V hit
  apply law P pr S size (costly M) (by intro s;unfold costly;split <;> norm_num) V
  intro n hn
  obtain ⟨u,v,w,c⟩ := hit n hn
  exact ⟨u,v,w,ite_eq_left c⟩

#print axioms model_nn
#print axioms sample_cover
#print axioms sample_upper
#print axioms sample_cost

end
end Roster
