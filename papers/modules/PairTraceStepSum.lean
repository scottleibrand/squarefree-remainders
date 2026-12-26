import PairStepStatement
import PairLfunStatement
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.Linarith

/-! A one-sided upper bound on every fiber is enough. Subtract the
common upper bound from each count. The resulting total absolute
mass is exactly p times that bound minus the sample size. -/
namespace PairStep
open Finset Filter PairLfun
open scoped Classical
noncomputable section

lemma deficit {p : ℕ} [Fact p.Prime] {ψ : AddChar (ZMod p) ℂ} (pr : ψ.IsPrimitive)
    {A : Type*} (S : Finset A) (g : A → ZMod p) {B : ℝ}
    (cap : ∀ a, ((S.filter fun x => g x = a).card:ℝ) ≤ B) :
    ‖∑ x ∈ S, ψ (g x)‖ ≤ p*B-(S.card:ℝ) := by
  let F (a) := S.filter fun x => g x = a
  have zero : ∑ a, ψ a = 0 := by simpa using AddChar.sum_mulShift 1 pr
  have fiberSum (a) : ∑ x ∈ F a, ψ (g x) = ((F a).card:ℂ)*ψ a := by
    calc
      _ = ∑ _ ∈ F a, ψ a := sum_congr rfl fun x m => congrArg ψ (mem_filter.mp m).2
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  have mass : ∑ a, (F a).card = S.card := by
    unfold F
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  have eq : ∑ x ∈ S, ψ (g x) = ∑ a, (((F a).card:ℂ)-B)*ψ a := by
    simp only [sub_mul,sum_sub_distrib,← mul_sum,zero,mul_zero,sub_zero,← fiberSum]
    exact (sum_fiberwise S g (fun x => ψ (g x))).symm
  rw [eq]
  calc
    _ ≤ ∑ a, ‖(((F a).card:ℂ)-B)*ψ a‖ := norm_sum_le _ _
    _ = ∑ a, (B-((F a).card:ℝ)) := by
      apply sum_congr rfl
      intro a _
      rw [norm_mul,AddChar.norm_apply,mul_one,← Complex.ofReal_natCast,
        ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr (cap a)),neg_sub]
    _ = _ := by
      rw [sum_sub_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,← Nat.cast_sum,mass]

theorem eventual_bound (h : estimate) : PairLfun.eventual := by
  intro p fp hp ψ pr c b cn _
  obtain ⟨C,cp,each⟩ := h hp
  have pp : 0 < p := by omega
  have pp' : (0:ℝ) < p := by positivity
  refine ⟨p*C+1, by positivity, ?_⟩
  filter_upwards [each,eventually_ge_atTop 1] with r H hr
  let K := GaloisField p (2*r)
  let : Fintype K := Fintype.ofFinite _
  let A := algebraMap (ZMod p) K
  let g (x : K) := Algebra.trace (ZMod p) K (A c*x+A b*(x⁻¹)^2)
  have mapc : A c ≠ 0 := (map_ne_zero_iff A A.injective).mpr cn
  have size : (((univ.erase (0:K)).card:ℕ):ℝ) = (p:ℝ)^(2*r)-1 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,← Nat.card_eq_fintype_card,
      GaloisField.card p _ (by omega),Nat.cast_sub (by exact Nat.one_le_pow _ _ pp)]
    push_cast
    rfl
  apply (deficit pr (univ.erase (0:K)) g (H (A c) (A b) mapc)).trans
  rw [size,mul_add,mul_div_cancel₀ _ pp'.ne']
  have one : (1:ℝ) ≤ (p:ℝ)^r := one_le_pow₀ (by exact_mod_cast pp)
  linarith

#print axioms eventual_bound
end
end PairStep
