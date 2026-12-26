import PlusRare

namespace PlusRow
open Finset Representation Spread Real
open PowerCounts (domain)
open scoped Classical
noncomputable section
variable {δ η : ℝ}

lemma absorb {ε : ℝ} (ep : 0 < ε) (d : ℕ) (dp : 0 < d) :
    ∃ A : ℝ, 0 < A ∧ ∀ X : ℕ, 0 < X → ((Nat.log 2 X:ℝ)+1)^d ≤ A*(X:ℝ)^ε := by
  let u := ε/(d:ℝ)
  have up : 0 < u := by unfold u;positivity
  have l : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(1/(u*Real.log 2)+1)^d,by positivity,?_⟩
  intro X xp
  have le := PowerCounts.length_bound up xp
  refine (pow_le_pow_left₀ (by positivity) le d).trans_eq ?_
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity),show u*d=ε by unfold u;field_simp]

theorem sparse (dp : 0 < δ) (ep : 0 < η) (B m : ℕ) :
    negligible (rare B δ η m) := by
  intro ε pe
  let α := (423:ℝ)/709+ε/2
  let t := (2:ℕ)^(m+3)
  obtain ⟨A,ap,bound⟩ := absorb (show 0 < ε/2 by positivity) (m+3) (by omega)
  obtain ⟨C,cp,small⟩ := count dp B (show 0 < ε/2 by positivity)
  have tp : 0 < t := by unfold t;positivity
  refine ⟨A*(C*(t:ℝ)^α/η),by positivity,?_⟩
  intro X xp
  have h : rowCost B δ m X ≤ C*(((t*X:ℕ):ℝ)^α) := by
    apply small (t*X) (by positivity)
    · intro n hn
      exact (mem_Ioc.mp (mem_filter.mp hn).1).2
    exact fun n hn => (mem_filter.mp hn).2
  refine (uniform ep X B δ m).trans ((mul_le_mul (bound X xp)
    (div_le_div_of_nonneg_right h ep.le) (div_nonneg (size_nonneg _) ep.le)
      (by positivity)).trans_eq ?_)
  rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),
    show (423:ℝ)/709+ε=ε/2+α by unfold α;ring,Real.rpow_add (by positivity : 0 < (X:ℝ)) (ε/2) α]
  ring

#print axioms sparse
end
end PlusRow
