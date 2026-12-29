import Rigidity.LowerOrderMove
namespace Rigidity
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p : Prices k} {A B : SplitSet k}
  {π : Equiv.Perm (Slot k)} {q : BitColumn k → ℝ} {v w : Slot k}

variable {n j : ℕ} {τ σ : Equiv.Perm (Slot k)} {p' : Prices k}

variable {M : Slot k → Prices k} {a : Prices k}

structure LowerTriangular (τ : Equiv.Perm (Slot k)) (M : Slot k → Prices k) : Prop where
  zero : ∀ i v, i < τ v → M i v = 0
  diag : ∀ i, 0 < M i (τ.symm i)

def lowerEquation (M : Slot k → Prices k) (a : Prices k) :=
  ∀ v, ∑ i, a i * M i v = 1

theorem LowerTriangular.solve (h : LowerTriangular τ M) : ∃ a, lowerEquation M a := by
  have aux (n : ℕ) (hn : n ≤ k-1) :
      ∃ a : Prices k, ∀ v, k-1-n ≤ (τ v).val → ∑ i, a i*M i v = 1 := by
    induction n with
    | zero =>
      exact ⟨0,fun v hv => False.elim ((τ v).isLt.not_ge (by simpa using hv))⟩
    | succ n ih =>
      obtain ⟨a,ha⟩ := ih (by omega)
      let j : Slot k := ⟨k-1-(n+1),by omega⟩
      let u := τ.symm j
      let d := (1-∑ i, a i*M i u)/M j u
      refine ⟨fun i => a i + if j = i then d else 0,fun v hv => ?_⟩
      simp only [add_mul,sum_add_distrib,ite_mul,zero_mul,sum_ite_eq,mem_univ,↓reduceIte]
      rcases (show j ≤ τ v from hv).eq_or_lt with e|e
      · have he : v = u := by rw [show u = τ.symm j from rfl,e,τ.symm_apply_apply]
        rw [he]
        exact (congrArg ((∑ i, a i*M i u)+·) (div_mul_cancel₀ _ (h.diag j).ne')).trans
          (by ring)
      have he : k-1-n ≤ (τ v).val := by
        have hj : k-1-(n+1) < (τ v).val := e
        omega
      rw [h.zero _ _ e,mul_zero,add_zero,ha v he]
  obtain ⟨a,ha⟩ := aux (k-1) le_rfl
  exact ⟨a,fun v => ha _ (by simp)⟩

theorem lowerEquation.eval (h : lowerEquation M a) (p : Prices k) :
    ∑ i, a i * priceEval p (M i) = ∑ v, p v := by
  simp only [priceEval,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun v _ => by simp_rw [mul_left_comm (a _) (p v)];rw [←mul_sum,h,mul_one]

theorem LowerTriangular.last (h : LowerTriangular τ M) (ha : lowerEquation M a)
    (i : Slot k) (hi : ∀ j, j ≤ i) : 0 < a i := by
  have he := ha (τ.symm i)
  rw [sum_eq_single i] at he
  · exact pos_of_mul_pos_left (he.symm ▸ zero_lt_one) (h.diag i).le
  · intro j _ hj
    rw [h.zero _ _ (by rw [τ.apply_symm_apply];exact (hi _).lt_of_ne hj),mul_zero]
  simp


end
end Rigidity
