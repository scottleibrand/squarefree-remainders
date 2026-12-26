import JointStatement
import PowerConclusion
import JointScale

namespace JointStatement
open Real Representation PowerCounts
open scoped Classical
noncomputable section

theorem same (k n : ℕ) : PowerStatement.U k n = LayerStatement.wins (PowerStatement.H n) k n :=
  (PowerStatement.card ..).trans (JointCounts.exact ..)

lemma failure (F : ℕ → ℕ → ℝ) (K c : ℕ) (η : ℝ) (n : ℕ) :
    fails F K c η n ↔ ∃ k ≥ K, k ≤ Nat.log 2 n ∧ Nat.log 2 n ≤ c*(Nat.log 2 n-k) ∧
      (JointCounts.admissible k n = 0 ∨ η < |JointCounts.proportion k n - F k n|) := by
  simp only [fails,fraction,same]
  rfl

theorem varying : growingLaw := by
  intro c cp η ep
  obtain ⟨K,kp,few⟩ := JointCounts.all_inputs c cp ep
  exact ⟨K,kp,negligible_mono few fun n h => (failure ..).mp h⟩

theorem profiles : simultaneous := by
  obtain ⟨K,kp,per,ok⟩ := distribution
  refine ⟨K,kp,profile,fun B => ⟨_,common_cycle B⟩,per,?_,?_,?_⟩
  · intro η ep
    obtain ⟨B,h⟩ := per η ep
    refine ⟨4*modulus B,mul_pos (by decide) (modulus_pos B),
      finiteProfile B (modulus B).totient,fun k hk n hn =>
        ⟨period hn ..,h B le_rfl _ (common_cycle _) k hk n hn⟩⟩
  · intro η ep
    obtain ⟨J,_,a⟩ := many η ep
    exact ⟨J,fun k hk => (a k hk).1⟩
  intro c cp η ep
  obtain ⟨J,_,b⟩ := JointCounts.all_inputs c cp (show 0 < η/2 by positivity)
  obtain ⟨L,_,good⟩ := many (η/2) (by positivity)
  have a : ∀ k ≥ K, negligible (JointCounts.misses η k) :=
    fun k hk => JointCounts.fixed (by omega) ep (ok k hk _ (by positivity))
  refine combine (N:=1) (finite_family a (max J L)) b ?_
  intro n np h
  obtain ⟨k,hk,le,room,err⟩ := (failure ..).mp h
  by_cases small : k < max J L
  · exact Or.inl ⟨k,hk,small,err⟩
  refine Or.inr ⟨k,by omega,le,room,?_⟩
  rcases err with z|e
  · exact Or.inl z
  right
  by_contra! tiny
  have u := (good k (by omega)).1 n np
  rw [abs_sub_comm] at u
  exact e.not_ge ((abs_sub_le _ _ _).trans ((add_le_add tiny u).trans (by linarith)))

theorem result : conclusion :=
  ⟨same,varying,profiles,LayerStatement.result,PowerStatement.result⟩

#print axioms result
end
end JointStatement
