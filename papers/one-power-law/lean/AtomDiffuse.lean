import AtomBridge

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

/-! Repeating the annulus bound exhausts the unit probability
budget. Only finitely many scales are needed for each tolerance. -/

lemma alternate_bridge (un : unbounded) (alt : diffuse altIdx (z/2)) :
    diffuse allIdx z := by
  intro η ep
  obtain ⟨τ,tp,J,b⟩ := alt (η/2) (by positivity)
  have step (m : ℕ) : ∃ ε : ℝ, 0 < ε ∧ ∃ D : ℕ, ∀ B ≥ D, ∀ T, cycle B T →
      η < freq B T allIdx z ε →
        freq B T allIdx z ε + m*(τ*η/12) ≤ 1 := by
    induction m with
    | zero => exact ⟨1,zero_lt_one,0,fun B _ T _ _ => by simpa using freq_le B T allIdx z 1⟩
    | succ m ih =>
      obtain ⟨δ,dp,D,h⟩ := ih
      obtain ⟨ε,pos,_,K,c⟩ := smaller_band un tp dp z
      refine ⟨ε,pos,max (max J K) D,?_⟩
      intro B big T per hi
      obtain ⟨jk,bd⟩ := max_le_iff.mp big
      obtain ⟨bj,bk⟩ := max_le_iff.mp jk
      have s := c B bk T per
      have u := mul_le_mul_of_nonneg_left (b B bj T per) tp.le
      have v := mul_lt_mul_of_pos_left hi tp
      have d : freq B T allIdx z ε + τ*η/12 ≤ freq B T allIdx z δ := by
        linarith only [u,v,s]
      have high : η < freq B T allIdx z δ :=
        (lt_add_of_lt_of_nonneg hi (by positivity)).trans_le d
      rw [Nat.cast_succ]
      linarith only [h B bd T per high,d]
  obtain ⟨m,hi⟩ := exists_nat_gt (1/(τ*η/12))
  obtain ⟨ε,pos,D,h⟩ := step m
  refine ⟨ε,pos,D,?_⟩
  intro B big T per
  by_contra! bad
  linarith only [h B big T per bad,bad,ep,(div_lt_iff₀ (by positivity)).mp hi]

theorem finite_diffuse (no : ¬Summable weight) (zp : 0 < z) :
    diffuse allIdx z := by
  rcases rich_or_large no with hi|un
  · exact diffuse_rich hi trivial zp
  exact alternate_bridge un (diffuse_rich (rich_alt un) (show altIdx 0 from rfl) (by positivity))

end
end LocalLaw
