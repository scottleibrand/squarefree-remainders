import PrimeLawCompute
import PrimeLawLimit

namespace PrimeLaw
open Finset PrimeLawStatement ScreenStatement PowerStatement JointStatement
open scoped Classical
noncomputable section

theorem all : typical μ := by
  intro η ep
  have dp : 0 < η/3 := by positivity
  obtain ⟨K,kp,g⟩ := Screen.all
  obtain ⟨a,_,rare⟩ := g _ dp
  obtain ⟨b,v⟩ := vanishing _ dp
  let B := max a b
  obtain ⟨J,jp,f⟩ := local_law B _ dp
  refine ⟨max K J,by omega,Representation.negligible_mono rare ?_⟩
  rintro n ⟨k,lk,hk,bad⟩
  refine ⟨k,by omega,by omega,?_⟩
  rcases bad with z|⟨E,large⟩
  · exact Or.inl z
  refine Or.inr ⟨B,le_max_left ..,?_⟩
  intro ok
  have np : 0 < n := by
    by_contra! l
    rw [show n=0 by omega,H,Nat.log_zero_right] at hk
    omega
  have first : |rate E k n - sampleRate (clip B E) k n| ≤ η/3 := ok.2.1 E
  have second := (f k n np (by omega) (by omega)).2 E
  have third : |model B E - μ E| ≤ η/3 := by
    rw [abs_sub_comm]
    exact ((distance B).2.2.2 E).trans (v B (le_max_right ..))
  exact large.not_ge ((abs_sub_le _ _ _).trans ((add_le_add first
    ((abs_sub_le _ _ _).trans (add_le_add second third))).trans_eq (by ring)))

#print axioms all
end
end PrimeLaw
