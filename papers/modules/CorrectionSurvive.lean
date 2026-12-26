import CorrectionPartition

namespace Correction
open Finset Filter Real PrimeLawStatement PrimeLaw ScreenStatement CorrectionStatement JointStatement
open scoped Classical Topology
noncomputable section

def clear : Event := fun x => ∀ p, ¬ x p

lemma top : μ (fun _ => True) = 1 := by
  apply tendsto_nhds_unique (convergence _) (tendsto_const_nhds.congr' ?_)
  exact Eventually.of_forall fun c => by
    change 1 = model c (fun _ => True)
    rw [PrimeLaw.const c (fun _ => True) True (fun _ => Iff.rfl)];simp

lemma clean_tail (B : ℕ) : μ (high B clear) = factor B := by
  have r : high B clear = rest (fun _ => True) (alarm B) := by
    funext x
    simp [high,clear,rest,alarm]
  have j : both (fun _ => True) (alarm B) = alarm B := by funext x;simp [both]
  rw [r,split_prob,j,top,tail,factor]
  ring

lemma split_clear (B : ℕ) : joint B clear clear = clear := by
  funext x
  apply propext
  constructor
  · intro h p f
    rcases le_or_gt p B with l|g
    · exact h.1 p ⟨l,f⟩
    exact h.2 p ⟨g,f⟩
  exact fun a => ⟨fun p h => a p h.2,fun p h => a p h.2⟩

lemma density : μ clear = 8/π^2 := by
  rw [← split_clear 0,factorize,clean_tail,factor,start]
  simp [clear,retain,roster]

lemma small_density (B : ℕ) : μ (low B clear) = retain B := by
  obtain ⟨l,q⟩ := independent B clear clear
  rw [split_clear,density,clean_tail,factor,← l] at q
  have p : 0 < 8/π^2 := by positivity
  apply mul_right_cancel₀ (show 8/π^2 ≠ 0 from p.ne')
  rw [← mul_div_assoc] at q
  exact ((eq_div_iff (retain_pos B).ne').mp q).symm.trans (mul_comm ..)

lemma full (k n : ℕ) : rate clear k n = fraction k n := by
  rw [Screen.fraction_eq,rate]
  exact congrArg (fun (P : ℕ → Prop) => sampleRate P k n)
    (funext fun y => propext (Screen.clean y).symm)

lemma partial_rate (B k n : ℕ) : rate (low B clear) k n = truncated B k n := by
  have eq : (fun y => low B clear (hits y)) = fun y => ∀ p ≤ B, ¬ hits y p := by
    funext y
    simp [low,clear]
  rw [rate,eq];rfl

theorem precise {k n : ℕ} {η : ℝ} (close : ∀ E, |rate E k n - μ E| ≤ η) (B : ℕ) :
    succeeds η B k n := by
  have a := calibrate _ _ _ close B clear clear
  rw [split_clear,full,partial_rate,clean_tail,mul_comm (truncated ..)] at a
  have d := close (rest (low B clear) (high B clear))
  have eq : both (low B clear) (high B clear) = clear := split_clear B
  rw [split_rate,split_prob,eq,partial_rate,full,small_density,density] at d
  have t := close (alarm B)
  rw [tail] at t
  exact ⟨a,d,t⟩

theorem valid : estimates := by
  intro η ep
  obtain ⟨K,kp,h⟩ := all η ep
  refine ⟨K,kp,Representation.negligible_mono h ?_⟩
  rintro n ⟨k,ge,le,u⟩
  refine ⟨k,ge,le,?_⟩
  rcases u with z|⟨B,err⟩
  · exact Or.inl z
  refine Or.inr ?_
  by_contra! no
  exact err (precise no B)

#print axioms valid
end
end Correction
