import Rigidity.PressLetters

/-! The three-letter estimate via a normalized reference law on codes.
The tilt is an arbitrary real number and may be negative. -/
namespace Rigidity
open Finset Module Real
open scoped Classical
noncomputable section
variable {k r : ℕ} {b : ℝ} {F : EntropyFlag k r}

variable (L : SplitRows k) (i : Slot k) (z : ℝ) {x y : BitColumn k}

private def tilt (x : BitColumn k) (j : Fin 3) :=
  if pressFree L i false x ∧ pressFree L i true x then
    (if j = 0 then exp z else 1) / (2+exp z)
  else if pressFree L i false x ∨ pressFree L i true x then
    (if j = 2 then 0 else 1/2)
  else if j = 0 then 1 else 0

private theorem tilt_total (x : BitColumn k) : ∑ j, tilt L i z x j = 1 := by
  unfold tilt
  by_cases h : pressFree L i false x ∧ pressFree L i true x
  · simp only [ite_eq_left h]
    norm_num [Fin.sum_univ_succ]
    field_simp
    ring
  simp only [ite_eq_right h]
  by_cases h' : pressFree L i false x ∨ pressFree L i true x <;>
    norm_num [h',Fin.sum_univ_succ]

private theorem tilt_pos (x : BitColumn k) :
    0 < tilt L i z x (pressCode L i x) := by
  unfold tilt pressCode
  by_cases e : pressFree L i false x <;> by_cases f : pressFree L i true x <;>
    simp [e,f] <;> split_ifs <;> first | positivity | norm_num at *

private theorem tilt_log (x : BitColumn k) :
    log (tilt L i z x (pressCode L i x)) =
      (if pressLetters L (pressBranch L i) (pressBlack k) x then z else 0) -
      log 2 * ((if pressFree L i false x then 1 else 0) +
               (if pressFree L i true x then 1 else 0)) +
      (if pressLetters L (pressDesc L i) (pressBlack k) x then pressD z else 0) := by
  rw [pressBranch_zero,pressDesc_zero]
  unfold tilt pressCode pressD
  by_cases e : pressFree L i false x <;> by_cases f : pressFree L i true x
  · simp [e,f]
    split_ifs <;>
      simp_all [log_div (exp_pos z).ne' (show 2+exp z ≠ 0 by positivity)] <;> ring
  · cases h : x (L.left i) <;> simp [e,f]
  · cases h : x (L.right i) <;> simp [e,f]
  simp [e,f]


private theorem tilt_bound (hc : canonicalRows L)
    (μ : BitColumn k → ℝ) (hμ : μ ∈ probVectors (BitColumn k)) :
    partitionEntropy μ (pressLetters L (pressBranch L i)) -
      partitionEntropy μ (pressLetters L (pressDesc L i)) ≤
      -(∑ x, μ x * log (tilt L i z x (pressCode L i x))) := by
  let R (x : BitColumn k) (u : BitColumn k × Fin 3) :=
    pressLetters L (pressDesc L i) x u.1 ∧ pressCode L i x = u.2
  let ν (u : BitColumn k × Fin 3) := μ u.1 * tilt L i z u.1 u.2
  have hn (u) : 0 ≤ ν u := by
    refine mul_nonneg (hμ.1 _) ?_
    unfold tilt
    split_ifs <;> positivity
  have ht : ∑ u, ν u = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [ν,←mul_sum,tilt_total,mul_one,hμ.2]
  have hr (u a) (ha : R a u) (b) (hb : R b u) : pressLetters L (pressBranch L i) a b :=
    pressCode_eq i hc ((pressLetters_equiv L _).trans ha.1
      ((pressLetters_equiv L _).symm hb.1)) (ha.2.trans hb.2.symm)
  have he (x) : pressMixed ν R x =
      blockMass μ (pressLetters L (pressDesc L i)) x * tilt L i z x (pressCode L i x) := by
    rw [pressMixed,Fintype.sum_prod_type,blockMass,sum_mul]
    refine sum_congr rfl fun y _ => ?_
    by_cases e : pressLetters L (pressDesc L i) x y
    · simp [ν,R,e,tilt,←pressFree_congr i e]
    simp [R,e]
  have pb (x) (h : μ x ≠ 0) :=
    pressBlock_pos hμ.1 (pressLetters_equiv L (pressDesc L i)) h
  have hp (x) (h : μ x ≠ 0) : 0 < pressMixed ν R x := by
    rw [he]; exact mul_pos (pb _ h) (tilt_pos L i z x)
  have g := pressLogBound hμ.1 (pressLetters_equiv L _) R hn hr hp
  have eq (x) : μ x * (log (blockMass μ (pressLetters L (pressBranch L i)) x) -
      log (pressMixed ν R x)) =
      μ x * log (blockMass μ (pressLetters L (pressBranch L i)) x) -
      μ x * log (blockMass μ (pressLetters L (pressDesc L i)) x) -
      μ x * log (tilt L i z x (pressCode L i x)) := by
    by_cases hx : μ x = 0
    · simp [hx]
    rw [he,log_mul (pb x hx).ne' (tilt_pos L i z x).ne']
    ring
  simp only [ht,hμ.2,eq,sum_sub_distrib] at g
  unfold partitionEntropy
  linarith


theorem pressLocalUpper_proved (k : ℕ) : pressLocalUpper k := by
  intro L hc μ hμ i z
  have h := tilt_bound L i z hc μ hμ
  let a (U : Finset (Slot k)) (x : BitColumn k) :=
    if pressLetters L U (pressBlack k) x then μ x else 0
  have he (x) : μ x * log (tilt L i z x (pressCode L i x)) =
      z * a (pressBranch L i) x -
      log 2 * (a (pressChild L i false) x + a (pressChild L i true) x) +
      pressD z * a (pressDesc L i) x := by
    rw [tilt_log]
    unfold a pressFree
    split_ifs <;> ring
  have ea (U) : ∑ x, a U x = pressZero L U μ := rfl
  simp only [he,sum_add_distrib,sum_sub_distrib,←mul_sum,ea] at h
  linarith

theorem pressureUpper_of_optimizer (hk : 2 ≤ k) (ho : pressOptimizers k) :
    pressureUpper k :=
  pressureUpper_of_cube hk ho (pressLocalUpper_proved k)

end
end Rigidity
