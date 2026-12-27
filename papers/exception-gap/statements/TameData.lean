import TameBound
import SplitMass

namespace Protected.Moment.Tame
open Finset Real Filter
open scoped Classical
noncomputable section
variable {d a m : ℕ → ℕ} {i j y z q p H : ℕ} {A c s : ℝ} {F G : Finset ℕ}

structure Assumptions (m : ℕ → ℕ) (A : ℝ) : Prop where
  one : 1 ≤ A
  multiplicity : ∀ j : ℕ, 1 < j → m j ≤ exp (A * (1 + log (len j)))
  tail : ∀ᶠ y : ℕ in atTop, ∀ S : Finset ℕ, (∀ j ∈ S, y ≤ j) →
    (∑ j ∈ S, (m j:ℝ)*(j:ℝ)⁻¹) ≤ A/log (log y)

def Sparse (m : ℕ → ℕ) := ∃ A : ℝ, Assumptions m A

lemma prices (u : Assumptions m A) :
    ∀ᶠ y : ℕ in atTop, ∀ (d : ℕ → ℕ) (F : Finset ℕ),
      supply d m F → (∀ i ∈ F, y ≤ d i) → mass d F ≤ A/log (log y) := by
  filter_upwards [u.tail] with y t
  intro d F cap lo
  apply (grouped_price cap (fun j => (j:ℝ)⁻¹) (by intros;positivity)).trans
  refine t _ fun j hj => ?_
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  exact lo i hi

def U (c : ℝ) (y : ℕ) := exp (c*log y)

lemma grows (cp : 0 < c) : Tendsto (U c) atTop atTop :=
  tendsto_exp_atTop.comp ((tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul_atTop cp)

lemma lg : Tendsto (fun y : ℕ => log y) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma constants (u : Assumptions m A) : 0 < A := zero_lt_one.trans_le u.one

def economical (c : ℝ) (y : ℕ) (d : ℕ → ℕ) (F : Finset ℕ) :=
  F.filter fun i => depth (d i) ≤ (U c y)^2

lemma tall {x : ℝ} {D : ℕ} (x1 : 1 ≤ x) (lo : exp x ≤ log D) (hi : log D ≤ 2*exp x) :
    x ≤ log (log D) ∧ log (len D) ≤ 4*x ∧ ell D ≤ 40*x := by
  have a : x ≤ log (log D) := by simpa using log_le_log (exp_pos _) lo
  have p : 0 < log D := (exp_pos _).trans_le lo
  have b : len D ≤ 3*exp x := by
    unfold len
    linarith [add_one_le_exp x]
  have d := log_le_log (len_pos D) b
  have e := log_le_log (by positivity : 0 < 2*log D) (by linarith : 2*log D ≤ 4*exp x)
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at d e
  unfold ell
  refine ⟨a,?_,?_⟩
  · linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]

#print axioms prices
#print axioms tall
end
end Protected.Moment.Tame
