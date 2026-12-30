import Dual
import PeakTransfer
import Process
open Real DeltaLimit MeasureTheory StickFour PeakUpper Peaks
noncomputable section
namespace Dual
def score (l : Weights) (g : Curve) (p y : ℝ) :=
  (l.map fun z => z.2*((g (y-z.1*p)+g (y+(z.1+1)*p))/2)).sum

lemma cos_pair (n : ℕ) (p y u : ℝ) :
    (cos ((2*(n:ℝ)+1)*(π*u*p)) : ℂ) * phase (y+p/2) u =
    (phase (y-n*p) u + phase (y+(n+1)*p) u)/2 := by
  rw [Complex.ofReal_cos,Complex.cos]
  unfold phase wave
  push_cast
  rw [div_mul_eq_mul_div,add_mul,← Complex.exp_add,← Complex.exp_add,add_comm]
  congr 3 <;> ring

lemma identity (ω : Path) (hi : Integrable (fun u => ‖bits (piece ω) u‖))
    (hf : ∀ y, (↑(Hooley.densityAt ω y) : ℂ) = ∫ u, phase y u * bits (piece ω) u)
    (l : Weights) (p y : ℝ) :
    let f := fun u => (test l (π*u*p) : ℂ) * phase (y+p/2) u * bits (piece ω) u
    Integrable f ∧ (∫ u, f u) = (score l (form ω) p y : ℂ) := by
  induction l with
  | nil => simp [test,score]
  | cons z l ih =>
    rcases z with ⟨n,a⟩
    let F := fun v u => phase v u * bits (piece ω) u
    let A := y-n*p
    let B := y+(n+1)*p
    have ia := phaseInt (spectrum_section ω) hi A
    have ib := phaseInt (spectrum_section ω) hi B
    have h : (fun u => (test ((n,a)::l) (π*u*p) : ℂ) * phase (y+p/2) u * bits (piece ω) u) =
        fun u => (a:ℂ)*((F A u+F B u)/2) +
          (test l (π*u*p) : ℂ) * phase (y+p/2) u * bits (piece ω) u := by
      funext u
      simp only [test,List.map_cons,List.sum_cons,Complex.ofReal_add,Complex.ofReal_mul]
      rw [add_mul,add_mul,mul_assoc (a:ℂ),cos_pair]
      unfold A B F
      ring
    have ii : Integrable (fun u => (a:ℂ)*((F A u+F B u)/2)) :=
      ((ia.add ib).div_const _).const_mul _
    dsimp only at ih ⊢
    rw [h]
    refine ⟨ii.add ih.1,?_⟩
    rw [integral_add ii ih.1,ih.2,integral_const_mul,integral_div,integral_add ia ib]
    simp only [score,List.map_cons,List.sum_cons,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_div,Complex.ofReal_ofNat]
    change _ = (a:ℂ)*((↑(Hooley.densityAt ω A)+↑(Hooley.densityAt ω B))/2) + _
    rw [hf,hf]
theorem domination : ∀ᵐ ω ∂sticks, ∀ p y, score weights (form ω) p y ≤ mass ω := by
  filter_upwards [Hooley.subset_sums] with ω h
  obtain ⟨_,hi,_,_,_,_,_,_,_,hf⟩ := h
  intro p y
  obtain ⟨ii,e⟩ := identity ω hi hf weights p y
  have b := norm_integral_le_integral_norm (μ:=volume)
    (fun u => (test weights (π*u*p) : ℂ) * phase (y+p/2) u * bits (piece ω) u)
  rw [e,Complex.norm_real,Real.norm_eq_abs] at b
  refine le_trans (le_abs_self _) (b.trans (integral_mono ii.norm hi ?_))
  intro u
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,phase,wave_one,mul_one]
  exact mul_le_of_le_one_left (norm_nonneg _) (control _)
#print axioms domination
end Dual
