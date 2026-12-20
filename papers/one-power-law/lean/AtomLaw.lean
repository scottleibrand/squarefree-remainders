import AtomUniform

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

theorem histogram_uniform (ep : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∀ z : ℝ, |histogram D z - law z| ≤ ε :=
  uniform_law hist_mono hist_limit (fun D _ => hist_neg D)
    (fun D _ big => (hist_top D big).trans (hist_top D le_rfl).symm) ep

theorem empirical_uniform (ep : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ z : ℝ, |smallRate z X - law z| ≤ ε :=
  uniform_law (F:=fun X z => smallRate z X) small_mono empirical_limit
    (fun X _ => small_neg X) (fun X _ => small_top X) ep

theorem law_answer : lawClaim := by
  obtain ⟨d,_,up,iffPos,lim⟩ := ShiftGap.Window.main_result
  have eq := law_at_boundary (lim _ Branch.family_obstruction).1
  exact ⟨law_mono,law_continuous,law_top le_rfl,eq.trans_le up,eq.symm ▸ iffPos,
    fun D z _ zn gap => ⟨hist_below D z,bracket D zn gap⟩,
    fun _ => histogram_uniform,fun _ => empirical_uniform⟩

theorem full_result : lawClaim ∧ leftClaim ∧ noPositiveClaim ∧ allClaim :=
  ⟨law_answer,left_answer,unconditional,all_answer⟩

end
end LocalLaw
