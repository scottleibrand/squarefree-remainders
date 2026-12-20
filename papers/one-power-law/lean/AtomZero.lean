import AtomMass

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

lemma fail_zero : failRate 0 = Branch.rate UniversalFailure := by
  funext X
  unfold failRate Branch.rate Branch.freq Branch.count
  congr 3
  ext n
  simp [Branch.oddsOnly,UniversalFailure]

lemma fail_one : failRate 1 = Branch.rate Fails := by
  funext X
  unfold failRate Branch.rate Branch.freq Branch.count
  congr 3
  ext n
  simp [Branch.oddsOnly,Fails,Nat.succ_le_iff]

theorem left_answer : leftClaim := by
  obtain ⟨d,nn,cap,iffPos,lim⟩ := ShiftGap.Window.main_result
  have ob := (lim _ Branch.family_obstruction).1
  exact ⟨d,nn,cap,iffPos,fail_zero ▸ (lim _ Branch.family_all).1,
    fail_one ▸ (lim _ Branch.family_pos).1,fun _ => near_limit ob,all_masses ob⟩

end
end LocalLaw
