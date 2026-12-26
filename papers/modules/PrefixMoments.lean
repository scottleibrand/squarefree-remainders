import PrefixOrdinary

/-! The first moments converge for all stopping points. In the upper regime the squared fractions have separated subsequences. -/
namespace Stopping
open BinaryLayer hiding block
open Finset Representation Spread PowerStatement JointStatement ScreenStatement DyadicStatement
open PrefixStatement Filter
open DyadicEdge (box)
open scoped Topology Classical
noncomputable section
variable {h k B C i j n t r m T d L b w N M : ℕ} {s : Finset ℕ}
variable {x y : ℕ} {a z ε η δ R : ℝ}
variable {f : ℝ → ℝ} {g : ℕ → ℝ}

open Real
open DyadicEdge (sq sq_good control id_good)
open DyadicLaw (laws)

lemma from_limits (ok : DyadicLaw.good f R) (rp : 0 < r) (v : laws r f a z) :
    control r f R a z := by
  obtain ⟨x,y,t,c⟩ := DyadicEdge.exist ok rp
  rwa [tendsto_nhds_unique v.1 t.1,tendsto_nhds_unique v.2 t.2]

theorem fractions : PrefixStatement.fractions := by
  intro r rp
  obtain ⟨v,a,z,u,gap⟩ := DyadicEdge.moments r rp
  have c := from_limits id_good rp v
  have q := two sq_good rp u (from_limits sq_good rp u)
  have p : 0 < 3 * (8/π^2)^2 / (512*4^r) := by positivity
  refine ⟨fun f R ok => ?_,law_lower id_good rp v c,upper_mean rp v c,
    ⟨a,z,q,?_⟩,incompatible q (by linarith only [gap,p])⟩
  · obtain ⟨y,t,law,h⟩ := DyadicEdge.exist ok rp
    exact ⟨y,t,law,law_lower ok rp law h,two ok rp law h⟩
  rw [mul_div_assoc] at gap
  linarith only [gap]

#print axioms fractions

end
end Stopping
