import LoopEigen
import Sanity

/-! Finite systems have no best member. The new system is generated
from a single reset block, has the same fivefold upper edge bound
and passes every isolated surplus test. -/
namespace Ties
open Real Finset
noncomputable section

def Achievable (s : ℝ) : Prop :=
  0 < s ∧ ∃ (α : Type) (_ : Fintype α) (p : Word → ℝ) (G : Presentation α p),
    Growth p ∧ LocalTests p ∧ ∃ h : α → ℝ, (∀ a, 0 < h a) ∧ G.Eigen s h

variable {p μ : Word → ℝ} {n : ℕ} {s d lo hi : ℝ}

theorem Ready.achieves (A : Ready p n) (hd : 0 < d)
    (h : 5^d/2 < resetMass p n d) :
    ∃ s > d, s < 1 ∧ Achievable s := by
  obtain ⟨s,u,v,e⟩ := LoopTree.bigger_root A (LoopTree.weight_large A h)
  exact ⟨s,u,v,hd.trans u,LoopTree.Addr n,inferInstance,_,LoopTree.graph p n,
    LoopTree.growth A.G n,LoopTree.tests A,_,LoopTree.vector_pos A s,LoopTree.eigen A e⟩

theorem improve_finite_rates (H : Growth p) (X : LocalTests p)
    (G : Current p μ d lo hi) (f : finiteRates p) :
    ∃ s > d, s < 1 ∧ Achievable s := by
  obtain ⟨_,_,A,k⟩ := beats_reset_budget H X G f (by positivity : (0:ℝ) < 5^d/2)
  exact A.achieves G.dpos k

theorem Achievable.improve (h : Achievable d) : ∃ s > d, Achievable s := by
  obtain ⟨hd,α,i,p,L,H,X,f,u,v⟩ := h
  obtain ⟨_,_,_,G⟩ := L.current H hd f u v
  obtain ⟨s,e,_,a⟩ := improve_finite_rates H X G L.finite
  exact ⟨s,e,a⟩

theorem Achievable.strict (h : Achievable d) : d < blockExponent := by
  obtain ⟨hd,α,i,p,L,H,X,f,u,v⟩ := h
  exact eigenvalue_gap L H X hd f u v

theorem Achievable.first : Achievable (log 2 / log 5) :=
  ⟨div_pos (log_pos (by norm_num)) (log_pos (by norm_num)),Unit,inferInstance,_,
    fives_graph,fives_growth,fives_tests,_,fun _ => one_pos,fives_eigen⟩

theorem no_best_finite : (∃ d, Achievable d) ∧
    (∀ d, Achievable d → ∃ s > d, Achievable s) :=
  ⟨⟨_,Achievable.first⟩,fun _ h => h.improve⟩

#print axioms Ready.achieves
#print axioms improve_finite_rates
#print axioms Achievable.improve
#print axioms no_best_finite
end
end Ties
