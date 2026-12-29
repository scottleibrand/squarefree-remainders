import Packing

/-! Price-tree obstruction up to single-test slope estimates and the
finite antichain estimate. The latter has no schedule weights. -/
namespace Ties
open Real Finset
noncomputable section

def Prices (p : Word → ℝ) (d K : ℝ) :=
  ∀ n (A : Word → ℝ), Times (nodes n) A → ∀ r ∈ nodes n,
    ∃ q : Word → ℝ, (∀ i ∈ cut r (level n), 0 < q i) ∧
      (∑ i ∈ cut r (level n), (q i)^(-d) ≤ K) ∧
      ∀ (Q : Priority p) t, r ∈ active (nodes n) A t →
        income Q r (active (nodes n) A t) q ≤ 1

variable {d lo hi K δ τ : ℝ} {p μ : Word → ℝ} {n : ℕ}

theorem nodes_tree (n : ℕ) : Ancestral (nodes n) := by
  intro u h
  exact ⟨List.nil_prefix,fun a _ e => nodes_mem.mpr (e.length_le.trans (nodes_mem.mp h))⟩

namespace Current
variable (G : Current p μ d lo hi)
include G

lemma pays (H : Growth p) (n : ℕ) : Charge (nodes n) (terminal p μ n) := by
  constructor
  · intro x
    unfold terminal; split
    · exact (div_pos (G.positive H _) (H.pos _)).le
    · exact le_rfl
  · intro x hx
    exact ite_eq_right (fun g : x.length = n => hx (nodes_mem.mpr g.le))

theorem funds (H : Growth p) (hδ : 0 < δ) (hτ : 0 < τ)
    (e : τ^d * hi * K = lo/2) (pr : Prices p d K) (U : Finset Word) :
    let T := powerClock H G.dpos (div_pos G.high hδ)
    ∃ V c, Funding T δ (τ*lo/(2*(hi/δ))) U V c := by
  let n := U.sup List.length + 1
  have small (x) (h : x ∈ U) : x.length < n :=
    Nat.lt_succ_of_le (Finset.le_sup (f:=List.length) h)
  refine ⟨nodes n,terminal p μ n,⟨fun x h => nodes_mem.mpr (small x h).le,
    nodes_tree n,G.pays H n,fun x h => ite_eq_right (small x h).ne,?_,?_,?_⟩⟩
  · rw [terminal_sum,←G.unit n]
    exact sum_congr rfl (fun x _ => mul_div_cancel₀ _ (H.pos x).ne')
  · intro r hr
    rw [terminal_cut]
    have eq : (∑ i ∈ cut r (level n), p i*(μ i/p i)) = μ r := by
      rw [←G.level_sum (nodes_mem.mp hr)]
      exact sum_congr rfl (fun x _ => mul_div_cancel₀ _ (H.pos x).ne')
    rw [eq]
    apply (G.above r).trans_eq
    change _ = hi/δ * (p r)^(-d)/p r * (δ*p r)
    have := H.pos r
    field_simp
  · intro Q A a r er
    obtain ⟨q,positive,pack,slope⟩ := pr n A a r er
    exact ⟨q,slope Q,G.comparison H (div_pos G.high hδ) hτ e (nodes_mem.mp er) positive pack⟩

theorem infinite (H : Growth p) (pass : Pass p) (Y : SlopeBounds p δ)
    (hK : 0 < K) (pr : Prices p d K) : ¬finiteRates p := by
  obtain ⟨t,ht,eq⟩ := threshold G.dpos G.low G.high hK
  have high := G.high
  have low := G.low
  have pos := Y.pos
  exact funded_obstruction H Y pass (G.mass H (div_pos G.high Y.pos))
    (by positivity : 0 < t*lo/(2*(hi/δ))) (G.funds H Y.pos ht eq pr)

end Current
#print axioms Current.funds
#print axioms Current.infinite
end
end Ties
