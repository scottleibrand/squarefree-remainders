import Rigidity.PriceCopy
import Rigidity.SharpPrices
import Rigidity.PriceCut

namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section
variable {k m n : ℕ} {L : SplitRows k} {p q : Prices k} {W : Slot k → List Bool}
  {z d R : ℝ}
variable {M : SplitRows m} {V : Slot m → List Bool} {A : SplitSet m} {u : List Bool}
  {f : Slot m → Slot k} {i j : Slot m}

def priceGraft (W : Slot k → List Bool) (p : Prices k) (x : PriceBox) :=
  (∀ a : Slot k, W a = [] → ∀ j, p j = p a * priceAt x (W j)) ∧
  ∀ v b, (¬∃ j, W j = v ++ [b]) → (x v b : ℝ) = sharpU

theorem price_graft (hk : 2 ≤ k) (h : SpectralLabels L W) (hp : SharpSeries L 1 p) :
    ∃ x, priceGraft W p x := by
  have hr := hp.ranges hk h.canonical
  have aux (v : List Bool) (b : Bool) : ∃ r : Set.Icc (5/2:ℝ) 5,
      (∀ i j, W i = v → W j = v ++ [b] → p j = p i * r.val) ∧
      ((¬∃ j, W j = v ++ [b]) → r.val = sharpU) := by
    by_cases hj : ∃ j, W j = v ++ [b]
    · obtain ⟨j,hj⟩ := hj
      obtain ⟨i,hi⟩ := h.closed j v ⟨[b],hj.symm⟩
      have hd := (price_direct h i j b (by rw [hi,hj])).1
      refine ⟨⟨p j / p i,by linarith [hr.lo _ _ hd,sharp_ratio_bounds.1],
        by linarith [hr.hi _ _ hd,sharp_U]⟩,?_,fun e => (e ⟨j,hj⟩).elim⟩
      intro i' j' hi' hj'
      rw [h.inj (hi'.trans hi.symm),h.inj (hj'.trans hj.symm)]
      exact (mul_div_cancel₀ (p j) (hr.pos i).ne').symm
    refine ⟨⟨sharpU,?_,by linarith [sharp_U]⟩,fun i j _ he => (hj ⟨j,he⟩).elim,fun _ => rfl⟩
    change 5/2 ≤ log 2 / sharpQ
    rw [le_div_iff₀ sharpQ_pos]
    unfold sharpQ
    linarith [precise_q.2,log_two_gt_d9]
  choose x hx using aux
  refine ⟨x,?_,fun v b => (hx v b).2⟩
  intro a ha j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_cases hz : j.val = 0
    · have e := price_zero h hz
      rw [e,priceAt,mul_one,h.inj (e.trans ha.symm)]
    obtain ⟨i,hd⟩ := lowerOrder_parent (show 0 < j.val by omega) L
    have he := h.direct.mp hd
    exact ((hx _ _).1 i j rfl he).trans (by rw [ih i hd.1.1,he,priceAt_child,mul_assoc])

theorem priceGraft_at {x : PriceBox} (h : SpectralLabels L W) (hg : priceGraft W p x)
    {a j : Slot k} (e : W j = W a ++ u) :
    p j = p a * priceAt (priceShift (W a) x) u := by
  obtain ⟨i,hi⟩ := h.closed a [] (by simp)
  rw [hg.1 i hi j,hg.1 i hi a,e,priceAt_append,mul_assoc]


end
end Rigidity
