import Rigidity.ConvSaddle

/-! A shifted simplex and the finite flow alternative replace the logarithmic
barrier calculation in the choice of strictly positive prices. -/
namespace Rigidity
open Finset
open scoped Classical
noncomputable section
variable {ι : Type} [Fintype ι] {edge : ι → ι → Prop} {c : ℝ}

theorem convex_flowPrices (edge : ι → ι → Prop) (c : ℝ) :
    Convex ℝ (flowPrices edge c) := by
  intro p hp q hq a b ha hb hab
  refine ⟨convex_probVec ι hp.1 hq.1 ha hb hab,fun i j he => ?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left (hp.2 i j he) ha,
    mul_le_mul_of_nonneg_left (hq.2 i j he) hb]

theorem compact_flowPrices (edge : ι → ι → Prop) (c : ℝ) :
    IsCompact (flowPrices edge c) := by
  have he : flowPrices edge c =
      probVectors ι ∩ ⋂ i, ⋂ j, ⋂ _ : edge i j, {p | c * p i ≤ p j} := by
    ext p; simp [flowPrices]
  rw [he]
  refine (probVectors_compact ι).inter_right (isClosed_iInter fun i =>
    isClosed_iInter fun j => isClosed_iInter fun _ => ?_)
  exact isClosed_le (by fun_prop) (by fun_prop)

theorem active_hull {K : Set (ι → ℝ)} {p g : ι → ℝ}
    (hg : g ∈ convexHull ℝ K) (hu : ∀ h ∈ K, priceEval p h ≤ priceEval p g) :
    g ∈ convexHull ℝ {h ∈ K | ∀ z ∈ K, priceEval p z ≤ priceEval p h} := by
  obtain ⟨J,hJ,z,w,hz,_,hw,hs,he⟩ := eq_pos_convex_span_of_mem_convexHull hg
  have heq (i : J) : priceEval p (z i) = priceEval p g := by
    have hle (i : J) (_ : i ∈ univ) : w i * priceEval p (z i) ≤ w i * priceEval p g :=
      mul_le_mul_of_nonneg_left (hu _ (hz ⟨i,rfl⟩)) (hw i).le
    apply mul_left_cancel₀ (hw i).ne'
    apply ((sum_eq_sum_iff_of_le hle).mp _ i (mem_univ i))
    rw [← sum_mul,hs,one_mul,← he]
    unfold priceEval
    simp only [sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by ring
  rw [← he]
  refine (convex_convexHull ℝ _).sum_mem (fun i _ => (hw i).le) hs ?_
  intro i _
  exact subset_convexHull ℝ _ ⟨hz ⟨i,rfl⟩,fun t ht => (hu t ht).trans_eq (heq i).symm⟩

private theorem shift_exists {X K : Set (ι → ℝ)} {z : ι → ℝ} {δ : ℝ}
    (hX : IsCompact X) (cx : Convex ℝ X) (hz : z ∈ X)
    (hzp : ∀ i, 0 < z i) (hx : ∀ p ∈ X, ∀ i, 0 ≤ p i)
    (hK : IsCompact K) (hn : K.Nonempty) (hd : 0 < δ) :
    ∃ Q : Set (ι → ℝ), Q.Nonempty ∧ IsCompact Q ∧ Convex ℝ Q ∧
      Q ⊆ X ∧ (∀ p ∈ Q, ∀ i, 0 < p i) ∧
      ∀ g ∈ K, (∀ p ∈ Q, δ ≤ priceEval p g) → ∀ q ∈ X, 0 < priceEval q g := by
  obtain ⟨u,_,hu⟩ := hK.exists_isMaxOn hn (f := priceEval z) (by unfold priceEval; fun_prop)
  let M := |priceEval z u| + δ + 1
  have hm : 0 < M := by unfold M; positivity
  let a := δ/M
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < 1-a := sub_pos.mpr ((div_lt_one hm).mpr
    (by unfold M; linarith [abs_nonneg (priceEval z u)]))
  let d (p : ι → ℝ) := a • z + (1-a) • p
  refine ⟨d '' X,⟨_,z,hz,rfl⟩,hX.image (by unfold d; fun_prop),?_,?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ s t hs ht hst
    refine ⟨_,cx hx hy hs ht hst,?_⟩
    ext i
    simp only [d,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination -(a*z i) * hst
  · rintro _ ⟨p,hp,rfl⟩
    exact cx hz hp ha.le hb.le (by ring)
  · rintro _ ⟨p,hp,rfl⟩ i
    exact add_pos_of_pos_of_nonneg (mul_pos ha (hzp i)) (mul_nonneg hb.le (hx p hp i))
  · intro g hg h q hq
    have bd := h _ ⟨q,hq,rfl⟩
    have e : priceEval (d q) g = a*priceEval z g + (1-a)*priceEval q g := by
      simp only [priceEval,d,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
        sum_add_distrib,mul_sum]
    rw [e] at bd
    have hlt : a*priceEval z g < δ := by
      have huv : priceEval z g ≤ priceEval z u := hu hg
      have he : a*M = δ := div_mul_cancel₀ _ hm.ne'
      exact (mul_lt_mul_of_pos_left (show priceEval z g < M by
        unfold M; linarith [le_abs_self (priceEval z u)]) ha).trans_eq he
    exact pos_of_mul_pos_right (by linarith : 0 < (1-a)*priceEval q g) hb.le


/-- A finite pressure margin on the normalized price cone gives a
strictly positive price and a convex combination of its maximizing
gradients with a strictly positive surplus after edge transfers.
The transfers need not be supported only on tight edges. -/
theorem optimal_flow {K : Set (ι → ℝ)} {δ : ℝ}
    (hK : IsCompact K) (hd : 0 < δ)
    (hz : ∃ z ∈ flowPrices edge c, ∀ i, 0 < z i)
    (hgap : ∀ p ∈ flowPrices edge c, (∀ i, 0 < p i) → ∃ g ∈ K, δ ≤ priceEval p g) :
    ∃ p ∈ flowPrices edge c, (∀ i, 0 < p i) ∧
      ∃ g ∈ convexHull ℝ {h ∈ K | ∀ q ∈ K, priceEval p q ≤ priceEval p h},
      ∃ f : ι → ι → ℝ, flowValid edge f ∧ ∀ i, 0 < g i + flowGain c f i := by
  obtain ⟨z,hz,hzp⟩ := hz
  obtain ⟨u,hu,_⟩ := hgap z hz hzp
  have hn : (convexHull ℝ K).Nonempty := ⟨u,subset_convexHull ℝ K hu⟩
  obtain ⟨Q,hne,hc,hv,hx,hp,hl⟩ := shift_exists (compact_flowPrices edge c)
    (convex_flowPrices edge c) hz hzp (fun _ h => h.1.1) (compact_hull hK) hn hd
  obtain ⟨p,hpq,g,hg,hs⟩ := saddle_eval hne hn hv (convex_convexHull ℝ K) hc (compact_hull hK)
  refine ⟨p,hx hpq,hp p hpq,g,active_hull hg (fun q hq =>
    hs p hpq q (subset_convexHull ℝ K hq)),positive_flow ⟨z,hz⟩ (hl g hg ?_)⟩
  obtain ⟨g',hg',hgδ⟩ := hgap p (hx hpq) (hp p hpq)
  exact fun x h => hgδ.trans (hs x h g' (subset_convexHull ℝ K hg'))

end
end Rigidity
