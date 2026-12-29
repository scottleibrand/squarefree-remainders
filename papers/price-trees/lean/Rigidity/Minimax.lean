import Rigidity.PressureGame

namespace Rigidity
open Finset
open scoped Classical
noncomputable section
variable {k : ℕ}

variable (L : SplitRows k)

theorem netPressure_convex (n : ℕ) : ConvexOn ℝ (conePrices L) (netPressure L n) := by
  refine ⟨cone_convex L,?_⟩
  intro x _ y _ a b ha hb _
  obtain ⟨g,hg,e⟩ := splitPressure_max L n (a • x + b • y)
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,sum_add_distrib,← mul_sum] at e
  have h : (∑ i : Slot k, if i.val < n then (a • x + b • y) i else 0) =
      a*(∑ i : Slot k, if i.val < n then x i else 0) +
      b*(∑ i : Slot k, if i.val < n then y i else 0) := by
    simp only [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i.val < n <;> simp [hi]
  unfold netPressure
  rw [e,h,smul_eq_mul,smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (splitPressure_support L n x hg) ha,
    mul_le_mul_of_nonneg_left (splitPressure_support L n y hg) hb]

def stagePay (p : Prices k) (w : Fin k → ℝ) :=
  ∑ i, w i * netPressure L i.val p

private theorem stagePay_convex (w : Fin k → ℝ) (hw : w ∈ probVectors (Fin k)) :
    ConvexOn ℝ (conePrices L) (fun p => stagePay L p w) := by
  refine ⟨cone_convex L,?_⟩
  intro x hx y hy a b ha hb he
  simp only [stagePay,smul_eq_mul,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hi := (netPressure_convex L i.val).2 hx hy ha hb he
  simp only [smul_eq_mul] at hi
  exact (mul_le_mul_of_nonneg_left hi (hw.1 i)).trans_eq (by ring)

private theorem stagePay_cont (w : Fin k → ℝ) : Continuous (fun p => stagePay L p w) := by
  refine continuous_finsetSum _ fun i _ => continuous_const.mul
    ((splitPressure_continuous L i.val).sub (continuous_finsetSum _ fun j _ => ?_))
  by_cases h : j.val < i.val <;> simp only [h,↓reduceIte] <;> fun_prop

private theorem unitWeight (i : Fin k) : Pi.single i (1:ℝ) ∈ probVectors (Fin k) := by
  refine ⟨fun j => ?_,by simp [Pi.single_apply]⟩
  rw [Pi.single_apply]; split <;> norm_num

theorem chronological_saddle (hk : 2 ≤ k) :
    ∃ p ∈ conePrices L, ∃ w ∈ probVectors (Fin k),
      IsSaddlePointOn (conePrices L) (probVectors (Fin k)) (stagePay L) p w := by
  obtain ⟨x,hx,_⟩ := cone_positive L hk
  refine Sion.exists_isSaddlePointOn' ⟨x,hx⟩ (cone_compact L)
    (fun w _ => (stagePay_cont L w).lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun w hw => (stagePay_convex L w hw).quasiconvexOn)
    (probVectors_convex _) (probVectors_compact _)
    (fun p _ => Continuous.upperSemicontinuous
      (show Continuous (stagePay L p) by unfold stagePay; fun_prop) |>.upperSemicontinuousOn _)
    (fun p _ => ConcaveOn.quasiconcaveOn ⟨probVectors_convex _,?_⟩)
    (cone_convex L) ⟨_,unitWeight ⟨0,by omega⟩⟩
  intro x _ y _ a b _ _ _
  simp only [stagePay,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
    sum_add_distrib,← mul_sum,le_refl]

theorem treeValue_attained (hk : 2 ≤ k) :
    ∃ p ∈ conePrices L, (∀ i : Fin k, netPressure L i.val p ≤ treeValue L) ∧
      ∃ w ∈ probVectors (Fin k), ∀ q ∈ conePrices L, treeValue L ≤ stagePay L q w := by
  obtain ⟨p,hp,w,hw,hs⟩ := chronological_saddle L hk
  have : Nonempty (Fin k) := ⟨⟨0,by omega⟩⟩
  let f (q : Prices k) := sSup (Set.range fun i : Fin k => netPressure L i.val q)
  have hlo (q : Prices k) : stagePay L q w ≤ f q := by
    calc
      _ ≤ ∑ i, w i * f q := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self i)) (hw.1 i)
      _ = _ := by rw [← sum_mul, hw.2, one_mul]
  have hhi (i : Fin k) : netPressure L i.val p ≤ stagePay L p w := by
    simpa [stagePay,Pi.single_apply] using hs p hp _ (unitWeight i)
  have he : treeValue L = stagePay L p w := by
    apply IsLeast.csInf_eq
    have h : f p ≤ stagePay L p w := csSup_le (Set.range_nonempty _) (by
      rintro _ ⟨i,rfl⟩; exact hhi i)
    refine ⟨⟨p,hp,h.antisymm (hlo p)⟩,?_⟩
    rintro _ ⟨q,hq,rfl⟩
    exact (hs q hq w hw).trans (hlo q)
  rw [he]
  exact ⟨p,hp,hhi,w,hw,fun q hq => hs q hq w hw⟩

theorem treeValue_nonneg (hk : 2 ≤ k) : 0 ≤ treeValue L := by
  obtain ⟨p,_,hp,_⟩ := treeValue_attained L hk
  obtain ⟨g,hg,e⟩ := splitPressure_max L 0 p
  obtain ⟨π,q,_,rfl⟩ := Set.mem_iUnion.mp hg
  simpa [netPressure,e,splitGradient] using hp ⟨0,by omega⟩

theorem treeEndpoint_lt_one (hk : 2 ≤ k) : treeEndpoint L < 1 := by
  exact (div_lt_one (by linarith [treeValue_nonneg L hk] : 0 < 1 + treeValue L)).mpr
    (by linarith)

theorem program_iff_endpoint (hk : 2 ≤ k) {b : ℝ} (hb : 0 ≤ b) :
    (∃ w, splitProgram L w b) ↔ b ≤ treeEndpoint L := by
  obtain ⟨p,hp,hi,w,hw,hq⟩ := treeValue_attained L hk
  have hv : 0 < 1 + treeValue L := by linarith [treeValue_nonneg L hk]
  constructor
  · rintro ⟨z,hz⟩
    apply (le_div_iff₀ hv).mpr
    have h : b ≤ (1-b) * treeValue L := calc
      _ ≤ _ := splitProgram_net hz p hp
      _ ≤ ∑ i, z i * treeValue L := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hi i) (hz.2.2.1 i)
      _ = _ := by rw [← sum_mul,hz.2.2.2.1]
    linarith
  intro e
  have h := e.trans_lt (treeEndpoint_lt_one L hk)
  have h0 := sub_nonneg.mpr h.le
  refine ⟨fun i => (1-b)*w i,hb,h,fun i => mul_nonneg h0 (hw.1 i),
    by rw [← mul_sum,hw.2,mul_one],fun q hq' => (program_net_iff _ _ _ _ hq').mpr ?_⟩
  simp only [mul_assoc,← mul_sum]
  exact le_trans (by linarith [(le_div_iff₀ hv).mp e] : b ≤ (1-b) * treeValue L)
    (mul_le_mul_of_nonneg_left (hq q hq') h0)

end
end Rigidity
