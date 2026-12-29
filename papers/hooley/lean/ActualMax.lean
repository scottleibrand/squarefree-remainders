import Height

/-! The half-open counts have an actual maximizer even though the shifts
range over all of ℝ and the counts can jump at endpoints. -/
open Set
noncomputable section
namespace DeltaLimit

theorem delta_attained (n : ℕ) (w : ℝ) :
    IsGreatest (range (fun a : ℝ =>
      (↑(n.divisors.filter fun d : ℕ => Real.log d ∈ Ioc a (a+w)).card : ℝ))) (delta n w) := by
  let f (a : ℝ) := (↑(n.divisors.filter fun d : ℕ =>
    Real.log d ∈ Ioc a (a+w)).card : ℝ)
  have h : (range f).Finite := by
    refine ((finite_Iic n.divisors.card).image (fun m : ℕ => (m:ℝ))).subset ?_
    rintro _ ⟨a,rfl⟩
    exact ⟨_,Finset.card_filter_le _ _,rfl⟩
  obtain ⟨m,hm,hmax⟩ := h.isCompact.exists_isMaxOn (range_nonempty f)
    (continuousOn_id : ContinuousOn (fun x : ℝ => x) _)
  have hg : IsGreatest (range f) m := ⟨hm,fun y hy => hmax hy⟩
  change IsGreatest (range f) (⨆ a, f a)
  rwa [hg.isLUB.ciSup_eq]

#print axioms delta_attained
end DeltaLimit
