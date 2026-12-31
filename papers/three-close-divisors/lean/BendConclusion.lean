import BendApplication
namespace TripleBend
open Real Filter TripleCount TripleEntropy AiryODE
noncomputable section

theorem path {v : ℝ} (h : RootRate v) : PathLaw v (intrinsic v) := by
  obtain ⟨A,a,b⟩ := longPrice h
  obtain ⟨L,e⟩ := eventually_atTop.mp b
  obtain ⟨D,d,r⟩ := shortPrice h (intrinsicNN h) L
  refine ⟨max A D, lt_max_of_lt_left a,?_⟩
  intro K x s u t j q
  have p := zero_lt_one.trans_le u
  rcases le_total K L with k|k
  · exact (r K k x s u t j).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (exp_pos _).le)
  exact (e K k x s u t q).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (exp_pos _).le)

theorem fullTime {v : ℝ} (h : RootRate v) :
    CapHistory.TimeGoal (leadingCost v) (airyCost v) (powerTerm v) := by
  have z := clockLaw h (intrinsicNN h) (path h)
  rwa [intrinsic,div_mul_cancel₀ _ (rootPos (positiveCentre h)).ne'] at z

theorem rootExists : ∃! v : ℝ, RootRate v := by
  obtain ⟨v,⟨lo,eq⟩,uniq⟩ := unique_root
  exact ⟨v,⟨lo,eq⟩,fun w h => uniq w ⟨h.range,h.eq⟩⟩

end
end TripleBend
#print axioms TripleBend.path
#print axioms TripleBend.fullTime
#print axioms TripleBend.rootExists
