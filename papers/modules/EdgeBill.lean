import EdgeGroups

/-! Full groups are charged by incidence, and a single split group costs at most one extra binomial term. -/
namespace EdgeLaw
open Finset Real Filter BinaryLayer Representation Spread PowerStatement JointStatement
open scoped Classical
noncomputable section
variable {h L k r n B T x y : ℕ} {δ η z : ℝ} {s t : Finset ℕ}

open Terminal TerminalStatement

def live (h k r n : ℕ) := (layer h (k+r)).filter fun s =>
  ∃ t ∈ viable h k n, belongs h s t

lemma costs (eq : h = k+r+1) (lo : 2^h ≤ n) :
    size (live h k r n)*((k+r).choose r:ℝ) ≤
    size (viable h k n)*(((r+1).choose r:ℝ)+1) := by
  let F := viable h (k+r) n
  let G := (layer h (k+r)).filter (crosses h k n)
  have cut : live h k r n ⊆ F ∪ G := by
    intro s xs
    obtain ⟨m,z⟩ := mem_filter.mp xs
    rcases lt_or_ge (value s) n with l|l
    · exact mem_union_left _ (mem_filter.mpr ⟨m,l⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨m,l,z⟩)
  have cap : size (live h k r n) ≤ size F + 1 := by
    have a := (card_le_card cut).trans ((card_union_le ..).trans
      (Nat.add_le_add_left (one_split h k r n) _))
    unfold size
    exact_mod_cast a
  have e : size F*((k+r).choose r:ℝ) ≤ size (viable h k n)*((r+1).choose r:ℝ) := by
    rw [show r+1=h-k by omega,← PlusRow.all_incidence]
    exact PlusRow.upper (filter_subset ..) (filter_subset ..)
  have i : layer (k+r) k ⊆ viable h k n := by
    intro t ht
    obtain ⟨inc,len⟩ := layer_mem.mp ht
    exact mem_filter.mpr ⟨layer_mem.mpr ⟨inc.trans (slots_mono (by omega)),len⟩,
      (small_value inc).trans_le (by rwa [← eq])⟩
  have z := size_mono i
  rw [size,layer_card,Nat.choose_symm_of_eq_add (show k+r=k+r from rfl)] at z
  exact (mul_le_mul_of_nonneg_right cap (by positivity)).trans (by
    rw [add_mul,one_mul,mul_add,mul_one]
    exact add_le_add e z)

lemma each {m : ℕ} (cy : cycle B T) (dp : 0 < δ)
    (samp : Terminal.sampling B T h (m+1) δ)
    (fac : ((m+1).factorial:ℝ) ≤ δ*h) (half : h ≤ 2*k)
    (s : Finset ℕ) (n : ℕ) :
    |deviation B T (m+1) (target B n s) (choices h (m+1) n s)| ≤
      5*δ*(2:ℝ)^(m+1)*((k+(m+1)).choose (m+1):ℝ) := by
  have u : ((m+1).factorial:ℝ) *
      |deviation B T (m+1) (target B n s) (choices h (m+1) n s)| ≤ 5*δ*(h:ℝ)^(m+1) := by
    unfold choices
    split
    · refine (basic cy samp (run_le ..) _).trans ?_
      gcongr
      norm_num
    exact slices cy samp fac (run_le ..) _ _
  have l := u.trans (mul_le_mul_of_nonneg_left (Screen.alphabet half (m+1)) (by positivity))
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul] at l
  apply le_of_mul_le_mul_left _ (show 0 < ((m+1).factorial:ℝ) by positivity)
  exact l.trans_eq (by ring)

def mix (B T h k r n : ℕ) :=
  ∑ s ∈ layer h (k+r), model B T r (target B n s) * size (part h (viable h k n) s)

lemma total_cost {m : ℕ} (cy : cycle B T) (dp : 0 < δ)
    (samp : Terminal.sampling B T h (m+1) δ)
    (fac : ((m+1).factorial:ℝ) ≤ δ*h) (half : h ≤ 2*k)
    (eq : h = k+(m+1)+1) (lo : 2^h ≤ n) :
    |size (screened B h k n) - mix B T h k (m+1) n| ≤
      5*δ*(2:ℝ)^(m+1)*((((m+1)+1).choose (m+1):ℝ)+1)*size (viable h k n) := by
  let r := m+1
  let C := 5*δ*(2:ℝ)^r
  have cp : 0 ≤ C := by unfold C;positivity
  let P (s : Finset ℕ) := ∃ t ∈ viable h k n, belongs h s t
  unfold mix
  rw [← partition (F:=screened B h k n) (k:=k) (j:=m+1)
    ((filter_subset ..).trans (filter_subset ..)) (by omega),← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  refine le_trans (b:=∑ s ∈ layer h (k+r), flag (P s)*(C*((k+r).choose r:ℝ))) ?_ ?_
  · apply sum_le_sum
    intro s xs
    by_cases a : P s
    · rw [yes a,one_mul,group_count xs,group_size xs]
      exact each cy dp samp fac half _ _
    have b (F : Finset (Finset ℕ)) (u : F ⊆ viable h k n) : size (part h F s) = 0 := by
      have empty : part h F s = ∅ := eq_empty_of_forall_notMem (fun t ht =>
        a ⟨t,u (mem_filter.mp ht).1,(mem_filter.mp ht).2⟩)
      simp [size,empty]
    rw [b (screened B h k n) (filter_subset ..),b _ (Subset.refl _),no a,mul_zero,sub_self,abs_zero,zero_mul]
  rw [← sum_mul,flag_sum]
  change size (live h k r n) * (C * _) ≤ C * _ * _
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (costs eq lo) cp).trans_eq (by ring)

#print axioms costs
#print axioms total_cost
end
end EdgeLaw
