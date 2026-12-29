import Rigidity.LowerOrderFloor
namespace Rigidity
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p : Prices k} {A B : SplitSet k}
  {π : Equiv.Perm (Slot k)} {q : BitColumn k → ℝ} {v w : Slot k}

theorem lowerOrder_parent (hv : 0 < v.val) (L : SplitRows k) :
    ∃ w, directSplit L w v := by
  let s := univ.filter fun j => splitAncestor L j v
  have hs : s.Nonempty := by
    refine ⟨⟨0,by omega⟩,mem_filter.mpr ⟨mem_univ _,⟨hv,?_⟩⟩⟩
    intro t h
    have : t.val < 0 := h
    omega
  obtain ⟨w,hw,hm⟩ := s.exists_max_image id hs
  refine ⟨w,(mem_filter.mp hw).2,?_⟩
  rintro ⟨u,hwu,huv⟩
  exact hwu.1.not_ge (hm u (mem_filter.mpr ⟨mem_univ _,huv⟩))

theorem lowerOrder_predecessor {u : Slot k} (hd : directSplit L w v)
    (he : splitAncestor L u v) : u = w ∨ splitAncestor L u w := by
  rcases lt_trichotomy u w with h|e|h
  · exact Or.inr ⟨h,fun j hj =>
      (he.2 j hj).trans (hd.1.2 j (hj.trans h)).symm⟩
  · exact Or.inl e
  exact (hd.2 ⟨u,⟨h,fun j hj =>
    (hd.1.2 j hj).trans (he.2 j (hj.trans h)).symm⟩,he⟩).elim

theorem lowerCone.extend (hp : lowerCone L p) (ha : lowerIdeal L A) (hv : v ∉ A)
    (hb : lowerIdeal L (insert v A)) {x : ℝ} (hx : 0 < x)
    (h : ∀ u, splitAncestor L u v → 7/5 * p u ≤ x) :
    ∃ r : Prices k, lowerCone L r ∧ (∀ j ∈ A, r j = p j) ∧ r v = x := by
  let t := max 1 (x / p v)
  have ht : 1 ≤ t := le_max_left ..
  have ht' : 0 < t := zero_lt_one.trans_le ht
  let r (j : Slot k) := if j ∈ A then p j else if j = v then x else t * p j
  have hf (j) (hj : j ∈ A) : r j = p j := ite_eq_left hj
  have hr : r v = x := by simp [r,hv]
  have hu (j) (hj : j ∉ insert v A) : r j = t*p j := by
    simp only [mem_insert,not_or] at hj
    simp [r,hj]
  have hle (j) : r j ≤ t*p j := by
    by_cases hj : j ∈ insert v A
    · rcases mem_insert.mp hj with rfl|hj
      · rw [hr];exact (div_le_iff₀ (hp.1 _)).mp (le_max_right ..)
      rw [hf _ hj]
      exact le_mul_of_one_le_left (hp.1 _).le ht
    exact (hu j hj).le
  refine ⟨r,⟨fun j => ?_,fun i j he => ?_⟩,hf,hr⟩
  · unfold r; split_ifs
    · exact hp.1 _
    · exact hx
    exact mul_pos ht' (hp.1 _)
  by_cases hj : j ∈ insert v A
  · rcases mem_insert.mp hj with rfl|hj
    · have hi := (mem_insert.mp (hb _ _ he (mem_insert_self ..))).resolve_left he.1.ne
      rw [hr,hf i hi];exact h _ he
    rw [hf j hj,hf i (ha _ _ he hj)]
    exact hp.2 _ _ he
  rw [hu _ hj]
  exact (mul_le_mul_of_nonneg_left (hle i) (by norm_num : (0:ℝ) ≤ 7/5)).trans
    (by rw [mul_left_comm];exact mul_le_mul_of_nonneg_left (hp.2 _ _ he) ht'.le)

variable {j : ℕ}

def lowerGoal (k j : ℕ) : ℝ :=
  if j = 0 then 0 else 1 + (j:ℝ)^2 / (4 * (k:ℝ)^2)

theorem lowerGoal_bounds (hj : 0 < j) (hk : j ≤ k) :
    1 < lowerGoal k j ∧ lowerGoal k j ≤ 5/4 := by
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have hk' : (j:ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (0:ℝ) < k := hj'.trans_le hk'
  rw [lowerGoal,ite_eq_right hj.ne']
  refine ⟨lt_add_of_pos_right _ (by positivity),?_⟩
  have hh : (j:ℝ)^2 / (4*k^2) ≤ 1/4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith

theorem lowerGoal_rise (hj : 0 < j) (hk : j < k) :
    lowerGoal k j < lowerGoal k (j+1) := by
  have hp : (0:ℝ) < k := by exact_mod_cast hj.trans hk
  simp only [lowerGoal,ite_eq_right hj.ne',Nat.succ_ne_zero,↓reduceIte,Nat.cast_add,Nat.cast_one]
  exact add_lt_add_right (div_lt_div_of_pos_right (by nlinarith [Nat.cast_nonneg (α:=ℝ) j])
    (by positivity)) _


end
end Rigidity
