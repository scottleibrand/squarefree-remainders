import TripleTentAdjusted
namespace TripleCount.Tent
open Real TripleEntropy Set Filter
noncomputable section
variable {v w c : ℝ}

lemma cover (hv : v ∈ Ioo (1/log 3) 1) (eq : equation v = 0)
    (h : 1/v < c) (u : c < log 3) :
    ∃ x ∈ Ioo (3/2) (TripleEntropy.join v), flatBend x = c := by
  have g := gp0
  have vp : 0 < v := lt_trans (by positivity : 0 < 1/log 3) hv.1
  have j : 3/2 < TripleEntropy.join v := (join_range vp eq).1
  have a : flatBend (3/2) = log 3 := by rw [flatBend,max_self,bot]
  have b : flatBend (TripleEntropy.join v) = 1/v := by
    rw [flatBend,max_eq_right j.le,TripleEntropy.top vp]
  obtain ⟨x,hx,k⟩ := intermediate_value_Icc' j.le bendCont.continuousOn
    (show c ∈ Icc (flatBend (TripleEntropy.join v)) (flatBend (3/2)) by rw [a,b];exact ⟨h.le,u.le⟩)
  refine ⟨x,⟨lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_⟩,k⟩
  · intro e
    rw [←e,a] at k
    linarith
  · intro e
    rw [e,b] at k
    linarith

lemma band (hv : v ∈ Ioo (1/log 3) 1) (eq : equation v = 0)
    (hw : 0 < w) (h : 1/v < c-w/2) (u : c+w/2 < log 3) :
    ∃ A B, 3/2 < A ∧ A < B ∧ B < TripleEntropy.join v ∧
      flatBend A = c+w/2 ∧ flatBend B = c-w/2 := by
  obtain ⟨A,a,e⟩ := cover hv eq (by linarith : 1/v < c+w/2) u
  obtain ⟨B,b,f⟩ := cover hv eq h (by linarith : c-w/2 < log 3)
  refine ⟨A,B,a.1,?_,b.2,e,f⟩
  by_contra! k
  linarith [bendAnti k]

theorem linearMass (hv : v ∈ Ioo (1/log 3) 1) (eq : equation v = 0)
    (hw : 0 < w) (h : 1/v < c-w/2) (u : c+w/2 < log 3) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ K : ℕ in atTop,
      M*K ≤ mass w c (baseline v K) (bendIndex v K) := by
  obtain ⟨A,B,pa,ab,j,e,f⟩ := band hv eq hw h u
  have p : 0 < B-A := sub_pos.mpr ab
  refine ⟨(B-A)/2*(w/2),by positivity,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4/(B-A))),
    eventually_gt_atTop 0] with K big hk
  have k : (0:ℝ) < K := by positivity
  let l := ⌊A*K⌋₊+1
  let r := ⌊B*K⌋₊
  have pa' : 0 < A := by linarith
  have pb : 0 < B := by linarith
  have hi : (l:ℝ) ≤ A*K+1 := by unfold l;push_cast; exact add_le_add (Nat.floor_le (by positivity)) le_rfl
  have lo : B*K < (r:ℝ)+1 := Nat.lt_floor_add_one _
  have rr : r ≤ bendIndex v K := by
    apply Nat.floor_mono
    rw [hingeJoin] at j
    rw [div_eq_mul_one_div,mul_comm (K:ℝ)]
    exact mul_le_mul_of_nonneg_right j.le k.le
  have wide : (B-A)/2*K ≤ (r:ℝ)-l := by
    linarith only [hi,lo,(div_le_iff₀ p).mp big]
  have le : l ≤ r := by
    exact_mod_cast (show (l:ℝ) ≤ r by linarith [mul_pos (half_pos p) k])
  have item (i) (hi : i ∈ Finset.Ico l r) :
      w/2 ≤ pulse w c (baseline v K i) := by
    obtain ⟨il,ir⟩ := Finset.mem_Ico.mp hi
    have low : A ≤ node K i := (le_div_iff₀ k).mpr ((Nat.lt_floor_add_one _).le.trans
      (by exact_mod_cast il))
    have up : node K (i+1) ≤ B := (div_le_iff₀ k).mpr
      ((show ((i+1:ℕ):ℝ) ≤ r by exact_mod_cast ir).trans (Nat.floor_le (by positivity)))
    have bnd := meanEdges hk i
    have ih := ir.trans_le rr
    simp only [baseline,ih,↓reduceIte,baseBefore hv eq hk ih]
    apply le_trans _ (le_max_right _ _)
    rw [le_sub_comm,abs_le]
    constructor <;> linarith only [e,f,bendAnti low,bendAnti up,bnd.1,bnd.2]
  have total := Finset.sum_le_sum item
  rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub le] at total
  refine le_trans ?_ (le_trans total (Finset.sum_le_sum_of_subset_of_nonneg
    (fun i hi => Finset.mem_range.mpr ((Finset.mem_Ico.mp hi).2.trans_le rr))
    (fun _ _ _ => nn)))
  linarith only [mul_le_mul_of_nonneg_right wide (half_pos hw).le]
end
end TripleCount.Tent
#print axioms TripleCount.Tent.cover
#print axioms TripleCount.Tent.linearMass
