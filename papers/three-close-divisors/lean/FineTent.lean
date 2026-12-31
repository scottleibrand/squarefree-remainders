import TightReal
/-! Explicit forms of the lower construction in Publish's TripleTentBands
and TripleTentLocate. The transition width may shrink with the cutoff. -/
namespace TripleCount.Tent
open Real TripleEntropy Filter
noncomputable section
variable {v w c : ℝ} {K : ℕ}

lemma span {A B : ℝ} (h : A ≤ B) :
    flatBend A - flatBend B ≤ 2 * (B-A) :=
  (Shape.fall h).trans (mul_le_mul_of_nonneg_right (Shape.slopeUp A) (sub_nonneg.mpr h))

theorem massFloor (hv : v ∈ Set.Ioo (1/log 3) 1) (eq : equation v = 0)
    (hw : 0 < w) (h : 1/v < c-w/2) (u : c+w/2 < log 3) (hk : 0 < K)
    (room : 8 ≤ w * K) :
    w^2/8*K ≤ mass w c (baseline v K) (bendIndex v K) := by
  obtain ⟨A,B,pa,ab,j,e,f⟩ := band hv eq hw h u
  have p : 0 < B-A := sub_pos.mpr ab
  have width : w ≤ 2*(B-A) := by linarith only [span ab.le,e,f]
  have big : 4/(B-A) ≤ K := by
    rw [div_le_iff₀ p]
    linarith only [room,mul_le_mul_of_nonneg_right width (Nat.cast_nonneg (α:=ℝ) K)]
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
  linarith only [mul_le_mul_of_nonneg_right wide (half_pos hw).le,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right width hw.le) k.le]

theorem explicitLocation (hv : v ∈ Set.Ioo (1/log 3) 1) (eq : equation v = 0)
    (hw : 0 < w) (gap : 6*w ≤ log 3 - 1/v) (hk : 0 < K) (room : 8 ≤ w * K) :
    Localized v w (w/4) K ∧ w^2/8*K ≤ mass w (high w) (baseline v K) (bendIndex v K) ∧
      w^2/8*K ≤ mass w (low v w) (baseline v K) (bendIndex v K) := by
  have a := massFloor hv eq hw (c:=high w)
    (by unfold high;linarith) (by unfold high;linarith) hk room
  have b := massFloor hv eq hw (c:=low v w)
    (by unfold low;linarith) (by unfold low;linarith) hk room
  obtain ⟨x,hx,fx⟩ := cover hv eq (c:=log 3-w) (by linarith) (by linarith)
  have start : flatBend (3/2) = log 3 := by rw [flatBend,max_self,bot]
  have px : 0 < w/4 := by positivity
  have sx : 3/2+2*(w/4) ≤ x := by linarith only [span hx.1.le,fx,start]
  have big : 1/(w/4) ≤ K := (div_le_iff₀ px).mpr (by linarith only [room])
  have pk : (0:ℝ) < K := by positivity
  have pm : 0 < w^2/8 := by positivity
  refine ⟨⟨(mul_pos pm pk).trans_le a,(mul_pos pm pk).trans_le b,?_,split hk hw gap⟩,a,b⟩
  intro k kr pos
  have lo : x < node K (k+1) := by
    by_contra! bad
    have z := (bendAnti bad).trans (meanEdges hk k).1
    simp only [baseline,kr,↓reduceIte,baseBefore hv eq hk kr,high] at pos
    have outp : pulse w (log 3-2*w) (reference K k) = 0 :=
      out (by linarith [le_abs_self (reference K k-(log 3-2*w))])
    linarith
  have d := (lt_div_iff₀ pk).mp lo
  push_cast at d
  linarith only [d,(div_le_iff₀ px).mp big,mul_le_mul_of_nonneg_right sx pk.le]
end
end TripleCount.Tent
#print axioms TripleCount.Tent.massFloor
#print axioms TripleCount.Tent.explicitLocation
