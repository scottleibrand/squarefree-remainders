import Rigidity.NecDecode
namespace Rigidity
open Finset Filter Real Module Submodule
open scoped Classical Topology
noncomputable section
variable {k r n : ℕ}

variable {v : Fin (r+1) → BitColumn k} {t : Fin (r+1) → ℝ}
    {W : Fin (r+1) → RowSpace k} {b T C : ℝ} {A A' : Finset ℕ}


def necLaw (z : BitColumn k → ℕ) (x : BitColumn k) : ℝ :=
  if (∑ y, z y) = 0 then (if x = fun _ => false then 1 else 0)
  else (z x:ℝ) / (∑ y, z y : ℕ)

theorem nec_nonneg (z : BitColumn k → ℕ) (x) : 0 ≤ necLaw z x := by
  unfold necLaw; split_ifs <;> positivity

theorem nec_total (z : BitColumn k → ℕ) : ∑ x, necLaw z x = 1 := by
  by_cases h : ∑ x, z x = 0
  · simp [necLaw,h]
  simp only [necLaw,h,ite_false,div_eq_mul_inv,← sum_mul,← Nat.cast_sum]
  exact mul_inv_cancel₀ (by exact_mod_cast h)

theorem necLaw_mul (z : BitColumn k → ℕ) (x) :
    ((∑ y, z y : ℕ):ℝ) * necLaw z x = z x := by
  have h : z x ≤ ∑ y, z y := single_le_sum (f:=z) (by intros; omega) (mem_univ x)
  unfold necLaw; split
  next he => simp [he,show z x = 0 by omega]
  next he => exact mul_div_cancel₀ _ (by exact_mod_cast he)

def necEq (W : RowSpace k) (x y : BitColumn k) := liftBits x - liftBits y ∈ W

theorem nec_bounds (z : BitColumn k → ℕ) (W : RowSpace k) (x : BitColumn k) :
    necLaw z x ≤ blockMass (necLaw z) (necEq W) x ∧
    blockMass (necLaw z) (necEq W) x ≤ 1 := by
  have e : necEq W x x := by simp [necEq]
  constructor
  · unfold blockMass
    apply le_trans _ (single_le_sum (f:=fun y => if necEq W x y then necLaw z y else 0)
      (by intros; split <;> simp [nec_nonneg]) (mem_univ x))
    simp [e]
  rw [← nec_total z]
  refine sum_le_sum fun y _ => ?_
  split <;> simp [nec_nonneg]

theorem nec_entropy_bounds (z : BitColumn k → ℕ) (W : RowSpace k) :
    0 ≤ partitionEntropy (necLaw z) (necEq W) ∧
    partitionEntropy (necLaw z) (necEq W) ≤ (Fintype.card (BitColumn k):ℝ) := by
  rw [partitionEntropy,← sum_neg_distrib]
  have h (x : BitColumn k) : 0 ≤ -(necLaw z x * log (blockMass (necLaw z) (necEq W) x)) ∧
      -(necLaw z x * log (blockMass (necLaw z) (necEq W) x)) ≤ 1 := by
    obtain ⟨ha,hb⟩ := nec_bounds z W x
    have hx := nec_nonneg z x
    have hh := log_nonpos (hx.trans ha) hb
    refine ⟨neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hx hh),?_⟩
    rcases hx.eq_or_lt with he|he
    · simp [←he]
    have h1 := log_le_sub_one_of_pos (inv_pos.mpr he)
    rw [log_inv] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hx
    rw [mul_sub,mul_inv_cancel₀ he.ne'] at h2
    linarith [mul_le_mul_of_nonneg_left (log_le_log he ha) hx]
  exact ⟨sum_nonneg (fun x _ => (h x).1),(sum_le_sum fun x _ => (h x).2).trans (by simp)⟩

def necMatch (w : NecSample v t b T A) (i : Fin (r+1)) (m : ℕ) :=
  m ∈ necRest w ∧ necCell t b T i m

def necHist (S : Finset ℕ) (w : NecSample v t b T A) (i : Fin (r+1)) (y : BitColumn k) :=
  (univ.filter (fun m : ↥S => necMatch w i m.val ∧ w.x m.val = y)).card

theorem nec_hist_sum (S : Finset ℕ) (w : NecSample v t b T A) (i : Fin (r+1)) :
    ∑ y, necHist S w i y =
      (univ.filter (fun m : ↥S => necMatch w i m.val)).card := by
  simp only [necHist,card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  by_cases h : necMatch w i m.val <;> simp [h]

theorem nec_hist_bound (S : Finset ℕ) (w : NecSample v t b T A) (i : Fin (r+1)) :
    ∑ y, necHist S w i y ≤ (A.filter (necCell t b T i)).card := by
  rw [nec_hist_sum]
  refine card_le_card_of_injOn Subtype.val ?_ (Subtype.val_injective.injOn)
  intro y hy
  obtain ⟨ha,hb⟩ := (mem_filter.mp hy).2
  exact mem_filter.mpr ⟨(mem_sdiff.mp ha).1,hb⟩

theorem nec_hist_support (S : Finset ℕ) (w : NecSample v t b T A) (i : Fin (r+1))
    (x : BitColumn k) (hx : liftBits x ∉ necSpan v i) :
    necLaw (necHist S w i) x = 0 := by
  have hne : x ≠ fun _ => false := by
    rintro rfl; apply hx
    rw [show liftBits (fun _ : Fin k => false) = 0 by ext; simp [liftBits]]
    exact zero_mem _
  have he : necHist S w i x = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro m hm
    obtain ⟨⟨ha,hb⟩,he⟩ := (mem_filter.mp hm).2
    exact hx (he ▸ w.supported _ (mem_sdiff.mp ha).1 i hb)
  simp [necLaw,he,hne]

def necFactor (w : NecSample v t b T A) (W : Fin (r+1) → RowSpace k)
    (i : Fin (r+1)) (m : ℕ) (y : BitColumn k) :=
  necMatch w i m → necEq (W i) (w.x m) y

theorem nec_factor_total (S : Finset ℕ) (w : NecSample v t b T A)
    (i : Fin (r+1)) (z : BitColumn k → ℕ) (hz : necHist S w i = z)
    (W : Fin (r+1) → RowSpace k) :
    (∏ m : ↥S, ∑ y, if necFactor w W i m.val y then necLaw z y else 0) =
    exp (-((∑ y, z y : ℕ):ℝ) * partitionEntropy (necLaw z) (necEq (W i))) := by
  let f (x : BitColumn k) := log (blockMass (necLaw z) (necEq (W i)) x)
  have ineq : ∀ m : ↥S, necMatch w i m.val → 0 < necLaw z (w.x m.val) := by
    intro m hm
    have he : 0 < z (w.x m.val) := by
      rw [←hz]; exact card_pos.mpr ⟨m,mem_filter.mpr ⟨mem_univ _,hm,rfl⟩⟩
    have hs : 0 < ∑ y, z y := he.trans_le (single_le_sum (f:=z) (by intros; omega) (mem_univ _))
    rw [necLaw,ite_eq_right hs.ne']; positivity
  have ee (m : ↥S) :
      (∑ y, if necFactor w W i m.val y then necLaw z y else 0) =
      exp (if necMatch w i m.val then f (w.x m.val) else 0) := by
    by_cases hm : necMatch w i m.val
    · simp only [necFactor,hm,true_implies,ite_true]
      exact (exp_log ((ineq m hm).trans_le (nec_bounds z (W i) (w.x m.val)).1)).symm
    · simp [necFactor,hm,nec_total]
  simp_rw [ee]
  rw [←exp_sum,partitionEntropy,neg_mul_neg,mul_sum]
  congr 1
  have he (y : BitColumn k) : ((∑ y, z y : ℕ):ℝ) *
      (necLaw z y * log (blockMass (necLaw z) (necEq (W i)) y)) =
      ∑ m : ↥S, if necMatch w i m.val ∧ w.x m.val = y then f y else 0 := by
    rw [←mul_assoc,necLaw_mul,←sum_filter,sum_const,nsmul_eq_mul]
    change (z y:ℝ)*f y = (necHist S w i y:ℝ)*f y
    rw [hz]
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  by_cases h : necMatch w i m.val <;> simp [h]

end
end Rigidity
