import PowerHeads

/-! A single exceptional set on odd residuals controls the whole count.
Each discarded prefix costs at most its share of all suffix choices. -/
namespace PowerCounts
open Finset Spread Representation
open scoped Classical
noncomputable section
variable {H r j n : ℕ} {u : List ℕ} {δ c : ℝ}

def baseBad (j : ℕ) (c δ : ℝ) (m : ℕ) := Odd m ∧ δ < |actual j m - c|
def shiftedBad (P : ℕ → Prop) (n : ℕ) (u : List ℕ) := shift u < n ∧ P (n-shift u)
def load (P : ℕ → Prop) (H r n : ℕ) :=
  ∑ u ∈ draws H r, flag (shiftedBad P n u)

lemma row_error (odd : Odd n) (eq : Nat.log 2 n = H) (hp : 2 ≤ H)
    (cap : (j:ℝ) ≤ δ*H) (dp : 0 < δ) (cp : 0 ≤ c) (cu : c ≤ 1) (u : List ℕ) :
    |total H j (represents (n-shift u)) - c*(H:ℝ)^j| ≤
      (2*δ + flag (u ∉ draws (H-2) r) +
        flag (shiftedBad (baseBad j c δ) n u))*(H:ℝ)^j := by
  have any : |total H j (represents (n-shift u)) - c*(H:ℝ)^j| ≤ (H:ℝ)^j := by
    have p : 0 ≤ (H:ℝ)^j := by positivity
    rw [abs_le]
    constructor <;> linarith only [p,total_low H j (represents (n-shift u)),
      total_high H j (represents (n-shift u)),mul_nonneg cp p,mul_le_mul_of_nonneg_right cu p]
  by_cases mem : u ∈ draws (H-2) r
  · obtain ⟨lt,od,lo,hi⟩ := residual odd eq hp mem
    by_cases err : shiftedBad (baseBad j c δ) n u
    · rw [yes err]
      exact any.trans (le_mul_of_one_le_left (by positivity) (by linarith [nn (u ∉ draws (H-2) r)]))
    have ok : |actual j (n-shift u) - c| ≤ δ :=
      le_of_not_gt fun bad => err ⟨lt,od,bad⟩
    rw [no err,no (not_not.mpr mem),add_zero,add_zero]
    exact residual_estimate hp lo hi cap ok cp cu
  rw [yes mem]
  exact any.trans (le_mul_of_one_le_left (by positivity)
    (by linarith [nn (shiftedBad (baseBad j c δ) n u)]))

lemma omitted (H r : ℕ) :
    (∑ u ∈ draws H r, flag (u ∉ draws (H-2) r)) =
      volume H r - volume (H-2) r := by
  have s : draws (H-2) r ⊆ draws H r := by
    intro u hu
    obtain ⟨t,nd⟩ := draw_mem.mp hu
    exact draw_mem.mpr ⟨tuples_mono (Nat.sub_le ..) _ t,nd⟩
  rw [flag_sum,show (draws H r).filter (fun u => u ∉ draws (H-2) r) =
      (draws H r) \ draws (H-2) r by ext;simp]
  rw [← draw_size H,← draw_size (H-2),size,card_sdiff_of_subset s,
    Nat.cast_sub (card_le_card s)]
  rfl

theorem free_error (odd : Odd n) (eq : Nat.log 2 n = H) (hp : 2 ≤ H)
    (jr : (j:ℝ) ≤ δ*H) (rr : (r:ℝ) ≤ δ*H) (dp : 0 < δ) (cp : 0 ≤ c) (cu : c ≤ 1)
    (few : load (baseBad j c δ) H r n ≤ δ*volume H r) :
    |freeTotal H r j n - c*(volume H r*(H:ℝ)^j)| ≤ 6*δ*(volume H r*(H:ℝ)^j) := by
  have eqc : c*(volume H r*(H:ℝ)^j) =
      ∑ _ ∈ draws H r, c*(H:ℝ)^j := by rw [sum_scale,draw_size];ring
  rw [freeTotal,eqc,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum
    (fun u _ => row_error (r:=r) odd eq hp jr dp cp cu u)).trans ?_)
  rw [← sum_mul,sum_add_distrib,sum_add_distrib,sum_scale,draw_size,omitted]
  unfold load at few
  rw [← mul_assoc (6*δ)]
  exact mul_le_mul_of_nonneg_right (by linarith only [few,lose_two hp rr]) (by positivity)

private lemma recover {A T V P : ℝ} (dp : 0 < δ) (small : δ ≤ 1/2)
    (cp : 0 ≤ c) (cu : c ≤ 1) (vp : 0 < V) (le : V ≤ P) (near : P-V ≤ δ*P)
    (lo : T ≤ A) (lost : A-T ≤ P-V) (err : |A-c*P| ≤ 6*δ*P) :
    |T/V-c| ≤ 14*δ := by
  have up : P ≤ 2*V := by linarith [mul_le_mul_of_nonneg_right small (vp.le.trans le)]
  have d := mul_le_mul_of_nonneg_left up dp.le
  have check := abs_le.mp err
  rw [abs_le,le_sub_iff_add_le,le_div_iff₀ vp,sub_le_iff_le_add,div_le_iff₀ vp]
  constructor <;> linarith only [d,check,lo,lost,near,mul_nonneg cp (sub_nonneg.mpr le),
    mul_le_mul_of_nonneg_right cu (sub_nonneg.mpr le)]

def fraction (k n : ℕ) := total (Nat.log 2 n) k (represents n) / volume (Nat.log 2 n) k

theorem prefix_bound (odd : Odd n) (eq : Nat.log 2 n = H) (hp : 2 ≤ H)
    (cap : ((j:ℝ)+1)*(r+j:ℝ) ≤ δ*H) (big : r+j ≤ H)
    (dp : 0 < δ) (small : δ ≤ 1/2) (cp : 0 ≤ c) (cu : c ≤ 1)
    (few : load (baseBad j c δ) H r n ≤ δ*volume H r) :
    |fraction (r+j) n - c| ≤ 14*δ := by
  have caps : (j:ℝ)*(r+j:ℝ) ≤ δ*H ∧ (j:ℝ) ≤ δ*H ∧ (r:ℝ) ≤ δ*H := by
    have jr := mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (Nat.cast_nonneg (α:=ℝ) r)
    constructor
    · linarith [Nat.cast_nonneg (α:=ℝ) r,Nat.cast_nonneg (α:=ℝ) j]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) r,Nat.cast_nonneg (α:=ℝ) j,sq_nonneg (j:ℝ)]
  obtain ⟨le,near⟩ := extensions (show 0 < H by omega) caps.1
  obtain ⟨lo,lost⟩ := sandwich H r j n
  rw [fraction,eq]
  exact recover dp small cp cu (volume_pos big) le near lo lost
    (free_error odd eq hp caps.2.1 caps.2.2 dp cp cu few)

#print axioms prefix_bound
end
end PowerCounts
