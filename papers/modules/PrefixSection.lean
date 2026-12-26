import PrefixEmpty

/-! The first fraction 2^(-d) of a block forces the largest omission, except at one boundary. Sum the smaller sieve cells. -/
namespace Stopping
open BinaryLayer hiding block
open Finset Representation Spread PowerStatement JointStatement ScreenStatement DyadicStatement
open PrefixStatement Filter
open DyadicEdge (box)
open scoped Topology Classical
noncomputable section
variable {h k B C i j n t r m T d L b w N M : ℕ} {s : Finset ℕ}
variable {x y : ℕ} {a z ε η δ R : ℝ}
variable {f : ℝ → ℝ} {g : ℕ → ℝ}

open NoHit (frequency bottom blank bracketed)
variable {q : ℕ}

lemma many (cy : cycle B T) (fit : L=(r+1)*T) (ds : L=q+(r+1))
    (e : w=N+q) :
    |view (fun h i => blank B h (h-r) (input h i)) (r+1) (2^(r+1)-1) w - bottom B r| ≤
      (1+(modulus B:ℝ)) * 2^q / 2^w := by
  let h := w+(r+1)
  let K := 2^L-2^q
  let g i := blank B h (h-r) (input h i)
  have eq : h=N+(r+1)*T := by unfold h;omega
  have scale : (2:ℕ)^w=2^q*2^N := by rw [e,Nat.add_comm N,pow_add]
  have start : (2^(r+1)-1)*2^w = K*2^N := by
    unfold K
    rw [scale,← mul_assoc,ds,Nat.add_comm q,pow_add _ (r+1) q,Nat.sub_mul,one_mul]
  have j : 2^q ≤ (2:ℕ)^L := Nat.pow_le_pow_right (by decide) (by omega)
  have len : K+2^q=2^L := Nat.sub_add_cancel j
  have ab (b : ℕ) (hb : b ∈ range (2^q)) :
      |(∑ i ∈ range (2^N), g (K*2^N+(b*2^N+i))) - (2:ℝ)^N * bottom B r| ≤
        1+modulus B := by
    have m : K+b < 2^((r+1)*T) := by rw [← fit,← len];exact Nat.add_lt_add_left (mem_range.mp hb) _
    have f := NoHit.cap cy (show (r+1)*T=(r+1)*T from rfl) m
    have iden := le_antisymm f.1 (f.2 (by
      rw [← fit,show L-(r+1)=q by omega];exact Nat.le_add_right ..))
    have u := NoHit.slice_cost cy eq (show h-r+(r+1)=h+1 by unfold h;omega) m
    rw [iden,Nat.add_mul] at u
    simp only [Nat.add_assoc] at u
    exact u
  have total : (2:ℝ)^w * bottom B r = ∑ _ ∈ range (2^q), (2:ℝ)^N * bottom B r := by
    rw [sum_scale,size,card_range,Nat.cast_pow,Nat.cast_ofNat,e,pow_add];ring
  change |(∑ i ∈ range (2^w), g ((2^(r+1)-1)*2^w+i))/(2:ℝ)^w - _| ≤ _
  rw [div_sub' (by positivity : (2:ℝ)^w ≠ 0),abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^w),
    total,start,scale,NoHit.by_batch,← sum_sub_distrib]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum ab).trans_eq ?_)
  rw [sum_scale,size,card_range,Nat.cast_pow,Nat.cast_ofNat,mul_comm]

lemma front_zero (c : bracketed r a z) :
    Tendsto (fun h => front (r+1) h (noOmission r)) atTop (𝓝 a) := by
  refine front_limit _ (through (Nat.sub_lt (by positivity) (by decide : 0 < 1))
    (fun ε ep => ?_))
  obtain ⟨B,low,l⟩ := (NoHit.small (half_pos ep)).exists
  have cy := common_cycle B
  let L := (r+1)*(modulus B).totient
  let q := L-(r+1)
  have ds : L=q+(r+1) := (Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ cy.1)).symm
  have near := c B _ low cy
  rw [NoHit.early_eq cy] at near
  refine ⟨_,bottom B r,(1+(modulus B:ℝ))*2^q,?_,
    (late_disc low r (half_pos ep)).mono (fun _ v => v.trans (by linarith only [l])),?_⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr near.1)]
    linarith only [ep,near.2.1,l]
  filter_upwards [eventually_ge_atTop q] with w wp
  exact many cy rfl ds (Nat.sub_add_cancel wp).symm

#print axioms front_zero

end
end Stopping
