import PlusReflect
import RepresentationCompare

/-! The estimate at each row is averaged only after separating the
exceptional rows. Here the powers are sampled with replacement. -/
namespace PlusRow
open Finset Spread Representation ShiftGap ShiftGap.Rankin
open scoped Classical
noncomputable section
variable {H m r B L R y i : ℕ} {δ : ℝ} {w : List ℕ}

def height (H m : ℕ) := H+(m+2)
def win (y : ℕ) (w : List ℕ) := Squarefree (y+shift w)
def unusual (B : ℕ) (δ : ℝ) (H m y : ℕ) :=
  ∃ w ∈ tuples H m, row B δ (2^(height H m)+(y+shift w))

lemma wide (H m : ℕ) (le : y ≤ 2^(H+1)) :
    y+m*2^H < 2^(height H m) := by
  rw [height,pow_add]
  have a := Nat.mul_lt_mul_of_pos_left (Nat.lt_two_pow_self : m+2 < 2^(m+2))
    (by positivity : 0 < (2:ℕ)^H)
  rw [mul_add,mul_comm (2^H) m] at a
  rw [pow_succ] at le
  omega

lemma win_small (le : y ≤ pad B L) (h : win y w) : safe B (pad B L-y) w := by
  intro p pr _ cap hit
  have dv := (neg pr.pos (cap.trans (Nat.le_add_left ..)) le _).mp hit
  rw [pow_two] at dv
  exact Nat.squarefree_iff_prime_squarefree.mp h p pr dv

lemma fail_hit (odd : Odd y) (le : y ≤ pad B L) (lt : i < L) (hw : w ∈ tuples H m)
    (pass : safe B (pad B L-y) ((1+i)::w)) (bad : ¬win y ((1+i)::w)) :
    hit B L (2^L+(y+shift w)) i := by
  unfold win at bad
  rw [Nat.squarefree_iff_prime_squarefree] at bad
  push Not at bad
  obtain ⟨q,pr,dv⟩ := bad
  rw [← pow_two] at dv
  have even : Even (shift ((1+i)::w)) := by
    rw [shift_cons]
    exact (even_two.pow_of_ne_zero (by omega)).add (size_shift hw).2
  have op : 2 < q := by
    have ne : q ≠ 2 := by
      intro e
      subst q
      have d := dvd_trans (by decide : 2 ∣ (2:ℕ)^2) dv
      have := Nat.odd_iff.mp (odd.add_even even)
      omega
    exact lt_of_le_of_ne pr.two_le (Ne.symm ne)
  refine ⟨q,⟨pr,op⟩,lt_of_not_ge fun l =>
    pass q pr op l ((neg pr.pos (l.trans (Nat.le_add_left ..)) le _).mpr dv),?_⟩
  rw [plusHit lt,powers]
  rwa [shift_cons,add_comm (2^(1+i)),← add_assoc] at dv

lemma gap (odd : Odd y) (le : y ≤ pad B L) (lt : H ≤ L)
    (hw : w ∈ tuples H m) :
    (∑ i ∈ range H, (flag (safe B (pad B L-y) ((1+i)::w))-flag (win y ((1+i)::w)))) ≤
    tally B L (y+shift w) := by
  let f := hit B L (2^L+(y+shift w))
  have e : tally B L (y+shift w) = ∑ i ∈ range L, flag (f i) := by
    rw [tally,struck,flag_sum,size]
  rw [e]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono lt) (fun _ _ _ => nn _))
  apply sum_le_sum
  intro i hi
  by_cases ok : win y ((1+i)::w)
  · rw [yes ok,yes (win_small le ok),sub_self]
    exact nn _
  rw [no ok,sub_zero]
  by_cases pass : safe B (pad B L-y) ((1+i)::w)
  · have h : f i := fail_hit odd le ((mem_range.mp hi).trans_le lt) hw pass ok
    rw [yes pass,yes h]
  rw [no pass]
  exact nn _

#print axioms gap
end
end PlusRow
