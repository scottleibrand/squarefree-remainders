import SpreadSpike
import MultipleQuestion

/-! Turn each usable preliminary list into a block of representations
by adjoining a larger exponent. The descending lists are distinct. -/
namespace Spread.Binary
open Finset Real ShiftGap ShiftGap.Orders ShiftGap.Rankin
open MultipleQuestion (valid rich)
open scoped Classical
noncomputable section

variable {n L m : ℕ} {w : List ℕ}

def width (m : ℕ) := 12800*(m+1)
def rare (n : ℕ) := Odd n ∧ ¬spike n ∧ (successes n).card ≤ (length n:ℝ)*(1/6400)
def choices (L m n : ℕ) (w : List ℕ) :=
  (successes (n-value w)).filter (fun i => m*L ≤ i)

lemma room (lp : 1 ≤ L) (large : 2^(width m*L) < n) (hw : w ∈ box L m) :
    value w < n ∧ 6400*((m+1)*L) ≤ length (n-value w) := by
  have bd := (box_spec hw).2.2.2.1
  let J := 6400*((m+1)*L)
  have lo : m*L+1 ≤ J := by unfold J;rw [Nat.succ_mul m L];omega
  have hi : J+1 ≤ width m*L := by
    unfold J width
    rw [mul_assoc,Nat.succ_mul m L]
    omega
  have sm := bd.trans_le (Nat.pow_le_pow_right (by decide) lo)
  have big := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hi).trans_lt large
  rw [pow_succ] at big
  refine ⟨by omega,Nat.le_log_of_pow_le (by decide) ?_⟩
  change 2^J ≤ n - value w - 1
  omega

lemma extra (lp : 1 ≤ L) (large : 2^(width m*L) < n)
    (odd : Odd n) (hw : w ∈ clear L m n) (ok : ¬rare (n-value w)) :
    L ≤ (choices L m n w).card := by
  obtain ⟨mem,free⟩ := mem_filter.mp hw
  obtain ⟨legal,vol⟩ := room lp large mem
  have parity := Nat.Odd.sub_even legal.le odd (box_spec mem).2.2.2.2
  let y := n-value w
  have many : (length y:ℝ)*(1/6400) < (successes y).card :=
    lt_of_not_ge fun few => ok ⟨parity,free,few⟩
  have hi : 6400*(((m+1)*L:ℕ):ℝ) ≤ length y := by exact_mod_cast vol
  have t : (m+1)*L ≤ (successes y).card := Nat.cast_le (α:=ℝ) |>.mp (by linarith)
  have sub : successes y ⊆ range (m*L) ∪ choices L m n w := by
    intro i hi
    rcases lt_or_ge i (m*L) with small|le
    · exact mem_union_left _ (mem_range.mpr small)
    exact mem_union_right _ (mem_filter.mpr ⟨hi,le⟩)
  have bd := t.trans ((card_le_card sub).trans (card_union_le ..))
  rw [card_range,Nat.succ_mul] at bd
  omega

def finish (v : Σ _ : List ℕ, ℕ) := (1 + v.2) :: v.1

lemma finish_inj : Function.Injective finish := by
  rintro ⟨x,i⟩ ⟨y,j⟩ h
  simp only [finish,List.cons.injEq,add_right_inj] at h
  obtain ⟨rfl,rfl⟩ := h
  rfl

lemma valid_finish {i : ℕ} (hw : w ∈ box L m) (hi : i ∈ choices L m n w) :
    valid (m+1) n (finish ⟨w,i⟩) := by
  obtain ⟨s,high⟩ := mem_filter.mp hi
  obtain ⟨lt,sq⟩ := success_iff.mp s
  obtain ⟨len,desc,bounds,_⟩ := box_spec hw
  change valid (m+1) n ((1+i)::w)
  rw [valid,show MultipleQuestion.value = value from rfl,value_cons]
  refine ⟨by simp [len],List.pairwise_cons.mpr ⟨?_,desc⟩,?_,Nat.lt_sub_iff_add_lt.mp lt,?_⟩
  · intro e he
    have := (bounds e he).2
    omega
  · intro e he
    rcases List.mem_cons.mp he with rfl|h
    · omega
    exact (bounds _ h).1
  rw [add_comm,← Nat.sub_sub]
  exact sq

lemma rich_from {U : Finset (List ℕ)} {c : ℝ} (lp : 1 ≤ L)
    (large : 2^(width m*L) < n) (odd : Odd n)
    (sub : U ⊆ clear L m n) (ok : ∀ w ∈ U, ¬rare (n-value w))
    (many : c*(Nat.log 2 n:ℝ)^(m+1) ≤ size U * L) : rich (m+1) (m+1) c n := by
  let T := U.sigma (choices L m n)
  refine ⟨T.image finish,?_,?_⟩
  · rw [card_image_of_injOn finish_inj.injOn]
    refine many.trans ?_
    unfold size T
    have le : U.card * L ≤ (U.sigma (choices L m n)).card := by
      rw [card_sigma,← smul_eq_mul,← sum_const]
      exact sum_le_sum fun w hw => extra lp large odd (sub hw) (ok w hw)
    exact_mod_cast le
  intro x hx
  obtain ⟨⟨w,i⟩,h,rfl⟩ := mem_image.mp hx
  obtain ⟨hw,hi⟩ := mem_sigma.mp h
  exact valid_finish (mem_filter.mp (sub hw)).1 hi

end
end Spread.Binary
