import DigitBudget

/-! Average a step function over successively narrower integer intervals.
Each difference moves endpoints only. -/
namespace DigitCost
open Finset
noncomputable section

def box (L : ℕ) (f : ℕ → ℝ) (x : ℕ) := (∑ i ∈ range L, f (x+i)) / (L:ℝ)
def diff (h : ℕ) (f : ℕ → ℝ) (x : ℕ) := f (x+h) - f x

def mixed : List ℕ → (ℕ → ℝ) → ℕ → ℝ
  | [], f => f
  | h::hs, f => diff h (mixed hs f)

def blur (L : ℕ → ℕ) : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f => f
  | k+1, f => box (L (k+1)) (blur L k f)

variable {C : ℝ} {f : ℕ → ℝ}

lemma box_bound {L : ℕ} (p : 0 < L) (hf : ∀ x, |f x| ≤ C) (x : ℕ) :
    |box L f x| ≤ C := by
  have q : 0 < (L:ℝ) := by exact_mod_cast p
  unfold box
  rw [abs_div,abs_of_pos q,div_le_iff₀ q]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum (s:=range L)
    (fun i _ => hf (x+i))).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul,mul_comm]))

lemma box_comm (L : ℕ) (hs : List ℕ) :
    mixed hs (box L f) = box L (mixed hs f) := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    rw [mixed,ih,mixed]
    ext x
    simp only [diff,box,← sub_div,← sum_sub_distrib, Nat.add_right_comm x h]

lemma endpoints (f : ℕ → ℝ) (x h L : ℕ) :
    (∑ i ∈ range L, f (x+h+i)) - ∑ i ∈ range L, f (x+i) =
      (∑ i ∈ range h, f (x+L+i)) - ∑ i ∈ range h, f (x+i) := by
  have z := congrArg (fun a => ∑ i ∈ range a, f (x+i)) (Nat.add_comm h L)
  rw [sum_range_add,sum_range_add] at z
  simp_rw [Nat.add_assoc]
  linarith

lemma moved {L : ℕ} (p : 0 < L) (hf : ∀ x, |f x| ≤ C) (h x : ℕ) :
    |diff h (box L f) x| ≤ 2*h*C/(L:ℝ) := by
  have q : 0 < (L:ℝ) := by exact_mod_cast p
  have sum (u : ℕ) : |∑ i ∈ range h, f (u+i)| ≤ h*C := by
    refine (abs_sum_le_sum_abs ..).trans ?_
    simpa using (sum_le_sum (s:=range h) fun i _ => hf (u+i))
  unfold diff box
  rw [← sub_div,endpoints,abs_div,abs_of_pos q]
  exact div_le_div_of_nonneg_right ((abs_sub ..).trans (by linarith [sum (x+L),sum x])) q.le

def fee (M : ℝ) (hs : List ℕ) : ℝ :=
  (hs.length.factorial:ℝ) * (hs.map fun h : ℕ => (h:ℝ)/(4*M)).prod

theorem differences (L : ℕ → ℕ) {M : ℝ} (mp : 0 < M)
    (size : ∀ j : ℕ, 0 < j → 8*M ≤ (j:ℝ)*L j) (hf : ∀ x, |f x| ≤ 1)
    {k : ℕ} (hs : List ℕ) (le : hs.length ≤ k) (x : ℕ) :
    |mixed hs (blur L k f) x| ≤ fee M hs := by
  have len (j) (hj : 0 < j) : 0 < L j := by
    have h := size j hj
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e] at h
    norm_num at h
    linarith
  induction k generalizing hs x with
  | zero =>
    have e := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero le)
    simpa [e,mixed,blur,fee] using hf x
  | succ k ih =>
    rw [blur]
    by_cases a : hs.length ≤ k
    · rw [box_comm]
      exact box_bound (len _ (by omega)) (ih _ a) x
    cases hs with
    | nil => simp at a
    | cons h t =>
      have eq : t.length = k := by simp only [List.length_cons] at a le; omega
      rw [mixed,box_comm]
      have z := moved (len (k+1) (by omega)) (ih t eq.le) h x
      refine z.trans ?_
      have cp : 0 ≤ fee M t := (abs_nonneg _).trans (ih t eq.le 0)
      have w : 0 < (L (k+1):ℝ) := by exact_mod_cast len (k+1) (by omega)
      have price : fee M (h::t) = ((k+1:ℕ):ℝ) * ((h:ℝ)/(4*M)) * fee M t := by
        simp only [fee,List.length_cons,eq,Nat.factorial_succ,Nat.cast_mul,
          List.map_cons,List.prod_cons]
        ring
      rw [price,div_le_iff₀ w]
      have u := mul_le_mul_of_nonneg_right (size (k+1) (by omega))
        (mul_nonneg (Nat.cast_nonneg (α:=ℝ) h) cp)
      field_simp
      nlinarith only [u]

#print axioms differences
end
end DigitCost
