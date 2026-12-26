import DigitDPLocal

/-! The digit query uses at most h+1 disjoint complete layers. Each
pays one edge term, even if the cutoff leaves very few choices. -/
namespace DigitDP
open Finset BinaryLayer DigitDPStatement LayerStatement
open scoped Classical
noncomputable section
variable {h H M j : ℕ} [NeZero M] {η : ℝ}

lemma combine {a b c d x t u : ℝ}
    (p : |a-x*b| ≤ η*b+t) (q : |c-x*d| ≤ η*d+u) :
    |a+c-x*(b+d)| ≤ η*(b+d)+(t+u) := by
  rw [abs_le] at p q ⊢
  constructor <;> linarith only [p,q]

lemma trace (hp : 0 < H) (le : h ≤ H) (ep : 0 < η) (ok : full_bound M j η)
    (P : ZMod M → Prop) (k n : ℕ) :
    |(query P h k n:ℝ) - mean P * (query (M:=M) (fun _ => True) h k n:ℝ)| ≤
      η * (query (M:=M) (fun _ => True) h k n:ℝ) + (h+1:ℝ)*(H:ℝ)^j := by
  induction h generalizing k n with
  | zero =>
    rw [query,query, Nat.cast_zero,zero_add,one_mul]
    split
    · exact per_table hp le ep ok P k _
    simp
  | succ h ih =>
    have q : h ≤ H := by omega
    have p : 0 ≤ (H:ℝ)^j := by positivity
    cases k with
    | zero =>
      rw [query,query]
      split
      · refine (per_table hp le ep ok P 0 _).trans (add_le_add_right ?_ _)
        exact le_mul_of_one_le_left p (by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) h])
      simp;positivity
    | succ k =>
      rw [query,query]
      split
      · rw [Nat.cast_add,Nat.cast_add]
        have u := combine (per_table hp q ep ok P (k+1) n) (ih q k (n-2^(h+1)))
        refine u.trans_eq ?_
        push_cast
        ring
      refine (ih q (k+1) n).trans (add_le_add_right ?_ _)
      exact mul_le_mul_of_nonneg_right (by push_cast;linarith) p

lemma total (M h k n : ℕ) :
    query (M:=M) (fun _ => True) h k n = (trials h k n).card := by
  rw [qry,count]
  congr 1
  ext s
  rw [mem (fun z => z < n ∧ True),trials,mem_filter]
  simp only [and_true]
  rfl

lemma total_rate (hp : 0 < H) (ep : 0 < η) (ok : full_bound M j η)
    (P : ZMod M → Prop) (k n : ℕ)
    (room : (H+1:ℝ)*(H:ℝ)^j ≤ η*(trials H k n).card)
    (pos : 0 < (trials H k n).card) :
    |(query P H k n:ℝ)/(trials H k n).card - mean P| ≤ 2*η := by
  have a := trace hp le_rfl ep ok P k n
  rw [total] at a
  have p : (0:ℝ) < (trials H k n).card := by positivity
  have e : (query P H k n:ℝ)/(trials H k n).card - mean P =
      ((query P H k n:ℝ) - mean P*(trials H k n).card)/(trials H k n).card := by
    rw [sub_div,mul_div_cancel_right₀ _ p.ne']
  rw [e,abs_div,abs_of_pos p,div_le_iff₀ p]
  rw [abs_le] at a ⊢
  constructor <;> linarith only [a,room]

#print axioms trace
#print axioms total_rate
end
end DigitDP
