import CapPerWord

/-! Three rotated budgets replace a binomial median estimate. -/
namespace CapHistory
open Real Finset
noncomputable section

/-- Number of words with strictly fewer than a disagreements. -/
def strictCount (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | a+1 => count n a

lemma strictStep (n a : ℕ) :
    strictCount (n+1) a = strictCount n a + 2*strictCount n (a-1) := by
  match a with
  | 0 => simp [strictCount]
  | 1 => simp [strictCount,countNone]
  | a+2 => simp [strictCount,countStep]

theorem rotate (n a b c : ℕ) (ha : 2*n < a+b+c) :
    (3:ℝ)^n ≤ strictCount n a + strictCount n b + strictCount n c := by
  induction n generalizing a b c with
  | zero =>
    cases a <;> cases b <;> cases c <;> first | omega | simp [strictCount,countZero]
  | succ n ih =>
    rw [strictStep,strictStep,strictStep,pow_succ]
    linarith only [ih a (b-1) (c-1) (by omega),ih (a-1) b (c-1) (by omega),
      ih (a-1) (b-1) c (by omega)]

lemma third (n k : ℕ) (h : 2*n ≤ 3*k+2) : (3:ℝ)^n ≤ 3*count n k := by
  have q := rotate n (k+1) (k+1) (k+1) (by omega)
  simp only [strictCount] at q
  linarith

lemma countLe (k : ℕ) {j n : ℕ} (h : j ≤ n) : count j k ≤ count n k := by
  induction h with
  | refl => exact le_rfl
  | @step n _ ih =>
    apply ih.trans
    cases k with
    | zero => simp [countNone]
    | succ k =>
      rw [countStep]
      exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (countPos ..).le)

def changes : Word → ℕ
  | [] => 0
  | a::s => changes s + if a=0 then 0 else 1

lemma validInfo {s : Word} {n k : ℕ} (h : valid s n k) :
    s.length = n ∧ changes s ≤ k := by
  induction s generalizing n k with
  | nil => exact ⟨(show n=0 from h).symm,Nat.zero_le _⟩
  | cons a s ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      simp only [List.length_cons,changes]
      rcases h with ⟨rfl,h⟩ | ⟨_,_,h⟩
      · simpa using ih h
      obtain ⟨l,z⟩ := ih h
      exact ⟨by omega,by split <;> omega⟩

def toll := log (3/2)
lemma tollPos : 0 < toll := log_pos (by norm_num)
lemma logThree : log 3 ≤ 3*toll := by
  have z := log_le_log (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ) ≤ (3/2)^3)
  rw [log_pow] at z
  simpa [toll] using z

theorem extExact (s : Word) :
    ((extWords s).card:ℝ) = exp (s.length * log 3 - toll*changes s) := by
  induction s with
  | nil => simp [extWords,changes]
  | cons a s ih =>
    rw [extSize,Triple.sizes,List.length_cons,changes,Nat.cast_mul,ih,Nat.cast_add,Nat.cast_add]
    by_cases h : a = 0
    · simp only [h,↓reduceIte,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,add_zero]
      rw [show ((s.length:ℝ)+1)*log 3-toll*changes s = log 3+
        ((s.length:ℝ)*log 3-toll*changes s) by ring,exp_add,exp_log (by norm_num)]
    · simp only [h,↓reduceIte,Nat.cast_ofNat,Nat.cast_one]
      have t : toll = log 3 - log 2 := log_div (by norm_num) (by norm_num)
      rw [show ((s.length:ℝ)+1)*log 3-toll*(changes s+1) = log 2+
        ((s.length:ℝ)*log 3-toll*changes s) by rw [t];ring,exp_add,exp_log (by norm_num)]

def discount (k d : ℕ) := exp (-toll*((k:ℝ)-d))
lemma discountPos (k d : ℕ) : 0 < discount k d := exp_pos _
lemma discountLe {k d : ℕ} (h : d ≤ k) : discount k d ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr tollPos.le)
    (sub_nonneg.mpr (by exact_mod_cast h)))

/-- s is any prefix of a word of total length N and total cost d.
Only the number of unprocessed coordinates matters. -/
theorem prefixBound (s : Word) (k d N : ℕ) (cap : d ≤ k)
    (span : 6*N ≤ 11*k) (left : s.length ≤ N)
    (available : d + s.length ≤ changes s + N) :
    discount k d * (extWords s).card ≤ 3 * count s.length k := by
  let j := min s.length ((3*k+1)/2)
  have a : j ≤ s.length := min_le_left _ _
  have b : 2*j ≤ 3*k+2 := by unfold j; omega
  have r : 3*(s.length-j) ≤ k-d+changes s := by unfold j; omega
  have e : 3*((s.length:ℝ)-j) ≤ (k:ℝ)-d+changes s := by
    have r' : (3:ℝ)*s.length + d ≤ k + (changes s:ℝ) + 3*j := by
      exact_mod_cast (show 3*s.length+d ≤ k+changes s+3*j by omega)
    linarith
  have f := mul_le_mul_of_nonneg_left e tollPos.le
  have g := mul_le_mul_of_nonneg_left logThree
    (sub_nonneg.mpr (show (j:ℝ) ≤ s.length by exact_mod_cast a))
  apply le_trans _ ((third j k b).trans (mul_le_mul_of_nonneg_left (countLe k a) (by norm_num)))
  rw [extExact,discount,← exp_add]
  have eq : (3:ℝ)^j = exp (j*log 3) := by rw [exp_nat_mul,exp_log (by norm_num)]
  rw [eq]
  exact exp_le_exp.mpr (by linarith only [f,g])
end
end CapHistory
#print axioms CapHistory.rotate
#print axioms CapHistory.prefixBound
