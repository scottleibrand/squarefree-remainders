import PowerExcess

/-! Mixed products of additive marks on distinct primes. -/
open Finset ArithmeticFunction
noncomputable section
namespace PrimeLogs
open DivisorMean

def P (n j : ℕ) : ℝ := ∑ p ∈ n.primeFactors, Real.log p ^ j
def mark (u : ℕ → ℝ) (J : List ℕ) : ℝ := (J.map u).prod
def F (J : List ℕ) : AF := ⟨fun n => T n * mark (P n) J, by simp⟩

lemma F_apply (J : List ℕ) (n : ℕ) : F J n = T n * mark (P n) J := rfl
@[simp] lemma mark_nil (u : ℕ → ℝ) : mark u [] = 1 := rfl
@[simp] lemma mark_cons (u : ℕ → ℝ) (j : ℕ) (J : List ℕ) :
    mark u (j::J) = u j * mark u J := rfl

def Positive (J : List ℕ) : Prop := ∀ j ∈ J, 1 ≤ j

lemma positive_cons {j : ℕ} {J : List ℕ} :
    Positive (j::J) ↔ 1 ≤ j ∧ Positive J := by simp [Positive]

lemma P_nn (n j : ℕ) : 0 ≤ P n j :=
  sum_nonneg fun _ _ => pow_nonneg (Real.log_natCast_nonneg _) _

lemma mark_nn {u : ℕ → ℝ} (hu : ∀ j, 0 ≤ u j) (J : List ℕ) : 0 ≤ mark u J := by
  apply List.prod_nonneg
  intro a ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
  exact hu j

lemma F_nn (J : List ℕ) : NN (F J) :=
  fun n => mul_nonneg (T_nn n) (mark_nn (P_nn _) _)

theorem P_first (n : ℕ) : P n 1 ≤ Real.log n := by
  rw [P,group_log]
  refine sum_le_sum fun p hp => ?_
  rw [pow_one]
  exact le_mul_of_one_le_left (Real.log_natCast_nonneg _) (by exact_mod_cast exp_pos hp)

lemma P_bound (n : ℕ) {j : ℕ} (hj : 1 ≤ j) : P n j ≤ Real.log n ^ j := by
  obtain _|k := j
  · omega
  have h := mul_le_mul_of_nonneg_left (P_first n) (pow_nonneg (Real.log_natCast_nonneg n) k)
  rw [pow_succ]
  apply le_trans _ h
  rw [P, P, Finset.mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [pow_succ,pow_one]
  have hp0 := (Nat.mem_primeFactors.mp hp).1.pos
  have e := Nat.le_of_mem_primeFactors hp
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.log_natCast_nonneg _)
    (Real.log_le_log (by exact_mod_cast hp0) (by exact_mod_cast e)) _) (Real.log_natCast_nonneg _)

def shifted (a b j : ℕ) : ℝ := Real.log a ^ j + P b j

lemma shifted_nn (a b j : ℕ) : 0 ≤ shifted a b j :=
  add_nonneg (pow_nonneg (Real.log_natCast_nonneg _) _) (P_nn _ _)

lemma shifted_bound {a b n : ℕ} (hn : n ≠ 0) (e : a*b = n)
    {j : ℕ} (hj : 1 ≤ j) : shifted a b j ≤ Real.log n ^ j := by
  have ha : a ≠ 0 := left_ne_zero_of_mul (e ▸ hn : a*b ≠ 0)
  have hb : b ≠ 0 := right_ne_zero_of_mul (e ▸ hn : a*b ≠ 0)
  have he : Real.log a + Real.log b = Real.log n := by
    rw [← Real.log_mul (by exact_mod_cast ha) (by exact_mod_cast hb), ← Nat.cast_mul,e]
  have h1 := Real.log_natCast_nonneg a
  have h2 := Real.log_natCast_nonneg b
  unfold shifted
  apply (add_le_add le_rfl (P_bound b hj)).trans
  obtain _|k := j
  · omega
  rw [pow_succ,pow_succ,pow_succ]
  calc
    _ ≤ Real.log n ^ k * Real.log a + Real.log n ^ k * Real.log b :=
      add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h1 (by linarith) _) h1)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h2 (by linarith) _) h2)
    _ = _ := by rw [← mul_add,he]

theorem mark_bound {u : ℕ → ℝ} (hu : ∀ j, 0 ≤ u j) {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ j, 1 ≤ j → u j ≤ x^j) {J : List ℕ} (hJ : Positive J) :
    mark u J ≤ x^J.sum := by
  induction J with
  | nil => simp
  | cons j J ih =>
    obtain ⟨hj,hJ⟩ := positive_cons.mp hJ
    rw [mark_cons,List.sum_cons,pow_add]
    exact mul_le_mul (h j hj) (ih hJ) (mark_nn hu _) (pow_nonneg hx _)

theorem P_simple {n p : ℕ} (h : p ∈ n.primeFactors) (he : n.factorization p = 1) :
    P n = shifted p (n/p) := by
  obtain ⟨hp,hd,hn⟩ := Nat.mem_primeFactors.mp h
  have hc := Nat.coprime_ordCompl hp hn
  rw [he,pow_one] at hc
  have h0 : n/p ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hp.pos).ne'
  have hmem : p ∉ (n/p).primeFactors := fun he' =>
    (hp.coprime_iff_not_dvd.mp hc) (Nat.mem_primeFactors.mp he').2.1
  have e : n.primeFactors = insert p (n/p).primeFactors := by
    have s := Nat.primeFactors_mul hp.ne_zero h0
    rw [Nat.mul_div_cancel' hd,hp.primeFactors,singleton_union] at s
    exact s
  funext j
  unfold shifted P
  rw [e,sum_insert hmem]

#print axioms P_first
#print axioms mark_bound
#print axioms shifted_bound
#print axioms P_simple

end PrimeLogs
