import StefPaths
namespace StefPrime
open Real Finset StefCount
open scoped Classical
noncomputable section
abbrev Paths := Finset (ℕ → ℕ)
def distinct (F : Paths) (n : ℕ) :=
  ∀ c ∈ F, ∀ d ∈ F, (∀ i < n, c i = d i) → c=d

def outputs (A J : ℝ) (n : ℕ) (F : Paths) :=
  (F.sigma fun c => stock A J c n).image fun a => ∏ p ∈ a.2, p

lemma inject {A : ℝ} (ha : 1 < A) (J : ℝ) (n : ℕ) {F : Paths} (inj : distinct F n) :
    Set.InjOn (fun a : Σ _ : ℕ → ℕ, Finset ℕ => ∏ p ∈ a.2, p)
      ↑(F.sigma fun c => stock A J c n) := by
  rintro ⟨c,S⟩ hs ⟨d,T⟩ ht e
  obtain ⟨hc,hS⟩ := mem_sigma.mp hs
  obtain ⟨hd,hT⟩ := mem_sigma.mp ht
  have u := (path ha J c n).1 S hS
  have v := (path ha J d n).1 T hT
  have eq := uniqueProducts S T (fun _ h => (u.bound _ h).1) (fun _ h => (v.bound _ h).1) e
  subst T
  have : c=d := inj _ hc _ hd fun i hi => (u.history i hi).symm.trans (v.history i hi)
  rw [this]

lemma totalMass {A : ℝ} (ha : 1 < A) (J : ℝ) (n : ℕ) {F : Paths} (inj : distinct F n) :
    reciprocal (outputs A J n F) = ∑ c ∈ F, mass (stock A J c n) := by
  rw [outputs,reciprocal,sum_image (inject ha J n inj),sum_sigma]
  rfl

lemma realize {A : ℝ} (ha : 1 < A) (J : ℝ) (n : ℕ) {F : Paths}
    {B : ℝ} (size : ∀ c ∈ F, budget J c n ≤ B) {m : ℕ} (h : m ∈ outputs A J n F) :
    0 < m ∧ Sparse A m ∧ log m ≤ B := by
  obtain ⟨⟨c,S⟩,h1,rfl⟩ := mem_image.mp h
  obtain ⟨hc,hS⟩ := mem_sigma.mp h1
  have u := (path ha J c n).1 S hS
  have pr : ∀ p ∈ S, Nat.Prime p := fun _ hp => (u.bound _ hp).1
  change 0 < ∏ p ∈ S,p ∧ Sparse A (∏ p ∈ S,p) ∧ log ((∏ p ∈ S,p : ℕ):ℝ) ≤ B
  exact ⟨prod_pos fun p hp => (pr p hp).pos, (productSparse S pr (by linarith : 0 < A)).mpr u.sp,
    (logProd S pr).le.trans (u.total.trans (size c hc))⟩

lemma smallBase {A : ℝ} (ha : 1 < A) {N m : ℕ} (big : 128*A ≤ log N)
    (hm : 0 < m) (size : log m ≤ log N / 4) :
    128 ≤ (N:ℝ)/m ∧ A*m*log N ≤ (N:ℝ)/m/4 := by
  have hn : 0 < (N:ℝ) := by
    by_contra! h
    have h0 := le_antisymm h (Nat.cast_nonneg N)
    rw [h0, log_zero] at big
    linarith
  have p : 0 < (m:ℝ) := by positivity
  have l : 128 ≤ log N := by linarith
  have lb : (4*A)*log N ≤ exp (log N / 2) := by
    have g := add_one_le_exp (log N/4)
    rw [show log N / 2 = log N/4+log N/4 by ring,exp_add]
    nlinarith only [mul_self_le_mul_self (by linarith : 0 ≤ log N/4+1) g,
      mul_le_mul_of_nonneg_right big (show 0 ≤ log N by linarith),l]
  have q : (4*A)*log N ≤ (N:ℝ)/((m:ℝ)*m) := by
    apply lb.trans
    rw [← exp_log (div_pos hn (mul_pos p p)),exp_le_exp,
      log_div hn.ne' (mul_pos p p).ne',log_mul p.ne' p.ne']
    linarith
  constructor
  · have h : (4*A)*log N ≤ (N:ℝ)/m := q.trans (div_le_div_of_nonneg_left hn.le p
      (le_mul_of_one_le_right p.le (by exact_mod_cast hm)))
    nlinarith
  · rw [le_div_iff₀ (by norm_num : (0:ℝ)<4),le_div_iff₀ p]
    linarith only [(le_div_iff₀ (mul_pos p p)).mp q]

def pos (c : ℕ → ℕ) (i : ℕ) := log 3 * count c i - i
def cost (c : ℕ → ℕ) (n : ℕ) := ∑ i ∈ range n, exp (pos c (i+1))
def lastCost (c : ℕ → ℕ) (n : ℕ) := ∑ i ∈ range n, exp ((i:ℝ)+1-n)*c i

theorem costs (A J : ℝ) (c : ℕ → ℕ) (n : ℕ) :
    charge A J c n = fee A * exp (1-J) * cost c n ∧
    budget J c n = exp (J+n)*lastCost c n := by
  constructor
  · rw [cost,mul_sum,charge]
    apply sum_congr rfl
    intro i _
    rw [loss,div_eq_mul_inv,← exp_neg,mul_assoc (fee A) (exp _),← exp_add]
    simp only [pos,Nat.cast_add,Nat.cast_one]
    rw [show 1-J+(log 3 * (count c (i+1):ℝ) - (i+1)) =
        (count c (i+1):ℝ) * log 3 + -(J+i) by ring,
      exp_add,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<3)]
    ring
  rw [lastCost,mul_sum,budget]
  apply sum_congr rfl
  intro i _
  rw [← mul_assoc,← exp_add, show J+(n:ℝ)+(i+1-n) = J+i+1 by ring,mul_comm]
end
end StefPrime
#print axioms StefPrime.totalMass
#print axioms StefPrime.realize
#print axioms StefPrime.smallBase
#print axioms StefPrime.costs
