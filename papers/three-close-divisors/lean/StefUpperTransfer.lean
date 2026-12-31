import StefFibres
import StefLowerTransfer
namespace StefPrime
open scoped Classical
open Real Finset StefCount DivisorMean Filter
noncomputable section
def mean (N : ℕ) := ∑ p ∈ ps N, intensity p
def normC := 1+H 2-log (log 2)+2*D/log 2

lemma correction {N : ℕ} (hn : 1 ≤ N) : mean N - H N ≤ 1 - 1/(N:ℝ) := by
  induction N,hn using Nat.le_induction with
  | base => norm_num [mean,H,ps,sum_filter,Nat.not_prime_one]
  | succ n h ih =>
    have e : ps ↑(n+1) = if (n+1).Prime then insert (n+1) (ps n) else ps n := by
      unfold ps
      rw [Nat.floor_natCast,Nat.floor_natCast,show Icc 1 (n+1) = insert (n+1) (Icc 1 n)
        by ext; simp; omega,filter_insert]
    have f : n+1 ∉ ps n := by simp [ps]
    rw [mean,H,e]
    have np : 0 < (n:ℝ) := by positivity
    by_cases hp : (n+1).Prime
    · simp only [hp,↓reduceIte]
      rw [sum_insert f,sum_insert f,intensity,Nat.cast_succ,add_sub_cancel_right]
      unfold mean H at ih
      linarith
    simp only [hp,↓reduceIte]
    exact ih.trans (sub_le_sub_left (one_div_le_one_div_of_le np (by simp)) _)

lemma normalizer {N : ℕ} (hn : 2 ≤ N) : exp (mean N) ≤ exp normC * log N := by
  have h : (2:ℝ) ≤ N := by exact_mod_cast hn
  have hp : 0 < log N := log_pos (by linarith)
  have b := (abs_le.mp (harmonic (by norm_num : (1:ℝ)<2) h)).2
  conv_rhs => rhs; rw [← exp_log hp]
  rw [← exp_add,exp_le_exp]
  unfold normC
  linarith [correction (show 1 ≤ N by omega),show 0 ≤ 1/(N:ℝ) by positivity]

/-- Exact probability that independent Poisson counts with means 1/(p-1)
are all at most one and their occupied set is separated. -/
def clean (A : ℝ) (N : ℕ) :=
  exp (-mean N) * ∑ S ∈ admissible A N, ∏ p ∈ S, intensity p

lemma harmonicUpper {A : ℝ} (ha : 1 < A) {N : ℕ} (hn : 2 ≤ N) :
    reciprocal (exceptions A N) ≤ exp normC * log N * clean A N := by
  have nn : 0 ≤ clean A N := by
    apply mul_nonneg (exp_pos _).le
    refine sum_nonneg fun S hS => prod_nonneg fun p hp => ?_
    have pp := ((memps (Nat.cast_nonneg N)).mp (mem_powerset.mp (mem_filter.mp hS).1 hp)).1
    exact one_div_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast pp.pos))
  apply le_trans _ (mul_le_mul_of_nonneg_right (normalizer hn) nn)
  rw [clean,← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]
  exact support ha N

def CleanBound (A : ℝ) : Prop := ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    clean A N ≤ C / ((log N)^beta * (log (log N))^((3:ℝ)/2))

theorem upperTransfer {A : ℝ} (ha : 1 < A) (h : CleanBound A) :
    ∃ u : ℝ, 0 < u ∧ ∀ᶠ N : ℕ in atTop, reciprocal (exceptions A N) ≤ u*scale N := by
  obtain ⟨C,hc,h⟩ := h
  refine ⟨exp normC*C, by positivity, ?_⟩
  filter_upwards [h,eventually_ge_atTop 2] with N he hn
  have hp : 0 < log N := log_pos (by exact_mod_cast (show 1 < N by omega))
  apply (harmonicUpper ha hn).trans
  apply (mul_le_mul_of_nonneg_left he (mul_nonneg (exp_pos normC).le hp.le)).trans
  rw [scale,rpow_sub hp, rpow_one]
  exact le_of_eq (by simp only [div_eq_mul_inv,mul_inv]; ring)

def Matching (A : ℝ) : Prop := ∃ l u : ℝ, 0 < l ∧ 0 < u ∧
  ∀ᶠ N : ℕ in atTop, l * shape N ≤ (exceptions A N).card ∧
    ((exceptions A N).card:ℝ) ≤ u*shape N

theorem fromTwoEstimates {A : ℝ} (ha : 1 < A) (walk : Ballot) (h : CleanBound A) :
    Matching A := by
  obtain ⟨l,hl,low⟩ := lowerTransfer ha walk
  obtain ⟨u,hu,high⟩ := upperTransfer ha h
  exact ⟨l/4,(log 4+5)*u,by positivity,mul_pos (by linarith [log_pos (by norm_num : (1:ℝ)<4)]) hu,
    order ha l u low high⟩
end
end StefPrime
#print axioms StefPrime.normalizer
#print axioms StefPrime.harmonicUpper
#print axioms StefPrime.fromTwoEstimates
