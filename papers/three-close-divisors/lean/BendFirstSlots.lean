import BendIntrinsic
import BendReserve
namespace TripleBend
open Real TripleCount TripleEntropy AiryODE
noncomputable section
variable {v : ℝ} {K : ℕ}

lemma gpHigh : log 3 ≤ 2 := by linarith [log_three_lt_d9]
lemma halfRate : 1/2 ≤ 1/log 3 := one_div_le_one_div_of_le gp0 gpHigh

lemma firstSlots (v : ℝ) (e : elbow K ≤ bendIndex v K) (i : ℕ) (lt : i < elbow K) :
    rates v K i = rates v K 0 := by
  have a := lt_of_lt_of_le lt e
  have k : 0 < K := Nat.pos_of_ne_zero fun h => by simp [h,bendZero] at a
  have z : (i:ℝ) ≤ 3/2*K :=
    (Nat.cast_le.mpr (show i ≤ ⌊(3:ℝ)/2*K⌋₊ from Nat.le_of_lt_succ lt)).trans
      (Nat.floor_le (by positivity))
  have b : node K i ≤ 3/2 := (div_le_iff₀ (by positivity : (0:ℝ) < K)).mpr z
  rw [rate0 v (Nat.zero_lt_of_lt a),rates,ite_eq_left a,flatBend,max_eq_left b,bot]

lemma shortSlots (h : RootRate v) (K : ℕ) {s A : ℝ} (sa : 0 ≤ A)
    (z : 0 ≤ s) (u : s ≤ 1/4) :
    walk (rates v K) s (bendIndex v K) 0 A ≤ exp (16*K + s*A) := by
  have b : 1/2 ≤ v := halfRate.trans h.range.1.le
  have g : 1/4 ≤ v-s := by linarith
  have p : 0 < v-s := by linarith
  have r : rates v K (0+bendIndex v K) = v-s+s := by rw [zero_add,rateLast,sub_add_cancel]
  have a := comparison p (ratesPos h K) r A
  have n : ∀ i, 1/2 ≤ rates v K i := fun i => halfRate.trans (rateLow h K i)
  have j := packPrice (l:=rates v K) (i:=0) (n:=bendIndex v K) (δ:=1) g n
    (fun i _ _ => abs_le.mpr ⟨by linarith [n i,h.range.2],by linarith [rateCap h K i]⟩)
  exact a.trans (exp_le_exp.mpr (add_le_add (by linarith [sizeCap h K])
    (mul_le_mul_of_nonneg_right (by linarith [rateCap h K 0]) sa)))

lemma rootMono {a b : ℝ} (na : 0 ≤ a) (e : a ≤ b) : root3 a ≤ root3 b :=
  Real.rpow_le_rpow na e (by positivity)

lemma shortPrice (h : RootRate v) {c : ℝ} (hc : 0 ≤ c) (L : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ K : ℕ, K ≤ L → ∀ A s : ℝ, 1 ≤ A → 0 ≤ s → s ≤ 1/4 →
      walk (rates v K) s (bendIndex v K) 0 A ≤
        D*(1+A)^3 * exp (s*A - c*root3 K - 5/6*log (K+1:ℝ)) := by
  refine ⟨exp (16*L+c*root3 L+5/6*log (L+1:ℝ)), exp_pos _,?_⟩
  intro K j A s a t u
  have p := zero_le_one.trans a
  have k : (K:ℝ) ≤ L := Nat.cast_le.mpr j
  refine (shortSlots h K p t u).trans ?_
  rw [mul_right_comm,← exp_add]
  refine le_trans (exp_le_exp.mpr ?_) (le_mul_of_one_le_right (exp_pos _).le
    (one_le_pow₀ (le_add_of_nonneg_right p)))
  linarith [mul_le_mul_of_nonneg_left (rootMono (Nat.cast_nonneg K) k) hc,
    log_le_log (by positivity : (0:ℝ)<K+1) (add_le_add_left k 1)]

end
end TripleBend
#print axioms TripleBend.shortPrice
