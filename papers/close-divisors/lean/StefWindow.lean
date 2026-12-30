import StefUpperTransfer
namespace StefPrime
open Real Finset Filter Chebyshev
noncomputable section
def left (p : ℕ) := log (psi (p-1:ℕ))
def right (p : ℕ) := log (psi p)
def eps (p : ℕ) := 1 / (log p)^2
def box (p : ℕ) := (right p-left p)/right p
def PsiEstimate : Prop := ∀ᶠ p : ℕ in atTop,
  |psi p - p| ≤ (p:ℝ)/(log p)^2

theorem fromPNT (h : ∃ c : ℝ, 0 < c ∧ (psi - id) =O[atTop]
      fun x : ℝ => x * exp (-c * (log x)^((1:ℝ)/2))) : PsiEstimate := by
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨K,hK,b⟩ := h.exists_pos
  have f : Tendsto (fun p : ℕ => log p) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually b.bound,
    f.eventually (eventually_ge_atTop (K / (c/6)^6)),eventually_gt_atTop 1] with p hp hl hn
  have pl := log_pos (show (1:ℝ) < p by exact_mod_cast hn)
  have l : K ≤ (c/6)^6 * log p := (div_le_iff₀' (by positivity)).mp hl
  let u := (c/6) * √(log p)
  have m : K * (log p)^2 ≤ exp (c * √(log p)) := by
    calc
      _ ≤ ((c/6)^6 * log p)*(log p)^2 := mul_le_mul_of_nonneg_right l (sq_nonneg _)
      _ = u^6 := by
        unfold u
        rw [mul_pow,show (√(log p))^6=((√(log p))^2)^3 by ring,sq_sqrt pl.le]
        ring
      _ ≤ (exp u)^6 := pow_le_pow_left₀ (by unfold u;positivity) (by linarith [add_one_le_exp u]) _
      _ = _ := by rw [← exp_nat_mul];congr 1;unfold u;push_cast;ring
  change |psi p-(p:ℝ)| ≤ _
  apply le_trans (b:=K*((p:ℝ)*exp (-c*(log p)^((1:ℝ)/2))))
  · simpa only [Pi.sub_apply,id_eq,Real.norm_eq_abs,abs_of_nonneg
      (show 0 ≤ (p:ℝ)*exp (-c*(log p)^((1:ℝ)/2)) by positivity)] using hp
  rw [← sqrt_eq_rpow,neg_mul,exp_neg]
  field_simp
  exact m

lemma jump {p : ℕ} (hp : p.Prime) : psi p = psi (p-1:ℕ) + log p := by
  have a := hp.pos
  rw [psi,psi,Nat.floor_natCast,Nat.floor_natCast,show Ioc 0 p = insert p (Ioc 0 (p-1)) by
    ext; simp only [mem_Ioc,mem_insert];omega,sum_insert (by simp),
    ArithmeticFunction.vonMangoldt_apply_prime hp,add_comm]

lemma huge {p : ℕ} (h : 256 ≤ log p) : (log p)^3 ≤ (p:ℝ) := by
  have hp : (0:ℝ) < p := by
    by_contra! f
    rw [le_antisymm f (Nat.cast_nonneg _),log_zero] at h;norm_num at h
  calc
    _ ≤ (log p/4)^4 := by
      nlinarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (log p)^3 by
        exact pow_nonneg (by linarith) _)]
    _ ≤ (exp (log p/4))^4 := pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (log p/4)]) _
    _ = _ := by rw [← exp_nat_mul,show (↑(4:ℕ):ℝ)*(log p/4)=log p by push_cast;ring,exp_log hp]

structure Valid (p : ℕ) : Prop where
  large : 256 ≤ log p
  lo : 1 ≤ left p
  lt : left p < right p
  error : ∀ y ∈ Set.Ioc (left p) (right p), |log p-y| ≤ 4*eps p
  hi : right p ≤ log p + 1
  pay : intensity p ≤ exp (8*eps p)*box p

theorem valid {p : ℕ} (hp : p.Prime) (l : 256 ≤ log p)
    (est : |psi p-p| ≤ (p:ℝ)/(log p)^2) : Valid p := by
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have t : 0 < log p := by linarith
  have sq : 256 ≤ (log p)^2 := by nlinarith
  have q : 0 < eps p := by unfold eps;positivity
  have tiny : eps p ≤ 1/256 := one_div_le_one_div_of_le (by norm_num) sq
  have small : log p ≤ p*eps p := by
    rw [eps,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    linarith only [huge l]
  obtain ⟨d,u⟩ := abs_le.mp est
  rw [div_eq_mul_one_div] at d u
  change -(p*eps p) ≤ _ at d
  change _ ≤ p*eps p at u
  have j := jump hp
  have half : (p:ℝ)/2 ≤ psi (p-1:ℕ) := by nlinarith [mul_le_mul_of_nonneg_left tiny pp.le]
  have lp : 0 < psi (p-1:ℕ) := by linarith
  have rp : 0 < psi p := by linarith
  have low : log p - left p ≤ 4 * eps p := by
    rw [left,← log_div pp.ne' lp.ne']
    apply (log_le_sub_one_of_pos (div_pos pp lp)).trans
    rw [sub_le_iff_le_add,div_le_iff₀ lp]
    nlinarith only [j,d,small,mul_le_mul_of_nonneg_right half q.le]
  have high : right p - log p ≤ eps p := by
    rw [right,← log_div rp.ne' pp.ne']
    apply (log_le_sub_one_of_pos (div_pos rp pp)).trans
    rw [sub_le_iff_le_add,div_le_iff₀ pp]
    linarith
  have a : 1 ≤ left p := by linarith
  have b : left p < right p := log_lt_log lp (by linarith)
  have r : 0 < right p := by linarith
  refine ⟨l,a,b,?_,by linarith,?_⟩
  · rintro y ⟨yl,yr⟩
    rw [abs_le];constructor <;> linarith
  have w : log p ≤ (right p-left p)*psi p := by
    have k := log_le_sub_one_of_pos (div_pos lp rp)
    rw [log_div lp.ne' rp.ne',le_sub_iff_add_le,le_div_iff₀ rp] at k
    unfold left right
    linarith
  have m : psi p ≤ exp (4*eps p)*((p:ℝ)-1) := by
    have a2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
    have z := mul_le_mul_of_nonneg_right (add_one_le_exp (4*eps p))
      (show 0 ≤ (p:ℝ)-1 by linarith)
    nlinarith only [z,u,small,l,tiny]
  have v : right p ≤ exp (4*eps p) * log p := by
    nlinarith only [high,mul_le_mul_of_nonneg_right (add_one_le_exp (4*eps p)) t.le,
      mul_le_mul_of_nonneg_right l q.le,q]
  have s : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  rw [intensity,box,← mul_div_assoc,div_le_div_iff₀ s r,one_mul,
    show 8*eps p=4*eps p+4*eps p by ring,exp_add]
  apply v.trans
  apply (mul_le_mul_of_nonneg_left w (exp_pos _).le).trans
  have g := mul_le_mul_of_nonneg_left m (mul_nonneg (exp_pos (4*eps p)).le (sub_nonneg.mpr b.le))
  linarith only [g]
end
end StefPrime
#print axioms StefPrime.fromPNT
#print axioms StefPrime.valid
