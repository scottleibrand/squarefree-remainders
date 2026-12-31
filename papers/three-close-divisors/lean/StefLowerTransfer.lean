import StefWeight
namespace StefPrime
open Real Finset StefCount Filter
noncomputable section

lemma adjust {n : ℕ} {T R d : ℝ} (nd : 0 < n) (h : (n:ℝ) ≤ T)
    (r : T ≤ n+(R+1)) (hd : 0 < d) :
    (d / exp ((1-beta)*(R+1))) * (exp ((1-beta)*T)/T^((3:ℝ)/2)) ≤
      exp ((1-beta)*n) * (d/(n:ℝ)^((3:ℝ)/2)) := by
  have en : (0:ℝ) < n := by positivity
  have et : 0 < T := en.trans_le h
  have a : exp ((1-beta)*T) ≤ exp ((1-beta)*n)*exp ((1-beta)*(R+1)) := by
    rw [← exp_add,← mul_add]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left r alphaPos.le)
  have b := rpow_le_rpow en.le h (by norm_num : (0:ℝ) ≤ 3/2)
  apply le_trans (b:= (d / exp ((1-beta)*(R+1))) *
    (exp ((1-beta)*n)*exp ((1-beta)*(R+1))/(n:ℝ)^((3:ℝ)/2)))
  · exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right a (by positivity)).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) b)) (by positivity)
  exact le_of_eq (by field_simp)

def Lower (A l : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∃ S : Finset ℕ,
    (∀ m ∈ S, 0 < m ∧ Sparse A m) ∧
    (∀ m ∈ S, 128 ≤ (N:ℝ)/m) ∧
    (∀ m ∈ S, A*m*log N ≤ (N:ℝ)/m/4) ∧
    l*scale N ≤ reciprocal S

/-- All arithmetic on the lower side, from an abstract finite path bound
with no arithmetic hypotheses. Cutoffs and constants depend only on A,K,d. -/
theorem lowerTransfer {A : ℝ} (ha : 1 < A) (hb : Ballot) :
    ∃ l : ℝ, 0 < l ∧ Lower A l := by
  obtain ⟨K,d,hk,hd,h⟩ := hb
  obtain ⟨n₀,h₀⟩ := eventually_atTop.1 h
  let J := 1+2*fee A*K
  let R := J+4*K
  have fp := feePos ha
  have hp : 0 < R := by unfold R J;positivity
  have cut : fee A*exp (1-J)*K ≤ 1/2 := by
    rw [show 1-J = -(2*fee A*K) by unfold J;ring,exp_neg]
    have e := add_one_le_exp (2*fee A*K)
    field_simp; linarith [add_one_le_exp (fee A * 2 * K)]
  have g : 0 < log 3 := by linarith [gpos]
  refine ⟨d / exp ((1-beta)*(R+1)) / (2*log 3),by positivity,?_⟩
  have tend : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  unfold Lower
  filter_upwards [tend.eventually (eventually_ge_atTop (128*A)),
    (tendsto_log_atTop.comp tend).eventually (eventually_ge_atTop (R+n₀+1))] with N hl ht
  let T := log (log N)
  change R+(n₀:ℝ)+1 ≤ T at ht
  let n := ⌊T-R⌋₊
  have hn : n₀+1 ≤ n := Nat.le_floor (by push_cast;linarith)
  have nd : 0 < n := by omega
  have nr : (n:ℝ) ≤ T-R := Nat.floor_le (by linarith)
  obtain ⟨F,good,prob⟩ := h₀ n (by omega)
  have hlog : 0 < log N := by linarith
  have size (c) (hc : c ∈ F) : budget J c n ≤ log N/4 := by
    rw [(costs A J c n).2]
    have u : J+n+4*K ≤ T := by unfold R at nr;linarith
    have h1 : exp (J+n+4*K) ≤ log N := (exp_le_exp.mpr u).trans_eq (exp_log hlog)
    rw [exp_add] at h1
    have h2 := mul_le_mul_of_nonneg_left (good.last c hc) (exp_pos (J+n)).le
    have h3 := mul_le_mul_of_nonneg_left (add_one_le_exp (4*K)) (exp_pos (J+n)).le
    linarith only [h1,h2,h3,exp_pos (J+n)]
  have bases := fun m (hm : m ∈ outputs A J n F) => realize ha J n size hm
  have enough' := fun m hm => smallBase ha hl (bases m hm).1 (bases m hm).2.2
  refine ⟨outputs A J n F,fun m hm => ⟨(bases m hm).1,(bases m hm).2.1⟩,
    fun m hm => (enough' m hm).1,fun m hm => (enough' m hm).2,?_⟩
  have a := adjust nd (show (n:ℝ) ≤ T by linarith) (show T ≤ n+(R+1) by
    have e : T-R < (n:ℝ)+1 := Nat.lt_floor_add_one _
    linarith) hd
  have b := (a.trans (mul_le_mul_of_nonneg_left prob (exp_pos _).le)).trans (pay ha good cut)
  rw [scale, rpow_def_of_pos hlog, mul_comm (log (log N)) (1-beta),
      div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 2*log 3),mul_comm (reciprocal _)]
  exact b

theorem lowerCount {A : ℝ} (ha : 1 < A) (hb : Ballot) :
    ∃ l : ℝ, 0 < l ∧ ∀ᶠ N : ℕ in atTop, l*shape N ≤ (exceptions A N).card := by
  obtain ⟨l,hpos,h⟩ := lowerTransfer ha hb
  refine ⟨l/4, by positivity, ?_⟩
  filter_upwards [h,eventually_gt_atTop 1] with N he hn
  obtain ⟨S,s,b,m,r⟩ := he
  apply le_of_mul_le_mul_right _ (log_pos (by exact_mod_cast hn : 1 < (N:ℝ)))
  rw [mul_assoc,identity hn]
  linarith only [(mul_le_mul_of_nonneg_left r (show 0 ≤ (N:ℝ)/4 by positivity)).trans
    (produce ha S s b m)]
end
end StefPrime
#print axioms StefPrime.lowerTransfer
#print axioms StefPrime.lowerCount
