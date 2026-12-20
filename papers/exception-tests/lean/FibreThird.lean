import FibreDiscard

/-! The squarefree sample extends to every product exponent strictly less than one third. The proof includes the divisor estimate for the arbitrary modulus in the hypothesis. -/
namespace ShiftGap.Price.Fibre
open Finset Real Branch Filter Early PairBound
open scoped Classical Topology
noncomputable section

variable {s t u Q A F : Finset ℕ} {n m X T L B q p j a b r d c i k : ℕ} {ε δ β C : ℝ} {S : ℕ → Prop}

lemma size_pow (L : ℕ) (δ : ℝ) (k : ℕ) : (size L δ)^k = size L (δ*k) := by
  rw [size, size,Real.rpow_mul (by positivity),rpow_natCast]

theorem tau_small (dp : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ 2^L → (m.divisors.card:ℝ) ≤ size L δ := by
  obtain ⟨k,h⟩ := exists_nat_gt (2/δ)
  obtain ⟨C,hC⟩ := divisor_cost k
  filter_upwards [large (show (0:ℝ)<1 by norm_num) C] with L b
  intro m mp le
  have goal : (m.divisors.card:ℝ)^k ≤ size L 1 * size L 1 := by
    apply le_trans (b:=((C*m:ℕ):ℝ)) (by exact_mod_cast hC m mp.ne')
    rw [Nat.cast_mul]
    exact mul_le_mul b (by unfold size;rw [rpow_one];exact_mod_cast le)
      (by positivity) (size_pos ..).le
  rw [← add] at goal
  have lt := (div_lt_iff₀ dp).mp h
  have s : (m.divisors.card:ℝ)^k ≤ (size L δ)^k :=
    goal.trans (by rw [size_pow];exact size_mono L (by linarith))
  by_contra! no
  have kp : k ≠ 0 := by intro e;rw [e,Nat.cast_zero,zero_mul] at lt;linarith
  exact s.not_gt (pow_lt_pow_left₀ no (size_pos ..).le kp)

lemma cube (L : ℕ) : size L (1/3)^3 = (2:ℝ)^L := by
  rw [size_pow,show (1:ℝ)/3*(↑(3:ℕ)) = 1 by norm_num,size,rpow_one]

lemma bounds_third (dp : 0 ≤ δ) (lt : δ < 1/3) (L : ℕ) :
    0 < ⌊size L δ⌋₊ ∧ ⌊size L δ⌋₊^3 ≤ 2^L ∧ size L δ ≤ 64*⌊size L δ⌋₊ ∧
    0 < ⌈size L (1/3)⌉₊ ∧ 2^L ≤ ⌈size L (1/3)⌉₊^3 := by
  have u := size_one L dp
  have f := Nat.floor_pos.mpr u
  have g := Nat.floor_le (size_pos L δ).le
  have v := Nat.le_ceil (size L (1/3))
  refine ⟨f,?_,?_,?_,?_⟩
  · have e := pow_le_pow_left₀ (by positivity) (g.trans (size_mono L lt.le)) 3
    rw [cube] at e
    exact_mod_cast e
  · have z : (1:ℝ) ≤ ⌊size L δ⌋₊ := by exact_mod_cast f
    linarith [Nat.lt_floor_add_one (size L δ)]
  · exact_mod_cast (size_pos ..).trans_le v
  have e := pow_le_pow_left₀ (size_pos ..).le v 3
  rw [cube] at e
  exact_mod_cast e

lemma third_limit (lt : δ < 1/3) :
    ∀ᶠ L : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ 36*⌊size L δ⌋₊^2 →
      76*m*⌈size L (1/3)⌉₊*m.divisors.card ≤ 2^L := by
  let t := 1/3-δ
  have p : 0 < t := sub_pos.mpr lt
  filter_upwards [tau_small p,large p 5472,large (show (0:ℝ) < 1/3 by norm_num) 36] with L ok c b
  intro m mp hi
  have lim : (m:ℝ) ≤ 36*size L δ^2 :=
    (show (m:ℝ) ≤ 36*(⌊size L δ⌋₊:ℝ)^2 by exact_mod_cast hi).trans
      (by gcongr;exact Nat.floor_le (size_pos ..).le)
  have le : m ≤ 2^L := by
    have e := lim.trans (mul_le_mul b (pow_le_pow_left₀ (size_pos ..).le
      (size_mono L lt.le) 2) (sq_nonneg _) (size_pos ..).le)
    rw [← pow_succ',cube] at e
    exact_mod_cast e
  have limB : (⌈size L (1/3)⌉₊:ℝ) ≤ 2*size L (1/3) := by
    linarith [Nat.ceil_lt_add_one (size_pos L (1/3)).le]
  have e : 76*(m:ℝ)*⌈size L (1/3)⌉₊*m.divisors.card ≤ (2:ℝ)^L := calc
    _ ≤ 76*(36*size L δ^2)*(2*size L (1/3))*size L t := by
      have := ok m mp le
      have := size_pos L t
      have := size_pos L (1/3)
      gcongr
    _ = 5472*size L δ^2*size L (1/3)*size L t := by ring
    _ ≤ size L t*size L δ^2*size L (1/3)*size L t := by
      have := size_pos L (1/3)
      have := size_pos L t
      gcongr
    _ = _ := by
      rw [size_pow,← add,← add,← add,show t+δ*↑(2:ℕ)+1/3+t=1 by unfold t;push_cast;ring,
        size,rpow_one]
  exact_mod_cast e

theorem reaches_third (dp : 0 ≤ δ) (lt : δ < 1/3) : reaches Squarefree δ := by
  intro ε ep
  filter_upwards [large ep 4,third_limit lt] with L c b
  obtain ⟨tp,cut,cost,bp,lim⟩ := bounds_third dp lt L
  refine ⟨_,tp,cut,cost,?_⟩
  intro m a dv mp hi _ co
  apply le_trans _ (square_third mp dv co bp lim (b _ mp hi))
  rw [size_sub,Nat.cast_pow,Nat.cast_ofNat,← div_mul_eq_div_div]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  gcongr

end
end ShiftGap.Price.Fibre
