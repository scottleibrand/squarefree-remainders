import StefCosts
namespace StefPrime
open Real Finset StefGrid Filter StefOrder
open scoped Classical
noncomputable section

def dropOne (i : ℕ) (c : ℕ → ℕ) (j : ℕ) := c j - if i=j then 1 else 0

lemma dropped {i n : ℕ} {c : ℕ → ℕ} (hi : i < n) (hc : 0 < c i) :
    weight c n * c i = b0 * weight (dropOne i c) n := by
  have e : poisson (c i) * c i = b0 * poisson (dropOne i c i) := by
    have h := StefLower.shiftMass b0 (c i-1)
    rw [Nat.sub_add_cancel hc] at h
    rw [mul_comm]
    simpa only [poisson,rate,b0,dropOne,↓reduceIte] using h
  have a : ∏ j ∈ (range n).erase i, poisson (c j) =
      ∏ j ∈ (range n).erase i, poisson (dropOne i c j) := by
    apply prod_congr rfl
    intro j hj
    simp [dropOne,Ne.symm (mem_erase.mp hj).1]
  unfold weight
  rw [← mul_prod_erase _ _ (mem_range.mpr hi),← mul_prod_erase (range n)
    (fun j => poisson (dropOne i c j)) (mem_range.mpr hi),a]
  rw [mul_right_comm,e,mul_assoc]

lemma drop_count {i : ℕ} {c : ℕ → ℕ} (hc : 0 < c i) (n : ℕ) :
    count (dropOne i c) n + (if i<n then 1 else 0) = count c n := by
  have eq (j : ℕ) : dropOne i c j + (if i=j then 1 else 0) = c j := by
    unfold dropOne;split <;> subst_vars <;> omega
  simpa [sum_add_distrib,count] using sum_congr (s₁:=range n) rfl (fun j _ => eq j)

lemma mark_bound {n i : ℕ} (hn : 6 ≤ n) (hi : i < n) :
    ∑ c ∈ pool n (endpt n), weight c n * c i ≤ b0 * exp 1 * prob n := by
  let F := (pool n (endpt n)).filter (fun c => 0 < c i)
  have prop (c) (hc : c ∈ F) :
      dropOne i c ∈ slice n (endpt n - 1) ∧ below n (dropOne i c) := by
    obtain ⟨h,hp⟩ := mem_filter.mp hc
    obtain ⟨s,b⟩ := mem_filter.mp h
    obtain ⟨a,r⟩ := mem_slice.mp s
    have m := drop_count hp n
    rw [ite_eq_left hi,a] at m
    refine ⟨mem_slice.mpr ⟨by omega,fun j hj => by simp [dropOne,r j hj]⟩,?_⟩
    intro j hj
    have l : count (dropOne i c) j ≤ count c j := by have := drop_count hp j;omega
    exact le_trans (sub_le_sub (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr l) (by linarith [gpos] : 0 ≤ log 3)) le_rfl) (b j hj)
  have inj : Set.InjOn (dropOne i) F := by
    intro c hc d hd h
    have a := (mem_filter.mp hc).2
    have b := (mem_filter.mp hd).2
    funext j
    have e := congrFun h j
    unfold dropOne at e
    split at e <;> subst_vars <;> omega
  have d : distinct (F.image (dropOne i)) n := by
    have sub : F.image (dropOne i) ⊆ slice n (endpt n-1) :=
      image_subset_iff.mpr (fun c hc => (prop c hc).1)
    exact fun c hc y hy => distinct_slice _ _ c (sub hc) y (sub hy)
  apply le_trans _ (mul_le_mul_of_nonneg_left (soft_le n _ d 0 0)
    (mul_nonneg bpos.le (exp_pos _).le))
  rw [sum_image inj,mul_sum,← sum_filter_of_ne (s:=pool n (endpt n))
    (p:=fun c => 0 < c i)]
  · apply sum_le_sum
    intro c hc
    obtain ⟨s,b⟩ := prop c hc
    have a := soft_lower (dropOne i c) n 0 0 0 le_rfl le_rfl (by
      intro j hj;rw [zero_add];exact b j hj)
    obtain ⟨l,_,z,_⟩ := endpt_bounds hn
    have low : -4 ≤ pos (dropOne i c) n := by
      rw [pos,(mem_slice.mp s).1,Nat.cast_sub l,Nat.cast_one]
      unfold height at z
      linarith [log_three_lt_d9]
    have w : 1 ≤ exp 1 * soft (dropOne i c) n 0 0 := by
      apply le_trans _ (mul_le_mul_of_nonneg_left a (exp_pos _).le)
      rw [← exp_add,one_le_exp_iff,zero_add,abs_of_nonpos (b n le_rfl)]
      linarith
    rw [dropped hi (mem_filter.mp hc).2]
    apply le_trans (le_mul_of_one_le_right
      (mul_nonneg bpos.le (wnn _ _)) w)
    exact le_of_eq (by ring)
  · intro c _ h
    by_contra! e
    simp [Nat.eq_zero_of_le_zero e] at h

lemma last_cost : ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop,
    (∑ c ∈ pool n (endpt n), weight c n * lastCost c n) * pow3 n ≤ D := by
  obtain ⟨C,hc,h⟩ := decay_verified
  let f := fun i : ℕ => exp (-(i:ℝ))
  have sm : Summable f := by
    simpa [f] using summable_pow_mul_exp_neg_nat_mul 0 (show (0:ℝ)<1 by norm_num)
  have p := (show 0 < f 0 from exp_pos _).trans_le
    (sm.le_tsum 0 (fun i _ => (exp_pos _).le))
  have b := bpos
  refine ⟨(∑' i, f i)*(b0*exp 1*C),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 6,h] with n hn he
  have nn : 0 < pow3 n := by unfold pow3;positivity
  have q : prob n * pow3 n ≤ C := (le_div_iff₀ nn).mp he
  have inj : Set.InjOn (fun i => n-(i+1)) (range n) := by
    intro i hi j hj e
    have := mem_range.mp hi
    have := mem_range.mp hj
    dsimp at e;omega
  have aux := sm.sum_le_tsum ((range n).image (fun i => n-(i+1)))
    (fun i _ => (exp_pos _).le)
  rw [sum_image inj] at aux
  apply le_trans _ (mul_le_mul_of_nonneg_right aux (by positivity))
  simp only [lastCost,mul_sum]
  rw [sum_comm,sum_mul,sum_mul]
  apply sum_le_sum
  intro i hi
  have l : i+1 ≤ n := mem_range.mp hi
  have e : exp ((i:ℝ)+1-n) = f (n-(i+1)) := by
    unfold f;rw [Nat.cast_sub l,Nat.cast_succ];congr 1;ring
  simp_rw [e,mul_left_comm (weight _ _) (f _)]
  rw [← mul_sum,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply (mul_le_mul_of_nonneg_right (mark_bound hn l) nn.le).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left q (by positivity)

#print axioms last_cost
end
end StefPrime
