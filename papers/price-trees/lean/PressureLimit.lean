import FiniteLimit

/-! Sharp finite identification from Yoon's two spectral power bounds
alone. A uniform positive lower bound for the best tree at each level
and linear growth of the upper bound suffice. -/
namespace Ties
open Finset Filter Real
noncomputable section
variable {p μ : Word → ℝ} {n : ℕ} {s d lo hi a b : ℝ}

def levelSum (p : Word → ℝ) (n : ℕ) (s : ℝ) := ∑ i ∈ level n, (p i)^(-s)

def PowerEstimates (d : ℝ) :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    (∀ n, ∃ p, Growth p ∧ p [] = 1 ∧ LocalTests p ∧ a ≤ levelSum p n d) ∧
    ∀ n p, Growth p → p [] = 1 → LocalTests p → levelSum p n d ≤ b*((n:ℝ)+1)

theorem grow_sum (H : Growth p) (o : p [] = 1) (n) (h : s < d) :
    ((5/2:ℝ)^(d-s))^n * levelSum p n d ≤ levelSum p n s := by
  rw [levelSum,levelSum,mul_sum,←rpow_mul_natCast (by norm_num : 0 ≤ (5/2:ℝ)),
    mul_comm (d-s),rpow_natCast_mul (by norm_num : 0 ≤ (5/2:ℝ))]
  apply sum_le_sum
  intro i m
  have e := (H.stretch [] i).1
  rw [o,List.nil_append,level_mem.mp m] at e
  have v : (5/2:ℝ)^n ≤ p i := by
    rw [show (5/2:ℝ) = (2/5:ℝ)⁻¹ by norm_num,inv_pow,←one_div]
    exact (div_le_iff₀' (by positivity)).mpr e
  have u := rpow_le_rpow (by positivity) v (sub_nonneg.mpr h.le)
  apply (mul_le_mul_of_nonneg_right u (rpow_nonneg (H.pos _).le (-d))).trans_eq
  rw [←rpow_add (H.pos _),show d-s + -d = -s by ring]

lemma beyond_linear (u : 1 < a) (v : 0 < b) :
    ∃ n : ℕ, b*(n+1:ℝ) < a^n := by
  have h := isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) 1 u
  have w : 0 < (2*b)⁻¹ := by positivity
  obtain ⟨n,e,g⟩ := ((h.def w).and (eventually_ge_atTop 2)).exists
  have h₂ : (2:ℝ) ≤ n := by exact_mod_cast g
  have ha : 0 < a := zero_lt_one.trans u
  simp only [pow_one,Real.norm_eq_abs,abs_of_nonneg (by positivity : (0:ℝ) ≤ n),
    abs_of_nonneg (by positivity : (0:ℝ) ≤ a^n)] at e
  rw [inv_mul_eq_div,le_div_iff₀ (by positivity)] at e
  exact ⟨n,by nlinarith⟩

theorem PowerEstimates.le (Y : PowerEstimates d) (h : Achievable s) : s ≤ d := by
  obtain ⟨hd,α,f,p,L,H,X,z,u,v⟩ := h
  obtain ⟨μ,t,w,G⟩ := L.current H hd z u v
  obtain ⟨_,b,_,hb,_,upper⟩ := Y
  by_contra! k
  obtain ⟨n,e⟩ := beyond_linear
    (one_lt_rpow (by norm_num : (1:ℝ) < 5/2) (sub_pos.mpr k)) (mul_pos G.high hb)
  have g : 1 ≤ w * levelSum p n s := by
    rw [levelSum,mul_sum,←G.unit n]
    exact sum_le_sum fun i _ => G.above i
  have r := mul_le_mul_of_nonneg_left g
    (show (0:ℝ) ≤ ((5/2:ℝ)^(s-d))^n by positivity)
  have y := mul_le_mul_of_nonneg_left ((grow_sum H L.root n k).trans (upper n p H L.root X))
    G.high.le
  nlinarith

lemma tall_test (H : Growth p) (X : LocalTests p) (o : p [] = 1)
    (v : (8:ℝ)^s < levelSum p n s) : s ∈ competitors := by
  refine ⟨[],n,p,⟨nodes_mem.mpr (Nat.zero_le n),H,o,fun _ _ => X [] _⟩,?_⟩
  rw [volume,nil_cut]
  simp_rw [mul_rpow (by norm_num : (0:ℝ) ≤ 8) (H.pos _).le]
  rw [←mul_sum,rpow_neg (by norm_num : (0:ℝ) ≤ 8),←div_eq_inv_mul,
    one_lt_div (by positivity)]
  exact v

theorem PowerEstimates.identify (Y : PowerEstimates d) : blockExponent = d := by
  apply le_antisymm (finite_supremum.1.2 (fun _ h => Y.le h))
  obtain ⟨a,_,ha,_,lower,_⟩ := Y
  apply le_of_forall_lt_imp_le_of_dense
  intro s k
  obtain ⟨n,e⟩ := pow_unbounded_of_one_lt ((8:ℝ)^s / a)
    (one_lt_rpow (by norm_num : (1:ℝ) < 5/2) (sub_pos.mpr k))
  obtain ⟨p,H,o,X,b⟩ := lower n
  have v := ((div_lt_iff₀ ha).mp e).trans_le (mul_le_mul_of_nonneg_left b (by positivity))
  exact le_csSup competitors_bounded (tall_test H X o (v.trans_le (grow_sum H o n k)))

theorem PowerEstimates.exact (Y : PowerEstimates d) :
    IsLUB {s | Achievable s} d ∧ ¬ Achievable d :=
  Y.identify ▸ finite_supremum

#print axioms PowerEstimates.le
#print axioms PowerEstimates.identify
#print axioms PowerEstimates.exact
end
end Ties
