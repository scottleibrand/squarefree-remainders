import FibreMomentAt

/-! Quantitative transfer from one prime class. A prime exception exponent no larger than 186/211 yields 9/10 up to an arbitrarily small loss on all odd inputs. -/
namespace ShiftGap.Price.Fibre
open Finset Real Branch Filter Early PairBound
open scoped Classical Topology
noncomputable section

variable {s t u Q A F : Finset ℕ} {n m X T L B q p j a b r d c i k : ℕ} {ε δ β C : ℝ} {S : ℕ → Prop}

lemma scaled_cost (L : ℕ) (w : ℝ) (cp : 0 < C) {γ : ℝ}
    (h : w * size L δ ≤ C * size L ε) (lt : 1-δ+ε ≤ γ) :
    (2:ℝ)^L*w ≤ C*size L γ := by
  apply le_of_mul_le_mul_right _ (size_pos L δ)
  calc
    _ = (2:ℝ)^L*(w*size L δ) := by ring
    _ ≤ (2:ℝ)^L*(C*size L ε) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = C*size L (1+ε) := by rw [add];unfold size;rw [rpow_one];ring
    _ ≤ C*size L (γ+δ) := mul_le_mul_of_nonneg_left (size_mono L (by linarith)) cp.le
    _ = C*size L γ*size L δ := by rw [add,mul_assoc]

lemma tenth_cost (L : ℕ) (ε : ℝ) :
    (2:ℝ)^L/(tenth L)*size L ε ≤ 16*size L (9/10+ε) := by
  rw [show (9:ℝ)/10=1-1/10 by norm_num,add,size_sub,←mul_assoc (16:ℝ)]
  apply mul_le_mul_of_nonneg_right _ (size_pos ..).le
  have t := tenth_pos L
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (size_pos ..)]
  exact (mul_le_mul_of_nonneg_left (ten_cost L) (by positivity : 0 ≤ (2:ℝ)^L)).trans_eq
    (by ring)

theorem window_result (h : windowInput) (hc : c.Coprime 36)
    (bt : β < 1) (bound : globalCount (target Nat.Prime c) β)
    {γ : ℝ} (g : 9/10 < γ) (gt : 1-211/250*(1-β) < γ) :
    globalCount Law.Far.failure γ := by
  let u := 211/250*(1-β)
  let μ := max (9/10) (1-u)
  have e : μ < γ := max_lt g gt
  let d := (γ-μ)/6
  have dp : 0 < d := by unfold d;linarith
  have gp : 0 < γ := by linarith
  obtain ⟨K,kp,v⟩ := finite hc dp
  obtain ⟨C,cp,w⟩ := window_mass h dp bt bound
  have p : 0 < K := by linarith
  let D := 432*128*C + (1+2*K)*128*16
  have pos : 0 < D := by unfold D;positivity
  apply (global_iff gp).mpr
  refine ⟨D,pos,?_⟩
  obtain ⟨B,ok⟩ := eventually_atTop.mp (w.and (overhead dp))
  filter_upwards [eventually_ge_atTop (B+6)] with i big
  obtain ⟨L,rfl⟩ : ∃ L : ℕ, i = L+6 := ⟨i-6,by omega⟩
  obtain ⟨hw,ho⟩ := ok L (by omega)
  have t := tenth_pos L
  have sm : (tenth L)^3 ≤ 2^L := by
    rw [tenth,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have z : (tenth L)^2 ≤ 2^(L+7) := ((Nat.pow_le_pow_right t (by decide : 2 ≤ 3)).trans sm).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have a : 1-u+6*d ≤ γ := by unfold d;linarith [show 1-u ≤ μ from le_max_right ..]
  have b : 9/10+3*d ≤ γ := by unfold d;linarith [show 9/10 ≤ μ from le_max_left ..]
  have c1 := scaled_cost L _ cp hw a
  have c2 := (tenth_cost L (3*d)).trans (mul_le_mul_of_nonneg_left (size_mono L b) (by norm_num))
  apply (v L _ _ t z).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega)) gp.le :
      size L γ ≤ size (L+6) γ) pos.le)
  change _ ≤ D*size L γ
  rw [show D=432*128*C + (1+2*K)*128*16 by rfl,add_mul]
  apply add_le_add
  · rw [Nat.cast_pow,Nat.cast_ofNat,pow_add]
    apply le_trans _ ((mul_le_mul_of_nonneg_left c1 (show (0:ℝ) ≤ 432*128 by norm_num)).trans_eq
      (by ring))
    exact le_of_eq (by ring)
  apply (residual _ _ _ _ dp kp t sm ho rfl).trans
  rw [mul_assoc, mul_assoc _ _ (size L γ)]
  exact mul_le_mul_of_nonneg_left c2 (by positivity)

theorem window_exponents (h : windowInput) (hc : c.Coprime 36) (bt : β < 1)
    (bound : exponent (target Nat.Prime c) β) :
    exponent Law.Far.failure (max (9/10) (1-211/250*(1-β))) := by
  intro γ lt
  obtain ⟨a,b⟩ := max_lt_iff.mp lt
  obtain ⟨η,d,u⟩ := exists_between (show β < min 1 (1-(1-γ)*250/211) from
    lt_min bt (by linarith))
  exact window_result h hc (lt_min_iff.mp u).1 (bound η d) a (by linarith [(lt_min_iff.mp u).2])

theorem window_seven (h : windowInput)
    (ev : ∀ᶠ n : ℕ in atTop, n.Prime → n ≡ 7 [MOD 36] →
      ∃ e : ℕ, 2^e < n ∧ Squarefree (n-2^e)) : exponent Law.Far.failure (9/10) := by
  obtain ⟨B,b⟩ := eventually_atTop.mp ev
  have bound : globalCount (target Nat.Prime 7) 0 := by
    refine ⟨B+1,by positivity,?_⟩
    intro X _ A _ hA
    have sub : A ⊆ range (B+1) := by
      intro n hn
      obtain ⟨pr,eq,_,fail⟩ := hA n hn
      by_contra! bad
      have u : B ≤ n := by rw [mem_range] at bad;omega
      obtain ⟨e,l,f⟩ := b n u pr eq
      exact fail e l f
    rw [rpow_zero,mul_one]
    simpa using Nat.cast_le (α:=ℝ) |>.mpr (card_le_card sub)
  intro γ lt
  exact window_result h (by decide) (by norm_num) bound lt (by linarith)

end
end ShiftGap.Price.Fibre
