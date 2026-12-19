import PairQuestion
import DegreePairs

/-! Bridge to a mathlib-only formulation. -/
namespace PairQuestion
open Finset Filter ArithmeticFunction Asymptotics
open scoped Classical Topology
noncomputable section

lemma mu_sq (n : ℕ) : (moebius n : ℝ)^2 = if Squarefree n then 1 else 0 := by
  rw [← Int.cast_pow, moebius_sq]
  split <;> simp

lemma count (h : ℕ) (x : ℝ) : correlation h x =
    (((Icc 1 ⌊x⌋₊).filter fun n => Squarefree n ∧ Squarefree (n+h)).card:ℝ) := by
  rw [correlation, ← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro n _
  rw [mu_sq, mu_sq]
  split_ifs <;> simp_all

lemma product_of_limit (h : ℕ) (c : ℝ)
    (lim : Tendsto (fun T : ℕ => ∏ p ∈ (Icc 2 T).filter Nat.Prime,
      (1 - (if p^2 ∣ h then 1 else 2)/(p:ℝ)^2)) atTop (𝓝 c)) :
    HasProd (localDensity h) c := by
  let f : ℕ → ℝ := fun p => if p.Prime then
    (1 - (if p^2 ∣ h then 1 else 2)/(p:ℝ)^2) else 1
  have fs : Function.mulSupport f ⊆ {p : ℕ | p.Prime} := by
    intro p hp
    by_contra hn
    apply hp
    exact ite_eq_right hn
  have eq : localDensity h = f ∘ (@Subtype.val ℕ Nat.Prime) := by
    funext p
    change localDensity h p = f p.val
    simp [localDensity, f, p.property]
  rw [eq]
  refine (hasProd_subtype_iff_of_mulSupport_subset fs).mpr ?_
  have interval (p : ℕ) : 0 ≤ f p ∧ f p ≤ 1 := by
    dsimp [f]
    split
    · rename_i pp
      have p2 : (2:ℝ) ≤ p := by exact_mod_cast pp.two_le
      have ps : 2 ≤ (p:ℝ)^2 := by nlinarith
      have pn : 0 < (p:ℝ)^2 := by linarith
      constructor
      · rw [sub_nonneg, div_le_iff₀ pn]
        split <;> linarith
      · apply sub_le_self
        split <;> positivity
    · norm_num
  have mono (S U : Finset ℕ) (hu : S ⊆ U) : ∏ p ∈ U, f p ≤ ∏ p ∈ S, f p :=
    prod_le_prod_of_subset_of_le_one₀ hu (fun p _ => (interval p).1)
      (fun p _ _ => (interval p).2)
  have lim' : Tendsto (fun T : ℕ => ∏ p ∈ Iic T, f p) atTop (𝓝 c) := by
    refine lim.congr' (Eventually.of_forall fun T => ?_)
    dsimp [f]
    rw [← Finset.prod_filter]
    apply Finset.prod_congr _ (fun _ _ => rfl)
    ext p
    simp only [mem_filter, mem_Icc, mem_Iic]
    exact ⟨fun v => ⟨v.1.2,v.2⟩,fun v => ⟨⟨v.2.two_le,v.1⟩,v.2⟩⟩
  change Tendsto (fun S : Finset ℕ => ∏ p ∈ S, f p) atTop (𝓝 c)
  apply tendsto_order.mpr
  constructor
  · intro a ac
    refine Eventually.of_forall fun S => ac.trans_le ?_
    apply le_of_tendsto lim'
    filter_upwards [eventually_ge_atTop (S.sup id)] with T hT
    exact mono S (Iic T) (fun p hp => mem_Iic.mpr ((le_sup (f:=id) hp).trans hT))
  · intro b cb
    obtain ⟨T,hT⟩ := ((tendsto_order.mp lim').2 b cb).exists
    filter_upwards [eventually_ge_atTop (Iic T)] with S hS
    exact (mono (Iic T) S hS).trans_lt hT

theorem answer : fixedShift := by
  intro h hp
  obtain ⟨c,cp,cl,g⟩ := SquarefreePairs.degree_fixed h hp
  have hc := product_of_limit h c cl
  have cs : series h = c := hc.tprod_eq
  simp only [cs]
  have cpos : 0 < c := by linarith
  refine ⟨hc,cpos,?_⟩
  intro ε ep
  obtain ⟨D,dp,v⟩ := g ε ep
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨D+c,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),tendsto_nat_floor_atTop.eventually v] with x hx w
  have xp : 0 ≤ x := by linarith
  have e : 0 ≤ 36/65 + ε := by positivity
  have h₁ := Nat.floor_le xp
  have h₂ := Nat.lt_floor_add_one x
  have h₃ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h₁ e) dp.le
  have h₄ := mul_le_mul_of_nonneg_left (Real.one_le_rpow hx e) cpos.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg xp _), count]
  rw [abs_le] at w ⊢
  constructor <;> nlinarith [w.1,w.2]

end
end PairQuestion

#print axioms PairQuestion.answer
