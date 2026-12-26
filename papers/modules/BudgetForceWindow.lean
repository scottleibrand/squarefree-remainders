import BudgetForceScale

/-! In an interval of length L every compatible congruence supplies
at least ⌊L/(2Q)⌋ odd offsets. This works for arbitrary target and
translation, including when the target representative exceeds L. -/
namespace Budget.Force
open Finset Filter ShiftGap ExceptionQuestion RosterStatement
open ShiftGap.Envelope (Good)
open scoped Classical
noncomputable section

lemma offset {Q L : ℕ} (qp : 0 < Q) (cop : Nat.Coprime 2 Q) (c x : ℕ) :
    ∃ f : ℕ → ℕ, Function.Injective f ∧ ∀ i < L/(2*Q),
      Odd (f i) ∧ f i ≤ L ∧ f i+c ≡ x [MOD Q] := by
  let t := x + Q - c%Q
  have eq : t + c ≡ x [MOD Q] := by
    apply ((Nat.mod_modEq c Q).symm.add_left t).trans
    rw [show t + c%Q = x + Q from Nat.sub_add_cancel
      ((Nat.mod_lt c qp).le.trans (Nat.le_add_left ..))]
    simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr (dvd_refl Q)).add_left x
  let a := Nat.chineseRemainder cop 1 t
  have small : a.val < 2*Q := Nat.chineseRemainder_lt_mul cop _ _ (by decide) qp.ne'
  let f := fun i => a.val + 2*Q*i
  have pos : 0 < 2*Q := by positivity
  refine ⟨f,fun i j e => Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel e),?_⟩
  intro i hi
  have congr : f i ≡ a.val [MOD 2*Q] := by
    apply Nat.ModEq.symm
    rw [show f i = a.val + 2*Q*i from rfl,
      Nat.modEq_iff_dvd' (Nat.le_add_right ..),Nat.add_sub_cancel_left]
    exact dvd_mul_right ..
  obtain ⟨h2,hq⟩ := (Nat.modEq_and_modEq_iff_modEq_mul cop).mpr congr
  refine ⟨Nat.odd_iff.mpr (h2.trans a.property.1),?_,((hq.trans a.property.2).add_right c).trans eq⟩
  have e := (Nat.mul_le_mul_left (2*Q) (show i+1 ≤ L/(2*Q) from hi)).trans
    (Nat.mul_div_le ..)
  rw [Nat.mul_succ] at e
  unfold f
  omega

lemma avoid {Q L X z : ℕ} {E : ℕ → Prop} (qp : 0 < Q) (cop : Nat.Coprime 2 Q)
    (endpt : z+L ≤ X) (few : (Probe.total E X+1) * (2 * (Q:ℝ)) ≤ L) (c x : ℕ) :
    ∃ u, Odd u ∧ u ≤ L ∧ u+c ≡ x [MOD Q] ∧ ¬E (z+u) := by
  obtain ⟨f,inj,terms⟩ := offset (L:=L) qp cop c x
  by_contra! fail
  have many : (range (L/(2*Q))).card ≤ ((Icc 1 X).filter E).card := by
    apply card_le_card_of_injOn (fun i => z+f i)
    · intro i hi
      obtain ⟨odd,le,congr⟩ := terms i (mem_range.mp hi)
      have pos := odd.pos
      change z+f i ∈ (Icc 1 X).filter E
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,fail _ odd le congr⟩
    exact fun _ _ _ _ e => inj (Nat.add_left_cancel e)
  rw [card_range] at many
  have gt : L < (((Icc 1 X).filter E).card+1)*(2*Q) := by
    rw [Nat.succ_mul]
    exact (Nat.lt_div_mul_add (a:=L) (by positivity : 0 < 2*Q)).trans_le
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ many) _)
  unfold Probe.total at few
  exact few.not_gt (by exact_mod_cast gt)

lemma find {E : ℕ → Prop} (save : saving (Probe.total E)) (r : ℕ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ h : ℕ in atTop, ∀ P, Good P → weight P ≤ ((2:ℝ)^h)^γ →
      ∀ z ≤ 2^(h+1), ∀ c x : ℕ,
      ∃ u, Odd u ∧ u ≤ 2^(h-r-1) ∧ u+c ≡ x [MOD modulus P] ∧ ¬E (z+u) := by
  obtain ⟨γ,gp,ev⟩ := room save r
  refine ⟨γ,gp,?_⟩
  filter_upwards [ev] with h ok
  intro P good cheap z zl c x
  have cop : Nat.Coprime 2 (modulus P) :=
    Nat.Coprime.prod_right fun p hp => (coprime_two (good _ hp)).pow_right _
  have high : z + 2^(h-r-1) ≤ 2^(h+2) := by
    have t := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show h-r-1 ≤ h+1 by omega)
    rw [pow_succ _ (h+1)]
    omega
  exact avoid (mod_pos good) cop high (by push_cast;exact ok P cheap) c x

#print axioms find

end
end Budget.Force
