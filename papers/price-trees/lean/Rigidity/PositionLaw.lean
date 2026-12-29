import Rigidity.Positions

/-! Reassigning the entries of the baseline set between positions in
each whole cell. The conditional law is the Bernoulli mass of the image,
normalized over injections. Reversal of source and image will prove that
this randomization preserves the original unconditioned law. -/
namespace Rigidity
open Finset
open scoped Classical
noncomputable section

variable {S B : Finset ℕ} {c : ℕ → ℕ} {k : ℕ}

theorem markChart_value (a : Positions S B c) (x : GridMarks k B) (p : ↥B) :
    markChart a x (labelEquiv a p) = x p := by
  simp [markChart]

theorem markChart_transport {k : ℕ} {μ : GridMarkLaw k}
    (hμ : ∀ i ∈ S, ∀ j ∈ S, c i = c j → μ.mass i = μ.mass j)
    (hb : B ⊆ S) (a : Positions S B c) (x : GridMarks k B) :
    markWeight μ B x = markWeight μ (placed a) (markChart a x) := by
  unfold markWeight
  rw [← (labelEquiv a).prod_comp]
  apply prod_congr rfl
  intro p _
  rw [markChart_value]
  exact congrFun (hμ p.val (hb p.property) _ (a.val p).property (a.property.2 p).symm) _

private theorem marked_sum_cast (x : GridMarks k B) (i : Fin k) :
    ((∑ n ∈ markedSubset B x i, n : ℕ) : ℚ) = ∑ p : ↥B, (p.val : ℚ) * liftBits (x p) i := by
  rw [markedSubset,sum_filter,← sum_coe_sort,Nat.cast_sum]
  apply sum_congr rfl
  intro p _
  simp [p.property,liftBits,mul_ite]

private theorem position_eval (L : SplitRows k) (a : Positions S B c)
    (x : GridMarks k B) (i : Fin (k-1)) :
    (markedVector L (placed a) (markChart a x) i : ℚ) =
      ∑ p : ↥B, ((a.val p).val : ℚ) *
        (liftBits (x p) (L.right i) - liftBits (x p) (L.left i)) := by
  simp only [markedVector,Int.cast_sub,Int.cast_natCast,marked_sum_cast,← sum_sub_distrib]
  rw [← (labelEquiv a).sum_comp]
  apply sum_congr rfl
  intro p _
  rw [markChart_value,mul_sub]
  rfl

theorem markedVector_collision {k : ℕ} (L : SplitRows k) (a : Positions S B c)
    (x y : GridMarks k B)
    (he : markedVector L (placed a) (markChart a y) = markedVector L (placed a) (markChart a x)) :
    ∑ p : ↥B, ((a.val p).val : ℚ) • markDiff L x y p = 0 := by
  funext i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,markDiff,Pi.zero_apply]
  simp_rw [mul_sub, sum_sub_distrib]
  have e := congrArg (fun z : Fin (k-1) → ℤ => (z i : ℚ)) he
  simp only [position_eval,mul_sub,sum_sub_distrib] at e
  exact sub_eq_zero.mpr e


private theorem ambient_nonneg (S A : Finset ℕ) : 0 ≤ atomWeight S A := by
  unfold atomWeight
  refine mul_nonneg (prod_nonneg fun i _ => by positivity) (prod_nonneg fun i _ => ?_)
  by_cases h : i = 0
  · simp [h]
  have hi : (1 : ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  exact sub_nonneg.mpr (by simpa using one_div_le_one_div_of_le zero_lt_one hi)

theorem position_nonneg (a : Positions S B c) : 0 ≤ positionWeight a :=
  div_nonneg (ambient_nonneg _ _) (sum_nonneg fun _ _ => ambient_nonneg _ _)

private def identityPlacement (hb : B ⊆ S) (c : ℕ → ℕ) : Positions S B c :=
  ⟨fun p => ⟨p.val,hb p.property⟩,fun _ _ h => Subtype.ext (congrArg (fun t : ↥S => t.val) h),
    fun _ => rfl⟩

theorem positionMass_pos (hs : ∀ n ∈ S, 1 < n) (hb : B ⊆ S) :
    0 < positionMass S B c := by
  let a := identityPlacement hb c
  apply sum_pos'
  · exact fun _ _ => ambient_nonneg _ _
  refine ⟨a,mem_univ _,?_⟩
  unfold atomWeight
  refine mul_pos (prod_pos fun n hn => ?_) (prod_pos fun n hn => ?_)
  · have h : (1:ℝ) < n := by exact_mod_cast hs n (placed_subset a hn)
    exact one_div_pos.mpr (zero_lt_one.trans h)
  · have h : (1:ℝ) < n := by exact_mod_cast hs n (mem_sdiff.mp hn).1
    exact sub_pos.mpr (by simpa using one_div_lt_one_div_of_lt zero_lt_one h)

theorem position_total {S B : Finset ℕ} {c : ℕ → ℕ} (hs : ∀ n ∈ S, 1 < n)
    (hb : B ⊆ S) : ∑ a : Positions S B c, positionWeight a = 1 := by
  unfold positionWeight
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul,← div_eq_mul_inv]
  exact div_self (positionMass_pos (c:=c) hs hb).ne'

/-- Precompose a placement by a cell-preserving bijection between slots. -/
private def relabelSlots {C : Finset ℕ} (e : ↥B ≃ ↥C)
    (hc : ∀ p, c (e p).val = c p.val) : Positions S B c ≃ Positions S C c where
  toFun a := ⟨a.val ∘ e.symm, a.property.1.comp e.symm.injective, by
    intro p
    exact (a.property.2 (e.symm p)).trans (by simpa using (hc (e.symm p)).symm)⟩
  invFun a := ⟨a.val ∘ e, a.property.1.comp e.injective,
    fun p => (a.property.2 _).trans (hc p)⟩
  left_inv a := by apply Subtype.ext; funext i; simp
  right_inv a := by apply Subtype.ext; funext i; simp

theorem positionMass_placed (a : Positions S B c) :
    positionMass S (placed a) c = positionMass S B c := by
  let E := relabelSlots (S:=S) (c:=c) (labelEquiv a) a.property.2
  unfold positionMass
  rw [← E.sum_comp]
  apply sum_congr rfl
  intro b _
  have he : placed (E b) = placed b := by
    ext i
    constructor
    · intro h
      obtain ⟨u,_,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨(labelEquiv a).symm u,mem_univ _,rfl⟩
    · intro h
      obtain ⟨u,_,rfl⟩ := mem_image.mp h
      refine mem_image.mpr ⟨labelEquiv a u,mem_univ _,?_⟩
      change (b.val ((labelEquiv a).symm (labelEquiv a u))).val = _
      rw [Equiv.symm_apply_apply]
  rw [he]


/-- Reverse each arrow from an old slot to its new label. -/
private def reversePosition (a : Positions S B c) (hb : B ⊆ S) :
    Positions S (placed a) c :=
  ⟨fun p => ⟨((labelEquiv a).symm p).val, hb ((labelEquiv a).symm p).property⟩, by
    intro p q h
    apply (labelEquiv a).symm.injective
    exact Subtype.ext (congrArg (fun z : ↥S => z.val) h), by
    intro p
    have h : c (labelEquiv a ((labelEquiv a).symm p)).val =
        c ((labelEquiv a).symm p).val := a.property.2 _
    rw [Equiv.apply_symm_apply] at h
    exact h.symm⟩

private theorem placed_reverse (a : Positions S B c) (hb : B ⊆ S) :
    placed (reversePosition a hb) = B := by
  ext p
  constructor
  · intro h
    obtain ⟨z,_,rfl⟩ := mem_image.mp h
    exact ((labelEquiv a).symm z).property
  · intro hp
    refine mem_image.mpr ⟨labelEquiv a ⟨p,hp⟩,mem_univ _,?_⟩
    change ((labelEquiv a).symm (labelEquiv a ⟨p,hp⟩)).val = p
    rw [Equiv.symm_apply_apply]

private abbrev Relabelling (S : Finset ℕ) (c : ℕ → ℕ) :=
  (B : ↥(S.powerset)) × Positions S B.val c

private def exchange (A : Relabelling S c) : Relabelling S c :=
  ⟨⟨placed A.2,mem_powerset.mpr (placed_subset _)⟩,
    reversePosition A.2 (mem_powerset.mp A.1.property)⟩

private theorem relabelling_ext {A D : Relabelling S c} (e : A.1.val = D.1.val)
    (same : ∀ i : ↥A.1.val, ∀ j : ↥D.1.val, i.val = j.val →
      (A.2.val i).val = (D.2.val j).val) : A = D := by
  obtain ⟨⟨B,hB⟩,a⟩ := A
  obtain ⟨⟨C,hC⟩,b⟩ := D
  change B = C at e
  subst C
  have h : a = b := Subtype.ext (funext fun i => Subtype.ext (same i i rfl))
  subst b
  rfl

private theorem exchange_twice : Function.Involutive (exchange (S:=S) (c:=c)) := by
  rintro ⟨B,a⟩
  let hb := mem_powerset.mp B.property
  let b := reversePosition a hb
  apply relabelling_ext (placed_reverse a hb)
  intro i j hij
  let p := (labelEquiv b).symm i
  have ep : (labelEquiv b p).val = i.val :=
    congrArg (fun z : ↥(placed b) => z.val) ((labelEquiv b).apply_symm_apply i)
  have hj : (labelEquiv a).symm p = j := Subtype.ext (ep.trans hij)
  change p.val = (labelEquiv a j).val
  rw [← hj,Equiv.apply_symm_apply]

private def exchangeEquiv (S : Finset ℕ) (c : ℕ → ℕ) :
    Relabelling S c ≃ Relabelling S c :=
  ⟨exchange,exchange,exchange_twice,exchange_twice⟩


/-- Detailed balance before grouping by the image. Both orientations of
a concrete bijection of slots have exactly the same joint mass. -/
theorem position_balance (a : Positions S B c) (hb : B ⊆ S) :
    ∃ b : Positions S (placed a) c, placed b = B ∧
      atomWeight S B * positionWeight a =
        atomWeight S (placed a) * positionWeight b := by
  refine ⟨reversePosition a hb,placed_reverse a hb,?_⟩
  unfold positionWeight
  rw [placed_reverse a hb,positionMass_placed a]
  ring

/-- Disintegration of the old-set law into the baseline subset and
its cell-preserving random assignment. The assertion includes empty
baselines and uses all signed real-valued tests. -/
theorem position_restrict {S : Finset ℕ} (c : ℕ → ℕ) (hs : ∀ n ∈ S, 1 < n)
    (f : Finset ℕ → ℝ) :
    (∑ B ∈ S.powerset, atomWeight S B * f B) =
    ∑ B : ↥(S.powerset), atomWeight S B.val *
      ∑ a : Positions S B.val c, positionWeight a * f (placed a) := by
  let before := fun A : Relabelling S c =>
    atomWeight S A.1.val * (positionWeight A.2 * f A.1.val)
  let after := fun A : Relabelling S c =>
    atomWeight S A.1.val * (positionWeight A.2 * f (placed A.2))
  have detailed (A : Relabelling S c) : before A = after (exchangeEquiv S c A) := by
    obtain ⟨B,a⟩ := A
    let hb := mem_powerset.mp B.property
    change atomWeight S B.val * (positionWeight a * f B.val) =
      atomWeight S (placed a) *
        (positionWeight (reversePosition a hb) * f (placed (reversePosition a hb)))
    unfold positionWeight
    rw [placed_reverse a hb,positionMass_placed a]
    ring
  calc
    _ = ∑ A, before A := by
      rw [← sum_coe_sort,Fintype.sum_sigma]
      apply sum_congr rfl
      intro B _
      simp only [before,← mul_sum,← sum_mul,position_total hs (mem_powerset.mp B.property),one_mul]
    _ = ∑ A, after (exchangeEquiv S c A) := sum_congr rfl (fun A _ => detailed A)
    _ = ∑ A, after A := (exchangeEquiv S c).sum_comp after
    _ = _ := by
      rw [Fintype.sum_sigma]
      simp only [after,mul_sum]

end
end Rigidity
