import Rigidity.PivotCode

/-! A slice chooses one non-jump cell uniformly and then an integer in
that cell with harmonic weight. The conditional normalization disappears
exactly for any test depending only on the selected cell. -/

namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section

variable {k r : ℕ} {F : EntropyFlag k r} {L : SplitRows k} {b τ δ D E : ℝ}
  {S : Finset ℕ} {N : Fin (k-1) → ℕ}

private abbrev Pick (C : Finset ℕ) (T : ℕ → Finset ℕ) := (g : ↥C) × ↥(T g.val)

private def harmonicMass (T : ℕ → Finset ℕ) (g : ℕ) : ℝ := ∑ x ∈ T g, (1:ℝ)/x

private def pickWeight (C : Finset ℕ) (T : ℕ → Finset ℕ) (x : Pick C T) : ℝ :=
  (1/(x.2.val:ℝ)) / harmonicMass T x.1.val / C.card

private theorem pick_average (C : Finset ℕ) (T : ℕ → Finset ℕ)
    (hp : ∀ g ∈ C, 0 < harmonicMass T g) (f : ℕ → ℝ) :
    (∑ x : Pick C T, pickWeight C T x * f x.1.val) =
      (∑ g ∈ C, f g) / C.card := by
  rw [Fintype.sum_sigma,← sum_attach C f,attach_eq_univ,div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun g _ => ?_
  have ht : (∑ x : ↥(T g.val), (1:ℝ)/x.val) = harmonicMass T g.val := by
    unfold harmonicMass
    rw [← sum_attach (T g.val) (fun x => (1:ℝ)/x),attach_eq_univ]
  simp only [pickWeight,div_eq_mul_inv] at ht ⊢
  rw [← sum_mul,← sum_mul,← sum_mul,ht,mul_inv_cancel₀ (hp _ g.property).ne',one_mul,mul_comm]

private theorem pick_bound {C : Finset ℕ} {T : ℕ → Finset ℕ} {u : ℝ}
    (hp : ∀ g ∈ C, 0 < harmonicMass T g)
    (hu : ∀ g ∈ C, u/C.card ≤ harmonicMass T g) (x : Pick C T) :
    u * pickWeight C T x ≤ 1 / (x.2.val:ℝ) := by
  have h0 := hp _ x.1.property
  have h1 := hu _ x.1.property
  have h2 : u / C.card / harmonicMass T x.1.val ≤ 1 := (div_le_one h0).mpr h1
  unfold pickWeight
  convert mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 1 / (x.2.val:ℝ)) using 1
  · ring
  · rw [one_mul]

private theorem pivotStage_pos (hb : b < F.time (Fin.last r)) (i : Fin (r+1)) :
    0 < stageLength F b i := by
  unfold stageLength
  apply sub_pos.mpr
  split
  · exact F.descending (show i < _ from Nat.lt_succ_self i.val)
  · exact hb.trans_le (F.descending.antitone (Fin.le_last i))

theorem pivot_slice (R : CellBands F L b τ δ D S N E) (h : PivotCode R)
    (hτ : τ < 1) (hb : b < F.time (Fin.last r)) (hb0 : 0 < b)
    (Z : CellAlphabet k) (label : ℕ → Fin Z.size)
    (hlaw : ∀ x ∈ S, (Z.law (label x)).mass = F.law (R.stage (R.c x)))
    (hrel : ∀ x ∈ S, Z.rel (label x) =
      (fun s t => liftBits s - liftBits t ∈ codeSpace h (R.c x))) :
    sliceTest F b Z S τ E (Real.log (gridVolume N) - ∑ i, (h.a i:ℝ))
      (∑ i, ((R.high i - h.a i : ℕ):ℝ)) label := by
  let C (i : Fin (r+1)) := (R.cells i).filter fun g => g ∉ Set.range h.a
  let T (g : ℕ) := S.filter fun x => R.c x = g
  let X (i : Fin (r+1)) := Pick (C i) T
  let a (z : Σ i, X i) := z.2.2.val
  have atStage (i : Fin (r+1)) (g : ↥(C i)) : R.stage g.val = i :=
    (R.atCell i _ (mem_filter.mp g.property).1).2.1
  have inj : Function.Injective a := by
    rintro ⟨i,g,x⟩ ⟨j,u,y⟩ ex
    change x.val = y.val at ex
    have eg : g.val = u.val := (mem_filter.mp x.property).2.symm.trans
      ((congrArg R.c ex).trans (mem_filter.mp y.property).2)
    have ei : i = j := (atStage i g).symm.trans ((congrArg R.stage eg).trans (atStage j u))
    subst j
    have eg' : g = u := Subtype.ext eg
    subst u
    have e : x = y := Subtype.ext ex
    subst y
    rfl
  have card (i : Fin (r+1)) : (0:ℝ) < (C i).card :=
    Nat.cast_pos.mpr (R.weights i h.a h.bound).1
  have bound (i : Fin (r+1)) (g : ℕ) (hg : g ∈ C i) :
      (1-τ)*R.Q*stageLength F b i / (C i).card ≤ harmonicMass T g :=
    (R.weights i h.a h.bound).2 g hg
  have hp (i : Fin (r+1)) (g : ℕ) (hg : g ∈ C i) : 0 < harmonicMass T g :=
    lt_of_lt_of_le (div_pos (mul_pos (mul_pos (sub_pos.mpr hτ) R.positive)
      (pivotStage_pos hb i)) (card i)) (bound i g hg)
  let U (i : Fin (r+1)) (x : X i) := codeSpace h x.1.val
  refine ⟨X,inferInstance,⟨a,inj⟩,fun i => pickWeight (C i) T,U,R.Q,R.positive.le,?_,?_,?_,?_,?_,?_⟩
  · intro i x
    exact div_nonneg (div_nonneg (by positivity) (hp i _ x.1.property).le) (card i).le
  · intro i
    simpa [div_self (card i).ne'] using pick_average (C i) T (hp i) (fun _ => 1)
  · intro i x
    exact codeSpace_bounds h (mem_filter.mp x.1.property).1
  · intro i j hij x y
    apply codeSpace_mono h
    by_contra! e
    have he := R.grades e.le
    rw [atStage i x.1,atStage j y.1] at he
    exact hij.not_ge he
  · intro i x
    obtain ⟨hx,hg⟩ := mem_filter.mp x.2.property
    refine ⟨hx,pick_bound (hp i) (bound i) x,?_,?_⟩
    · exact (hlaw _ hx).trans (congrArg F.law ((congrArg R.stage hg).trans (atStage i x.1)))
    · exact (hrel _ hx).trans (by rw [hg])
  · refine (R.price h.a h.bound).trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) R.positive.le) _)
    refine le_trans ?_ (pick_average (C i) T (hp i)
      (fun g => sliceCost F b i (codeSpace h g))).symm.le
    refine div_le_div_of_nonneg_right (sum_le_sum fun g _ => ?_) (card i).le
    have hu : 0 ≤ stageCost F b i := by
      refine add_nonneg (pivotStage_pos hb i).le ?_
      unfold reserve
      split <;> positivity
    exact mul_le_mul_of_nonneg_left (codeSpace_cost h i g) hu

end
end Rigidity
