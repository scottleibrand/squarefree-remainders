import Rigidity.ReverseEntropy
import Rigidity.SeparationProof
import Rigidity.CreditInputs

/-! Averaging reverse samplers on the actual cube of bit columns.
All mixture weights and all conditional laws may contain zeros. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section

variable {J X : Type*} [Fintype J] [Fintype X]

def mixLaw (w : J → ℝ) (p : J → X → ℝ) (x : X) : ℝ := ∑ j, w j * p j x

private def taggedLaw (w : J → ℝ) (p : J → X → ℝ) (z : J × X) := w z.1 * p z.1 z.2

private theorem tag_mass (w : J → ℝ) (p : J → X → ℝ) (ht : ∀ j, ∑ x, p j x = 1)
    (z : J × X) :
    blockMass (taggedLaw w p) (sameOutcome Prod.fst) z = w z.1 := by
  unfold blockMass
  rw [Fintype.sum_prod_type,sum_eq_single z.1]
  · simp [sameOutcome,taggedLaw,← mul_sum,ht]
  · intro j _ hj
    simp [sameOutcome,Ne.symm hj]
  · simp

private theorem tag_joint_mass (w : J → ℝ) (p : J → X → ℝ)
    (Q : X → X → Prop) (z : J × X) :
    blockMass (taggedLaw w p) (joint (fun x y => Q x.2 y.2) (sameOutcome Prod.fst)) z =
      w z.1 * blockMass (p z.1) Q z.2 := by
  unfold blockMass
  rw [Fintype.sum_prod_type,sum_comm,mul_sum]
  apply sum_congr rfl
  intro x _
  by_cases h : Q z.2 x <;> simp [joint,sameOutcome,taggedLaw,h]

private theorem tag_forget (w : J → ℝ) (p : J → X → ℝ) (Q : X → X → Prop) :
    partitionEntropy (taggedLaw w p) (fun x y => Q x.2 y.2) =
    partitionEntropy (mixLaw w p) Q := by
  have e : finitePush Prod.snd (taggedLaw w p) = mixLaw w p := by
    funext x
    unfold finitePush
    rw [sum_filter,Fintype.sum_prod_type]
    simp [taggedLaw,mixLaw]
  rw [← e,partitionEntropy_push]

private theorem tag_conditional (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (p : J → X → ℝ) (hp : ∀ j x, 0 ≤ p j x) (ht : ∀ j, ∑ x, p j x = 1)
    (Q : X → X → Prop) (hq : Equivalence Q) :
    partitionEntropy (taggedLaw w p) (joint (fun x y => Q x.2 y.2) (sameOutcome Prod.fst)) -
      partitionEntropy (taggedLaw w p) (sameOutcome Prod.fst) =
      ∑ j, w j * partitionEntropy (p j) Q := by
  unfold partitionEntropy
  simp_rw [tag_joint_mass,tag_mass _ _ ht]
  rw [← sum_neg_distrib,← sum_neg_distrib,← sum_sub_distrib,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  rw [mul_neg,mul_sum,← sum_neg_distrib]
  apply sum_congr rfl
  intro x _
  rcases (hw j).eq_or_lt with h|h
  · simp [taggedLaw,← h]
  rcases (hp j x).eq_or_lt with hx|hx
  · simp [taggedLaw,← hx]
  have m : 0 < blockMass (p j) Q x := by
    apply sum_pos'
    · intro y _
      split <;> simp [hp]
    exact ⟨x,mem_univ _,by simp [hq.refl x,hx]⟩
  simp only [taggedLaw, log_mul h.ne' m.ne']
  ring

theorem partitionEntropy_mix (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (p : J → X → ℝ) (hp : ∀ j x, 0 ≤ p j x) (ht : ∀ j, ∑ x, p j x = 1)
    (Q : X → X → Prop) (hq : Equivalence Q) :
    (∑ j, w j * partitionEntropy (p j) Q) ≤ partitionEntropy (mixLaw w p) Q := by
  let B := fun x y : J × X => Q x.2 y.2
  let T := fun _ _ : J × X => True
  have cond := conditioning_nonnegative_law (taggedLaw w p) (fun _ => mul_nonneg (hw _) (hp _ _))
    B T (sameOutcome Prod.fst)
    ⟨fun _ => hq.refl _,fun h => hq.symm h,fun h e => hq.trans h e⟩
    ⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩
    ⟨fun _ => rfl,fun h => Eq.symm h,fun h e => Eq.trans h e⟩ (fun _ _ _ => trivial)
  have full : ∑ z, taggedLaw w p z = 1 := by
    rw [Fintype.sum_prod_type]
    simp [taggedLaw,← mul_sum,ht,hw1]
  have he : joint B T = B := by funext x y; simp [joint,T]
  have h0 : partitionEntropy (taggedLaw w p) T = 0 := by
    simp [partitionEntropy,blockMass,T,full]
  rw [he,h0,sub_zero] at cond
  rw [← tag_forget,← tag_conditional w hw p hp ht Q hq]
  exact cond


/-- One piece of a stage, on which the sampling program does not change.
The map D orders all target differences, the first n being active.
No choices of test subspace occur in these data. -/
structure ReversePiece (k n : ℕ) (D : (Fin k → ℚ) →ₗ[ℚ] (ℕ → ℚ)) where
  state : Type
  sampler : ReverseProcess state
  bits : sampler.sample → BitColumn k
  pad : ∀ x j, n ≤ j → D (liftBits (bits x)) j = 0
  credit : ℕ → ℝ
  valid : ∀ i < n, projectsCredit sampler (fun x => D (liftBits (bits x))) n i (credit i)

variable {k n r : ℕ} {D : (Fin k → ℚ) →ₗ[ℚ] (ℕ → ℚ)}

def pieceLaw (a : ReversePiece k n D) := finitePush a.bits a.sampler.p

private theorem finitePush_total' (f : J → X) (p : J → ℝ) :
    (∑ x, finitePush f p x) = ∑ z, p z := by
  exact sum_fiberwise univ f p

omit [Fintype X] in
private theorem finitePush_support' (f : J → X) (p : J → ℝ) (P : X → Prop)
    (h : ∀ z, P (f z)) (x : X) (hx : ¬ P x) : finitePush f p x = 0 := by
  apply sum_eq_zero
  intro z hz
  exact (hx ((mem_filter.mp hz).2 ▸ h z)).elim

theorem pieceLaw_total (a : ReversePiece k n D) : ∑ x, pieceLaw a x = 1 := by
  rw [pieceLaw,finitePush_total']
  exact a.sampler.normalized

theorem pieceLaw_nonneg (a : ReversePiece k n D) (x : BitColumn k) : 0 ≤ pieceLaw a x :=
  sum_nonneg fun _ _ => a.sampler.nonneg _

theorem pieceLaw_support (a : ReversePiece k n D) (V : RowSpace k)
    (hv : ∀ z, liftBits (a.bits z) ∈ V) (x : BitColumn k) (hx : liftBits x ∉ V) :
    pieceLaw a x = 0 := by
  exact finitePush_support' _ _ (fun b => liftBits b ∈ V) hv x hx

theorem pieceLaw_chain (a : ReversePiece k n D) (W : RowSpace k) (hd : D.ker ≤ W) :
    (∑ i ∈ range n, if lacksPivot (W.map D) i then a.credit i else 0) ≤
      partitionEntropy (pieceLaw a) (fun x y => liftBits x - liftBits y ∈ W) := by
  rw [pieceLaw, partitionEntropy_push]
  refine (projected_quotient_bound a.sampler (fun x => D (liftBits (a.bits x)))
    n a.pad (W.map D) a.credit a.valid).trans_eq ?_
  congr 1
  funext x y
  apply propext
  rw [← map_sub, ← Submodule.mem_comap, Submodule.comap_map_eq, sup_eq_left.mpr hd]

/-- The stage law uses the normalized lengths of the pieces as weights. -/
def pieceMix (w : J → ℝ) (a : J → ReversePiece k n D) : BitColumn k → ℝ :=
  mixLaw w (fun j => pieceLaw (a j))

def averageCredit (w : J → ℝ) (a : J → ReversePiece k n D) (i : ℕ) :=
  ∑ j, w j * (a j).credit i

theorem pieceMix_total (w : J → ℝ) (hw1 : ∑ j, w j = 1) (a : J → ReversePiece k n D) :
    ∑ x, pieceMix w a x = 1 := by
  unfold pieceMix mixLaw
  rw [sum_comm]
  simp [← mul_sum,pieceLaw_total,hw1]

theorem pieceMix_nonneg (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (a : J → ReversePiece k n D)
    (x : BitColumn k) : 0 ≤ pieceMix w a x :=
  sum_nonneg fun _ _ => mul_nonneg (hw _) (pieceLaw_nonneg _ _)

theorem pieceMix_support (w : J → ℝ) (a : J → ReversePiece k n D) (V : RowSpace k)
    (hv : ∀ j z, liftBits ((a j).bits z) ∈ V) (x : BitColumn k) (hx : liftBits x ∉ V) :
    pieceMix w a x = 0 := by
  apply sum_eq_zero
  intro j _
  exact mul_eq_zero_of_right _ (pieceLaw_support _ V (hv j) _ hx)

/-- The missing-pivot estimate of branching.tex §2, averaged over all
pieces and applied to the lifted cube. The map D may have the diagonal
as kernel since every tested subspace contains that line. -/
theorem pieceMix_chain (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (a : J → ReversePiece k n D) (W : RowSpace k) (hd : D.ker ≤ W) :
    (∑ i ∈ range n, if lacksPivot (W.map D) i then averageCredit w a i else 0) ≤
      partitionEntropy (pieceMix w a) (fun x y => liftBits x - liftBits y ∈ W) := by
  let Q := fun x y : BitColumn k => liftBits x - liftBits y ∈ W
  have hq : Equivalence Q := by
    refine ⟨fun x => ?_, ?_, ?_⟩
    · simp [Q]
    · intro x y h
      simpa [Q] using W.neg_mem h
    · intro x y z h e
      simpa [Q] using W.add_mem h e
  refine le_trans ?_ (partitionEntropy_mix w hw hw1 (fun j => pieceLaw (a j))
    (fun j => pieceLaw_nonneg _) (fun j => pieceLaw_total _) Q hq)
  refine le_trans ?_ (sum_le_sum (fun j _ =>
    mul_le_mul_of_nonneg_left (pieceLaw_chain (a j) W hd) (hw j)))
  simp_rw [mul_sum]
  rw [sum_comm (s := univ) (t := range n)]
  apply sum_le_sum
  intro i _
  by_cases e : lacksPivot (W.map D) i <;> simp [e,averageCredit]


open Module

/-- Prefix subspaces in the original finite-dimensional source. -/
def cutAt (D : (Fin k → ℚ) →ₗ[ℚ] (ℕ → ℚ)) (W : RowSpace k) (i : ℕ) : RowSpace k where
  carrier := {x | x ∈ W ∧ ∀ j, i ≤ j → D x j = 0}
  add_mem' := by
    rintro a b ⟨ha,h⟩ ⟨hb,g⟩
    exact ⟨W.add_mem ha hb,fun j hj => by simp [h j hj,g j hj]⟩
  zero_mem' := ⟨W.zero_mem,fun _ _ => by simp⟩
  smul_mem' := by
    rintro c a ⟨ha,h⟩
    exact ⟨W.smul_mem c ha,fun j hj => by simp [h j hj]⟩

private theorem cutAt_increment (W : RowSpace k) (i : ℕ) :
    finrank ℚ (cutAt D W (i+1)) + (if lacksPivot (W.map D) i then 1 else 0) =
      finrank ℚ (cutAt D W i) + 1 := by
  let T := cutAt D W (i+1)
  let L := ((LinearMap.proj i : (ℕ → ℚ) →ₗ[ℚ] ℚ).comp D).comp T.subtype
  have lk : L.ker.map T.subtype = cutAt D W i := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change D y.val i = 0 at hy
      refine ⟨y.property.1,?_⟩
      intro j hj
      rcases hj.eq_or_lt with e|e
      · subst j; exact hy
      · exact y.property.2 j e
    · intro h
      exact ⟨⟨x,h.1,fun j hj => h.2 j (by omega)⟩,h.2 i le_rfl,rfl⟩
  have lr := LinearMap.finrank_range_add_finrank_ker L
  rw [← Submodule.finrank_map_subtype_eq T L.ker,lk] at lr
  change finrank ℚ T + _ = _
  split
  next h =>
    have hl : L.range = ⊥ := by
      apply eq_bot_iff.mpr
      rintro z ⟨x,rfl⟩
      change D x.val i = 0
      by_contra ne
      exact h ⟨D x.val,⟨x.val,x.property.1,rfl⟩,ne,fun j hj => x.property.2 j hj⟩
    rw [hl,finrank_bot] at lr
    omega
  next h =>
    have hl : L.range = ⊤ := by
      obtain ⟨_,⟨x,hx,rfl⟩,ne,tail⟩ := not_not.mp h
      apply LinearMap.range_eq_top.mpr
      intro z
      let y : T := ⟨x,hx,tail⟩
      refine ⟨(z / D x i) • y,?_⟩
      rw [map_smul]
      exact div_mul_cancel₀ z ne
    rw [hl,finrank_top,finrank_self] at lr
    omega

theorem missing_rank (W : RowSpace k) (hd : D.ker ≤ W)
    (pad : ∀ x ∈ W, ∀ j, n ≤ j → D x j = 0) :
    (∑ i ∈ range n, if lacksPivot (W.map D) i then 1 else 0) + finrank ℚ W =
      n + finrank ℚ D.ker := by
  have base : cutAt D W 0 = D.ker := by
    ext x
    exact ⟨fun h => LinearMap.mem_ker.mpr (funext (fun j => h.2 j (Nat.zero_le j))),
      fun h => ⟨hd h,fun j _ => by rw [LinearMap.mem_ker.mp h]; rfl⟩⟩
  have last : cutAt D W n = W := by
    ext x
    exact ⟨fun h => h.1,fun h => ⟨h,pad x h⟩⟩
  suffices aux : ∀ m, (∑ i ∈ range m, if lacksPivot (W.map D) i then 1 else 0) +
      finrank ℚ (cutAt D W m) = m + finrank ℚ D.ker by
    have e := aux n
    rw [last] at e
    exact e
  intro m
  induction m with
  | zero => rw [base]; simp
  | succ m ih =>
    rw [sum_range_succ]
    have h := cutAt_increment (D := D) W m
    omega


theorem missing_rank_cost (V W : RowSpace k) (hW : W ≤ V) (hd : D.ker ≤ W)
    (pad : ∀ x ∈ V, ∀ j, n ≤ j → D x j = 0)
    (full : ∀ i < n, ¬ lacksPivot (V.map D) i) :
    (∑ i ∈ range n, if lacksPivot (W.map D) i then (1:ℝ) else 0) =
      ((finrank ℚ V - finrank ℚ W : ℕ) : ℝ) := by
  have hv := missing_rank V (hd.trans hW) pad
  have hw := missing_rank W hd (fun x hx => pad x (hW hx))
  have zero : (∑ i ∈ range n, if lacksPivot (V.map D) i then (1:ℕ) else 0) = 0 := by
    exact sum_eq_zero fun i hi => ite_eq_right (full _ (mem_range.mp hi))
  rw [zero,zero_add] at hv
  have e : (∑ i ∈ range n, if lacksPivot (W.map D) i then (1:ℕ) else 0) =
      finrank ℚ V - finrank ℚ W := by omega
  simpa using congrArg (Nat.cast : ℕ → ℝ) e

private theorem range_as_mask {N m : ℕ} (h : m ≤ N) (M : ℕ → Prop)
    (f : ℕ → ℝ) :
    (∑ i : Fin N, if i.val < m ∧ M i.val then f i.val else 0) =
      ∑ i ∈ range m, if M i then f i else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < m ∧ M i then f i else 0) N]
  have e : (range N).filter (· < m) = range m := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [← e, sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : i < m <;> simp [hi]

/-- Data independent of the tested subflag W. Pivots in V can be
witnessed by block indicators. Intervals are normalized within this stage. -/
structure ReverseStage (D : (Fin k → ℚ) →ₗ[ℚ] (ℕ → ℚ)) (V : RowSpace k)
    (law : BitColumn k → ℝ) where
  n : ℕ
  length_le : n ≤ k-1
  pad : ∀ x ∈ V, ∀ j, n ≤ j → D x j = 0
  full : ∀ i < n, ¬ lacksPivot (V.map D) i
  pieces : Type
  finite : Fintype pieces
  w : pieces → ℝ
  nonneg : ∀ j, 0 ≤ w j
  normalized : letI := finite; ∑ j, w j = 1
  a : pieces → ReversePiece k n D
  mixed : letI := finite; law = pieceMix w a

attribute [instance] ReverseStage.finite

def stageCredit {V : RowSpace k} {law : BitColumn k → ℝ}
    (G : ReverseStage D V law) := averageCredit G.w G.a

/-- The coordinate-test interface of CreditInputs, including both the
entropy bound and the exact rank count, derived for all rational subflags.
The remaining inputs concern the tree, its ordering, and scalar tests. -/
theorem coordinateTests_of_reverse (F : EntropyFlag k r) (b : ℝ)
    (hb : 0 < b) (hl : b < F.time (Fin.last r)) (hf : F.time 0 < 1)
    (hv : F.V (Fin.last r) = ⊤)
    (D : (Fin k → ℚ) →ₗ[ℚ] (ℕ → ℚ)) (hd : D.ker ≤ diagonalLine k)
    (G : ∀ j, ReverseStage D (F.V j) (F.law j))
    (start : Fin (k-1) → Fin (r+1))
    (active : ∀ i j, start i ≤ j ↔ i.val < (G j).n)
    (positive : ∀ i q, start i ≤ q → 0 < ∑ j : Fin (r+1), if start i ≤ j ∧ j ≤ q
      then stageLength F b j * (stageCredit (G j) i.val - 1) - reserve b j else 0) :
    coordinateTests F b := by
  refine ⟨hb,hl,hf,hv,start,fun i j => stageCredit (G j) i.val,positive,?_⟩
  intro W hW
  let m := fun (i : Fin (k-1)) j => i.val < (G j).n ∧ lacksPivot ((W j).map D) i.val
  have align (j : Fin (r+1)) (f : ℕ → ℝ) :
      (∑ i : Fin (k-1), @ite ℝ (m i j) (Classical.propDecidable _) (f i.val) 0) =
        ∑ i ∈ range (G j).n, if lacksPivot ((W j).map D) i then f i else 0 := by
    refine Eq.trans ?_ (range_as_mask (G j).length_le (lacksPivot ((W j).map D)) f)
    apply sum_congr rfl
    intro i _
    by_cases e : m i j
    · exact (ite_eq_left e).trans (ite_eq_left e).symm
    · exact (ite_eq_right e).trans (ite_eq_right e).symm
  refine ⟨m,fun i j h => (active i j).mpr h.1,?_,?_,?_⟩
  · intro i j l hij hjl h
    refine ⟨(active i j).mp hij,?_⟩
    rintro ⟨v,hv,ne,last⟩
    exact h.2 ⟨v,Submodule.map_mono (hW.1 hjl) hv,ne,last⟩
  · intro j
    exact (align j (fun _ => 1)).trans
      (missing_rank_cost _ _ (hW.2 j).2 (hd.trans (hW.2 j).1) (G j).pad (G j).full)
  · intro j
    refine (align j (stageCredit (G j))).trans_le ?_
    unfold cosetEntropy
    conv_rhs => rw [(G j).mixed]
    exact pieceMix_chain _ (G j).nonneg (G j).normalized _ _ (hd.trans (hW.2 j).1)


/-- Concavity of conditional entropy, including laws with vanishing masses. -/
theorem conditional_mix {I Y : Type*} [Fintype I] [Fintype Y]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (p : I → Y → ℝ)
    (hp : ∀ i x, 0 ≤ p i x) (ht : ∀ i, ∑ x, p i x = 1)
    (Q R : Y → Y → Prop) (hq : Equivalence Q) (hr : Equivalence R)
    (href : ∀ x y, Q x y → R x y) :
    (∑ i, w i * (partitionEntropy (p i) Q - partitionEntropy (p i) R)) ≤
      partitionEntropy (mixLaw w p) Q - partitionEntropy (mixLaw w p) R := by
  let B := fun x y : I × Y => Q x.2 y.2
  let C := fun x y : I × Y => R x.2 y.2
  let D := sameOutcome (@Prod.fst I Y)
  have ec : Equivalence C :=
    ⟨fun _ => hr.refl _,fun h => hr.symm h,fun h e => hr.trans h e⟩
  have cond := conditioning_nonnegative_law (taggedLaw w p) (fun _ => mul_nonneg (hw _) (hp _ _))
    B C (joint C D)
    ⟨fun _ => hq.refl _,fun h => hq.symm h,fun h e => hq.trans h e⟩ ec
    (jointEquiv _ _ ec (show Equivalence D from ⟨fun _ => rfl,fun e => Eq.symm e,fun a b => Eq.trans a b⟩)) (fun _ _ e => e.1)
  have e1 : joint B C = B := by
    funext x y
    exact propext ⟨And.left,fun h => ⟨h,href _ _ h⟩⟩
  have e2 : joint B (joint C D) = joint B D := by
    funext x y
    exact propext ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,href _ _ h.1,h.2⟩⟩
  rw [e1,e2] at cond
  simp only [mul_sub,sum_sub_distrib]
  rw [← tag_conditional w hw p hp ht Q hq, ← tag_conditional w hw p hp ht R hr,
    ← tag_forget, ← tag_forget, sub_sub_sub_cancel_right]
  exact cond

end
end Rigidity
