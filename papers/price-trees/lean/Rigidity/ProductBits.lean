import Rigidity.QuotientChain

/-!
Independent blocks in branching.tex §4.  Local samples and states may
have different types.  There is no requirement that the coordinates of
a single block be consecutive in the global order.
-/

namespace Rigidity
open Finset
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {Ω : I → Type} [∀ i, Fintype (Ω i)]

/-- Split one coordinate off a finite product before summing. -/
private theorem product_separate (p : ∀ i, Ω i → ℝ) (b : I) (f : Ω b → ℝ) :
    (∑ x : ∀ i, Ω i, (∏ i ∈ univ.erase b, p i (x i)) * f (x b)) =
      (∏ i ∈ univ.erase b, ∑ y, p i y) * ∑ y, f y := by
  let g : ∀ i, Ω i → ℝ := Function.update p b f
  have gb : g b = f := Function.update_self _ _ _
  have gi (i : I) (hi : i ∈ univ.erase b) : g i = p i :=
    Function.update_of_ne (mem_erase.mp hi).1 _ _
  calc
    _ = ∑ x : ∀ i, Ω i, ∏ i, g i (x i) := by
      refine sum_congr rfl fun x _ => ?_
      rw [← prod_erase_mul univ _ (mem_univ b),gb]
      congr 1
      exact prod_congr rfl fun i hi => by rw [gi i hi]
    _ = _ := by
      rw [← Fintype.prod_sum,← prod_erase_mul univ _ (mem_univ b),gb]
      congr 1
      exact prod_congr rfl fun i hi => by rw [gi i hi]

def independentMass (p : ∀ i, Ω i → ℝ) (x : ∀ i, Ω i) : ℝ := ∏ i, p i (x i)

theorem independentMass_total (p : ∀ i, Ω i → ℝ) (ht : ∀ i, ∑ y, p i y = 1) :
    ∑ x, independentMass p x = 1 := by
  unfold independentMass
  rw [← Fintype.prod_sum]
  simp [ht]

theorem independentMass_marginal (p : ∀ i, Ω i → ℝ) (ht : ∀ i, ∑ y, p i y = 1)
    (b : I) (f : Ω b → ℝ) :
    (∑ x, independentMass p x * f (x b)) = ∑ y, p b y * f y := by
  have h := product_separate p b (fun y => p b y * f y)
  simp only [ht,prod_const_one,one_mul] at h
  refine Eq.trans (sum_congr rfl fun x _ => ?_) h
  rw [← mul_assoc,prod_erase_mul univ _ (mem_univ b)]
  rfl

omit [∀ i, Fintype (Ω i)] in
private theorem product_positive (p : ∀ i, Ω i → ℝ) (hp : ∀ i y, 0 ≤ p i y)
    (b : I) {x : ∀ i, Ω i} (hx : 0 < independentMass p x) :
    0 < (∏ i ∈ univ.erase b, p i (x i)) ∧ 0 < p b (x b) := by
  unfold independentMass at hx
  rw [← prod_erase_mul univ _ (mem_univ b)] at hx
  exact ⟨pos_of_mul_pos_left hx (hp b _),
    pos_of_mul_pos_right hx (prod_nonneg fun i _ => hp i _)⟩

/-- A refined history fixes all other blocks in full, including their
earlier coordinates. This only lowers the entropy available for use. -/
def blockHistory (b : I) (R : Ω b → Ω b → Prop) (x y : ∀ i, Ω i) : Prop :=
  (∀ i, i ≠ b → x i = y i) ∧ R (x b) (y b)

private theorem product_fiber (p : ∀ i, Ω i → ℝ)
    (b : I) (x : ∀ i, Ω i) (E : Ω b → Prop) :
    (∑ y, if (∀ i, i ≠ b → x i = y i) ∧ E (y b) then independentMass p y else 0) =
      (∏ i ∈ univ.erase b, p i (x i)) * ∑ z, if E z then p b z else 0 := by
  let g (i : I) (z : Ω i) := if x i = z then p i z else 0
  have h := product_separate g b (fun z => if E z then p b z else 0)
  have ht (i : I) : ∑ z, g i z = p i (x i) := by simp [g]
  simp only [ht] at h
  refine Eq.trans (sum_congr rfl fun y _ => ?_) h
  by_cases ho : ∀ i, i ≠ b → x i = y i
  · have he : (∏ i ∈ univ.erase b, g i (y i)) = ∏ i ∈ univ.erase b, p i (y i) :=
      prod_congr rfl fun i hi => ite_eq_left (ho i (mem_erase.mp hi).1)
    by_cases hu : E (y b)
    · rw [ite_eq_left ⟨ho,hu⟩,he,ite_eq_left hu]
      exact (prod_erase_mul univ (fun i => p i (y i)) (mem_univ b)).symm
    · simp [hu]
  · rw [ite_eq_right (fun he => ho he.1)]
    push Not at ho
    obtain ⟨i,hi,he⟩ := ho
    rw [prod_eq_zero (mem_erase.mpr ⟨hi,mem_univ i⟩)
      (show g i (y i) = 0 from ite_eq_right he),zero_mul]

theorem reverseAtom_product (p : ∀ i, Ω i → ℝ) (hp : ∀ i y, 0 ≤ p i y)
    (b : I) (R : Ω b → Ω b → Prop) (o : Ω b → Fin 3) (x : ∀ i, Ω i)
    (hx : 0 < independentMass p x) (a : Fin 3) :
    reverseAtom (independentMass p) (blockHistory b R) (fun y => o (y b)) x a =
      reverseAtom (p b) R o (x b) a := by
  unfold reverseAtom blockMass blockHistory
  simp only [and_assoc]
  refine Eq.trans ?_ (mul_div_mul_left _ _ (product_positive p hp b hx).1.ne')
  apply congrArg₂ (· / ·)
  · convert product_fiber p b x (fun z => R (x b) z ∧ o z = a) using 1
    · refine sum_congr rfl fun y _ => ?_
      split <;> rfl
    · congr 1
      refine sum_congr rfl fun z _ => ?_
      split <;> rfl
  · convert product_fiber p b x (R (x b)) using 1
    refine sum_congr rfl fun y _ => ?_
    split <;> rfl

/-- A local credit passes unchanged to the global sampler provided the
other blocks and the local suffix together determine the global suffix.
The local alphabet is neither coarsened nor assumed to have full support. -/
theorem admitsCredit_product (p : ∀ i, Ω i → ℝ) (hp : ∀ i y, 0 ≤ p i y)
    (ht : ∀ i, ∑ y, p i y = 1) (b : I) (d : Ω b → ℕ → ℚ)
    (v : (∀ i, Ω i) → ℕ → ℚ) (i l : ℕ)
    (here : ∀ x, v x i = d (x b) l)
    (later : ∀ x y, (∀ j, j ≠ b → x j = y j) → (∀ m, l < m → d (x b) m = d (y b) m) →
      ∀ j, i < j → v x j = v y j)
    {c : ℝ} (hc : admitsCredit (p b) d l c) : admitsCredit (independentMass p) v i c := by
  rcases hc with h | ⟨s,h⟩
  · exact Or.inl h
  have hr : Equivalence (blockHistory b s.R) := by
    refine ⟨fun x => ⟨fun _ _ => rfl,s.history.refl (x b)⟩,?_,?_⟩
    · exact fun h => ⟨fun j hj => (h.1 j hj).symm,s.history.symm h.2⟩
    · exact fun h h' => ⟨fun j hj => (h.1 j hj).trans (h'.1 j hj),s.history.trans h.2 h'.2⟩
  right
  refine ⟨⟨blockHistory b s.R, hr, fun x y h =>
    later x y h.1 (s.later (x b) (y b) h.2), fun x => s.outcome (x b), ?_,
    fun x => s.law (x b), ?_⟩, ?_⟩
  · intro x y hx hy he
    rw [here x,here y]
    exact s.code _ _ (product_positive p hp b hx).2 (product_positive p hp b hy).2 he.2
  · intro x hx a
    exact (reverseAtom_product p hp b s.R s.outcome x hx a).trans
      (s.atoms (x b) (product_positive p hp b hx).2 a)
  · exact h.trans_eq (independentMass_marginal p ht b (fun z => stepCredit (s.law z))).symm

variable {S : I → Type}

abbrev ProductSamples (r : ∀ b, ReverseProcess (S b)) := ∀ b, (r b).sample

/-- A paid coordinate has a block, an index, and the corresponding
readout. All later active coordinates are also read from blocks. The
relative order is needed only for two coordinates of the same block. -/
def productProjects (r : ∀ b, ReverseProcess (S b)) (v : ProductSamples r → ℕ → ℚ)
    (n i : ℕ) (c : ℝ) : Prop :=
  c ≤ 0 ∨ ∃ b l, l < (r b).length ∧ c ≤ (r b).credit l ∧
    (∀ x, v x i = (r b).d (x b) l) ∧
    ∀ j, i < j → j < n → ∃ b' m, (b' = b → l < m) ∧ ∀ x, v x j = (r b').d (x b') m

theorem admitsCredit_of_productProjects (r : ∀ b, ReverseProcess (S b))
    (v : ProductSamples r → ℕ → ℚ) (n : ℕ) (pad : ∀ x j, n ≤ j → v x j = 0)
    {i : ℕ} {c : ℝ} (h : productProjects r v n i c) :
    admitsCredit (independentMass (fun b => (r b).p)) v i c := by
  rcases h with h | ⟨b,l,hl,hc,here,later⟩
  · exact Or.inl h
  refine admitsCredit_product (fun b => (r b).p) (fun b => (r b).nonneg)
    (fun b => (r b).normalized) b (r b).d v i l here ?_ ?_
  · intro x y hout hs j hj
    by_cases hjn : j < n
    · obtain ⟨b',m,hm,he⟩ := later j hj hjn
      rw [he x,he y]
      by_cases e : b' = b
      · subst b'
        exact hs m (hm rfl)
      · rw [hout b' e]
    · rw [pad _ _ (le_of_not_gt hjn),pad _ _ (le_of_not_gt hjn)]
  · rcases (r b).earned l hl with h | ⟨s,h⟩
    · exact Or.inl (hc.trans h)
    · exact Or.inr ⟨s,hc.trans h⟩

/-- The global process has exactly the target coordinates, in their
global order. At old positions the readout can be an arbitrary function
of the terminal bits, with credit zero. -/
def productProcess (r : ∀ b, ReverseProcess (S b)) (v : ProductSamples r → ℕ → ℚ)
    (n : ℕ) (pad : ∀ x j, n ≤ j → v x j = 0) (c : ℕ → ℝ)
    (h : ∀ i < n, productProjects r v n i (c i)) : ReverseProcess Unit where
  sample := ProductSamples r
  finite := inferInstance
  p := independentMass (fun b => (r b).p)
  state := fun _ => ()
  d := v
  length := n
  pad := pad
  credit := c
  nonneg := fun _ => prod_nonneg fun b _ => (r b).nonneg _
  normalized := independentMass_total (fun b => (r b).p) (fun b => (r b).normalized)
  earned := fun i hi => admitsCredit_of_productProjects r v n pad (h i hi)

variable {k n : ℕ} {D : (Fin k → ℚ) →ₗ[ℚ] (ℕ → ℚ)}

/-- Product realization on one common bit column. No condition on a
test subspace is required in order to construct this piece. -/
def productPiece (r : ∀ b, ReverseProcess (S b)) (bits : ProductSamples r → BitColumn k)
    (pad : ∀ x j, n ≤ j → D (liftBits (bits x)) j = 0) (c : ℕ → ℝ)
    (h : ∀ i < n, productProjects r (fun x => D (liftBits (bits x))) n i (c i)) :
    ReversePiece k n D where
  state := Unit
  sampler := productProcess r (fun x => D (liftBits (bits x))) n pad c h
  bits := bits
  pad := pad
  credit := c
  valid := fun i hi => Or.inr ⟨i,hi,le_rfl,fun _ => rfl,fun j hj _ => ⟨j,hj,fun _ => rfl⟩⟩

/-- Directly matches the existential sampler obligation in CutAssembly.
The per-coordinate predicate can be the time-dependent paidAt condition. -/
theorem productPiece_exists (V : RowSpace k) (test : (ℕ → ℝ) → Prop)
    (r : ∀ b, ReverseProcess (S b)) (bits : ProductSamples r → BitColumn k)
    (hb : ∀ x, liftBits (bits x) ∈ V) (pad : ∀ y ∈ V, ∀ j, n ≤ j → D y j = 0)
    (c : ℕ → ℝ) (h : ∀ i < n, productProjects r (fun x => D (liftBits (bits x))) n i (c i))
    (ht : test c) :
    ∃ a : ReversePiece k n D, (∀ x, liftBits (a.bits x) ∈ V) ∧ test a.credit :=
  ⟨productPiece r bits (fun x => pad _ (hb x)) c h,hb,ht⟩

theorem productPiece_chain (r : ∀ b, ReverseProcess (S b)) (bits : ProductSamples r → BitColumn k)
    (pad : ∀ x j, n ≤ j → D (liftBits (bits x)) j = 0) (c : ℕ → ℝ)
    (h : ∀ i < n, productProjects r (fun x => D (liftBits (bits x))) n i (c i))
    (W : RowSpace k) (hw : D.ker ≤ W) :
    (∑ i ∈ range n, if lacksPivot (W.map D) i then c i else 0) ≤
      partitionEntropy (finitePush bits (independentMass (fun b => (r b).p)))
        (fun x y => liftBits x - liftBits y ∈ W) :=
  pieceLaw_chain (productPiece r bits pad c h) W hw

end
end Rigidity
