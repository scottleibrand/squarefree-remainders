import Rigidity.PressSchedule

/-! The mask term of every bill equals the value of its own law in
decreasing price order. Thus only common quotients need a reserve. -/
namespace Rigidity
open Finset Module Real
open scoped Classical
noncomputable section
variable {k r : ℕ} {b : ℝ} {F : EntropyFlag k r}

variable (L : SplitRows k) {V : RowSpace k} {μ : BitColumn k → ℝ}
  {n : ℕ} {p : Prices k}

theorem pressEntropy_congr {Ω : Type*} [Fintype Ω] (q : Ω → ℝ)
    {A B : Ω → Ω → Prop}
    (h : ∀ x, q x ≠ 0 → ∀ y, q y ≠ 0 → (A x y ↔ B x y)) :
    partitionEntropy q A = partitionEntropy q B := by
  unfold partitionEntropy
  congr 1
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : q x = 0
  · simp [hx]
  congr 2
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : q y = 0
  · simp [hy]
  simp [h x hx y hy]

theorem pressEntropy_const {Ω : Type*} [Fintype Ω] (q : Ω → ℝ)
    (hq : ∑ x, q x = 1) {A : Ω → Ω → Prop}
    (h : ∀ x, q x ≠ 0 → ∀ y, q y ≠ 0 → A x y) :
    partitionEntropy q A = 0 := by
  rw [pressEntropy_congr q (B := fun _ _ => True)
    (fun x hx y hy => iff_true_intro (h _ hx _ hy))]
  simp [partitionEntropy,blockMass,hq]

def pressLetters (S : Finset (Slot k)) (x y : BitColumn k) : Prop :=
  ∀ i ∈ S, splitLetter L i x = splitLetter L i y

theorem pressEntropy_letters (S : Finset (Slot k))
    (hs : ∀ x, μ x ≠ 0 → liftBits x ∈ V) :
    pressEntropy μ (pressMask L V S) = partitionEntropy μ (pressLetters L S) := by
  refine pressEntropy_congr _ fun x hx y hy => ?_
  change (_ ∈ V ∧ _) ↔ _
  simp only [V.sub_mem (hs x hx) (hs y hy),true_and,Pi.sub_apply,pressLetters,splitLetter]
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  constructor <;> intro h <;> linarith

theorem pressLayout_le (P : PressLayout F) (hk : 2 ≤ k) (q : Fin (r+1)) :
    F.V q ≤ rowSpace P.L (pressAt P hk q).val := by
  intro x hx i hi
  exact P.frozen i q (lt_of_not_ge (fun e => not_lt.mpr hi ((pressAt_iff P hk q i).2 e))) x hx

theorem pressLaw_mem (P : PressLayout F) (hk : 2 ≤ k) (q : Fin (r+1)) :
    F.law q ∈ splitLaws P.L (pressAt P hk q).val :=
  ⟨⟨F.nonneg q,F.total q⟩,fun x h => F.supported q x (mt (fun t =>
    pressLayout_le P hk q t) h)⟩

variable (C : PressCuts p)

def PressCuts.suffix (m : ℕ) : Finset (Slot k) :=
  univ.filter fun j => m ≤ (C.order j).val

theorem pressLetters_suffix (hμ : μ ∈ splitLaws L n) (m : ℕ) :
    partitionEntropy μ (pressLetters L (C.suffix m)) =
    partitionEntropy μ (fun x y => ∀ i, i.val < n → m ≤ (C.order i).val →
      splitLetter L i x = splitLetter L i y) := by
  refine pressEntropy_congr _ fun x hx y hy => ⟨fun h i _ hi =>
    h i (mem_filter.mpr ⟨mem_univ _,hi⟩), fun h i hi => ?_⟩
  rcases lt_or_ge i.val n with e|e
  · exact h i e (mem_filter.mp hi).2
  have hs (z) (hz : μ z ≠ 0) : liftBits z ∈ rowSpace L n :=
    by_contra fun hn => hz (hμ.2 _ hn)
  simp [splitLetter,hs x hx i e,hs y hy i e]

theorem pressGradient_step (hμ : μ ∈ splitLaws L n) (i : Slot k) :
    splitGradient L n C.order μ i =
      partitionEntropy μ (pressLetters L (C.suffix (C.order i).val)) -
      partitionEntropy μ (pressLetters L (C.suffix ((C.order i).val+1))) := by
  rw [pressLetters_suffix L C hμ, pressLetters_suffix L C hμ, splitGradient]
  split
  next hi =>
    congr 2
    funext x y
    apply propext
    constructor
    · rintro ⟨e,h⟩ j hj z
      rcases (show C.order i ≤ C.order j from z).eq_or_lt with t|t
      · obtain rfl := C.order.injective t
        exact e
      exact h j hj t
    · intro h
      exact ⟨h _ hi le_rfl,fun j hj z => h _ hj (le_of_lt z)⟩
  next hi =>
    symm
    apply sub_eq_zero.mpr
    refine pressEntropy_congr _ fun x _ y _ => ⟨fun h j hj t =>
      h _ hj (Nat.le_of_succ_le t),fun h j hj t => ?_⟩
    rcases (show C.order i ≤ C.order j from t).eq_or_lt with z|z
    · obtain rfl := C.order.injective z
      exact (hi hj).elim
    exact h _ hj z


theorem pressGradient_sum (hμ : μ ∈ splitLaws L n) (i : Slot k) :
    partitionEntropy μ (pressLetters L (C.mask i)) =
      ∑ j, if C.order i ≤ C.order j then splitGradient L n C.order μ j else 0 := by
  let g (m : ℕ) := partitionEntropy μ (pressLetters L (C.suffix (max m (C.order i).val)))
  have he (j : Slot k) : (if C.order i ≤ C.order j then splitGradient L n C.order μ j
      else 0) = g (C.order j).val - g ((C.order j).val+1) := by
    by_cases h : C.order i ≤ C.order j
    · simp only [ite_eq_left h,pressGradient_step L C hμ,g,max_eq_left (show (C.order i).val ≤ (C.order j).val from h),
        max_eq_left (Nat.le_succ_of_le h)]
    have hv : (C.order j).val < (C.order i).val := lt_of_not_ge h
    simp [g,h,max_eq_right hv.le,max_eq_right (show (C.order j).val+1 ≤ _ from hv)]
  simp_rw [he]
  rw [Equiv.sum_comp C.order (fun j => g j.val - g (j.val+1)),
    Fin.sum_univ_eq_sum_range (fun j => g j - g (j+1)),sum_range_sub']
  have hzero : g (k-1) = 0 := by
    refine pressEntropy_const _ hμ.1.2 fun _ _ _ _ j hj => ?_
    have a := (mem_filter.mp hj).2
    exact ((C.order j).isLt.not_ge ((le_max_left _ _).trans a)).elim
  rw [hzero,sub_zero]
  simp only [g,Nat.zero_max]
  rfl

def PressCuts.base (L : SplitRows k) (μ : BitColumn k → ℝ) :=
  ∑ i, C.w i * partitionEntropy μ (pressLetters L (C.mask i))

theorem pressBase_eq (hμ : μ ∈ splitLaws L n) :
    C.base L μ = ∑ i, p i * splitGradient L n C.order μ i := by
  simp only [PressCuts.base,pressGradient_sum L C hμ,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [←C.recover i,sum_mul]
  simp [ite_mul,mul_ite]

theorem pressBase_le (hμ : μ ∈ splitLaws L n) :
    C.base L μ ≤ splitPressure L n p := by
  rw [pressBase_eq L C hμ]
  exact splitPressure_ge L n p C.order hμ

theorem pressMask_sup_full {S T : Finset (Slot k)} (hd : Disjoint S T)
    (hv : V ≤ rowSpace L n) (hf : ∀ j ∈ S, j.val < n → rowIndicator L j ∈ V) :
    pressMask L V S ⊔ pressMask L V T = V := by
  refine le_antisymm (sup_le (fun _ hx => hx.1) (fun _ hx => hx.1)) fun x hx => ?_
  let y := ∑ i ∈ S, rowMap L x i.val • rowIndicator L i
  have hy : y ∈ V := by
    refine Submodule.sum_mem V fun j hj => ?_
    rcases lt_or_ge j.val n with h|h
    · exact V.smul_mem _ (hf _ hj h)
    rw [rowSpace_pad L n x (hv hx) _ h,zero_smul]
    exact V.zero_mem
  have eq (i : Slot k) : rowMap L y i.val = if i ∈ S then rowMap L x i.val else 0 := by
    simp [y,map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,rowMap_indicator]
  refine Submodule.mem_sup.mpr ⟨x-y,⟨V.sub_mem hx hy,?_⟩,y,⟨hy,?_⟩,sub_add_cancel ..⟩
  · intro i hi
    apply Eq.symm
    apply sub_eq_zero.mp
    rw [←rowMap_apply,map_sub,Pi.sub_apply,eq,ite_eq_left hi,sub_self]
  · intro i hi
    apply Eq.symm
    apply sub_eq_zero.mp
    rw [←rowMap_apply,eq,ite_eq_right (disjoint_right.mp hd hi)]

theorem pressCommon_full (S : Finset (Slot k)) (i : Slot k)
    (hv : V ≤ rowSpace L n) (hf : ∀ j, j.val < n → rowIndicator L j ∈ V) :
    pressCommon L V S i = V := by
  refine pressMask_sup_full L (disjoint_left.mpr ?_) hv fun j _ h => hf _ h
  intro j hj ht
  have a := ((pressChild_mem L i j false).1 (mem_inter.mp hj).2).2
  have b := ((pressChild_mem L i j true).1 (mem_inter.mp ht).2).2
  simp [a] at b

theorem pressBill_eq (hs : ∀ x, μ x ≠ 0 → liftBits x ∈ V)
    (ht : ∑ x, μ x = 1)
    (hr : ∀ i j, pressCommon L V (C.mask i) j = V) :
    C.bill L V μ = C.base L μ := by
  have h : pressEntropy μ V = 0 :=
    pressEntropy_const μ ht (fun x hx y hy => V.sub_mem (hs _ hx) (hs _ hy))
  simp [PressCuts.bill,PressCuts.base,pressAccount,hr,h,pressEntropy_letters L _ hs]

theorem pressPoint_full (P : PressLayout F) (hk : 2 ≤ k) (q : Fin (r+1))
    (hf : F.V q = rowSpace P.L (pressAt P hk q).val) :
    C.bill P.L (F.V q) (F.law q) ≤ splitPressure P.L (pressAt P hk q).val p := by
  have hs : ∀ x, F.law q x ≠ 0 → liftBits x ∈ F.V q :=
    fun x hx => by_contra fun hn => hx (F.supported q x hn)
  rw [pressBill_eq P.L C hs (F.total q) (fun i j => pressCommon_full P.L _ _
    (pressLayout_le P hk q) (fun u hu => hf.symm ▸ rowIndicator_mem P.L u hu))]
  exact pressBase_le P.L C (pressLaw_mem P hk q)

end
end Rigidity
