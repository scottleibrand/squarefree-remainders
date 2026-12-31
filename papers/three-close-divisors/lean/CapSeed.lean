import CapAdaptive
namespace CapHistory
open MeasureTheory Real StefGeom Set PowerGate Finset
noncomputable section

/-- Weight an ordered pair if its two centers lie within w. This is
translation invariant, unlike the auxiliary grid used for seedCost. -/
def near (w x y : ℝ) : ℝ := if |x-y| ≤ w then 1 else 0

lemma nearBounds (w x y : ℝ) : 0 ≤ near w x y ∧ near w x y ≤ 1 := by
  unfold near; split <;> norm_num

lemma nearMeas {A : Type*} [MeasurableSpace A] {x y : A → ℝ} (w : ℝ)
    (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun a => near w (x a) (y a)) :=
  Measurable.ite (measurableSet_le (continuous_abs.measurable.comp (hx.sub hy)) measurable_const)
    measurable_const measurable_const

variable {ι : Type*}
def pairs (S : Finset ι) (w : ℝ) (f : ι → ℝ) :=
  ∑ i ∈ S, ∑ j ∈ S, near w (f j) (f i)

def bill (S : Finset ι) (w : ℝ) (f : ι → ℝ) := pairs S w f / S.card

theorem billBounds (S : Finset ι) (ne : S.Nonempty) (w : ℝ) (hw : 0 < w) (f : ι → ℝ) :
    1 ≤ bill S w f ∧ bill S w f ≤ S.card := by
  have a : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr ne
  unfold bill pairs
  rw [le_div_iff₀ a,div_le_iff₀ a]
  constructor
  · calc
      _ = ∑ _ ∈ S, (1:ℝ) := by simp
      _ ≤ _ := by
        refine sum_le_sum (fun i hi => ?_)
        have q : near w (f i) (f i) = 1 := by simp [near,hw.le]
        exact q.symm.trans_le (single_le_sum (f := fun j => near w (f j) (f i))
          (fun _ _ => (nearBounds ..).1) hi)
  · calc
      _ ≤ ∑ _ ∈ S, ∑ _ ∈ S, (1:ℝ) :=
        sum_le_sum fun _ _ => sum_le_sum fun _ _ => (nearBounds ..).2
      _ = _ := by simp

theorem billMeas {A : Type*} [MeasurableSpace A] (S : Finset ι) (w : ℝ)
    (f : A → ι → ℝ) (m : ∀ i ∈ S, Measurable (fun a => f a i)) :
    Measurable (fun a => bill S w (f a)) :=
  (Finset.measurable_fun_sum S fun i hi =>
    Finset.measurable_fun_sum S fun j hj => nearMeas w (m j hj) (m i hi)).div_const _

def patch (S : Finset ι) (w : ℝ) (f : ι → ℝ) : Set ℝ :=
  ⋃ i ∈ S, (Set.Icc (f i-w) (f i+w) ∪ Set.Icc (-f i-w) (-f i+w))

theorem patchMem (S : Finset ι) (w y : ℝ) (f : ι → ℝ) :
    y ∈ patch S w f ↔ ∃ i ∈ S, |y-f i| ≤ w ∨ |y+f i| ≤ w := by
  simp only [patch,mem_iUnion,exists_prop,mem_union,Set.mem_Icc,abs_le]
  apply exists_congr
  intro i
  apply and_congr_right
  intro _
  constructor <;> rintro (⟨a,b⟩|⟨a,b⟩)
  · left; constructor <;> linarith
  · right; constructor <;> linarith
  · left; constructor <;> linarith
  · right; constructor <;> linarith

lemma patchCompact (S : Finset ι) (w : ℝ) (f : ι → ℝ) : IsCompact (patch S w f) :=
  S.isCompact_biUnion fun _ _ => isCompact_Icc.union isCompact_Icc

lemma patchPos (S : Finset ι) (ne : S.Nonempty) (w : ℝ) (hw : 0 < w) (f : ι → ℝ) :
    0 < length (patch S w f) := by
  obtain ⟨i,hi⟩ := ne
  have q : Set.Icc (f i-w) (f i+w) ⊆ patch S w f :=
    fun _ z => mem_iUnion₂.mpr ⟨i,hi,Or.inl z⟩
  apply lt_of_lt_of_le _ (measureReal_mono (μ:=volume) q (patchCompact S w f).measure_lt_top.ne)
  rw [volume_real_Icc]
  exact lt_max_of_lt_left (by linarith)

theorem patchGraph {A : Type*} [MeasurableSpace A] (S : Finset ι) (w : ℝ)
    (f : A → ι → ℝ) (m : ∀ i ∈ S, Measurable (fun a => f a i)) :
    MeasurableSet {p : A × ℝ | p.2 ∈ patch S w (f p.1)} := by
  simp_rw [patch,mem_iUnion,ofPred_exists]
  apply MeasurableSet.biUnion S.countable_toSet
  intro i hi
  have z : Measurable (fun p : A × ℝ => f p.1 i) := (m i hi).comp measurable_fst
  exact ((measurableSet_le (z.sub_const w) measurable_snd).inter
    (measurableSet_le measurable_snd (z.add_const w))).union
      ((measurableSet_le (z.neg.sub_const w) measurable_snd).inter
        (measurableSet_le measurable_snd (z.neg.add_const w)))

def restartModel (S : Finset ι) (ne : S.Nonempty) (w : ℝ) (hw : 0 < w)
    (f : ι → ℝ) (n : ℕ) : Model where
  seed := patch S w f
  compact := patchCompact S w f
  positive := patchPos S ne w hw f
  K := n
  horizon := n

def cell (w x : ℝ) := ⌊x/w⌋
lemma cellMem {w : ℝ} (hw : 0 < w) (x : ℝ) :
    x ∈ Set.Ico ((cell w x:ℝ)*w) (((cell w x:ℝ)+1)*w) :=
  ⟨(le_div_iff₀ hw).mp (Int.floor_le _), (div_lt_iff₀ hw).mp (Int.lt_floor_add_one _)⟩

lemma share {w x y : ℝ} {k : ℤ}
    (hx : x ∈ Set.Ico ((k:ℝ)*w) (((k:ℝ)+1)*w))
    (hy : y ∈ Set.Ico ((k:ℝ)*w) (((k:ℝ)+1)*w)) : |x-y| ≤ w := by
  rw [abs_le]
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

theorem pairsBound (S : Finset ι) (w : ℝ) (hw : 0 < w) (f : ι → ℝ) :
    Model.collision S (cell w ∘ f) ≤ pairs S w f := by
  let g := cell w ∘ f
  have map : ∀ i ∈ S, g i ∈ S.image g := fun i h => mem_image_of_mem g h
  have z := sum_fiberwise_of_maps_to' map (fun b => ((S.filter fun i => g i = b).card : ℝ))
  simp only [sum_const,nsmul_eq_mul,← sq] at z
  change Model.collision S g ≤ _
  rw [Model.collision,z]
  apply sum_le_sum
  intro i _
  rw [← sum_boole]
  apply sum_le_sum
  intro j _
  split
  next h =>
    have c := cellMem hw (f j)
    change cell w (f j) = cell w (f i) at h
    rw [h] at c
    simp [near,share c (cellMem hw (f i))]
  exact (nearBounds ..).1

theorem patchSupply [DecidableEq ι] (S : Finset ι) (ne : S.Nonempty) (w : ℝ)
    (hw : 0 < w) (f : ι → ℝ) :
    w*S.card ≤ length (patch S w f) * bill S w f := by
  let M := restartModel S ne w hw f 0
  apply (M.seedCost S (cell w ∘ f) hw ne ?_).trans
  · apply mul_le_mul_of_nonneg_left _ M.positive.le
    exact div_le_div_of_nonneg_right (pairsBound S w hw f) (Nat.cast_nonneg _)
  intro i hi y hy
  exact (patchMem ..).mpr ⟨i,hi,Or.inl (share hy (cellMem hw (f i)))⟩
end
end CapHistory
#print axioms CapHistory.patchGraph
#print axioms CapHistory.patchSupply
#print axioms CapHistory.billBounds
