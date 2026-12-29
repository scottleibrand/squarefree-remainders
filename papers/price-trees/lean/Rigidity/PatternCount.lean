import Rigidity.PatternGrid
import Rigidity.Windows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Lower bounds for exact choices in fresh windows. No asymptotic
product estimate is required: the exclusion factors telescope. -/
namespace Rigidity
open Finset Filter
open scoped Classical
noncomputable section

variable {k d : ℕ}

def gridVolume (N : Fin d → ℕ) : ℝ := ∏ i, (N i : ℝ)

def gridMass (N : Fin d → ℕ) : ℝ :=
  1 / (((5*(d:ℝ)+2)^d * gridVolume N)^2) * (1/3)^d

def gridSuccess (d : ℕ) (α : ℝ) : ℝ := α / (6 * (5*(d:ℝ)+2)^2)^d

/-- Fraction α of grid volume, supported by actual integer vectors.
Only the old sample B is used. -/
def gridGood (L : SplitRows k) (N : Fin (k-1) → ℕ) (α : ℝ) (B : Finset ℕ) : Prop :=
  ∃ X : Finset (Fin (k-1) → ℤ), α * gridVolume N ≤ (X.card : ℝ) ∧
    (∀ x ∈ X, activeBox N x) ∧ ∀ x ∈ X, representsGrid L B x

theorem exclusion_telescope {a b : ℕ} (ha : 1 ≤ a) (hb : a ≤ b) :
    (∏ j ∈ Icc a b, (1 - (1:ℝ)/j)) * (b:ℝ) = (a:ℝ)-1 := by
  induction b, hb using Nat.le_induction with
  | base =>
    have hp : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a from ha)
    rw [Icc_self,prod_singleton]
    field_simp
  | succ b hb ih =>
    have hp : 0 < (↑(b+1) : ℝ) := by positivity
    rw [prod_Icc_succ_top (by omega),mul_assoc,sub_mul,one_mul,one_div,
      inv_mul_cancel₀ hp.ne',Nat.cast_succ,add_sub_cancel_right]
    exact ih

theorem grid_exclusion_one {N : Fin d → ℕ} (hn : ∀ i, 0 < N i) (i : Fin d) :
    1/3 ≤ ∏ j ∈ gridWindow N i, (1 - (1:ℝ)/j) := by
  have h := (gridBase_bounds N i).1
  have hp := hn i
  let a := gridBase N i - N i
  let b := gridBase N i + 2 * N i
  have ha : 1 ≤ a := by unfold a; omega
  have hb : a ≤ b := by unfold a b; omega
  have hsize : b + 3 ≤ 3*a := by unfold a b; omega
  have hs : (b:ℝ) + 3 ≤ 3*a := by exact_mod_cast hsize
  have hbp : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  apply (mul_le_mul_iff_left₀ hbp).mp
  rw [show gridWindow N i = Icc a b by rfl,exclusion_telescope ha hb]
  linarith

private theorem grid_label_pos {N : Fin d → ℕ} (hn : ∀ i, 0 < N i) {i : Fin d}
    {j : ℕ} (hj : j ∈ gridWindow N i) : 1 ≤ j := by
  have hh := (gridBase_bounds N i).1
  have hp := hn i
  have he := (mem_Icc.mp hj).1
  omega

theorem grid_exclusion {N : Fin d → ℕ} (hn : ∀ i, 0 < N i) (hd : gridDisjoint N)
    (R : Finset ℕ) :
    (1/3 : ℝ)^d ≤ ∏ j ∈ gridWindows N \ R, (1 - (1:ℝ)/j) := by
  have hp : (↑(univ : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint (gridWindow N) :=
    fun i _ j _ hij => hd i j hij
  calc
    _ = ∏ _ : Fin d, (1/3:ℝ) := by simp
    _ ≤ ∏ j ∈ gridWindows N, (1 - (1:ℝ)/j) := by
      unfold gridWindows
      rw [prod_biUnion hp]
      exact prod_le_prod₀ (fun _ _ => by norm_num) (fun i _ => grid_exclusion_one hn i)
    _ ≤ _ := by
      apply prod_le_prod_of_subset_of_le_one₀ sdiff_subset
      · intro j hj
        obtain ⟨i,_,hi⟩ := mem_biUnion.mp hj
        have h : (1:ℝ) ≤ j := by exact_mod_cast grid_label_pos hn hi
        exact sub_nonneg.mpr ((one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) h).trans
          (by norm_num))
      · intro j _ _
        exact sub_le_self _ (by positivity)

private theorem grid_label_upper {N : Fin d → ℕ} {i : Fin d}
    {j : ℕ} (hj : j ∈ gridWindow N i) : (j:ℝ) ≤ (5*(d:ℝ)+2) * N i := by
  have hu := (mem_Icc.mp hj).2
  have hh := (gridBase_bounds N i).2
  have h : j ≤ (5*d+2)*N i := by rw [add_mul]; omega
  exact_mod_cast h

theorem grid_inclusion {N : Fin d → ℕ} {X : Finset (Fin d → ℤ)} {p : GridSource d}
    (hn : ∀ i, 0 < N i) (hd : gridDisjoint N)
    (hx : ∀ x ∈ X, activeBox N x) (hp : p ∈ correctionGrid N X) :
    1 / (((5*(d:ℝ)+2)^d * gridVolume N)^2) ≤ ∏ j ∈ gridPattern p, (1:ℝ)/j := by
  have h (i : Fin d) (b : Bool) :
      1 / ((5*(d:ℝ)+2) * N i) ≤ (1:ℝ) / gridPick p (i,b) := by
    have hm := gridPick_mem hx hp i b
    have hs : (1:ℝ) ≤ gridPick p (i,b) := by exact_mod_cast grid_label_pos hn hm
    exact one_div_le_one_div_of_le (by linarith) (grid_label_upper hm)
  unfold gridPattern
  rw [prod_image (gridPick_injective hd hx hp).injOn,Fintype.prod_prod_type]
  calc
    _ = ∏ i : Fin d, ((1:ℝ) / ((5*(d:ℝ)+2) * N i))^2 := by
      rw [prod_pow,prod_div_distrib,prod_mul_distrib]
      simp only [prod_const,card_univ,Fintype.card_fin,gridVolume,div_pow,one_pow]
    _ ≤ _ := by
      apply prod_le_prod₀ (fun _ _ => by positivity)
      intro i _
      rw [Fintype.prod_bool,sq]
      exact mul_le_mul (h i true) (h i false) (by positivity) (by positivity)

theorem grid_atom_lower {N : Fin d → ℕ} {X : Finset (Fin d → ℤ)} {p : GridSource d}
    (hn : ∀ i, 0 < N i) (hd : gridDisjoint N)
    (hx : ∀ x ∈ X, activeBox N x) (hp : p ∈ correctionGrid N X) :
    gridMass N ≤ atomWeight (gridWindows N) (gridPattern p) :=
  mul_le_mul (grid_inclusion hn hd hx hp) (grid_exclusion hn hd _) (by positivity)
    (prod_nonneg fun _ _ => by positivity)

theorem gridVolume_pos {N : Fin d → ℕ} (hn : ∀ i, 0 < N i) : 0 < gridVolume N := by
  exact prod_pos fun i _ => by exact_mod_cast hn i

theorem gridMass_pos {N : Fin d → ℕ} (hn : ∀ i, 0 < N i) : 0 < gridMass N := by
  have hp := gridVolume_pos hn
  unfold gridMass
  positivity

theorem gridSuccess_bound {N : Fin d → ℕ} {X : Finset (Fin d → ℤ)} {α : ℝ}
    (hn : ∀ i, 0 < N i) (hd : gridDisjoint N)
    (hc : α * gridVolume N ≤ (X.card : ℝ)) (hx : ∀ x ∈ X, activeBox N x) :
    gridSuccess d α ≤ (gridPatterns N X).card * gridMass N := by
  have hp := gridVolume_pos hn
  have hq := (Nat.cast_le (α := ℝ)).mpr (gridPatterns_count hd hx)
  rw [Nat.cast_mul, Nat.cast_prod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hq
  have hb : α * gridVolume N * gridVolume N ≤
      ((gridPatterns N X).card:ℝ) * 2^d :=
    (mul_le_mul_of_nonneg_right hc hp.le).trans hq
  have he : α * gridVolume N * gridVolume N / 2^d ≤ ((gridPatterns N X).card:ℝ) :=
    (div_le_iff₀ (by positivity)).mpr hb
  calc
    _ = (α * gridVolume N * gridVolume N / 2^d) * gridMass N := by
      unfold gridSuccess gridMass
      rw [show (6:ℝ) = 2 * 3 by norm_num, mul_pow, mul_pow, pow_right_comm, div_pow]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right he (gridMass_pos hn).le

/-- The observed sample fixes the vector family. No equal-sums event or
probability for a successful correction is an input. -/
theorem grid_patterns_exist {L : SplitRows k} {B : Finset ℕ}
    {N : Fin (k-1) → ℕ} {α ρ : ℝ}
    (hn : ∀ i, 0 < N i) (hd : gridDisjoint N) (hg : gridGood L N α B)
    (hr : ρ ≤ gridSuccess (k-1) α) :
    ∃ (P : Finset (Finset ℕ)) (w : ℝ), P ⊆ (gridWindows N).powerset ∧
      0 < w ∧ ρ ≤ P.card * w ∧ ∀ R ∈ P, w ≤ atomWeight (gridWindows N) R ∧ balances L B R := by
  obtain ⟨X,hc,hx,he⟩ := hg
  refine ⟨gridPatterns N X,gridMass N,?_,gridMass_pos hn,
    hr.trans (gridSuccess_bound hn hd hc hx),?_⟩
  · intro R hR
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hR
    exact mem_powerset.mpr (gridPattern_subset hx hp)
  · intro R hR
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hR
    exact ⟨grid_atom_lower hn hd hx hp,gridPattern_balances hd hx he hp⟩

theorem patternStep_of_grid {L : SplitRows k} {N : Fin (k-1) → ℕ} {α ρ δ D : ℝ}
    {S T : Finset ℕ} (hn : ∀ i, 0 < N i) (hd : gridDisjoint N)
    (hs : Disjoint S (gridWindows N)) (ht : gridWindows N ⊆ T)
    (hg : logProb D (fun A => ¬ gridGood L N α (A ∩ S)) ≤ δ)
    (hr : ρ ≤ gridSuccess (k-1) α) :
    patternStep L ρ δ D S T :=
  ⟨gridWindows N,gridGood L N α,hs,ht,hg,fun _ _ hb => grid_patterns_exist hn hd hb hr⟩

/-- The output needed from the fractional moment and box estimates.
Coordinates may vanish here. -/
def gridRich (L : SplitRows k) (N : Fin (k-1) → ℕ) (α : ℝ) (B : Finset ℕ) : Prop :=
  ∃ X : Finset (Fin (k-1) → ℤ), α * gridVolume N ≤ (X.card : ℝ) ∧
    (∀ x ∈ X, boundedBox N x) ∧ ∀ x ∈ X, representsGrid L B x

/-- A sufficient finite lower bound on every side. For fixed d and α>0
it holds as soon as the shortest side is large enough. -/
def gridLarge (N : Fin d → ℕ) (α : ℝ) : Prop :=
  ∀ i, 2 * (d:ℝ) * 3^d ≤ α * N i

theorem grid_half_survives {N : Fin d → ℕ} {X : Finset (Fin d → ℤ)} {α : ℝ}
    (hd : 0 < d) (hn : ∀ i, 0 < N i) (hl : gridLarge N α)
    (hc : α * gridVolume N ≤ (X.card : ℝ)) (hx : ∀ x ∈ X, boundedBox N x) :
    (α/2) * gridVolume N ≤ ((X.filter (activeBox N)).card : ℝ) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hv := gridVolume_pos hn
  let Z := fun i => X.filter fun x => x i = 0
  have hs (i : Fin d) : ((Z i).card:ℝ) ≤ α * gridVolume N / (2*d) := by
    have hp : 0 < (N i:ℝ) := by exact_mod_cast hn i
    have h := (Nat.cast_le (α := ℝ)).mpr (grid_zero_count hn hx i)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_prod] at h
    rw [le_div_iff₀ (by positivity)]
    apply (mul_le_mul_iff_left₀ hp).mp
    calc
      _ = (2*(d:ℝ)) * (((Z i).card:ℝ) * N i) := by ring
      _ ≤ (2*(d:ℝ)) * (3^d * gridVolume N) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = (2*(d:ℝ)*3^d) * gridVolume N := by ring
      _ ≤ α * N i * gridVolume N := mul_le_mul_of_nonneg_right (hl i) hv.le
      _ = _ := by ring
  have ht : (∑ i, ((Z i).card:ℝ)) ≤ α * gridVolume N / 2 := by
    refine (sum_le_sum (s := univ) fun i _ => hs i).trans ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    apply le_of_eq
    field_simp
  have hu := (Nat.cast_le (α := ℝ)).mpr (grid_discard hx)
  rw [Nat.cast_add,Nat.cast_sum] at hu
  unfold Z at ht
  linarith

theorem gridGood_of_gridRich {L : SplitRows k} {N : Fin (k-1) → ℕ} {B : Finset ℕ}
    {α : ℝ} (hk : 2 ≤ k) (hn : ∀ i, 0 < N i) (hl : gridLarge N α)
    (hg : gridRich L N α B) : gridGood L N (α/2) B := by
  obtain ⟨X,hc,hx,he⟩ := hg
  exact ⟨X.filter (activeBox N),grid_half_survives (by omega) hn hl hc hx,
    fun _ h => (mem_filter.mp h).2,fun _ h => he _ (mem_filter.mp h).1⟩

theorem patternStep_of_box {L : SplitRows k} {N : Fin (k-1) → ℕ} {α ρ δ D : ℝ}
    {S T : Finset ℕ} (hk : 2 ≤ k) (hn : ∀ i, 0 < N i) (hl : gridLarge N α)
    (hd : gridDisjoint N) (hs : Disjoint S (gridWindows N)) (ht : gridWindows N ⊆ T)
    (hg : logProb D (fun A => ¬ gridRich L N α (A ∩ S)) ≤ δ)
    (hr : ρ ≤ gridSuccess (k-1) (α/2)) :
    patternStep L ρ δ D S T := by
  refine patternStep_of_grid hn hd hs ht ?_ hr
  exact (logProb_mono fun _ _ hbad hx =>
    hbad (gridGood_of_gridRich hk hn hl hx)).trans hg

/-- No pattern probability is postulated. For any fixed number of trials
the same α must be available, while the required D can depend on J. -/
def gridSchedule (k : ℕ) (b : ℝ) : Prop :=
  ∃ L : SplitRows k, ∀ δ : ℝ, 0 < δ → ∃ α : ℝ, 0 < α ∧
    ∀ J : ℕ, ∀ᶠ D : ℝ in atTop, ∃ S : ℕ → Finset ℕ, Monotone S ∧
      (∀ j, S j ⊆ (ambient D).filter fun n => D ^ b < (n : ℝ)) ∧
      ∀ j < J, ∃ N : Fin (k-1) → ℕ,
        (∀ i, 0 < N i) ∧ gridLarge N α ∧ gridDisjoint N ∧
        Disjoint (S j) (gridWindows N) ∧ gridWindows N ⊆ S (j+1) ∧
        logProb D (fun A => ¬ gridRich L N α (A ∩ S j)) ≤ δ

theorem pairSchedule_of_gridSchedule {b : ℝ} (hk : 2 ≤ k) (h : gridSchedule k b) :
    pairSchedule k b := by
  obtain ⟨L,hL⟩ := h
  refine ⟨L,fun δ hδ => ?_⟩
  obtain ⟨α,ha,hh⟩ := hL δ hδ
  have hp : 0 < gridSuccess (k-1) (α/2) := by unfold gridSuccess; positivity
  refine ⟨min (gridSuccess (k-1) (α/2)) 1, lt_min hp zero_lt_one, min_le_right _ _, ?_⟩
  intro J
  filter_upwards [hh J] with D hD
  obtain ⟨S,hS,ht,hG⟩ := hD
  refine ⟨S,hS,ht,fun j hj => ?_⟩
  obtain ⟨N,hn,hl,hd,hdis,hsub,hg⟩ := hG j hj
  exact patternStep_of_box hk hn hl hd hdis hsub hg (min_le_left _ _)

/-! A finite interface to the fractional moment in the paper. First
convert it to a bound on the size of the support. Splitting at mass t
suffices, so the proof does not require a sharp Hölder constant. -/

theorem fractional_support {ι : Type*} {X : Finset ι} {p : ι → ℝ} {t θ : ℝ}
    (ht : 0 < t) (hθ : 0 < θ) (hp : ∀ x ∈ X, 0 ≤ p x)
    (htotal : ∑ x ∈ X, p x = 1) (hm : (∑ x ∈ X, p x ^ (1+θ)) ≤ t^θ/2) :
    (1:ℝ)/2 ≤ X.card * t := by
  have htθ := Real.rpow_pos_of_pos ht θ
  have hs : (∑ x ∈ X, p x * t^θ) ≤ ∑ x ∈ X, (t * t^θ + p x ^ (1+θ)) := by
    refine sum_le_sum fun x hx => ?_
    rcases le_total (p x) t with h|h
    · exact (mul_le_mul_of_nonneg_right h htθ.le).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg (hp x hx) _))
    · rw [Real.rpow_add_of_nonneg (hp x hx) zero_le_one hθ.le,Real.rpow_one]
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.le h hθ.le) (hp x hx)).trans
        (le_add_of_nonneg_left (mul_nonneg ht.le htθ.le))
  rw [← sum_mul, htotal, one_mul, sum_add_distrib, sum_const,nsmul_eq_mul] at hs
  apply (mul_le_mul_iff_left₀ htθ).mp
  linarith

/-- Per-label laws are fixed before observing the selected sample B.
Labels outside the current cells can be assigned any probability law. -/
structure GridMarkLaw (k : ℕ) where
  mass : ℕ → (Fin k → Bool) → ℝ
  nonneg : ∀ i v, 0 ≤ mass i v
  total : ∀ i, ∑ v, mass i v = 1

abbrev GridMarks (k : ℕ) (B : Finset ℕ) := ↥B → Fin k → Bool

def markWeight (μ : GridMarkLaw k) (B : Finset ℕ) (m : GridMarks k B) : ℝ :=
  ∏ i : ↥B, μ.mass i.val (m i)

def markedSubset (B : Finset ℕ) (m : GridMarks k B) (u : Fin k) : Finset ℕ :=
  B.filter fun n => if h : n ∈ B then m ⟨n,h⟩ u = true else False

def markedVector (L : SplitRows k) (B : Finset ℕ) (m : GridMarks k B) (i : Fin (k-1)) : ℤ :=
  (↑(∑ n ∈ markedSubset B m (L.right i), n) : ℤ) -
    ↑(∑ n ∈ markedSubset B m (L.left i), n)

def liveMarks (μ : GridMarkLaw k) (B : Finset ℕ) : Finset (GridMarks k B) :=
  univ.filter (fun m => markWeight μ B m ≠ 0)

def markedSupport (L : SplitRows k) (μ : GridMarkLaw k) (B : Finset ℕ) :=
  (liveMarks μ B).image (markedVector L B)

def markedMass (L : SplitRows k) (μ : GridMarkLaw k) (B : Finset ℕ)
    (x : Fin (k-1) → ℤ) : ℝ :=
  ∑ m ∈ liveMarks μ B with markedVector L B m = x, markWeight μ B m

def markedMoment (L : SplitRows k) (μ : GridMarkLaw k) (B : Finset ℕ) (θ : ℝ) : ℝ :=
  ∑ x ∈ markedSupport L μ B, markedMass L μ B x ^ (1+θ)

theorem markedMass_nonneg (L : SplitRows k) (μ : GridMarkLaw k) (B : Finset ℕ)
    (x : Fin (k-1) → ℤ) : 0 ≤ markedMass L μ B x :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => μ.nonneg _ _

theorem markedMass_total (L : SplitRows k) (μ : GridMarkLaw k) (B : Finset ℕ) :
    ∑ x ∈ markedSupport L μ B, markedMass L μ B x = 1 := by
  have h : ∀ m ∈ liveMarks μ B, markedVector L B m ∈ markedSupport L μ B :=
    fun _ hm => mem_image_of_mem _ hm
  unfold markedMass
  rw [sum_fiberwise_of_maps_to h,liveMarks,sum_filter_ne_zero]
  unfold markWeight
  rw [← Fintype.prod_sum (fun i : ↥B => μ.mass i.val)]
  simp [μ.total]

theorem markedSupport_represents (L : SplitRows k) (μ : GridMarkLaw k) (B : Finset ℕ)
    (x : Fin (k-1) → ℤ) (hx : x ∈ markedSupport L μ B) : representsGrid L B x := by
  obtain ⟨m,_,rfl⟩ := mem_image.mp hx
  exact ⟨markedSubset B m, fun _ => filter_subset _ _, fun _ => rfl⟩

/-- A genuine conditional product law on the old sample, followed by
the signed row-sum map. G includes the count and box restrictions. -/
def gridMoment (L : SplitRows k) (N : Fin (k-1) → ℕ) (D δ C θ : ℝ) (S : Finset ℕ) : Prop :=
  ∃ (G : Finset ℕ → Prop) (μ : GridMarkLaw k), 0 < θ ∧
    logProb D (fun A => ¬ G (A ∩ S)) ≤ δ/2 ∧
    (∀ B ⊆ S, G B → ∀ x ∈ markedSupport L μ B, boundedBox N x) ∧
    (∑ A ∈ (ambient D).powerset, if G (A ∩ S) then
      atomWeight (ambient D) A * markedMoment L μ (A ∩ S) θ else 0) ≤
        (δ/4) * (C / gridVolume N)^θ

/-- Markov's inequality is taken under the original finite product law.
The bad samples cost δ/2 and the fractional-moment tail costs δ/2. -/
theorem gridRich_of_moment {L : SplitRows k} {N : Fin (k-1) → ℕ} {D δ C θ : ℝ}
    {S : Finset ℕ} (hn : ∀ i, 0 < N i) (hC : 0 < C) (hg : gridMoment L N D δ C θ S) :
    logProb D (fun A => ¬ gridRich L N (1/(2*C)) (A ∩ S)) ≤ δ := by
  obtain ⟨G,μ,hθ,hbad,hp,hm⟩ := hg
  let score (B : Finset ℕ) := markedMoment L μ B θ
  let t := C / gridVolume N
  let u := t^θ / 2
  have hv := gridVolume_pos hn
  have ht : 0 < t := div_pos hC hv
  have hu : 0 < u := by unfold u; positivity
  have hsupport (B : Finset ℕ) (hb : B ⊆ S) (hG : G B) :
      0 ≤ score B ∧ (score B ≤ u → gridRich L N (1/(2*C)) B) := by
    refine ⟨sum_nonneg fun x _ => Real.rpow_nonneg (markedMass_nonneg L μ B x) _, ?_⟩
    intro h
    have hf := fractional_support ht hθ (fun x _ => markedMass_nonneg L μ B x)
      (markedMass_total L μ B) h
    refine ⟨markedSupport L μ B,?_,hp B hb hG,markedSupport_represents L μ B⟩
    unfold t at hf
    field_simp at hf ⊢
    linarith
  let bad (A : Finset ℕ) := ¬ gridRich L N (1/(2*C)) (A ∩ S)
  have hs : logProb D bad * u ≤ logProb D (fun A => ¬ G (A ∩ S)) * u +
      ∑ A ∈ (ambient D).powerset,
        if G (A ∩ S) then atomWeight (ambient D) A * score (A ∩ S) else 0 := by
    unfold logProb
    rw [sum_mul,sum_mul,← sum_add_distrib]
    refine sum_le_sum fun A _ => ?_
    have hA := atomWeight_nonneg D A
    by_cases hG : G (A ∩ S)
    · obtain ⟨hs0,hs⟩ := hsupport (A ∩ S) inter_subset_right hG
      by_cases hb : bad A
      · have he : u ≤ score (A ∩ S) := le_of_not_ge fun h => hb (hs h)
        simpa [hb,hG] using mul_le_mul_of_nonneg_left he hA
      · simpa [hb,hG] using mul_nonneg hA hs0
    · by_cases hb : bad A
      · simp [hb,hG]
      · simpa [hb,hG] using mul_nonneg hA hu.le
  apply (mul_le_mul_iff_left₀ hu).mp
  refine hs.trans ((add_le_add (mul_le_mul_of_nonneg_right hbad hu.le) hm).trans ?_)
  unfold u t
  apply le_of_eq
  ring

/-- Uniformity required for the finite sequence of trials. θ belongs to
the fixed flag. C may depend on δ and the flag but not on J, D or j. -/
def momentSchedule (k : ℕ) (b : ℝ) : Prop :=
  ∃ (L : SplitRows k) (θ : ℝ), 0 < θ ∧ θ < 1 ∧
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
    ∀ J : ℕ, ∀ᶠ D : ℝ in atTop, ∃ S : ℕ → Finset ℕ, Monotone S ∧
      (∀ j, S j ⊆ (ambient D).filter fun n => D ^ b < (n : ℝ)) ∧
      ∀ j < J, ∃ N : Fin (k-1) → ℕ,
        (∀ i, 0 < N i) ∧ gridLarge N (1/(2*C)) ∧ gridDisjoint N ∧
        Disjoint (S j) (gridWindows N) ∧ gridWindows N ⊆ S (j+1) ∧
        gridMoment L N D δ C θ (S j)

theorem gridSchedule_of_momentSchedule {b : ℝ} (h : momentSchedule k b) :
    gridSchedule k b := by
  obtain ⟨L,θ,_,_,hh⟩ := h
  refine ⟨L,fun δ hδ => ?_⟩
  obtain ⟨C,hC,hH⟩ := hh δ hδ
  refine ⟨1/(2*C),by positivity,fun J => ?_⟩
  filter_upwards [hH J] with D hD
  obtain ⟨S,hS,ht,hG⟩ := hD
  refine ⟨S,hS,ht,fun j hj => ?_⟩
  obtain ⟨N,hn,hl,hd,hdis,hsub,hg⟩ := hG j hj
  exact ⟨N,hn,hl,hd,hdis,hsub,gridRich_of_moment hn hC hg⟩

theorem pairSchedule_of_momentSchedule {b : ℝ} (hk : 2 ≤ k) (h : momentSchedule k b) :
    pairSchedule k b :=
  pairSchedule_of_gridSchedule hk (gridSchedule_of_momentSchedule h)

end

end Rigidity
