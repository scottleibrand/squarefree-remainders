import Rigidity.BandStarts
import Rigidity.PositionBox
import Rigidity.BandCell
import Rigidity.BandPrice
import Rigidity.BandFrame
import Rigidity.BandGrid

/-! Fill the successive log-scale strips of a finite, strictly descending
flag. The shift per trial and the two pricing constants do not depend on D,
the number of trials, or their required success rate. -/
namespace Rigidity
open Finset Real Filter
open scoped Classical
noncomputable section

variable {k r : ℕ} {F : EntropyFlag k r} {L : SplitRows k} {b Q τ δ α C D : ℝ}
  {l H : Fin (r+1) → ℕ}

private def cellStage (H : Fin (r+1) → ℕ) (g : ℕ) :=
  (univ.filter fun i => g ≤ H i).sup id

private lemma cellStage_anti (H : Fin (r+1) → ℕ) : Antitone (cellStage H) := by
  intro g h hg
  apply Finset.sup_mono
  exact fun i hi => mem_filter.mpr ⟨mem_univ _,hg.trans (mem_filter.mp hi).2⟩

private lemma grade_stage (f : BandFrame F b Q τ l H) (i : Fin (r+1)) {g : ℕ}
    (hl : nextRoof H i < g) (hu : g ≤ H i) (a : Fin (r+1)) :
    a ≤ i ↔ g ≤ H a := by
  refine ⟨fun h => hu.trans (f.anti h),?_⟩
  intro h
  by_contra! he
  have h0 : i.val < r := by omega
  rw [nextRoof,dite_eq_left h0] at hl
  exact hl.not_ge (h.trans (f.anti (show (⟨i.val+1,by omega⟩ : Fin (r+1)) ≤ a from he)))

private lemma grade_cell (f : BandFrame F b Q τ l H) (i : Fin (r+1)) {g : ℕ}
    (hg : g ∈ Ioc (l i) (H i)) : cellStage H g = i := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hg
  refine le_antisymm (Finset.sup_le ?_) (Finset.le_sup (f:=id) (s:=univ.filter fun a => g ≤ H a)
    (mem_filter.mpr ⟨mem_univ i,hu⟩))
  intro a ha
  exact (grade_stage f i ((f.sep i).trans_lt hl) hu a).mpr (mem_filter.mp ha).2

private def bandSet (D : ℝ) (l H : Fin (r+1) → ℕ) :=
  (ambient D).filter fun x => ∃ i, bandGrade x ∈ Ioc (l i) (H i)

private lemma band_full (hD : 0 < D) (f : BandFrame F b (log D) τ l H)
    (i : Fin (r+1)) {g : ℕ} (hg : g ∈ Ioc (l i) (H i)) (x : ℕ) (hx : 0 < x)
    (he : bandGrade x = g) : x ∈ bandSet D l H := by
  obtain ⟨hl,hr⟩ := mem_Ioc.mp hg
  have hx' := ((bandGrade_iff hx ((Nat.zero_le _).trans_lt hl)).mp he).2
  have hh := exp_le_exp.mpr ((Nat.cast_le.mpr hr).trans (f.upper i))
  rw [exp_log hD] at hh
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hx,Nat.le_floor (hx'.trans hh)⟩,i,he.symm ▸ hg⟩

private lemma band_above (hD : 0 < D) (f : BandFrame F b (log D) τ l H)
    {x : ℕ} (hx : x ∈ bandSet D l H) : D ^ b < (x:ℝ) := by
  obtain ⟨ha,i,hi⟩ := mem_filter.mp hx
  have hl := (mem_Ioc.mp hi).1
  have he := ((bandGrade_iff (show 0 < x from (mem_Icc.mp ha).1)
    ((Nat.zero_le _).trans_lt hl)).mp rfl).1
  rw [rpow_def_of_pos hD,mul_comm]
  refine lt_trans (exp_lt_exp.mpr ((f.lower i).trans_le ?_)) he
  have h : (l i:ℝ) + 1 ≤ (bandGrade x:ℝ) := by exact_mod_cast hl
  linarith


private lemma stage_span (he : b < F.time (Fin.last r)) (i : Fin (r+1)) :
    0 < stageLength F b i := by
  apply sub_pos.mpr
  split
  · exact F.descending (show i < _ from Nat.lt_succ_self i.val)
  · exact he.trans_le (F.descending.antitone (Fin.le_last i))

private lemma band_retained (f : BandFrame F b Q τ l H) (he : b < F.time (Fin.last r))
    (hq : 0 < Q) (hu : τ < 1) (i : Fin (r+1)) (a : Fin (k-1) → ℕ) :
    let U := (Ioc (l i) (H i)).filter (fun g => g ∉ Set.range a)
    0 < U.card ∧ (1-τ)*Q*stageLength F b i / U.card ≤ 1-τ/2 := by
  intro U
  have hl := f.wide i
  let V := (Ioc (l i) (H i)).filter (fun g => g ∈ Set.range a)
  have hv : V.card ≤ k-1 := by
    have hs : V ⊆ univ.image a := by
      intro x hx
      obtain ⟨j,rfl⟩ := (mem_filter.mp hx).2
      exact mem_image_of_mem _ (mem_univ j)
    exact (card_le_card hs).trans (card_image_le.trans (by simp))
  have ha : V.card + U.card = H i - l i := by
    rw [← Nat.card_Ioc]
    exact card_filter_add_card_filter_not (s:=Ioc (l i) (H i)) (fun g => g ∈ Set.range a)
  have hp : 0 < U.card := by omega
  have ht : 0 < (U.card:ℝ) := by exact_mod_cast hp
  have hle : (1-τ/2)*Q*stageLength F b i ≤ U.card := by
    apply (f.slack i).trans
    rw [sub_le_iff_le_add,sub_le_iff_le_add]
    exact_mod_cast (show H i ≤ U.card + (k-1) + l i by omega)
  refine ⟨hp,(div_le_iff₀ ht).mpr ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hle (show 0 ≤ 1-τ/2 by linarith))
  nlinarith only [mul_nonneg (sq_nonneg τ) (mul_pos hq (stage_span he i)).le]

private def bandW (δ Q : ℝ) := (4/δ)*(1+Q)

private lemma scales_grow (k : ℕ) (hb : 0 < b) (ht : 0 < τ)
    (hd : 0 < δ) (ha : 0 < α) :
    ∀ᶠ Q : ℝ in atTop, 1 ≤ b*Q ∧
      16*(bandW δ Q + (k:ℝ) + 1 + 1/τ) ≤ exp (b*Q) ∧
      2*((k-1:ℕ):ℝ)*3^(k-1:ℕ) ≤ α*exp (b*Q) := by
  let W0 := (4/δ : ℝ)
  let A := 16*(W0 + (k:ℝ) + 1 + 1/τ)
  let B := 2*((k-1:ℕ):ℝ)*3^(k-1:ℕ) / α
  have hW : 0 < W0 := by unfold W0; positivity
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_id.const_mul_atTop hb).eventually (eventually_ge_atTop (1:ℝ)),
    (tendsto_id.const_mul_atTop (show 0 < b^2/4 by positivity)).eventually
      (eventually_ge_atTop (A+16*W0+B))] with Q hq hq' hq''
  change A + 16*W0 + B ≤ b^2/4*Q at hq''
  have hQ : 0 ≤ Q := zero_le_one.trans hq
  have he : (b*Q/2)^2 ≤ exp (b*Q) := by
    have h := add_one_le_exp (b*Q/2)
    have hx := pow_le_pow_left₀ (show 0 ≤ b*Q/2 by positivity)
      (show b*Q/2 ≤ exp (b*Q/2) by linarith) 2
    rw [sq (exp _),←exp_add,add_halves] at hx
    exact hx
  have hu : (A+16*W0+B)*Q ≤ exp (b*Q) := by
    exact (mul_le_mul_of_nonneg_right hq'' hQ).trans ((by ring : b^2/4*Q*Q=(b*Q/2)^2).le.trans he)
  refine ⟨hq',?_,?_⟩
  · change 16*(W0*(1+Q) + (k:ℝ) + 1 + 1/τ) ≤ _
    refine le_trans ?_ hu
    have h := mul_le_mul_of_nonneg_left hq hA.le
    unfold A at *
    linarith only [h,mul_nonneg hB hQ]
  · rw [mul_comm α,←div_le_iff₀ ha]
    change B ≤ _
    exact (le_mul_of_one_le_right hB hq).trans
      ((mul_le_mul_of_nonneg_right (by linarith : B ≤ A+16*W0+B) hQ).trans hu)


private lemma fresh_step {H' : Fin (r+1) → ℕ} {G : ℕ} (hD : 0 < D)
    (f : BandFrame F b (log D) τ l H) (f' : BandFrame F b (log D) τ l H')
    (step : ∀ i, H' i = H i + G) (a : Fin (k-1) → Fin (r+1)) (N : Fin (k-1) → ℕ)
    (window : ∀ i, ∀ x ∈ gridWindow N i, 0 < x ∧
      H (a i) < bandGrade x ∧ bandGrade x ≤ H (a i) + G)
    (same : ∀ i j, i ≠ j → H (a i) = H (a j) → Disjoint (gridWindow N i) (gridWindow N j)) :
    gridDisjoint N ∧ Disjoint (bandSet D l H) (gridWindows N) ∧
      gridWindows N ⊆ bandSet D l H' := by
  have grade (i) {x : ℕ} (hx : x ∈ gridWindow N i) :
      bandGrade x ∈ Ioc (l (a i)) (H' (a i)) := by
    obtain ⟨_,h1,h2⟩ := window i x hx
    have := f.wide (a i)
    rw [step]
    exact mem_Ioc.mpr ⟨by omega,h2⟩
  refine ⟨?_,disjoint_left.mpr ?_,?_⟩
  · intro i j hne
    refine disjoint_left.mpr fun x hi hj => ?_
    have e := (grade_cell f' _ (grade i hi)).symm.trans (grade_cell f' _ (grade j hj))
    exact disjoint_left.mp (same i j hne (congrArg H e)) hi hj
  · intro x hx hy
    obtain ⟨_,j,hj⟩ := mem_filter.mp hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hy
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hj
    have he : a i = j := (grade_cell f' _ (grade i hi)).symm.trans
      (grade_cell f' j (mem_Ioc.mpr ⟨hl,by rw [step];omega⟩))
    exact (window i x hi).2.1.not_ge (by rw [he];exact hu)
  · intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact band_full hD f' _ (grade i hi) _ (window i x hi).1 rfl


private def bandA (k : ℕ) := log (10 * (4 * ((k:ℝ)+1)))

private def bandE (k r : ℕ) (C : ℝ) :=
  ((k-1:ℕ):ℝ) * log (C+1) + (r+1:ℝ)*(k:ℝ)*(k+3)

private lemma band_mono (F : EntropyFlag k r) (b D : ℝ) (J G : ℕ) :
    Monotone fun j => bandSet D (floorBand F b (log D)) (roofBand F (log D) J G j) := by
  intro i j hij x hx
  obtain ⟨hs,q,hq⟩ := mem_filter.mp hx
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hq
  refine mem_filter.mpr ⟨hs,q,mem_Ioc.mpr ⟨hl,hu.trans ?_⟩⟩
  exact Nat.sub_le_sub_left (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hij _)) _

private lemma cell_live (hD : 0 < D) (f : BandFrame F b (log D) τ l H)
    (hb : 1 ≤ b * log D) (x : ℕ) (hx : x ∈ bandSet D l H) :
    1 < x ∧ 0 < bandGrade x ∧ bandGrade x ∈ Ioc (l (cellStage H (bandGrade x)))
      (H (cellStage H (bandGrade x))) := by
  have he := band_above hD f hx
  rw [rpow_def_of_pos hD,mul_comm] at he
  have h1 : (1:ℝ) < x := (one_le_exp (zero_le_one.trans hb)).trans_lt he
  obtain ⟨_,i,hi⟩ := mem_filter.mp hx
  rw [grade_cell f _ hi]
  exact ⟨by exact_mod_cast h1,(Nat.zero_le _).trans_lt (mem_Ioc.mp hi).1,hi⟩


private lemma fill_band (hk : 2 ≤ k) (hD : 1 < D)
    (f : BandFrame F b (log D) τ l H) (he : b < F.time (Fin.last r))
    (ht : 0 < τ) (hu : τ < 1) (hd : 0 < δ) (hc : 1 ≤ C)
    (hb : 1 ≤ b * log D)
    (hw : 16*(bandW δ (log D) + (k:ℝ) + 1 + 1/τ) ≤ exp (b*log D))
    (n : Fin (r+1) → ℕ) (a : Fin (k-1) → Fin (r+1))
    (hspace : ∀ i, F.V i = rowSpace L (n i)) (hn : ∀ i, n i ≤ k-1) (ha : Monotone a)
    (hact : ∀ i j, j.val < n i ↔ a j ≤ i)
    (N : Fin (k-1) → ℕ) (hscale : ∀ j, 4*(k:ℝ)*exp (H (a j)) ≤ δ*N j)
    (hN : log (gridVolume N) ≤ ∑ j, ((H (a j) : ℝ)+log (C+1))) :
    ∃ R : CellBands F L b τ δ D (bandSet D l H) N (bandE k r C), R.A = bandA k := by
  have hD' := zero_lt_one.trans hD
  have hq := log_pos hD
  have hp : 0 < bandW δ (log D) := by unfold bandW; positivity
  have hx (x : ℕ) (hx : x ∈ bandSet D l H) : 0 < x := (mem_Icc.mp (mem_filter.mp hx).1).1
  have live := cell_live hD' f hb
  have large (i : Fin (r+1)) (g : ℕ) (hg : g ∈ Ioc (l i) (H i)) :
      2 ≤ g ∧ 16*(bandW δ (log D)+(k:ℝ)+1+1/τ) ≤ exp g := by
    have hl := (f.lower i).trans (Nat.cast_lt.mpr (mem_Ioc.mp hg).1)
    exact ⟨by exact_mod_cast (show (1:ℝ) < g from hb.trans_lt hl),
      hw.trans (exp_le_exp.mpr hl.le)⟩
  have hcell (i : Fin (r+1)) (g : ℕ) (hg : g ∈ Ioc (l i) (H i)) :=
    band_cell hk hp ht hu (large i g hg).1 (large i g hg).2 hx (band_full hD' f i hg)
  have atX (x : ℕ) (hx : x ∈ bandSet D l H) :=
    hcell _ _ (live x hx).2.2
  have active (i : Fin (r+1)) (g : ℕ) (hl : nextRoof H i < g) (hr : g ≤ H i)
      (j : Fin (k-1)) : j.val < n i ↔ g ≤ H (a j) :=
    (hact i j).trans (grade_stage f i hl hr _)
  refine ⟨{
    Q := log D, positive := hq, c := bandGrade, stage := cellStage H,
    cells := fun i => Ioc (l i) (H i), high := fun j => H (a j), n := n,
    W := bandW δ (log D), M := fun g => exp g / (4*((k:ℝ)+1)), K := 10, A := bandA k,
    hW := hp, hK := by norm_num, ordered := f.anti.comp_monotone ha,
    grades := cellStage_anti H, spaces := hspace, dimensions := hn, live := live,
    atCell := ?_, upper := ?_, scale := hscale, count := ?_, compare := ?_, size := ?_,
    rate := ?_, weights := ?_, price := ?_ },rfl⟩
  · intro i g hg
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hg
    exact ⟨(Nat.zero_le _).trans_lt hl,grade_cell f i hg,
      active i g ((f.sep i).trans_lt hl) hr⟩
  · intro x h
    exact ((bandGrade_iff (hx x h) (live x h).2.1).mp rfl).2
  · refine (position_harmonic hD.le (filter_subset _ _)).trans (le_of_eq ?_)
    unfold bandW
    field_simp
  · exact fun x h y h' e => (atX x h).1 x h rfl y h' e.symm
  · exact fun x h => ⟨by positivity,(atX x h).2.1⟩
  · intro x _
    rw [bandA,exp_sub,exp_log (by positivity)]
    exact (div_div_eq_mul_div ..).le
  · intro i u _
    obtain ⟨hu',hbound⟩ := band_retained f he hq hu i u
    exact ⟨hu',fun g hg => hbound.trans (hcell i g (mem_filter.mp hg).1).2.2⟩
  · refine band_price F hq (log_nonneg (by linarith : 1 ≤ C+1)) N (fun j => H (a j))
      n H l hn hN f.sep ?_ f.wide active (fun j => f.anti (Fin.zero_le _))
    intro i
    have h := f.cost i
    unfold nextRoof at h
    split at h
    next e => simpa only [e,dite_true] using h
    next e => simpa only [e,dite_false,Nat.cast_zero] using h


/-- A finite sequence of fresh windows exists for every fixed number of
trials. The cell comparison and pricing constants are uniform in that
number and in the minimum grid size. -/
theorem fullBands_proof : fullBands := by
  intro k hk r F L b hpre hb he hf htop τ ht hu δ hd
  obtain ⟨n,a,hspace,hn,ha,hact⟩ := bandStarts hpre htop
  let C := 1 + 4*(k:ℝ)/δ
  have hc : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  have hC : 4*(k:ℝ) ≤ δ*C := by
    unfold C
    rw [mul_add,mul_one,mul_div_cancel₀ _ hd.ne']
    exact le_add_of_nonneg_left hd.le
  let G := ⌈(5*(k:ℝ)+2)*(C+1)⌉₊
  have hG : (5*(k:ℝ)+2)*(C+1) ≤ exp G :=
    (Nat.le_ceil _).trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  refine ⟨bandA k,bandE k r C,log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) k]),?_⟩
  intro α ha' J
  have hsize : ∀ᶠ D : ℝ in atTop, ∀ i, ((J*G:ℕ):ℝ) + (k:ℝ) + 3 ≤
      (τ/2)*log D*stageLength F b i := by
    apply eventually_all.mpr
    intro i
    exact ((tendsto_log_atTop.const_mul_atTop (show 0 < τ/2 by positivity)).atTop_mul_const
      (stage_span he i)).eventually (eventually_ge_atTop _)
  filter_upwards [eventually_gt_atTop (1:ℝ),
    tendsto_log_atTop.eventually (scales_grow k hb ht hd ha'),hsize] with D hD hg hw
  obtain ⟨hlo,hW,hlarge⟩ := hg
  have hD' := zero_lt_one.trans hD
  have frames := frame_exists hb he hf (log_pos hD) hu J G hw
  refine ⟨_,band_mono F b D J G,?_,?_⟩
  · intro j x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,band_above hD' (frames j) hx⟩
  intro j hj
  let H := roofBand F (log D) J G j
  let high := fun i => H (a i)
  let N := bandGrid C high
  have hl (i) : 2*((k-1:ℕ):ℝ)*3^(k-1:ℕ) ≤ α * exp (high i) := by
    have h := (frames j).wide (a i)
    have e : b * log D < high i :=
      ((frames j).lower (a i)).trans_le (Nat.cast_le.mpr ((Nat.le_add_right _ _).trans h.le))
    exact hlarge.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr e.le) ha'.le)
  obtain ⟨hpos,hgrid,hscale,hN,hwindow,hsame⟩ := band_grid hc ha' hd hC hG high hl
  obtain ⟨hdis,hfresh,hnext⟩ := fresh_step hD' (frames j) (frames (j+1))
    (roof_step hj (frames j)) a N hwindow hsame
  exact ⟨N,hpos,hgrid,hdis,hfresh,hnext,
    fill_band hk hD (frames j) he ht hu hd hc hlo hW n a hspace hn ha hact N hscale hN⟩

end
end Rigidity
