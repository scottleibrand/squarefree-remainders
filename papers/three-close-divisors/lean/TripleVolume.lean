import TripleRound
namespace TripleCount
open Finset Real MeasureTheory
open scoped Classical ENNReal
noncomputable section

def block {n : ℕ} (d : ℝ) (t : Times n) : Set (Times n) :=
  Set.univ.pi fun i => Set.Icc (⌊t i/d⌋₊ * d) (⌊t i/d⌋₊ * d + d)

def pathVolume (N : ℕ) (w : ℝ) (n : ℕ) :=
  MeasureTheory.volume.real {t : Times n | Track N w t}

variable {n N : ℕ} {w d : ℝ}

lemma blockMeasure (hd : 0 < d) (t : Times n) :
    MeasureTheory.volume (block d t) = ENNReal.ofReal (d^n) := by
  rw [block,volume_pi_pi];simp [Real.volume_Icc,ENNReal.ofReal_pow hd.le]

lemma inBlock {u t : Times n} (hd : 0 < d) (hu : Track N w u) (ht : Track N w t)
    (e : slots d u = slots d t) : u ∈ block d t := by
  have r : ceilSlot d u = ceilSlot d t := by
    have c := slotsCard hd ht.mono
    exact (orderEmbOfFin_unique c (f:=ceilSlot d u)
      (fun i => e ▸ (show ceilSlot d u i ∈ slots d u from mem_image_of_mem _ (mem_univ i)))
      (orderedSlots hd hu.mono)).trans (orderEmbOfFin_unique c
        (fun i => mem_image_of_mem _ (mem_univ i)) (orderedSlots hd ht.mono)).symm
  intro i _
  have f := congrFun r i
  unfold ceilSlot at f
  have eq : ⌊u i/d⌋₊ = ⌊t i/d⌋₊ := by omega
  have lo := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (hu.pos i) hd.le))
  have hi := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (u i/d))
  rw [eq] at lo hi
  exact ⟨lo,by linarith⟩

def weightSlots (d : ℝ) (S : Tiles) := ∏ j ∈ S, slotMass (levels d) j

theorem partitionVolume (hd : 0 < d) (G : Finset Tiles)
    (cover : ∀ t : Times n, Track N w t → slots d t ∈ G) :
    MeasureTheory.volume {t : Times n | Track N w t} ≤ ENNReal.ofReal (G.card*d^n) := by
  let f (S : Tiles) := {t : Times n | Track N w t ∧ slots d t = S}
  have bound (S : Tiles) : MeasureTheory.volume (f S) ≤ ENNReal.ofReal (d^n) := by
    rcases (f S).eq_empty_or_nonempty with e|⟨t,ht,eq⟩
    · simp [e]
    rw [← blockMeasure hd t]
    exact measure_mono fun u hu => inBlock hd hu.1 ht (hu.2.trans eq.symm)
  have sub : {t : Times n | Track N w t} ⊆ ⋃ S ∈ G, f S := fun t ht =>
    Set.mem_iUnion₂.mpr ⟨_,cover t ht,ht,rfl⟩
  refine (measure_mono sub).trans ((measure_biUnion_finset_le G f).trans
    ((sum_le_sum fun S _ => bound S).trans_eq ?_))
  rw [sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]

lemma slotCompare (hd : 0 < d) (hn : (n:ℝ)*d ≤ 1) {S : Tiles} (size : S.card = n) :
    d^n ≤ exp 1 * weightSlots d S := by
  have q (j : ℕ) : d ≤ exp d * slotMass (levels d) j := by
    unfold slotMass levels
    rw [←exp_sub,show (j:ℝ)*d - ↑(j+1)*d = -d by push_cast;ring,
      mul_sub,mul_one,←exp_add,add_neg_cancel,exp_zero]
    linarith [add_one_le_exp d]
  have z := prod_le_prod₀ (s:=S) (fun _ _ => hd.le) (fun j _ => q j)
  rw [prod_const,prod_mul_distrib,prod_const,size,← exp_nat_mul] at z
  exact z.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hn)
    (prod_nonneg fun j _ => slotPos (levelPos d) (levelMono hd) j))

theorem volumeBound (hd : 0 < d) (hn : (n:ℝ)*d ≤ 1) (F : Finset Tiles)
    (cover : ∀ t : Times n, Track N w t → slots d t ∈ F) :
    pathVolume N w n ≤ exp 1 * ∑ S ∈ F with S.card = n, weightSlots d S := by
  let G := F.filter (fun S => S.card = n)
  have h := partitionVolume (N:=N) (w:=w) (n:=n) hd G (fun t ht =>
    mem_filter.mpr ⟨cover t ht,slotsCard hd ht.mono⟩)
  have z := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (by positivity)] at z
  refine z.trans ?_
  rw [mul_sum,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun S hs => slotCompare hd hn (mem_filter.mp hs).2

end
end TripleCount
#print axioms TripleCount.volumeBound
