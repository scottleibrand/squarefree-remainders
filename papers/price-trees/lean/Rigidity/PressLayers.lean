import Rigidity.PressRank

/-! Finite integration of rank charges. Every mask, even a non-price
mask, yields a valid inequality using the common quotient tests. -/
namespace Rigidity
open Finset Module Real
open scoped Classical
noncomputable section
variable {k r : ℕ} {b : ℝ} {F : EntropyFlag k r}


def pressEntropy (q : BitColumn k → ℝ) (W : RowSpace k) :=
  partitionEntropy q (fun x y => liftBits x - liftBits y ∈ W)

def pressAccount (L : SplitRows k) (V : RowSpace k) (q : BitColumn k → ℝ)
    (S : Finset (Slot k)) :=
  pressEntropy q (pressMask L V S) + ∑ i, pressEntropy q (pressCommon L V S i)

theorem pressStage_nonneg (ht : b < F.time (Fin.last r)) (i : Fin (r+1)) :
    0 ≤ stageLength F b i := by
  unfold stageLength
  apply sub_nonneg.mpr
  split
  · exact (F.descending (show i < _ from Nat.lt_succ_self _)).le
  exact ht.le.trans (F.descending.antitone (Fin.le_last i))

theorem pressStage_sum (F : EntropyFlag k r) (b : ℝ) (j : Fin (r+1)) :
    (∑ i, if j ≤ i then stageLength F b i else 0) = F.time j - b := by
  let f (n : ℕ) := if h : n < r+1 then F.time ⟨n,h⟩ else b
  let h (n : ℕ) := f (max n j.val)
  have he (i : Fin (r+1)) :
      (if j ≤ i then stageLength F b i else 0) = h i.val - h (i.val+1) := by
    by_cases hij : j ≤ i
    · have hv : j.val ≤ i.val := hij
      simp only [ite_eq_left hij,h,max_eq_left hv,max_eq_left (Nat.le_succ_of_le hv)]
      by_cases hi : i.val < r
      · simp [f,stageLength,hi,Nat.lt_succ_iff.mp i.isLt]
      simp [f,stageLength,hi,Nat.lt_succ_iff.mp i.isLt]
    · have hv : i.val < j.val := lt_of_not_ge hij
      simp [h,max_eq_right hv.le,max_eq_right (show i.val+1 ≤ j.val from hv),hij]
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun i => h i - h (i+1)),sum_range_sub']
  simp [h,f,Nat.lt_succ_iff.mp j.isLt]

theorem pressCharge {W : Fin (r+1) → RowSpace k} (hc : chargedEntropy F b)
    (hw : subflagTest F W) :
    b * pressRank (F.V (Fin.last r)) (W (Fin.last r)) +
      (∑ i, stageLength F b i * pressRank (F.V i) (W i)) ≤
    ∑ i, stageLength F b i * pressEntropy (F.law i) (W i) := by
  have H := hc.2.2.2 _ hw
  have eq (i) : rankCost F W i = pressRank (F.V i) (W i) :=
    Nat.cast_sub (Submodule.finrank_mono (hw.2 i).2)
  simp only [entropySurplus,eq,mul_sub,sum_sub_distrib] at H
  exact le_sub_iff_add_le.mp H

theorem pressAccount_integrated (P : PressLayout F) (hc : chargedEntropy F b)
    (S : Finset (Slot k)) :
    (∑ i, if i ∈ S then F.time (P.start i) else 0) ≤
      ∑ q, stageLength F b q * pressAccount P.L (F.V q) (F.law q) S := by
  have h := pressCharge hc (pressMask_subflag P.L S F)
  have hj := sum_le_sum (s := univ) (fun i _ => pressCharge hc (pressCommon_subflag P.L S F i))
  have hs := add_le_add h hj
  have rearrange (f : Fin (r+1) → RowSpace k → ℝ) :
      (∑ t, stageLength F b t *
        (f t (pressMask P.L (F.V t) S) + ∑ i, f t (pressCommon P.L (F.V t) S i))) =
      (∑ t, stageLength F b t * f t (pressMask P.L (F.V t) S)) +
      ∑ i, ∑ t, stageLength F b t * f t (pressCommon P.L (F.V t) S i) := by
    simp_rw [mul_add,mul_sum,sum_add_distrib]
    rw [sum_comm (f := fun t i => stageLength F b t * f t (pressCommon P.L (F.V t) S i))]
  unfold pressAccount
  rw [rearrange (fun t => pressEntropy (F.law t))]
  apply le_trans _ hs
  rw [sum_add_distrib,←mul_sum,add_add_add_comm,
    ←rearrange (fun t => pressRank (F.V t)),←mul_add]
  simp_rw [←pressRank_exact]
  simp_rw [mul_sum]
  rw [sum_comm (f := fun q i => stageLength F b q *
    if i ∈ S ∧ P.start i ≤ q then (1:ℝ) else 0),←sum_add_distrib]
  apply le_of_eq
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · simp [hi,mul_ite,pressStage_sum,Fin.le_last]
  simp [hi]

structure PressCuts (p : Prices k) where
  order : Equiv.Perm (Slot k)
  w : Prices k
  ordered : ∀ i j, order i ≤ order j → p i ≤ p j
  pos : ∀ i, 0 ≤ w i
  recover : ∀ i, (∑ j, if order j ≤ order i then w j else 0) = p i

theorem pressCuts_exists {p : Prices k} (hp : ∀ i, 0 ≤ p i) : Nonempty (PressCuts p) := by
  let key (i : Slot k) := toLex (p i, i)
  have hi : Function.Injective key := fun i j h => congrArg (fun a => (ofLex a).2) h
  let s := univ.image key
  have hc : s.card = k-1 := by simp [s,card_image_of_injective _ hi]
  have h (i : Slot k) : ∃ j, key j = s.orderEmbOfFin hc i := by
    obtain ⟨j,_,hj⟩ := mem_image.mp (s.orderEmbOfFin_mem hc i)
    exact ⟨j,hj⟩
  choose v hv using h
  have hinj : Function.Injective v := fun i j h' =>
    (s.orderEmbOfFin hc).injective (by rw [←hv,←hv,h'])
  let e := Equiv.ofBijective v ⟨hinj,Finite.surjective_of_injective hinj⟩
  have hmono : Monotone (fun i => p (e i)) := by
    intro i j h
    rcases h.eq_or_lt with rfl|h
    · exact le_rfl
    have hr := (s.orderEmbOfFin hc).strictMono h
    rw [←hv,←hv] at hr
    simp only [key,Prod.Lex.toLex_lt_toLex] at hr
    exact hr.elim le_of_lt fun h' => h'.1.le
  let f (n : ℕ) := if h : 0 < n ∧ n ≤ k-1 then p (e ⟨n-1,by omega⟩) else 0
  have h0 : f 0 = 0 := by simp [f]
  have hj (i : Slot k) : f (i.val+1) = p (e i) := by
    have h : 0 < i.val+1 ∧ i.val+1 ≤ k-1 := ⟨by omega,i.isLt⟩
    simp only [f,dite_eq_left h,Nat.add_sub_cancel,Fin.eta]
  let w (i : Slot k) := f ((e.symm i).val+1) - f (e.symm i).val
  refine ⟨⟨e.symm,w,fun i j h => by simpa using hmono h,?_,?_⟩⟩
  · intro i
    unfold w
    rw [hj,sub_nonneg]
    unfold f
    split
    · apply hmono
      exact Nat.sub_le _ _
    exact hp _
  · intro i
    rw [← e.sum_comp]
    simp only [w,e.symm_apply_apply]
    let g (n : ℕ) := f (min n ((e.symm i).val+1))
    have hg (u : Slot k) :
        (if u ≤ e.symm i then f (u.val+1) - f u.val else 0) = g (u.val+1) - g u.val := by
      by_cases h : u ≤ e.symm i
      · simp only [ite_eq_left h,g,min_eq_left (Nat.succ_le_succ h),
          min_eq_left (Nat.le_succ_of_le h)]
      · have hh : (e.symm i).val+1 ≤ u.val := lt_of_not_ge h
        simp [h,g,min_eq_right hh,min_eq_right (Nat.le_succ_of_le hh)]
    simp_rw [hg]
    rw [Fin.sum_univ_eq_sum_range (fun n => g (n+1)-g n),sum_range_sub]
    have le : (e.symm i).val + 1 ≤ k-1 := (e.symm i).isLt
    simp only [g,min_eq_right le,min_eq_left (Nat.zero_le _),hj,h0,e.apply_symm_apply,sub_zero]

def PressCuts.mask {p : Prices k} (C : PressCuts p) (i : Slot k) :=
  univ.filter fun j => C.order i ≤ C.order j

def PressCuts.bill {p : Prices k} (C : PressCuts p) (L : SplitRows k)
    (V : RowSpace k) (q : BitColumn k → ℝ) :=
  ∑ i, C.w i * pressAccount L V q (C.mask i)

theorem pressBill_integrated (P : PressLayout F) (hc : chargedEntropy F b)
    {p : Prices k} (C : PressCuts p) :
    (∑ i, p i * F.time (P.start i)) ≤
      ∑ q, stageLength F b q * C.bill P.L (F.V q) (F.law q) := by
  calc
    _ = ∑ i, C.w i * ∑ j, if j ∈ C.mask i then F.time (P.start j) else 0 := by
      simp_rw [mul_sum]
      rw [sum_comm (f := fun i j => C.w i *
        if j ∈ C.mask i then F.time (P.start j) else 0)]
      refine sum_congr rfl fun i _ => ?_
      rw [←C.recover i,sum_mul]
      simp [PressCuts.mask,mul_ite,ite_mul]
    _ ≤ ∑ i, C.w i * ∑ q, stageLength F b q *
        pressAccount P.L (F.V q) (F.law q) (C.mask i) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (pressAccount_integrated P hc (C.mask i)) (C.pos i)
    _ = _ := by
      unfold PressCuts.bill
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun q _ => sum_congr rfl fun i _ => by ring

end
end Rigidity
