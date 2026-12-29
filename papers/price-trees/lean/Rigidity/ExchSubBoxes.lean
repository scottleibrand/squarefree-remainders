import Rigidity.ExchSubFront

/-! Telescoping the nonlinear loss on the free suffix of ancestors. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p : Prices k} {A B : SplitSet k}
  {τ : Equiv.Perm (Slot k)} {μ : BitColumn k → ℝ} {v w : Slot k}
variable {c d e f : Prices k} {P Q U : SplitSet k} {a b t i j : ℕ} {r s l : ℝ}
variable {u : Slot k} {x y : BitColumn k}

def exchBox (L : SplitRows k) (B : SplitSet k) (c : Prices k)
    (x : BitColumn k) (i : Slot k) :=
  if exchBoth L B i x then c i else 0

def exchStack (L : SplitRows k) (B : SplitSet k) (c : Prices k)
    (v : Slot k) (x : BitColumn k) :=
  ∑ i ∈ exchAnc L v, exchBox L (B.erase v) c x i

def exchTilt (L : SplitRows k) (p : Prices k) (B : SplitSet k) (c : Prices k)
    (v : Slot k) (x : BitColumn k) :=
  (exchL L p v - exchStack L B c v x) / p v

def exchUpdate (L : SplitRows k) (p : Prices k) (v : Slot k) (c : Prices k) :=
  exchRun L (p v) (exchL L p v) v c

def exchPot (L : SplitRows k) (p : Prices k) (A B : SplitSet k) (c : Prices k)
    (x : BitColumn k) :=
  (∑ i ∈ A \ B, exchBase L p i) - exchFront L p A B x - ∑ i, exchBox L B c x i

theorem exchBox_congr (g : pressLetters L B x y) (i : Slot k) :
    exchBox L B c x i = exchBox L B c y i := by
  rw [exchBox,exchBox,exchBoth_congr _ g]

theorem exchPot_congr (g : pressLetters L B x y) :
    exchPot L p A B c x = exchPot L p A B c y := by
  rw [exchPot,exchPot,exchFront_congr g]
  exact congrArg (_ - ·) (sum_congr rfl fun i _ => exchBox_congr g i)

theorem exchTilt_congr (g : pressLetters L (B.erase v) x y) :
    exchTilt L p B c v x = exchTilt L p B c v y := by
  have e : exchStack L B c v x = exchStack L B c v y :=
    sum_congr rfl (fun i _ => exchBox_congr g i)
  rw [exchTilt,exchTilt,e]

theorem exchPay_congr {z : BitColumn k → ℝ} (g : pressLetters L (B.erase v) x y)
    (hz : z x = z y) :
    exchBranchPay L B v z x = exchBranchPay L B v z y := by
  have e : exchBoth L B v x ↔ exchBoth L B v y := and_congr (exchFree_congr _ g) (exchFree_congr _ g)
  rw [exchBranchPay,exchBranchPay,exchFree_congr false g,exchFree_congr true g,hz,e]

theorem exchStack_path (L : SplitRows k) (B : SplitSet k) (v : Slot k) (x : BitColumn k) :
    ∃ a ≤ k, ∀ c : Prices k, exchStack L B c v x = exchCost c (exchAnc L v) a k := by
  let T := (exchAnc L v).filter fun i => exchBoth L (B.erase v) i x
  have e (c : Prices k) : exchStack L B c v x = ∑ i ∈ T, c i := by
    simp [T,exchStack,sum_filter,exchBox]
  by_cases hg : T.Nonempty
  · obtain ⟨i,hi,hmin⟩ := T.exists_min_image id hg
    have eq : T = exchSeg (exchAnc L v) i.val k := by
      ext j
      rw [exchSeg_mem]
      refine ⟨fun hj => ⟨(mem_filter.mp hj).1,hmin j hj,exchSlot j⟩,?_⟩
      rintro ⟨hj,he,_⟩
      rcases he.eq_or_lt with h|h
      · exact Fin.ext h ▸ hi
      obtain ⟨hi,hg⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hj,exchBoth_down hg (exchAnc_chain.2 i hi j hj h)⟩
    exact ⟨i.val,(exchSlot i).le,fun c => by rw [e,eq,exchCost]⟩
  exact ⟨k,le_rfl,fun c => by rw [e,not_nonempty_iff_eq_empty.mp hg,sum_empty,exchCost_empty le_rfl]⟩

theorem exchStack_update (L : SplitRows k) (p : Prices k) (B : SplitSet k)
    (v : Slot k) (c : Prices k) (x : BitColumn k) :
    exchStack L B (exchUpdate L p v c) v x =
      exchG (p v) (exchL L p v) (exchStack L B c v x) - exchG (p v) (exchL L p v) 0 := by
  obtain ⟨a,ha,e⟩ := exchStack_path L B v x
  rw [e,e c,exchUpdate,exchRun,exchCost_step ha,exchCost_empty le_rfl]

theorem exchStack_zero (h : ¬ exchBoth L B v x) (c : Prices k) :
    exchStack L B c v x = 0 := by
  refine sum_eq_zero fun i hi => ite_eq_right fun g => h ?_
  rw [exchBoth_erase (u := v) (v := v) (fun h => lt_irrefl _ h.1)]
  exact exchBoth_down g (exchAnc_mem.mp hi)

theorem exchBox_before (hv : v ∈ B) (hc : c v = 0) :
    (∑ i ∈ insert v (exchAnc L v), exchBox L B c x i) =
      if exchMerge L B v x then exchStack L B c v x else 0 := by
  rw [sum_insert exchAnc_irrefl]
  have zero : exchBox L B c x v = 0 := by simp [exchBox,hc]
  rw [zero,zero_add]
  by_cases hm : exchMerge L B v x
  · rw [ite_eq_left hm]
    refine sum_congr rfl fun i hi => ?_
    simp only [exchBox,exchBoth_mark hv (exchAnc_mem.mp hi),hm,and_true]
  rw [ite_eq_right hm]
  exact sum_eq_zero (fun i hi => ite_eq_right fun h =>
    hm ((exchBoth_mark hv (exchAnc_mem.mp hi)).mp h).2)

theorem exchBox_after :
    (∑ i ∈ insert v (exchAnc L v), exchBox L (B.erase v) (exchUpdate L p v c) x i) =
      p v * (if exchBoth L B v x then pressD (exchTilt L p B c v x) else 0) := by
  rw [sum_insert exchAnc_irrefl]
  change exchBox _ _ _ _ _ + exchStack _ _ _ _ _ = _
  rw [exchBox,←exchBoth_erase (u := v) (v := v) (fun h => lt_irrefl _ h.1)]
  by_cases hm : exchBoth L B v x
  · rw [ite_eq_left hm,ite_eq_left hm,exchStack_update]
    have val : exchUpdate L p v c v = exchG (p v) (exchL L p v) 0 := by
      simp only [exchUpdate,exchRun,exchNext,exchAnc_irrefl,↓reduceIte]
    rw [val,add_sub_cancel,exchG,exchTilt]
  rw [ite_eq_right hm,ite_eq_right hm,exchStack_zero hm,add_zero,mul_zero]

theorem exchBoxes_step (hv : v ∈ B) (hc : c v = 0) :
    (∑ i, exchBox L (B.erase v) (exchUpdate L p v c) x i) - (∑ i, exchBox L B c x i) =
      p v * (if exchBoth L B v x then pressD (exchTilt L p B c v x) else 0) -
        (if exchMerge L B v x then exchStack L B c v x else 0) := by
  rw [←exchBox_after,←exchBox_before hv hc,←sum_sub_distrib,←sum_sub_distrib]
  symm
  refine sum_subset (subset_univ _) fun i _ hi => sub_eq_zero.mpr ?_
  have hi' : i ≠ v ∧ i ∉ exchAnc L v := by simpa only [mem_insert,not_or] using hi
  rw [exchBox,exchBox,exchBoth_erase (B := B) (mt exchAnc_mem.mpr hi'.2)]
  simp only [exchUpdate,exchRun,exchNext,hi'.2,hi'.1,↓reduceIte]


theorem exchPot_step (hc : canonicalRows L) (h : exchSubStage L A B v)
    (hp : 0 < p v) (hz : c v = 0) :
    exchPot L p A B c x =
      (exchPot L p A (B.erase v) (exchUpdate L p v c) x -
        p v * exchBranchPay L B v (exchTilt L p B c v) x) +
      p v * (if exchMerge L B v x then exchTilt L p B c v x else 0) := by
  have e := exchBoxes_step (p := p) (L := L) (x := x) h.mem hz
  have tilt : p v * (if exchMerge L B v x then exchTilt L p B c v x else 0) =
      (if exchMerge L B v x then exchL L p v else 0) -
        (if exchMerge L B v x then exchStack L B c v x else 0) := by
    split
    · rw [exchTilt,mul_div_cancel₀ _ hp.ne']
    · ring
  rw [tilt,exchPot,exchPot,h.erase,sum_insert h.not_old,exchFront_step hc h,
    exchBase,exchFreePay,exchBranchPay]
  linear_combination e

theorem exchPot_last (L : SplitRows k) (p : Prices k) (A : SplitSet k)
    (c : Prices k) (x : BitColumn k) :
    exchPot L p A ∅ c x = (∑ i ∈ A, exchBase L p i) - ∑ i, c i := by
  simp [exchPot,exchFront,exchBox,exchBoth_iff]

end
end Rigidity
