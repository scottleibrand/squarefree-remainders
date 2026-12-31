import CapCollision
namespace CapHistory
open Real MeasureTheory Set PDF Finset StefGeom
noncomputable section

def costWord (w : ℝ) : Word → Hist → ℝ
  | [],_ => 1
  | a::s,u => costWord w s (dropH 1 u) + (extWords (a::s)).card * fee w (u 0)

theorem loadAvg (w : ℝ) (hw : 0 < w) (s : Word) (q : Word) (hq : q ∈ extWords s)
    (u h : Hist) : avg s.length u h (load w s q) ≤ costWord w s u := by
  induction s generalizing q u with
  | nil =>
    simp only [extWords,Finset.mem_singleton] at hq
    subst q
    simp only [List.length_nil,avg,load,extWords,Finset.sum_singleton,costWord,hits]
    exact (nearBounds ..).2
  | cons a s ih =>
    obtain ⟨b,hb,r,hr,rfl⟩ := (extMem ..).mp hq
    let c := ((extWords (a::s)).card:ℝ)*fee w (u 0)
    have z : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) (feeNN hw _)
    rw [List.length_cons,avg,costWord]
    have p := loadPay w s r
    apply (avgMono _ _ _ (innerPay (loadPay ..) _) (p.add (Pay.const z))
      (loadOne w hw (u 0) a b hb s r)).trans
    rw [avgAdd _ _ _ p (Pay.const z),avgConst]
    exact add_le_add (ih _ hr _) le_rfl

def energy (w : ℝ) (s : Word) (h : Hist) := bill (extWords s) w (fun r => dot r h)

theorem energyPay (w : ℝ) (hw : 0 < w) (s : Word) : Pay (energy w s) := by
  have b (h : Hist) := billBounds (extWords s) (extNe s) w hw (fun r => dot r h)
  exact ⟨billMeas (extWords s) w (fun h r => dot r h) (fun i _ => dotMeas i),
    fun h => zero_le_one.trans (b h).1,_,Nat.cast_nonneg _,fun h => (b h).2⟩

/-- Per-word collision estimate under the actual independent quadratic marks
at *arbitrary fixed* log times. No cap or good-bin assumption is used. -/
theorem energyAvg (w : ℝ) (hw : 0 < w) (s : Word) (u h : Hist) :
    avg s.length u h (energy w s) ≤ costWord w s u := by
  have nc : 0 < ((extWords s).card:ℝ) := by exact_mod_cast card_pos.mpr (extNe s)
  have eq : energy w s = fun h => ((extWords s).card:ℝ)⁻¹ *
      (∑ q ∈ extWords s, load w s q h) := by
    funext z
    rw [energy,bill,div_eq_inv_mul]
    rfl
  rw [eq,avgMul,avgSum _ _ _ _ (fun q _ => loadPay w s q)]
  apply (mul_le_mul_of_nonneg_left
    (sum_le_sum (fun q hq => loadAvg w hw s q hq u h)) (inv_nonneg.mpr nc.le)).trans
  rw [sum_const,nsmul_eq_mul,inv_mul_cancel_left₀ nc.ne']

/-- The newest mark hits an oriented old pair. The energy depends
only on older marks, and is charged on every hit, selected or not. -/
def trigger (w : ℝ) (s : Word) (h : Hist) :=
  near w (h 0) (-dot s (dropH 1 h))

def work (w : ℝ) (s : Word) (h : Hist) :=
  trigger w s h * energy w s (dropH 1 h)

theorem triggerPay (w : ℝ) (s : Word) : Pay (trigger w s) :=
  Pay.unit (nearMeas w (measurable_pi_apply 0) ((dotMeas s).comp (dropMeas 1)).neg)
    (fun _ => nearBounds ..)

theorem workPay (w : ℝ) (hw : 0 < w) (s : Word) : Pay (work w s) :=
  (triggerPay w s).mul ((energyPay w hw s).comp (dropMeas 1))

theorem workAvg (w : ℝ) (hw : 0 < w) (s : Word) (u h : Hist) :
    avg (s.length+1) u h (work w s) ≤ fee w (u 0) * costWord w s (dropH 1 u) := by
  have e := energyPay w hw s
  have b (z : Hist) : innerMark (u 0) (work w s) z ≤ fee w (u 0) * energy w s z := by
    have q : (∫ y, near w y (-dot s z) ∂(marks (u 0)).law) ≤ fee w (u 0) := by
      simpa using smallBall w hw (u 0) 1 0 (by decide) 0 (-dot s z)
    have eq (y : ℝ) : work w s (push y z) = near w y (-dot s z) * energy w s z := by
      simp [work,trigger,push]
    unfold innerMark
    simp_rw [eq,integral_mul_const]
    exact mul_le_mul_of_nonneg_right q (e.nn _)
  rw [avg]
  apply (avgMono _ _ _ (innerPay (workPay w hw s) _)
    ((Pay.const (feeNN hw _)).mul e) b).trans
  rw [avgMul]
  exact mul_le_mul_of_nonneg_left (energyAvg w hw s _ _) (feeNN hw _)
end
end CapHistory
#print axioms CapHistory.energyAvg
#print axioms CapHistory.workAvg
