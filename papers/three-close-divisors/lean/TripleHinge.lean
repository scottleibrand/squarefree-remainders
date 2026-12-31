import TripleAccept
import TripleProfile
namespace TripleCount
open Real TripleEntropy
noncomputable section

def hinge (v : ℝ) := 1-exp (-v⁻¹)
def bendIndex (v : ℝ) (K : ℕ) := ⌊(K:ℝ)/hinge v⌋₊

lemma hingeRange {v : ℝ} (hv : v ∈ Set.Ioo (1/log 3) 1) :
    4/7 < hinge v ∧ hinge v < 2/3 := by
  have g := gp0
  have vp : 0 < v := lt_trans (by positivity : 0 < 1/log 3) hv.1
  have a : 1 < v⁻¹ := by rw [←one_div,lt_div_iff₀ vp];linarith [hv.2]
  have b : v⁻¹ < log 3 := by rw [←one_div,div_lt_iff₀ vp];linarith [(div_lt_iff₀ g).mp hv.1]
  have m := exp_one_gt_d9.trans (exp_lt_exp.mpr a)
  have t := exp_lt_exp.mpr b
  rw [exp_log (by norm_num : 0 < (3:ℝ))] at t
  have w : 1/3 < exp (-v⁻¹) := by
    rw [exp_neg,←one_div (exp _),div_lt_div_iff₀ (by norm_num) (exp_pos _)]
    linarith
  have z : exp (-v⁻¹) < 3/7 := by
    rw [exp_neg,←one_div (exp _),div_lt_iff₀ (exp_pos _)]
    linarith
  unfold hinge
  constructor <;> linarith

theorem bendRound {v : ℝ} (hv : v ∈ Set.Ioo (1/log 3) 1) (K : ℕ) :
    bendIndex v K ≤ 2*K ∧ (K:ℝ) ≤ bendIndex v K * hinge v + 1 := by
  obtain ⟨l,u⟩ := hingeRange hv
  have q : 0 < hinge v := by linarith
  have a := (le_div_iff₀ q).mp (Nat.floor_le (div_nonneg (Nat.cast_nonneg K) q.le))
  have b := (div_lt_iff₀ q).mp (Nat.lt_floor_add_one ((K:ℝ)/hinge v))
  unfold bendIndex
  constructor
  · have z := mul_le_mul_of_nonneg_left l.le (Nat.cast_nonneg (α:=ℝ) ⌊(K:ℝ)/hinge v⌋₊)
    exact_mod_cast (show (⌊(K:ℝ)/hinge v⌋₊:ℝ) ≤ 2*K by linarith)
  · linarith

theorem chooseCurve {v B : ℝ} (hv : v ∈ Set.Ioo (1/log 3) 1) (b : 0 < B) :
    let p := hinge v
    0 < p ∧ p < 1 ∧ TripleEntropy.slope (TripleEntropy.penalty p) = v⁻¹ ∧
    0 ≤ TripleEntropy.penalty p ∧
    ∃ η > (0:ℝ), η*B ≤ (1-TripleEntropy.penalty p)*log (3/2) ∧ η*B ≤ 1/2 := by
  intro p
  obtain ⟨l,u⟩ := hingeRange hv
  change 4/7 < p at l
  change p < 2/3 at u
  have p0 : 0 < p := by linarith
  have p1 : p < 1 := by linarith
  have low := ((TripleEntropy.admissible p0 p1).mpr ⟨l.le,u.le⟩).1
  refine ⟨p0,p1,?_,low,?_⟩
  · rw [exact_slope p0 p1,show 1-p = exp (-v⁻¹) by unfold p hinge;ring,log_exp,neg_neg]
  · have hi : TripleEntropy.penalty p < 1 := by
      rw [TripleEntropy.penalty,div_lt_iff₀ cpos,one_mul,
        log_lt_log_iff (by have := sub_pos.mpr p1;positivity) (by norm_num),div_lt_iff₀ p0]
      linarith
    let M := (1-TripleEntropy.penalty p)*log (3/2)
    have mp : 0 < M := mul_pos (sub_pos.mpr hi) cpos
    refine ⟨min M (1/2)/B,by positivity,?_⟩
    rw [div_mul_cancel₀ _ b.ne']
    exact ⟨min_le_left _ _,min_le_right _ _⟩
end
end TripleCount
#print axioms TripleCount.bendRound
#print axioms TripleCount.chooseCurve
