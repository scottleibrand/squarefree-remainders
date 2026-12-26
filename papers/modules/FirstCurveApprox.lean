import FirstCurveGrid

/-! Scaled counts permit whole-block estimates for both ends of a cut.
The previous full prefix contributes at the finite model rate. -/
namespace FirstCurve
open Finset Filter Representation Spread PowerStatement PrefixStatement
open ScreenStatement DyadicStatement
open NoHit (blank raw frequency)
open ZeroStatement (lateModel earlyModel loss)
open FirstCurveStatement
open scoped Topology Classical
noncomputable section

variable {B C T h k r w j m u N H L M : ℕ} {a b z v ε δ : ℝ}

open Stopping (cut)

lemma whole (cy : cycle B T) (e : h = w+(r+1)*T) :
    |(∑ i ∈ range (2^h), localFlag B r h i) -
      (2:ℝ)^h * lateModel B T r| ≤ error B T r := by
  have a := rest_cost cy e (le_refl (count T r)) (fun _ => rfl) (Nat.zero_le (2^w))
  rw [Nat.add_zero,Nat.cast_zero,zero_mul,add_zero,rate_total,← mul_assoc,
    ← split_size e] at a
  have z : count T r * 2^w = 2^h := by rw [count,e,add_comm w,pow_add]
  rwa [z] at a

lemma model_cut (cy : cycle B T) (e : h = w+(r+1)*T)
    (le : m ≤ count T r) (fit : m = count T r → u = 0) (last : u ≤ 2^w)
    (endp : m*2^w+u+k = 2^h) :
    |(2:ℝ)^h * lateModel B T r + cut h k (blank B h (h-r)) -
      bridge B T r m u w| ≤ 2*error B T r := by
  have total : (∑ i ∈ range (2^h), localFlag B r h i) =
      (∑ i ∈ range (m*2^w+u), localFlag B r h i) + cut h k (blank B h (h-r)) := by
    rw [cut,show 2^h-k=m*2^w+u by omega]
    conv => lhs;arg 1;arg 1;rw [← endp]
    rw [sum_range_add]
    rfl
  have a := abs_le.mp (whole cy e)
  have b := abs_le.mp (rest_cost cy e le fit last)
  rw [total,split_size e] at a
  rw [bridge,mass,abs_le,split_size e]
  constructor <;> linarith only [a.1,a.2,b.1,b.2]

lemma uniform (low : 2 ≤ B) (cy : cycle B T) (ep : 0 < ε)
    (br : NoHit.bracketed r a b)
    (lim : Tendsto (fun h : ℕ => firstN (noOmission r) (2^h)) atTop (𝓝 b)) :
    ∀ᶠ h in atTop, ∀ k, k ≤ 2^h →
      let z := (2:ℝ)^h * lateModel B T r + cut h k (blank B h (h-r))
      let val := ((2:ℝ)^h+k) * firstN (noOmission r) (2^h+k)
      z - ε*2^h ≤ val ∧ val ≤ z + (2^h+(k:ℝ)) * loss B + ε*2^h := by
  have half := half_pos ep
  have sm := br B T low cy
  filter_upwards [transfer_cut low r half,Metric.tendsto_nhds.mp lim _ half] with h v p k len
  obtain ⟨l,u⟩ := v k len
  rw [Real.dist_eq,abs_lt] at p
  dsimp only
  rw [Stopping.append _ len,mul_div_cancel₀ _ (by positivity : (2:ℝ)^h+k ≠ 0)]
  have left := mul_le_mul_of_nonneg_left (sm.2.2.1.trans
    (show b ≤ firstN (noOmission r) (2^h) + ε/2 by linarith only [p.1]))
    (show 0 ≤ (2:ℝ)^h by positivity)
  have right := mul_le_mul_of_nonneg_left
    (show firstN (noOmission r) (2^h) ≤ lateModel B T r + loss B + ε/2 by
      linarith only [p.2,sm.2.2.2]) (show 0 ≤ (2:ℝ)^h by positivity)
  have pos : 0 < ε*2^h := by positivity
  constructor <;> linarith only [left,right,l,u,pos]

#print axioms model_cut
#print axioms uniform

end
end FirstCurve
