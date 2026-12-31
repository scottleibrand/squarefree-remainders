import JointWalk
namespace TripleCount
open TripleBend Real Filter AiryODE
noncomputable section

theorem airyPositive {v : ℝ} (h : RootRate v) : 0 < airyCost v := by
  have p := positiveCentre h
  apply mul_pos p
  refine intervalIntegral.integral_pos h.cut.1 (curveCont p).continuousOn
    (fun _ _ => curveNN _ _) ⟨3/2,⟨le_rfl,h.cut.1.le⟩,?_⟩
  have a := Shape.slopePos (3/2)
  have b := bendPos (3/2)
  rw [priceProduct h,←crossPrice h]
  exact Smoothing.energy_pos (by positivity) (by positivity)

theorem coefficients {v : ℝ} (h : RootRate v) :
    0 < leadingCost v ∧ leadingCost v < 1/400 ∧ 0 < airyCost v ∧
      0 < polynomial v ∧ polynomial v < 5/6 :=
  ⟨leadingPositive h, leadingSmall h.pos h.eq, airyPositive h, powerPos h,
    sub_lt_self _ (half_pos (sub_pos.mpr h.range.1))⟩

namespace Endpoint
def time (x : ℝ) := log (log x)
def fee (v t : ℝ) := leadingCost v * t + airyCost v * root3 t + polynomial v * log t
def target (v x : ℝ) := log x - fee v (time x)
def loss (v : ℝ) := 1 + leadingCost v + airyCost v + polynomial v

theorem targetNat (v : ℝ) (n : ℕ) :
    target v n = log n - price (leadingCost v) (airyCost v) (polynomial v) n := by
  simp only [target,fee,time,price,L,T,root3,one_div,Nat.cast_ofNat]

lemma logStep {x y : ℝ} (p : 1 ≤ x) (l : x ≤ y) (d : y ≤ x+1) :
    log x ≤ log y ∧ log y ≤ log x+1 := by
  have a := zero_lt_one.trans_le p
  have b := a.trans_le l
  refine ⟨log_le_log a l,?_⟩
  have q := log_le_log b (show y ≤ x*2 by linarith)
  rw [log_mul a.ne' (by norm_num)] at q
  linarith only [q,log_two_lt_d9]

lemma rootStep {x y : ℝ} (p : 1 ≤ x) (l : x ≤ y) (d : y ≤ x+1) :
    root3 x ≤ root3 y ∧ root3 y ≤ root3 x+1 := by
  have a := zero_le_one.trans p
  have b := a.trans l
  have w := cubeCompare b a
  rw [abs_of_nonpos (sub_nonpos.mpr l)] at w
  have h := rootMono a l
  have k : 1 ≤ root3 y := by
    have f := rootMono zero_le_one (p.trans l)
    simpa [root3] using f
  exact ⟨h, by linarith only [w,d,le_mul_of_one_le_left (sub_nonneg.mpr h) (one_le_pow₀ k (n:=2))]⟩

theorem floorCost {v : ℝ} (h : RootRate v) :
    ∀ᶠ x : ℝ in atTop,
      log (T ⌊x⌋₊) ≤ log (time x) ∧ |target v x - target v ⌊x⌋₊| ≤ loss v := by
  have f : Tendsto (fun x : ℝ => ⌊x⌋₊) atTop atTop := tendsto_nat_floor_atTop
  filter_upwards [eventually_ge_atTop (0:ℝ), f.eventually (eventually_ge_atTop 1),
    (logLimit.comp f).eventually (eventually_ge_atTop 1),
    (tLimit.comp f).eventually (eventually_ge_atTop 1)] with x px n s u
  let k := (⌊x⌋₊:ℝ)
  have kn : 1 ≤ k := by unfold k;exact_mod_cast n
  have r := logStep kn (Nat.floor_le px) (Nat.lt_floor_add_one x).le
  have t := logStep (show 1 ≤ log k from s) r.1 r.2
  have g : 1 ≤ log (log k) := u
  have m := logStep g t.1 t.2
  have d := rootStep g t.1 t.2
  have z {p a b : ℝ} (hp : 0 < p) (w : a ≤ b ∧ b ≤ a+1) :
      p*a ≤ p*b ∧ p*b ≤ p*a + p :=
    ⟨mul_le_mul_of_nonneg_left w.1 hp.le,by linarith only [mul_le_mul_of_nonneg_left w.2 hp.le]⟩
  have i := z (leadingPositive h) t
  have j := z (airyPositive h) d
  have b := z (show 0 < polynomial v from powerPos h) m
  refine ⟨m.1,?_⟩
  change |target v x - target v k| ≤ loss v
  unfold target loss fee time
  rw [abs_le]
  constructor <;> linarith only [i.1,i.2,j.1,j.2,b.1,b.2,r.1,r.2]

end Endpoint
end
end TripleCount
#print axioms TripleCount.coefficients
#print axioms TripleCount.Endpoint.floorCost
