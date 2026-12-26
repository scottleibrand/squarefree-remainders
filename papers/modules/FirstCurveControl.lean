import FirstCurveApprox

/-! Uniform transfer to actual prefixes with the same limiting penalty
as for a complete block. -/
namespace FirstCurve
open Finset Filter Representation Spread PowerStatement PrefixStatement
open ScreenStatement DyadicStatement
open NoHit (blank raw frequency)
open ZeroStatement (lateModel earlyModel loss)
open FirstCurveStatement
open scoped Topology Classical
noncomputable section

variable {B C T h k r w j m u N H L M : ℕ} {a b z v ε δ : ℝ}


def controlled (B T r : ℕ) (ε : ℝ) (h : ℕ) :=
  ∀ w m u N : ℕ, h = w+(r+1)*T → m ≤ count T r →
    (m = count T r → u = 0) → u ≤ 2^w →
    2^h ≤ N → N + (m*2^w+u) = 2^(h+1) →
    bridge B T r m u w ≤ (N:ℝ) * (firstN (noOmission r) N + ε) ∧
    (N:ℝ) * (firstN (noOmission r) N - loss B - ε) ≤ bridge B T r m u w

lemma control (low : 2 ≤ B) (cy : cycle B T) (ep : 0 < ε)
    (br : NoHit.bracketed r a b)
    (lim : Tendsto (fun h : ℕ => firstN (noOmission r) (2^h)) atTop (𝓝 b)) :
    ∀ᶠ h in atTop, controlled B T r ε h := by
  filter_upwards [uniform low cy (half_pos ep) br lim,
    NoHit.powDecay (2*error B T r) (half_pos ep)] with h bound sm
  intro w m u N e le fit last start stop
  rw [pow_succ] at stop
  let k := N-2^h
  have eq : N = 2^h+k := (Nat.add_sub_of_le start).symm
  have endp : m*2^w+u+k = 2^h := by omega
  have s := bound k (by omega)
  have c := abs_le.mp (model_cut cy e le fit last endp)
  have p : 0 ≤ (k:ℝ)*ε := by positivity
  rw [div_lt_iff₀ (by positivity)] at sm
  rw [eq,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
  constructor <;> linarith only [c.1,c.2,s.1,s.2,p,sm]

lemma endpoints (ctl : controlled B T r ε h) (e : h = w+(r+1)*T)
    (le : m ≤ count T r) (fit : m = count T r → u = 0) (last : u ≤ 2^w)
    (start : 2^h ≤ N) (stop : N + (m*2^w+u) = 2^(h+1)) :
    lateModel B T r - ε ≤ firstN (noOmission r) N ∧
      firstN (noOmission r) N ≤ peak B T r + loss B + ε := by
  have np : (0:ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) start)
  obtain ⟨l,u⟩ := ctl _ _ _ _ e le fit last start stop
  obtain ⟨x,y⟩ := bridge_range e le fit last stop B
  constructor
  · linarith only [le_of_mul_le_mul_left (x.trans l) np]
  linarith only [le_of_mul_le_mul_left (u.trans y) np]

lemma span
    (ev : ∀ᶠ h in atTop, controlled B T r ε h) :
    ∀ᶠ N in atTop, lateModel B T r - ε ≤ firstN (noOmission r) N ∧
      firstN (noOmission r) N ≤ peak B T r + loss B + ε := by
  obtain ⟨L,bound⟩ := eventually_atTop.mp ev
  filter_upwards [eventually_ge_atTop (2^(L+(r+1)*T))] with N lb
  let h := Nat.log 2 N
  have np : 0 < N := lt_of_lt_of_le (by positivity) lb
  have big : L+(r+1)*T ≤ h := Nat.le_log_of_pow_le (by decide) lb
  have start : 2^h ≤ N := Nat.pow_log_le_self 2 np.ne'
  have fin : N < 2^(h+1) := Nat.lt_pow_succ_log_self (by decide) _
  let w := h-(r+1)*T
  let R := 2^(h+1)-N
  let m := R/2^w
  let u := R%2^w
  have e : h=w+(r+1)*T := (Nat.sub_add_cancel (by omega)).symm
  have last : u < 2^w := Nat.mod_lt _ (by positivity)
  have stop : N+(m*2^w+u) = 2^(h+1) := by rw [Nat.div_add_mod'];exact Nat.add_sub_of_le fin.le
  have size : m*2^w +u ≤ count T r * 2^w := by
    rw [count,← pow_add,Nat.add_comm _ w,← e]
    rw [pow_succ] at stop
    omega
  have le : m ≤ count T r :=
    Nat.le_of_mul_le_mul_right ((Nat.le_add_right _ _).trans size) (by positivity)
  exact endpoints (bound h (by omega)) e le (by intro id;rw [id] at size;omega)
    last.le start stop

#print axioms control
#print axioms span

end
end FirstCurve
