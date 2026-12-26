import RepresentationScale

namespace Representation
open Finset Real Filter Spread Spread.Binary ShiftGap ShiftGap.Rankin ShiftGap.Orders PairBound
open scoped Classical
noncomputable section
variable {q r m k j B D L n a b R T X : ℕ} {δ η ε C : ℝ} {S : Finset ℕ} {w : List ℕ}

/-! Trim the exponent interval to leave room below n and to have
an integer number of complete periods. -/

def cutLength (m T a : ℕ) := T*((a-(m+2))/T)

lemma cut_lower (tp : 0 < T) (m a : ℕ) : a < cutLength m T a + (m+2) + T := by
  have h := Nat.div_add_mod (a-(m+2)) T
  have r := Nat.mod_lt (a-(m+2)) tp
  unfold cutLength
  omega

lemma cut_small (m T a : ℕ) : cutLength m T a ≤ a :=
  (Nat.mul_div_le _ _).trans (Nat.sub_le ..)

structure Ready (m T R a : ℕ) (δ : ℝ) : Prop where
  high : m+2 ≤ a
  twice : a+1 ≤ 2*cutLength m T a
  big : 2^(2*R) ≤ cutLength m T a
  trim : ((m+1:ℕ):ℝ)*((a:ℝ)-cutLength m T a) ≤ δ*a
  collisions : ((m+1:ℕ):ℝ)^2 ≤ δ*cutLength m T a

theorem eventually_ready (tp : 0 < T) (dp : 0 < δ) (m R : ℕ) :
    ∀ᶠ a : ℕ in atTop, Ready m T R a δ := by
  let K := m+2+T
  let d := ((m+1:ℕ):ℝ)
  have dp' : 0 ≤ d := by unfold d;positivity
  have grew := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop ((d*K + 2*d^2)/δ))
  filter_upwards [eventually_ge_atTop (2*K + 2^(2*R) + 1),grew] with a ha enough
  have lower := cut_lower tp m a
  have nonneg := Nat.zero_le ((2:ℕ)^(2*R))
  have twice : a+1 ≤ 2*cutLength m T a := by unfold K at ha;omega
  have b := (div_le_iff₀ dp).mp enough
  have u : (a:ℝ)-cutLength m T a ≤ K := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show a ≤ K + cutLength m T a by unfold K;omega)
  have v : (a:ℝ) ≤ 2*cutLength m T a := by
    exact_mod_cast (show a ≤ 2*cutLength m T a by omega)
  refine ⟨by unfold K at ha;omega,twice,by unfold K at ha;omega,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left u dp').trans (by nlinarith)
  change d^2 ≤ _
  linarith [mul_le_mul_of_nonneg_left v dp.le,mul_nonneg dp' (Nat.cast_nonneg K)]

lemma room_for_all (np : 0 < n) (ready : Ready m T R (Nat.log 2 n) δ) :
    Window m (cutLength m T (Nat.log 2 n)) n := by
  let H := Nat.log 2 n
  let L := cutLength m T H
  have high : m+2 ≤ H := ready.high
  have le : m+2+L ≤ H := by
    have s : L ≤ H-(m+2) := Nat.mul_div_le ..
    omega
  have pre : m+1 < 2^(m+2) :=
    (Nat.lt_succ_self _).trans (Nat.lt_two_pow_self (n:=m+2))
  constructor
  · refine (Nat.mul_lt_mul_of_pos_right pre (by positivity : 0 < (2:ℕ)^L)).trans_le ?_
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide) le).trans (Nat.pow_log_le_self 2 np.ne')
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans
    (Nat.pow_le_pow_right (by decide) ready.twice)

end
end Representation
