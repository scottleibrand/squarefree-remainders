import SmoothStep

namespace Protected.Moment
open Finset
open scoped Classical
noncomputable section

def raw (p a : ℕ) := (p:ℝ)⁻¹^a
def rate (y p a : ℕ) : ℝ := if a = 0 then 1 else (if p < y then 1 else 2) * raw p a

lemma raw_nn (p a) : 0 ≤ raw p a := by unfold raw; positivity
lemma rate_nn (y p a) : 0 ≤ rate y p a := by
  unfold rate
  split
  · norm_num
  exact mul_nonneg (by split <;> norm_num) (raw_nn ..)

lemma rate_anti (y : ℕ) {p} (hp : Nat.Prime p) : Antitone (rate y p) := by
  have p2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have pp : (0:ℝ) < p := by linarith
  have sq : (p:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine antitone_nat_of_succ_le fun a => ?_
  cases a with
  | zero =>
    simp only [rate,Nat.succ_ne_zero,↓reduceIte,raw,Nat.zero_add,pow_one]
    rw [←div_eq_mul_inv, div_le_iff₀ pp]
    split <;> linarith
  | succ a =>
    simp only [rate,Nat.succ_ne_zero,↓reduceIte,raw]
    refine mul_le_mul_of_nonneg_left ?_ (by split <;> norm_num)
    rw [pow_succ _ (a+1)]
    exact mul_le_of_le_one_right (by positivity) sq

def EvenLaw (p n : ℕ) (D : Law ℕ) :=
  D.E (fun _ => 1) = 1 ∧ ∀ b a, a < n → D.prob (fun r => r ≡ b [MOD p^a]) ≤ raw p a

theorem choose_even {p : ℕ} (hp : p.Prime) (n : ℕ) : ∃ D, EvenLaw p n D := by
  let A : Axis := ⟨fun _ => ∅, 0⟩
  obtain ⟨D,hD⟩ := axis_law (A := A) (p := p) (by simp [Legal,A,hp.pos]) n
  refine ⟨D,hD.1, fun b a h => ?_⟩
  simpa [mass,raw,A] using hD.2.2 a h.le b

lemma do_small {y p n : ℕ} (lt : p < y) {D : Law ℕ} (even : EvenLaw p n D) :
    limits (fun _ => D) p n (rate y p) := by
  intro _ b a h
  have g := even.2 b a h
  cases a <;> simpa [rate,lt,raw] using g

lemma do_large {y p n : ℕ} (ge : y ≤ p) {D : Law ℕ} (even : EvenLaw p n D)
    (G : Point → ℕ → Prop) :
    limits (fun x => D.boost (G x)) p n (rate y p) := by
  intro x b a h
  unfold rate
  split
  · exact D.boost_max (G x) _
  rw [ite_eq_right ge.not_gt]
  exact (D.boost_upper (G x) _).trans (mul_le_mul_of_nonneg_left (even.2 b a h) (by norm_num))

theorem start (n y : ℕ) : ∃ L, Bounds n (rate y) (past y) L ∧ L.E (fun _ => 1) = 1 := by
  suffices ∀ b ≤ y, ∃ L, Bounds n (rate y) (past b) L ∧ L.E (fun _ => 1) = 1 from
    this y le_rfl
  intro b
  induction b with
  | zero =>
    rw [show past 0 = ∅ by simp [past]]
    exact fun _ => ⟨_, initial n _,rfl⟩
  | succ p ih =>
    intro h
    obtain ⟨L,hL,h1⟩ := ih (by omega)
    by_cases hp : p.Prime
    · rw [past_new hp]
      obtain ⟨D,hD⟩ := choose_even hp n
      refine ⟨_,step hL (by simp : p ∉ past p) _ (do_small h hD) (rate_anti y hp)
        (rate_nn y p),?_⟩
      change L.E (fun _ => D.E (fun _ => 1)) = 1
      rw [hD.1,h1]
    rw [past_same hp]
    exact ⟨L,hL,h1⟩

#print axioms start
end
end Protected.Moment
