import SmoothBill

namespace Protected.Moment
open Finset
open scoped Classical
noncomputable section
variable {d a : ℕ → ℕ} {F : Finset ℕ} {p n k : ℕ} {D : Law ℕ}

def gap (d a : ℕ → ℕ) (F P : Finset ℕ) (x : Point) :=
  ∀ i ∈ F, (d i).primeFactors ⊆ P → ¬watch d a P i x

def safe (d a : ℕ → ℕ) (F : Finset ℕ) (p : ℕ) (x : Point) (r : ℕ) :=
  ∀ i ∈ band d F p, ¬(watch d a (past p) i x ∧ r ≡ a i [MOD p^((d i).factorization p)])

def ask (d a : ℕ → ℕ) (F : Finset ℕ) (p : ℕ) (x : Point) :=
  ∑ i ∈ band d F p, unit d p i * flag (watch d a (past p) i x)

lemma escape {x : Point} {r : ℕ} (h : gap d a F (past p) x) (s : safe d a F p x r) :
    gap d a F (insert p (past p)) (Function.update x p r) := by
  intro i hi sub g
  have w := (watch_extend _ _ _ _ _ _ _ (by simp : p ∉ past p)).mp g
  by_cases e : p ∈ (d i).primeFactors
  · exact s i (mem_filter.mpr ⟨hi,e,sub⟩) w
  exact h i hi (fun q hq => (mem_insert.mp (sub hq)).resolve_left
    (fun eq => e (eq ▸ hq))) w.1

theorem safety (size : ∀ i ∈ F, 1 < d i ∧ d i < n) (even : EvenLaw p n D) (x : Point) :
    1 - ask d a F p x ≤ D.prob (safe d a F p x) := by
  apply D.avoid _ (band d F p)
    (fun i r => watch d a (past p) i x ∧ r ≡ a i [MOD p^((d i).factorization p)])
    (fun _ => True) _ (by simpa [Law.prob] using even.1) _ (fun _ _ s => s)
  intro i hi
  by_cases w : watch d a (past p) i x
  · simp only [w,true_and,flag_yes,mul_one]
    exact even.2 _ _ (val_lt (size i (mem_filter.mp hi).1) p)
  simp [w,Law.prob,flag]

lemma boosted {Y : Type} (L : Law Y) (P : Y → Prop)
    (k : ℕ) {u : ℝ} (nn : 0 ≤ u) (h : 1 - u ≤ L.prob P) :
    1 - (2*u)^k ≤ (L.boost P).prob P := by
  by_cases g : 1/2 ≤ L.prob P
  · rw [L.boost_ok,L.boost_one,Law.liftRate,ite_eq_left g,
      inv_mul_cancel₀ (by linarith : L.prob P ≠ 0)]
    exact sub_le_self _ (by positivity)
  have one := one_le_pow₀ (by linarith : 1 ≤ 2*u) (n := k)
  exact (sub_nonpos.mpr one).trans (Law.prob_nn ..)

theorem keep (size : ∀ i ∈ F, 1 < d i ∧ d i < n) (even : EvenLaw p n D) (x : Point) (k : ℕ) :
    flag (gap d a F (past p) x) - 2^k * ask d a F p x ^ k ≤
      ((D.boost (safe d a F p x)).map (Function.update x p)).prob (gap d a F (insert p (past p))) := by
  have nn : 0 ≤ ask d a F p x := sum_nonneg fun _ _ => mul_nonneg (raw_nn ..) (flag_nonneg _)
  by_cases h : gap d a F (past p) x
  · rw [flag_yes h,←mul_pow]
    exact (boosted D (safe d a F p x) k nn (safety size even x)).trans
      ((D.boost _).prob_mono (Q := fun r => gap d a F (insert p (past p)) (Function.update x p r))
        (fun _ s => escape h s))
  rw [flag_no h]
  exact (sub_nonpos.mpr (by positivity)).trans (Law.prob_nn ..)

#print axioms keep
end
end Protected.Moment
