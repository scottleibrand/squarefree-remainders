import SmoothCaps

namespace Protected.Moment
open Finset
open scoped Classical
noncomputable section

def addCoord (L : Law Point) (p : ℕ) (K : Point → Law ℕ) :=
  L.bind fun x => (K x).map (Function.update x p)

def limits (K : Point → Law ℕ) (p n : ℕ) (u : ℕ → ℝ) :=
  ∀ x b a, a < n → (K x).prob (fun r => r ≡ b [MOD p^a]) ≤ u a

lemma val_lt {d n : ℕ} (g : 1 < d ∧ d < n) (p : ℕ) : d.factorization p < n :=
  (Nat.factorization_lt p (by omega : d ≠ 0)).trans g.2

theorem step {n p : ℕ} {L : Law Point} {U : ℕ → ℕ → ℝ} {P : Finset ℕ}
    (bb : Bounds n U P L) (no : p ∉ P) (K : Point → Law ℕ)
    (lim : limits K p n (U p)) (anti : Antitone (U p)) (un : ∀ a, 0 ≤ U p a) :
    Bounds n U (insert p P) (addCoord L p K) := by
  intro k kp d a F w M sz nn mn hc
  let v := fun i => (d i).factorization p
  let W := fun i x => w i * flag (watch d a P i x)
  let J := fun i (_ : Point) r => r ≡ a i [MOD p^v i]
  let T := M^k * ∏ r ∈ P, cost (U r) k n
  have all (i) (hi : i ∈ F) : v i < n := val_lt (sz i hi) p
  have cap (b : ℕ) (_ : b ≤ n) :
      L.E (fun x => (∑ i ∈ cylinder F v b, W i x)^k) ≤ (b:ℝ)^k * T := by
    rw [show (b:ℝ)^k*T = ((b:ℝ)*M)^k * ∏ r ∈ P, cost (U r) k n by
      rw [mul_pow,mul_assoc]]
    apply bb k kp d a _ w _ _ _ (by positivity) (shrink hc b)
    · exact fun _ hi => sz _ (mem_filter.mp hi).1
    exact fun _ hi => nn _ (mem_filter.mp hi).1
  have h := layers L K F v W J
    (fun i hi x => mul_nonneg (nn i hi) (flag_nonneg _))
    (U p) anti (fun i hi x => lim x (a i) (v i) (all i hi)) kp n cap 0
    (fun j _ => un j)
  have eq : cylinder F v n = F := filter_true_of_mem all
  rw [eq,zero_mul,add_zero] at h
  rw [prod_insert no,mul_left_comm]
  refine le_trans ?_ h
  refine le_of_eq ?_
  change L.E (fun x => (K x).E (fun r =>
    (∑ i ∈ F, w i * flag (watch d a (insert p P) i (Function.update x p r)))^k)) = _
  simp_rw [watch_extend _ _ _ _ p _ _ no, ←flag_mul,←mul_assoc]
  rfl

#print axioms step
end
end Protected.Moment
