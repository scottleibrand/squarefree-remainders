import AtomThin

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

lemma miss_one (per : cycle D T) (no : ¬ Obstruction n) :
    1/(T:ℝ) ≤ model D T 1 n := by
  have h : ∀ p ∈ primes D, Allowed p := fun _ hp => (prime_mem.mp hp).1
  obtain ⟨i,_,miss⟩ := escape 1 h (fun cover => no ⟨primes D,h,cover⟩)
  have ok : passesAt (primes D) allIdx n (i%T) := by
    refine ⟨trivial,?_⟩
    intro p hp eq
    apply miss
    refine ⟨p,hp,?_⟩
    have e := (symbol_eq (h _ hp)).mpr
      (Nat.ModEq.of_dvd (div_period hp per) (Nat.mod_modEq i T))
    exact e.symm.trans eq
  rw [← score_eq,score,portion]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have mem : i%T ∈ range T := mem_range.mpr (Nat.mod_lt i per.1)
  exact (yes ok).symm.le.trans (single_le_sum (fun _ _ => nn _) mem)

lemma shrink_event (le : D ≤ B) (dp : 0 < D) (per : cycle B T) (k : ℕ) (ep : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      Branch.freq X (oddSet (shrinks D B T k)) ≤ 1/(D:ℝ) + ε := by
  have rep : repeatsAt (modulus B) (shrinks D B T k) := by
    have sub : primes D ⊆ primes B := fun _ h =>
      prime_mem.mpr ⟨(prime_mem.mp h).1,(prime_mem.mp h).2.trans le⟩
    have dv : modulus D ∣ modulus B := prod_dvd_prod_of_subset _ _ (fun p : ℕ => p^2) sub
    intro a b eq
    rw [shrinks,shrinks,Representation.periodic eq,Representation.periodic (eq.of_dvd dv)]
  filter_upwards [odd_error (Nat.coprime_two_left.mp (modulus_odd B)) rep ep] with X h
  have u := half_circle le dp per k
  rw [show (2:ℝ)/D = 2*(1/(D:ℝ)) by ring] at u
  linarith only [(abs_le.mp h).2,u]

def nearMiss (η : ℝ) (n : ℕ) := Odd n ∧ ¬Obstruction n ∧ actual 1 n ≤ η

theorem few_near (dp : 0 < D) (per : cycle D T) (ep : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      Branch.freq X (nearMiss (1/(T:ℝ)/4)) ≤ 1/(D:ℝ) + ε := by
  have tp := per.1
  have pos : 0 < 1/(T:ℝ)/48 := by positivity
  obtain ⟨J,bd⟩ := approx (by decide : 0 < 1) pos (half_pos ep)
  let B := max D J
  let U := (modulus B).totient
  have fine : cycle B U := common_cycle B
  have le : D ≤ B := le_max_left ..
  filter_upwards [bd B (le_max_right ..) U fine,shrink_event le dp fine 1 (half_pos ep)]
    with X u h
  have x : Branch.freq X (nearMiss (1/(T:ℝ)/4)) ≤
      Branch.freq X (oddSet (shrinks D B U 1)) +
      Branch.freq X (deviate B U 1 (1/(T:ℝ)/48)) := by
    apply freq_cover
    rintro n ⟨o,ok,small⟩
    have large := miss_one per ok
    rw [independent per (enlarge fine le)] at large
    by_cases hit : |actual 1 n - model B U 1 n| ≤ 12 * (1/(T:ℝ)/48)
    · exact Or.inl ⟨o,lt_of_lt_of_le (by positivity) large,by
        linarith only [large,(abs_le.mp hit).1,small]⟩
    exact Or.inr ⟨o,lt_of_not_ge hit⟩
  linarith only [u,h,x]

end
end LocalLaw
