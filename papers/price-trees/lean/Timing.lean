import BlockBound

/-! Comparing two monotone schedules from samples at t,2t,...,Kt.
We charge any difference to one endpoint within one grid spacing. -/

namespace Ties
open Finset MeasureTheory
noncomputable section

lemma pulse_nonneg (a b : ℝ) {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    0 ≤ pulse a b x t := Set.indicator_nonneg (fun _ _ => hx) _

lemma pulse_bound (a b : ℝ) {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    pulse a b x t ≤ x := by
  by_cases e : t ∈ Set.Icc a b
  · simp [pulse,e]
  · simpa [pulse,e] using hx

variable {K : ℕ}

lemma next_sample {t u : ℝ} (ht : 0 < t) (hu : 0 < u) (h : u ≤ K*t) :
    ∃ k : Fin K, u ≤ clock k * t ∧ clock k * t ≤ u+t := by
  let j := ⌈u/t⌉₊
  have hj : j ≤ K := Nat.ceil_le.mpr ((div_le_iff₀ ht).mpr h)
  have hp : 0 < j := Nat.ceil_pos.mpr (div_pos hu ht)
  let k : Fin K := ⟨j-1,by omega⟩
  have e : clock k = (j : ℝ) := by
    unfold clock k
    simp only [Nat.cast_sub (show 1 ≤ j from hp),Nat.cast_one,sub_add_cancel]
  refine ⟨k,?_⟩
  rw [e]
  have x := Nat.le_ceil (u/t)
  have y : (j:ℝ) < u/t+1 := Nat.ceil_lt_add_one (div_pos hu ht).le
  refine ⟨(div_le_iff₀ ht).mp x,?_⟩
  have y' := (lt_div_iff₀ ht).mp (show (j:ℝ)-1 < u/t by linarith)
  linarith

variable {X : Type}

/-- Each split leaves the test once. Convention at zero is immaterial. -/
def Until (S : ℝ → Finset X) (A : X → ℝ) :=
  ∀ v u, 0 < u → (v ∈ S u ↔ u < A v)

def lateCost (Z : Finset X) (A : X → ℝ) (t u : ℝ) : ℝ :=
  ∑ v ∈ Z, pulse (A v - t) (A v) 3 u

lemma late_nonneg (Z : Finset X) (A : X → ℝ) (t u : ℝ) :
    0 ≤ lateCost Z A t u := sum_nonneg fun _ _ => pulse_nonneg _ _ (by norm_num) _

lemma late_area (Z : Finset X) (A : X → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (lateCost Z A t) ∧ ∫ u, lateCost Z A t u = Z.card * (3*t) := by
  have h (v : X) (_ : v ∈ Z) : Integrable (pulse (A v-t) (A v) 3) :=
    pulse_hasIntegral _ _ _
  refine ⟨integrable_finsetSum _ h,?_⟩
  unfold lateCost
  rw [integral_finsetSum _ h]
  trans ∑ _ ∈ Z, (3*t)
  · apply sum_congr rfl
    intro v _
    rw [pulse_area (by linarith)]
    ring
  · rw [sum_const,nsmul_eq_mul]

variable [DecidableEq X]

lemma one_exit {Z : Finset X} {A A' : X → ℝ} {S S' : ℝ → Finset X}
    (hs : Until S A) (hs' : Until S' A') {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    (ku : u ≤ K*t)
    (equal : ∀ k : Fin K, S (clock k*t) ∩ Z = S' (clock k*t) ∩ Z)
    (ne : ¬ S u ∩ Z ⊆ S' u ∩ Z) : 3 ≤ lateCost Z A t u := by
  obtain ⟨v,hv,hn⟩ := not_subset.mp ne
  obtain ⟨h1,hz⟩ := mem_inter.mp hv
  have a := (hs v u hu).mp h1
  have a' : A' v ≤ u := le_of_not_gt fun h => hn (mem_inter.mpr ⟨(hs' v u hu).mpr h,hz⟩)
  obtain ⟨k,hk,hk'⟩ := next_sample ht hu ku
  have kp := hu.trans_le hk
  have w : A v ≤ clock k*t := by
    by_contra! h
    have hM : v ∈ S' (clock k*t) ∩ Z := by
      rw [←equal k]
      exact mem_inter.mpr ⟨(hs v _ kp).mpr h,hz⟩
    have b := (hs' v _ kp).mp (mem_inter.mp hM).1
    linarith
  have hm : u ∈ Set.Icc (A v-t) (A v) := ⟨by linarith,a.le⟩
  calc
    _ = pulse (A v-t) (A v) 3 u := by simp [pulse,hm]
    _ ≤ _ := single_le_sum (f := fun i => pulse (A i-t) (A i) 3 u)
       (fun _ _ => pulse_nonneg _ _ (by norm_num) _) hz

lemma any_exit {Z : Finset X} {A A' : X → ℝ} {S S' : ℝ → Finset X}
    (hs : Until S A) (hs' : Until S' A') {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    (ku : u ≤ K*t)
    (equal : ∀ k : Fin K, S (clock k*t) ∩ Z = S' (clock k*t) ∩ Z)
    (ne : S u ∩ Z ≠ S' u ∩ Z) : 3 ≤ lateCost Z A t u + lateCost Z A' t u := by
  by_cases h : S u ∩ Z ⊆ S' u ∩ Z
  · have q := one_exit hs' hs ht hu ku (fun k => (equal k).symm)
      (fun e => ne (Subset.antisymm h e))
    exact q.trans (le_add_of_nonneg_left (late_nonneg _ _ _ _))
  · exact (one_exit hs hs' ht hu ku equal h).trans (le_add_of_nonneg_right (late_nonneg _ _ _ _))

#print axioms any_exit
#print axioms late_area
end
end Ties
