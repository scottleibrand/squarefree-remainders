import BoxDouble
import Mathlib.Order.ConditionallyCompleteLattice.Finset

namespace Protected
open Real Finset Filter
open scoped Topology
noncomputable section

def seedSet : Finset ℕ := {2,3,4,6,12}
def seedPhase (d : ℕ) :=
  if d = 4 then 1 else if d = 6 then 5 else if d = 12 then 7 else 0

lemma seed : Minimal seedSet seedPhase := by
  apply from_only
  · intro d h
    simp [seedSet] at h
    omega
  · intro n
    suffices ∀ i < 12, ∃ d ∈ seedSet, i ≡ seedPhase d [MOD d] by
      obtain ⟨d,hd,g⟩ := this (n%12) (Nat.mod_lt n (by decide))
      have dv : d ∣ 12 := by
        simp [seedSet] at hd
        rcases hd with rfl|rfl|rfl|rfl|rfl <;> decide
      exact ⟨d,hd, ((Nat.mod_mod_of_dvd n dv).symm : n ≡ n%12 [MOD d]).trans g⟩
    decide
  intro d hd
  simp [seedSet] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl
  · exact ⟨2,by decide⟩
  · exact ⟨3,by decide⟩
  · exact ⟨1,by decide⟩
  · exact ⟨11,by decide⟩
  · exact ⟨7,by decide⟩

/-- h is zero-based, so this is the set of possible (h+1)-st values. -/
def levels (h : ℕ) : Set ℕ :=
  {m | ∃ S a, Minimal S a ∧ m ∈ S ∧ (S.filter (· < m)).card = h}

lemma levels_step {m h : ℕ} (hm : m ∈ levels h) : 2*m ∈ levels (h+1) := by
  obtain ⟨S,a,s,i,r⟩ := hm
  exact ⟨_,_,double s,mem_insert_of_mem (mem_image_of_mem (2*·) i),by rw [rank_double s i,r]⟩

theorem attain (h : ℕ) : 2^(h+1) ∈ levels h := by
  induction h with
  | zero => exact ⟨_,_,seed,by decide,by decide⟩
  | succ n ih =>
    rw [pow_succ' _ (n+1)]
    exact levels_step ih

theorem levels_bdd :
    ∃ C : ℝ, 0 < C ∧ ∀ h, ∀ m ∈ levels h, (m:ℝ) < C*2^h := by
  obtain ⟨C,c,t⟩ := jth
  refine ⟨C,c,fun h m hm => ?_⟩
  obtain ⟨S,a,s,i,r⟩ := hm
  rw [←r]
  exact t _ _ s m i

lemma levels_finite (h : ℕ) : (levels h).Finite := by
  obtain ⟨C,_,t⟩ := levels_bdd
  obtain ⟨N,hN⟩ := exists_nat_gt (C*2^h)
  exact (finite_toSet (range N)).subset (fun m hm => mem_range.mpr
    (Nat.cast_lt.mp ((t h m hm).trans hN)))

def maximum (h : ℕ) := sSup (levels h)

lemma maximum_mem (h : ℕ) : maximum h ∈ levels h :=
  Set.Nonempty.csSup_mem ⟨_,attain h⟩ (levels_finite h)

lemma le_maximum {m h : ℕ} (hm : m ∈ levels h) : m ≤ maximum h :=
  le_csSup (levels_finite h).bddAbove hm

def ratio (h : ℕ) : ℝ := maximum h / (2:ℝ)^h

lemma ratio_up : Monotone ratio := by
  refine monotone_nat_of_le_succ fun h => ?_
  have t : 2 * (maximum h:ℝ) ≤ maximum (h+1) := by
    exact_mod_cast le_maximum (levels_step (maximum_mem h))
  rw [ratio,ratio,pow_succ,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right t (show (0:ℝ) ≤ 2^h by positivity)]

theorem asymptotic : ∃ R : ℝ, 2 ≤ R ∧ Tendsto ratio atTop (𝓝 R) := by
  obtain ⟨C,_,up⟩ := levels_bdd
  have bd : BddAbove (Set.range ratio) := by
    use C
    rintro _ ⟨h,rfl⟩
    exact (div_le_iff₀ (by positivity : (0:ℝ) < 2^h)).mpr (up _ _ (maximum_mem h)).le
  refine ⟨⨆ n, ratio n,?_,tendsto_atTop_ciSup ratio_up bd⟩
  have low := le_maximum (attain 0)
  refine le_trans ?_ (le_ciSup bd 0)
  simp only [ratio,pow_zero,div_one]
  exact_mod_cast low

#print axioms attain
#print axioms asymptotic
end
end Protected
