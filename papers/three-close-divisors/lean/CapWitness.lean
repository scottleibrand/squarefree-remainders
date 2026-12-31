import CapDigits
import PowerUpper
open Finset Real
namespace CapWitness
noncomputable section

def pick (S : Finset ℕ) (f : ℕ → Bool) := S.filter (fun i => f i = true)
lemma sumPick (S : Finset ℕ) (f : ℕ → Bool) (y : ℕ → ℝ) :
    ∑ i ∈ pick S f, y i = ∑ i ∈ S, (f i).toNat * y i := by
  rw [pick,sum_filter]
  apply sum_congr rfl
  intro i _
  cases f i <;> simp

lemma separate {S : Finset ℕ} {f g : ℕ → Bool} {i : ℕ} (hi : i ∈ S) (h : f i ≠ g i) :
    pick S f ≠ pick S g := by
  intro e
  have m : i ∈ pick S f ↔ i ∈ pick S g := by rw [e]
  simp [pick,hi] at m
  exact h m

lemma subWord (S : Finset ℕ) (y : ℕ → ℝ) (s : ℕ → ℤ) (f g : ℕ → Bool)
    (h : ∀ i, s i = ((f i).toNat : ℤ) - (g i).toNat) :
    (∑ i ∈ S, (s i : ℝ)*y i) = (∑ i ∈ pick S f, y i) - ∑ i ∈ pick S g, y i := by
  rw [sumPick,sumPick,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [h,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,sub_mul]

/-- Two distinguished arrivals certify distinctness even if label sums coincide.
The digit hypotheses are imposed only on used indices. -/
theorem kill (S : Finset ℕ) (y : ℕ → ℝ) (s d : ℕ → ℤ) (w : ℝ)
    (digits : ∀ i ∈ S, s i ∈ ({-1,0,1} : Finset ℤ) ∧ d i ∈ Triple.digit (s i))
    (pair : ∃ i ∈ S, s i ≠ 0)
    (extension : ∃ j ∈ S, s j = 0 ∧ d j ≠ 0)
    (hs : |∑ i ∈ S, (s i : ℝ)*y i| < w/2)
    (hd : |∑ i ∈ S, (d i : ℝ)*y i| < w/2) :
    ¬ PowerBoxes.Free w S y := by
  classical
  let a := fun i => if i ∈ S then s i else (0:ℤ)
  let b := fun i => if i ∈ S then d i else (0:ℤ)
  have h (i) : ∃ x y z : Bool, a i = (x.toNat : ℤ)-y.toNat ∧ b i = (z.toNat : ℤ)-x.toNat := by
    apply (Triple.allowed _ _).mp
    by_cases hi : i ∈ S
    · simpa [a,b,hi] using digits i hi
    · simp [a,b,hi,Triple.digit]
  choose f g r eq using h
  obtain ⟨i,hi,u⟩ := pair
  obtain ⟨j,hj,v,m⟩ := extension
  have di : f i ≠ g i := by
    intro e
    have z := (eq i).1
    simp [a,hi,e] at z
    exact u z
  have dj : f j ≠ r j ∧ g j ≠ r j := by
    have z := eq j
    simp only [a,b,hj,ite_true,v] at z
    revert z
    cases f j <;> cases g j <;> cases r j <;> simp <;> omega
  have ea : (∑ i ∈ S, (s i : ℝ)*y i) = ∑ i ∈ S, (a i : ℝ)*y i :=
    sum_congr rfl fun i h => by simp [a,h]
  have eb : (∑ i ∈ S, (d i : ℝ)*y i) = ∑ i ∈ S, (b i : ℝ)*y i :=
    sum_congr rfl fun i h => by simp [b,h]
  rw [ea,subWord S y a f g (fun k => (eq k).1),abs_lt] at hs
  rw [eb,subWord S y b r f (fun k => (eq k).2),abs_lt] at hd
  intro free
  have h' := free (pick S f) (filter_subset _ _) (pick S g) (filter_subset _ _)
    (pick S r) (filter_subset _ _) (separate hi di) (separate hj dj.1) (separate hj dj.2)
  simp only [le_abs] at h'
  rcases h' with (h|h)|((h|h)|(h|h)) <;> linarith
end
end CapWitness
#print axioms CapWitness.kill
