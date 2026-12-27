import DefectCount
import DefectPowers
import CoverTail
import FibreQuestion

namespace Defect
open Finset Real Filter
open scoped Classical
noncomputable section
variable {B R n m p : ℕ} {J U S P : Finset ℕ} {Z Y σ ε : ℝ}
open ShiftGap
variable {X η κ C : ℝ} {L H i : ℕ}

def powers (H : ℕ) := (range H).image fun i => 2^(1+i)
def small (X η : ℝ) (H n : ℕ) :=
  (eligible (pool X η) (powers H) n).filter (fun p => 2 < p)
def successes (n L : ℕ) := (range L).filter fun i => Squarefree (n - 2^(1+i))

lemma good (X η : ℝ) (H n : ℕ) : Envelope.Good (small X η H n) := by
  intro p h
  obtain ⟨t,b⟩ := mem_filter.mp h
  exact ⟨(pool_iff.mp (mem_filter.mp t).1).1,b⟩

lemma gap_square (odd : Odd n) (pos : 2^(1+i) < n)
    (no : ¬ Squarefree (n-2^(1+i))) :
    ∃ p, Allowed p ∧ Hit p n (1+i) ∧ p^2 ∣ n-2^(1+i) := by
  rw [Nat.squarefree_iff_prime_squarefree] at no
  push Not at no
  obtain ⟨p,pr,dv⟩ := no
  have high : 2 < p := by
    by_contra! le
    have q := (dvd_mul_right p p).trans dv
    rw [le_antisymm le pr.two_le] at q
    have ev : Even ((2:ℕ)^(1+i)) := Even.pow_of_ne_zero even_two (by omega)
    have := Nat.odd_iff.mp (Nat.Odd.sub_even pos.le odd ev)
    omega
  rw [←sq] at dv
  exact ⟨p,⟨pr,high⟩,(Nat.modEq_iff_dvd' pos.le).mpr dv,dv⟩

lemma loss_each (odd : Odd n) (nx : (n:ℝ) ≤ X) (ep : 0 < η) (lh : L ≤ H)
    (legal : 2^L < n) (hi : i ∈ Envelope.left (small X η H n) n L) :
    i ∈ successes n L ∨ deep n (1+i) η := by
  obtain ⟨a,miss⟩ := Envelope.left_mem.mp hi
  have lt := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (show 1+i ≤ L by omega)) legal
  by_cases sf : Squarefree (n-2^(1+i))
  · exact Or.inl (mem_filter.mpr ⟨mem_range.mpr a,sf⟩)
  obtain ⟨p,pr,hit,fac⟩ := gap_square odd lt sf
  have out : X^η < p := by
    by_contra! b
    have mem : 2^(1+i) ∈ powers H := mem_image.mpr ⟨i,mem_range.mpr (a.trans_le lh),rfl⟩
    exact miss p (mem_filter.mpr
      ⟨mem_filter.mpr ⟨pool_iff.mpr ⟨pr.1,b⟩,2^(1+i),mem,hit.symm⟩,pr.2⟩) hit
  exact Or.inr ⟨lt,p,fac,(rpow_le_rpow (by positivity) nx ep.le).trans out.le⟩

#print axioms loss_each
end
end Defect
