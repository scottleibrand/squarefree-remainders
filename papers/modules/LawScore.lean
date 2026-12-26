import LawBase

/-! An exact split by a new prime. The discrepancy on the right
is evaluated on progressions with a smaller population. -/
namespace PairBound.Law
open Finset Real WeightedGap Correlation
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}

variable {S : Finset ℕ}

def slice (k p b t : ℕ) (S : Finset ℕ) := S.filter fun i => (b+i)%(p^k) = t

def total (k : ℕ) (f : Masks) (P : Finset ℕ) (b : ℕ) (S : Finset ℕ) (F : Test) :=
  ∑ i ∈ S, F (emit k f P (b+i))

def error (k : ℕ) (f : Masks) (P : Finset ℕ) (b N d : ℕ) (S : Finset ℕ) (F : Test) :=
  total k f P b S F - N/(d:ℝ)^k*ideal k f P F

lemma split_sum (b k p : ℕ) (f : Masks) (S : Finset ℕ) (Z : ℕ → ℕ → ℝ) :
    (∑ t ∈ f p, ∑ i ∈ slice k p b t S, Z i t) =
      ∑ i ∈ S, if (b+i)%(p^k) ∈ f p then Z i ((b+i)%(p^k)) else 0 := by
  simp only [slice,sum_filter]
  rw [sum_comm]
  simp only [sum_ite_eq]

lemma total_step (k b p : ℕ) (f : Masks) (P S : Finset ℕ) (F : Test) :
    total k f (insert p P) b S F = total k f P b S F +
      ∑ t ∈ f p, total k f P b (slice k p b t S) (change p t F) := by
  unfold total
  rw [split_sum b k p f S (fun i t => change p t F (emit k f P (b+i))),← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : (b+i)%(p^k) ∈ f p
  · simp [emit,filter_insert,h,change,put]
  simp [emit,filter_insert,h]

lemma error_step (k b N d : ℕ) (f : Masks) (S : Finset ℕ) (F : Test) (top : ∀ q ∈ P, q < p) :
    error k f (insert p P) b N d S F = error k f P b N d S F +
      ∑ t ∈ f p, error k f P b N (d*p) (slice k p b t S) (change p t F) := by
  unfold error
  rw [total_step,ideal_diff _ _ _ top,mul_add,mul_sum,sum_sub_distrib]
  have e (t : ℕ) : (N:ℝ)/(d:ℝ)^k*(ideal k f P (change p t F)/(p:ℝ)^k) =
      (N:ℝ)/(↑(d*p:ℕ):ℝ)^k*ideal k f P (change p t F) := by
    rw [Nat.cast_mul,mul_pow]
    ring
  simp only [e];ring

lemma refine (hp : Nat.Coprime (d^k) (p^k)) (lt : t < p^k) (b N z : ℕ) :
    ∃ a, slice k p b t (ap b N (d^k) z) = ap b N ((d*p)^k) a := by
  obtain ⟨a,ha⟩ := Translate.ap_refine (z:=z) (r:=t) hp
  refine ⟨a,?_⟩
  ext i
  simp only [slice,ap,mem_filter,mul_pow,← ha,and_assoc]
  simp only [Nat.ModEq,Nat.mod_eq_of_lt lt]

end
end PairBound.Law
