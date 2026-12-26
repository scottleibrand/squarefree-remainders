import FarRuns
import Rotate

/-! Explicit uniform draws and reindexing by a unit in the independent model. -/
namespace PairBound.Law.Far
open Finset Real WeightedGap Correlation Filter
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}
variable {R j q r n n' a c i w l : ℕ} {S H : Finset ℕ}

def draw (f : Masks) (p t : ℕ) (S : Record) : Record :=
  if t ∈ f p then insert (p,t) S else S

lemma full (pr : p.Prime) (v : f p ⊆ range (p^2)) (top : ∀ q ∈ P, q < p) (F : Test) :
    ideal 2 f (insert p P) F =
    (∑ t ∈ range (p^2), ideal 2 f P (fun s => F (draw f p t s)))/(p:ℝ)^2 := by
  let z := ideal 2 f P F
  let h (t) := ideal 2 f P (fun s => F (draw f p t s))
  have eq : ∑ t ∈ f p, ideal 2 f P (change p t F) = ∑ t ∈ range (p^2), (h t-z) := by
    rw [← sum_subset v]
    · apply sum_congr rfl
      intro t ht
      rw [change,ideal_sub]
      simp [z,h,draw,ht]
      rfl
    intro t _ out
    simp [h,z,draw,out]
  rw [ideal_diff _ _ _ top,← sum_div,eq,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,
    Nat.cast_pow]
  have pos := pr.pos
  change z + (_ - _)/_ = (∑ t ∈ range (p^2), h t)/(p:ℝ)^2
  field_simp
  ring

lemma mul_sum (c : ℕ) (cop : c.Coprime m) (F : ℕ → ℝ) :
    ∑ t ∈ range m, F t = ∑ t ∈ range m, F (c*t%m) := by
  by_cases mp : m = 0
  · simp [mp]
  let g (t : ℕ) := c*t%m
  have hj : Set.InjOn g ↑(range m) := by
    intro i hi j hj e
    have v : i ≡ j [MOD m] := Nat.ModEq.cancel_left_of_coprime cop.symm
      (show c*i ≡ c*j [MOD m] from e)
    exact v.eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
  have h : (range m).image g = range m := eq_of_subset_of_card_le
    (image_subset_iff.mpr fun _ _ => mem_range.mpr (Nat.mod_lt _ (by omega))) (card_image_of_injOn hj).ge
  exact (congrArg (fun S => ∑ t ∈ S, F t) h.symm).trans (sum_image hj)

lemma mark {W : Record} (ha : a ∈ H) (lt : t < p^2) :
    (q,a%(q^2)) ∈ draw (mask 1 H) p t W ↔
    (q,a%(q^2)) ∈ W ∨ q=p ∧ a ≡ t [MOD p^2] := by
  have eq : a ≡ t [MOD p^2] ↔ a%(p^2) = t := by
    rw [Nat.ModEq,Nat.mod_eq_of_lt lt]
  rw [eq]
  by_cases g : t ∈ mask 1 H p
  · simp only [draw,ite_eq_left g,mem_insert,Prod.mk.injEq]
    by_cases h : q=p <;> simp [h,or_comm]
  have ne : a%(p^2) ≠ t := fun e => g (mem_image.mpr ⟨a,ha,by rwa [one_mul]⟩)
  simp [draw,g,ne]

end
end PairBound.Law.Far
