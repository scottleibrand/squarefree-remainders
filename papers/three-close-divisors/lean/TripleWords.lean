import TripleCount
import StefWords
namespace TripleCount
open Finset Real
open StefCount (gap logProd uniqueProducts divisorSubset)

def Free (w : ℝ) (S : Finset ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ U ⊆ S, ∀ V ⊆ S, ∀ W ⊆ S, U ≠ V → U ≠ W → V ≠ W →
    w ≤ |(∑ i ∈ U, f i) - ∑ i ∈ V, f i| ∨
    w ≤ |(∑ i ∈ U, f i) - ∑ i ∈ W, f i| ∨
    w ≤ |(∑ i ∈ V, f i) - ∑ i ∈ W, f i|

theorem squarefree {A : ℝ} (ha : 0 < A) (S : Finset ℕ)
    (pr : ∀ i ∈ S, Nat.Prime i) :
    Sparse A (∏ p ∈ S, p) ↔ Free (log A) S (fun p => log p) := by
  let n := ∏ p ∈ S, p
  have pos : 0 < n := prod_pos fun i hi => (pr i hi).pos
  constructor
  · intro h U hu V hv W hw uv uw vw
    have pu := fun i hi => pr i (hu hi)
    have pv := fun i hi => pr i (hv hi)
    have pw := fun i hi => pr i (hw hi)
    have a := mt (uniqueProducts U V pu pv) uv
    have b := mt (uniqueProducts U W pu pw) uw
    have c := mt (uniqueProducts V W pv pw) vw
    have du := prod_dvd_prod_of_subset U S (fun i => i) hu
    have dv := prod_dvd_prod_of_subset V S (fun i => i) hv
    have dw := prod_dvd_prod_of_subset W S (fun i => i) hw
    have far {x y z : ℕ} (dx : x ∣ n) (dy : y ∣ n) (dz : z ∣ n)
        (xy : x < y) (yz : y < z) : log A ≤ log z - log x :=
      (gap ha (Nat.pos_of_dvd_of_pos dx pos) (Nat.pos_of_dvd_of_pos dz pos)).mp
        (h x y z dx dy dz xy yz)
    rw [← logProd U pu, ← logProd V pv, ← logProd W pw]
    rcases lt_or_gt_of_ne a with e|e
    · rcases lt_or_gt_of_ne c with f|f
      · exact .inr (.inl (by rw [abs_sub_comm]; exact (far du dv dw e f).trans (le_abs_self _)))
      rcases lt_or_gt_of_ne b with g|g
      · exact .inl (by rw [abs_sub_comm]; exact (far du dw dv g f).trans (le_abs_self _))
      exact .inr (.inr ((far dw du dv g e).trans (le_abs_self _)))
    rcases lt_or_gt_of_ne b with f|f
    · exact .inr (.inr (by rw [abs_sub_comm]; exact (far dv du dw e f).trans (le_abs_self _)))
    rcases lt_or_gt_of_ne c with g|g
    · exact .inl ((far dv dw du g f).trans (le_abs_self _))
    exact .inr (.inl ((far dw dv du g e).trans (le_abs_self _)))
  · intro h d e f hd he hf de ef
    have pd := Nat.pos_of_dvd_of_pos hd pos
    have pe := pd.trans de
    have pf := pe.trans ef
    have a := Real.log_le_log (by exact_mod_cast pd : (0:ℝ) < d) (by exact_mod_cast de.le : (d:ℝ) ≤ e)
    have b := Real.log_le_log (by exact_mod_cast pe : (0:ℝ) < e) (by exact_mod_cast ef.le : (e:ℝ) ≤ f)
    apply (gap ha pd pf).mpr
    obtain ⟨U,hu,rfl⟩ := divisorSubset S pr d hd
    obtain ⟨V,hv,rfl⟩ := divisorSubset S pr e he
    obtain ⟨W,hw,rfl⟩ := divisorSubset S pr f hf
    have q := h U hu V hv W hw (by rintro rfl; omega) (by rintro rfl; omega) (by rintro rfl; omega)
    rw [← logProd U (fun i hi => pr i (hu hi)), ← logProd V (fun i hi => pr i (hv hi)),
      ← logProd W (fun i hi => pr i (hw hi))] at q
    rcases q with q|q|q <;> rcases le_abs.mp q with q|q <;> linarith

theorem perturb {w E : ℝ} {S : Finset ℕ} {f g : ℕ → ℝ}
    (h : Free w S f) (err : ∑ i ∈ S, |f i - g i| ≤ E) :
    Free (w - 2*E) S g := by
  have b (U : Finset ℕ) (hu : U ⊆ S) : |(∑ i ∈ U, f i) - ∑ i ∈ U, g i| ≤ E := by
    rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum_of_subset_of_nonneg hu
      (fun _ _ _ => abs_nonneg _)).trans err)
  intro U hu V hv W hw uv uw vw
  have a := abs_le.mp (b U hu)
  have c := abs_le.mp (b V hv)
  have d := abs_le.mp (b W hw)
  rcases h U hu V hv W hw uv uw vw with r|r|r
  · left; rw [le_abs]; rcases le_abs.mp r with t|t <;> [left;right] <;> linarith
  · right; left; rw [le_abs]; rcases le_abs.mp r with t|t <;> [left;right] <;> linarith
  · right; right; rw [le_abs]; rcases le_abs.mp r with t|t <;> [left;right] <;> linarith
end TripleCount
#print axioms TripleCount.squarefree
#print axioms TripleCount.perturb
