import SlopeModelBase

/-! A product inequality on independent rows. The score only needs to
be bounded on records that can occur in the product sample. -/
namespace Slope
open Finset Filter Real TowellStatement
open scoped Classical
noncomputable section

variable {P S : Finset ℕ} {W p t : ℕ} {F : Score} {a c x : ℝ} {f : ℕ → ℕ}

def record (P S : Finset ℕ) (f : ℕ → ℕ) : Labels := P.biUnion fun p => row S p (f p)
def legal (P : Finset ℕ) (f : ℕ → ℕ) := ∀ p ∈ P, f p < p^2
def rate (w : ℕ → ℕ → ℝ) (p : ℕ) := (∑ t ∈ range (p^2), w p t) / (p:ℝ)^2

lemma put (m : p ∈ P) (S : Finset ℕ) (t : ℕ) (f : ℕ → ℕ) :
    record P S (fun q => if q=p then t else f q) =
      record (P.erase p) S f ∪ row S p t := by
  let g := fun q => if q=p then t else f q
  have eq : record (P.erase p) S g = record (P.erase p) S f := by
    ext x
    simp only [record,mem_biUnion]
    exact exists_congr fun q => and_congr_right fun hq => by
      simp [g,(mem_erase.mp hq).1]
  calc
    _ = record (insert p (P.erase p)) S g := by rw [insert_erase m]
    _ = row S p (g p) ∪ record (P.erase p) S g := biUnion_insert
    _ = _ := by rw [eq,union_comm];simp [g]

theorem average (w : ℕ → ℕ → ℝ) (S : Finset ℕ)
    (bound : ∀ f, legal P f → F (record P S f) ≤ c * ∏ p ∈ P, w p (f p)) :
    model P S F ≤ c * ∏ p ∈ P, rate w p := by
  induction P using Finset.strongInductionOn generalizing F c with
  | _ P ih =>
    by_cases hp : P.Nonempty
    case neg =>
      have e := not_nonempty_iff_eq_empty.mp hp
      subst P
      rw [model,dite_eq_right (by simp)]
      simpa [record] using bound (fun _ => 0) (by simp [legal])
    let p := P.max' hp
    have m : p ∈ P := max'_mem P hp
    have step (t : ℕ) (ht : t ∈ range (p^2)) :
        model (P.erase p) S (fun s => F (s ∪ row S p t)) ≤
        c * w p t * ∏ q ∈ P.erase p, rate w q := by
      apply ih (P.erase p) (erase_ssubset m)
      intro f ok
      let g := fun q => if q=p then t else f q
      have allow : legal P g := by
        intro q hq
        by_cases eq : q=p
        · subst q;simpa [g] using mem_range.mp ht
        simpa [g,eq] using ok q (mem_erase.mpr ⟨eq,hq⟩)
      have e : (∏ q ∈ P.erase p, w q (g q)) = ∏ q ∈ P.erase p, w q (f q) :=
        prod_congr rfl fun q hq => by simp [g,(mem_erase.mp hq).1]
      have h := bound g allow
      rw [put m S t f,← mul_prod_erase P (fun q => w q (g q)) m,e,
        show g p=t by simp [g],← mul_assoc] at h
      exact h
    rw [model,dite_eq_left hp]
    apply (div_le_div_of_nonneg_right (sum_le_sum step) (by positivity : 0 ≤ (p:ℝ)^2)).trans
    rw [← sum_mul,← mul_sum,← mul_prod_erase P (rate w) m,rate]
    exact le_of_eq (by ring)

end
end Slope
