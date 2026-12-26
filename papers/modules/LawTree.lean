import LawStop

/-! Descending-prime inclusion and exclusion with a stopping rule.
The test function can read every retained prime and residue. -/
namespace PairBound.Law
open Finset Real WeightedGap Correlation
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}

variable {S : Finset ℕ}

theorem tree (c : Funds k N T Y C α) (ty : T ≤ Y) (h : Bounded F B) (v : Valid k f P)
    (pr : Primes A) (e : edge T A) (sort : ∀ p ∈ P, ∀ q ∈ A, p < q)
    (s : S = ap b N ((rad A)^k) z) :
    |error k f P b N (rad A) S F| ≤ B*budget k f T Y C α A P b S := by
  induction P using induction_on_max generalizing A S z F B with
  | empty =>
    rcases le_or_gt (rad A) T with small|large
    · exact complete c h (small.trans ty) pr.pos s
    exact stop c h v large e s
  | insert p P top ih =>
    rcases le_or_gt (rad A) T with small|large
    case inr => exact stop c h v large e s
    have out : p ∉ P := fun u => (top p u).false
    have sep := sort p (mem_insert_self ..)
    have fresh : p ∉ A := fun u => (sep p u).false
    have pp := v.1 p (mem_insert_self ..)
    have sub := v.sub (subset_insert p P)
    have sorted (r) (hr : r ∈ P) := sort r (mem_insert_of_mem hr)
    have a := ih h sub pr e sorted s
    have cop := (pp.coprime_iff_not_dvd.mpr (mt (pr.mem pp).mp fresh)).symm.pow k k
    have val (t) (ht : t ∈ f p) :
        |error k f P b N (rad A*p) (slice k p b t S) (change p t F)| ≤
          B*(2*budget k f T Y C α (insert p A) P b (slice k p b t S)) := by
      obtain ⟨r,ref⟩ := refine cop (mem_range.mp (v.2 p (mem_insert_self ..) ht)) b N z
      rw [← s] at ref
      have add : rad (insert p A) = rad A*p := by rw [rad,prod_insert fresh,mul_comm];rfl
      rw [← add] at ref ⊢
      have prev : Primes (insert p A) := fun q u =>
        (mem_insert.mp u).elim (fun w => w.symm ▸ pp) (pr q)
      rw [← mul_assoc,mul_comm B]
      exact ih (h.diff p t) sub prev (new_edge small sep)
        (fun q hq r hr => (mem_insert.mp hr).elim (fun z => z.symm ▸ top q hq) (sorted q hq r)) ref
    rw [error_step _ _ _ _ _ _ _ top,budget_step _ _ _ _ _ _ _ _ _ out fresh,
      mul_add B,mul_sum]
    exact (abs_add_le ..).trans (add_le_add a ((abs_sum_le_sum_abs ..).trans (sum_le_sum val)))

theorem approximate (c : Funds k N T Y C α) (ty : T ≤ Y) (h : Bounded F 1)
    (v : Valid k f P) (b : ℕ) :
    |total k f P b (range N) F - N*ideal k f P F| ≤
      3*C*reserve f P α + spill k f T Y ∅ P b (range N) := by
  have s : range N = ap b N ((rad ∅)^k) 0 := by ext i; simp [ap,rad,Nat.ModEq,Nat.mod_one]
  have u := tree c ty h v (A:=∅) (by simp [Primes]) (by simp [edge]) (by simp) s
  simpa [error,rad,budget,charge] using u

end
end PairBound.Law
