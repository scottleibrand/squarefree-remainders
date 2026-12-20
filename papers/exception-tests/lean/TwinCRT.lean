import TwinSupport

/-! Every compatible pair of conditions gives one residue class
of the precise density used in the finite Euler product. -/
namespace PairBound.Correlation
open Finset
open scoped Classical
noncomputable section

variable {P A B : Finset ℕ} {p n q r X h T : ℕ}

lemma matches_iff (a : Primes A) (b : Primes B) (i h : ℕ) :
    (rad A)^2 ∣ h+1+i ∧ (rad B)^2 ∣ 1+i ↔
    (∀ p ∈ A, h+1+i ≡ 0 [MOD p^2]) ∧ (∀ p ∈ B, h+1+i ≡ h [MOD p^2]) := by
  rw [a.squares,b.squares]
  have t (p : ℕ) : p^2 ∣ 1+i ↔ h+1+i ≡ h [MOD p^2] := by
    rw [Nat.ModEq.comm,Nat.modEq_iff_dvd' (by omega),show h+1+i-h = 1+i by omega]
  simp_rw [t,Nat.modEq_zero_iff_dvd]

lemma compatible (a : Primes A) (b : Primes B) {i : ℕ} (hi : i ∈ hits X h (rad A) (rad B)) :
    valid h A B := by
  obtain ⟨s,t⟩ := (matches_iff a b i h).mp (mem_filter.mp hi).2
  intro p hp
  obtain ⟨pa,pb⟩ := mem_inter.mp hp
  exact Nat.modEq_zero_iff_dvd.mp ((t p pb).symm.trans (s p pa))

lemma combined (a : Primes A) (b : Primes B) (ok : valid h A B) :
    ∃ z, ∀ X, hits X h (rad A) (rad B) = WeightedGap.ap (h+1) X ((rad (A ∪ B))^2) z := by
  have u := a.union b
  let f (p : ℕ) := if p ∈ A then 0 else h
  obtain ⟨z,hz⟩ := Nat.chineseRemainderOfFinset f (fun p => p^2) (A ∪ B)
    (fun p hp => pow_ne_zero _ (u p hp).ne_zero)
    (fun p hp q hq e => ((Nat.coprime_primes (u p hp) (u q hq)).mpr e).pow 2 2)
  have l (p) (hp : p ∈ A) : z ≡ 0 [MOD p^2] := by
    simpa only [f,ite_eq_left hp] using hz p (mem_union_left B hp)
  have r (p) (hp : p ∈ B) : z ≡ h [MOD p^2] := by
    by_cases pa : p ∈ A
    · exact (l p pa).trans (Nat.modEq_zero_iff_dvd.mpr (ok p (mem_inter.mpr ⟨pa,hp⟩))).symm
    simpa only [f,ite_eq_right pa] using hz p (mem_union_right A hp)
  refine ⟨z,fun X => ?_⟩
  ext i
  simp only [hits,WeightedGap.ap,mem_filter,matches_iff a b,u.cong]
  refine and_congr_right (fun _ => ⟨?_,?_⟩)
  · rintro ⟨w,v⟩ p hp
    exact (mem_union.mp hp).elim (fun t => (w p t).trans (l p t).symm)
      (fun t => (v p t).trans (r p t).symm)
  exact fun g => ⟨fun p hp => (g p (mem_union_left B hp)).trans (l p hp),
    fun p hp => (g p (mem_union_right A hp)).trans (r p hp)⟩

theorem discrepancy (a : Primes A) (b : Primes B) (X h : ℕ) :
    |((hits X h (rad A) (rad B)).card:ℝ) - X*prob h A B| ≤ 1 := by
  unfold prob
  by_cases d : valid h A B
  · obtain ⟨z,w⟩ := combined a b d
    have e := WeightedGap.apBounds (h+1) X ((rad (A ∪ B))^2) z
      (pow_pos (a.union b).pos 2)
    rw [w,ite_eq_left d,← div_eq_mul_inv,abs_le]
    push_cast at e
    constructor <;> linarith
  have e : hits X h (rad A) (rad B) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ hi => d (compatible a b hi)
  simp [e,d]

end
end PairBound.Correlation
