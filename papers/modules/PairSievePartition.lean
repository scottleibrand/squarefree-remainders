import PairSieveInject

/-! Count each ordered pair once, choosing one witness h,j and
placing it in the corresponding slice. -/
namespace PairSieve
open Finset
open scoped Classical
noncomputable section

variable {X U V h j u v : ℕ} {t : ℤ} {S : Finset (ℕ × ℕ)}

private theorem coprime (pr : v.Prime) (nd : ¬v ∣ t.natAbs)
    (e : (u:ℤ)^2*h-(v:ℤ)^2*j=t) : v.Coprime h := by
  apply pr.coprime_iff_not_dvd.mpr
  intro dv
  apply nd
  rw [← Int.ofNat_dvd, Int.dvd_natAbs, ← e]
  exact dvd_sub (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr dv) _)
    (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _)

theorem partition (vu : V ≤ U)
    (valid : ∀ p ∈ S, PairBox.valid X U V t p.1 p.2) :
    ∃ f j : ℕ×ℕ → ℕ, Set.MapsTo f S (Icc 1 (X/U^2)) ∧
      ∀ h ∈ Icc 1 (X/U^2), Slice h V (X/V^2) t (S.filter (fun p => f p=h)) j := by
  choose! f j b using fun p m => (valid p m).2.2.2.2.2.2.2.2.2
  refine ⟨f,j,fun p m => (b p m).1,?_⟩
  intro h _
  refine ⟨fun p m => (valid p (mem_filter.mp m).1).1,
    fun p m => vu.trans_lt (valid p (mem_filter.mp m).1).2.2.2.1,
    fun p m => (valid p (mem_filter.mp m).1).2.2.2.2.2.2.1,?_,
    fun p m => (mem_Icc.mp (b p (mem_filter.mp m).1).2.1).2,?_⟩
  · intro p m
    obtain ⟨pm,e⟩ := mem_filter.mp m
    rw [← e]
    exact coprime (valid p pm).2.1 (valid p pm).2.2.2.2.2.2.2.2.1 (b p pm).2.2
  · intro p m
    obtain ⟨pm,e⟩ := mem_filter.mp m
    rw [← e]
    exact (b p pm).2.2

end
end PairSieve
