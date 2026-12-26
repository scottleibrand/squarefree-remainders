import PairSingularNormalize
import PairSingularRational

/-! With disjoint pairs and at least three distinct rational poles,
an off-pole root of the signed inverse-square sum cannot also kill its
derivative. This covers a repeated pole within either pair. -/
namespace PairSingular

theorem no_root (curve : CuspFree) {K : Type*} [Field K] [CharZero K]
    {a b c d : ℚ} (width : a ≠ b ∨ c ≠ d)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d)
    {r : K} (p : r-a ≠ 0) (q : r-b ≠ 0) (s : r-c ≠ 0) (t : r-d ≠ 0)
    (hit : matchAt (r-a) (r-b) (r-c) (r-d)) : False := by
  obtain ⟨z, rfl⟩ := Cert.rational_root width ac ad bc bd p q s t hit
  apply no_rational_root (r := z) curve ac bd ad
  · apply Rat.cast_injective (α := K)
    push_cast
    exact hit.1
  · apply Rat.cast_injective (α := K)
    push_cast
    exact hit.2

#print axioms PairSingular.no_root
end PairSingular
