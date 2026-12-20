import FarBin

/-! Count ordered pairs by the smaller prime and a short interval for the larger one. -/
namespace PairBound.Law.Far
open Finset Real WeightedGap Correlation Filter
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}
variable {R j q r n n' a c i w l : ℕ} {S H : Finset ℕ}

lemma band (s : Grid T Y R) (meth : Method T Y R) (sz : ∀ n ∈ S, n ≤ R^(Y+T))
    {x y : ℕ → ℕ}
    (hit : ∀ n ∈ S, Joint T Y R n a b (x n) (y n))
    (good : ∀ n ∈ S, ¬(x n:ℤ) ∣ (a:ℤ)-b)
    (lev : ∀ n ∈ S, Zone T Y R m i (x n) (y n)) :
    S.card ≤ R^(Y+6) := by
  rcases S.eq_empty_or_nonempty with e|⟨g,hg⟩
  · simp [e]
  have big := s.rp
  have rp := s.one
  by_cases sm : m+i ≤ Y+1
  · apply (flat s sz hit (A:=Icc 1 (R^(m+1))) (P:=Icc 1 (R^(i+1))) _).trans
    · rw [Nat.card_Icc,Nat.card_Icc,Nat.add_sub_cancel,Nat.add_sub_cancel,← pow_add]
      exact Nat.pow_le_pow_right rp (by omega)
    exact fun n hn => mem_product.mpr
      ⟨mem_Icc.mpr ⟨(hit n hn).left.prime.pos,(lev n hn).qh⟩,
       mem_Icc.mpr ⟨(hit n hn).right.prime.pos,(lev n hn).rh⟩⟩
  have t := lev g hg
  obtain ⟨u,l,ui,cost,chart⟩ := meth m i t.lo t.mid t.hi (by omega)
  let V := R^u
  let key n := (x n,y n/V)
  have maps (n) (hn : n ∈ S) : key n ∈ Icc 1 (R^(m+1)) ×ˢ range (R^(i+1)/V+1) :=
    mem_product.mpr ⟨mem_Icc.mpr ⟨(hit n hn).left.prime.pos,(lev n hn).qh⟩,
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (lev n hn).rh))⟩
  apply (card_le_mul_card_image_of_maps_to maps (R^(l+2)) ?_).trans
  · have up : R^(i+1)/V ≤ R^(i+1-u) := by
      apply Nat.div_le_of_le_mul
      unfold V
      rw [← pow_add]
      exact Nat.pow_le_pow_right rp (by omega)
    have cap : R^(i+1)/V+1 ≤ R^(i+1-u+1) := by
      rw [pow_succ' R (i+1-u)]
      have z := Nat.mul_le_mul_right (R^(i+1-u)) (show 2 ≤ R by omega)
      have p : 0 < R^(i+1-u) := by positivity
      omega
    rw [card_product,card_range,Nat.card_Icc,Nat.add_sub_cancel]
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cap)).trans
    simp only [← pow_add]
    exact Nat.pow_le_pow_right rp (by omega)
  rintro ⟨q,w⟩ _
  let W := S.filter fun n => key n = (q,w)
  have sub : W ⊆ S := filter_subset ..
  have on (n) (hn : n ∈ W) : x n = q ∧ y n/V = w := Prod.mk.inj (mem_filter.mp hn).2
  rcases W.eq_empty_or_nonempty with e|⟨v,hv⟩
  · change W.card ≤ _
    simp [e]
  have ok := good v (sub hv)
  rw [(on v hv).1] at ok
  apply bin s chart (v:=y) (w:=w) (fun n hn => sz n (sub hn)) ok _ _ (fun n hn => (on n hn).2)
  · intro n hn
    rw [← (on n hn).1]
    exact hit n (sub hn)
  intro n hn
  rw [← (on n hn).1]
  exact lev n (sub hn)

lemma bad (s : Grid T Y R) (sz : ∀ n ∈ S, n ≤ R^(Y+T))
    {x y : ℕ → ℕ} (hit : ∀ n ∈ S, Joint T Y R n a b (x n) (y n))
    (loss : ∀ n ∈ S, (x n:ℤ) ∣ (a:ℤ)-b) : S.card ≤ R^(T+1) := by
  rcases S.eq_empty_or_nonempty with e|⟨g,hg⟩
  · simp [e]
  let d := ((a:ℤ)-b).natAbs
  have nz : d ≠ 0 := by
    have := (hit g hg).distinct s (sz g hg)
    unfold d
    omega
  have dx : d ≤ R^(Y+T) := by
    have := sz g hg
    have := (hit g hg).left.lt
    have := (hit g hg).right.lt
    unfold d
    omega
  apply (flat s sz hit (A:=d.divisors) (P:=Icc 1 (R^T)) _).trans
  · rw [Nat.card_Icc,Nat.add_sub_cancel,pow_succ']
    exact Nat.mul_le_mul_right _ (s.tau _ nz dx)
  intro n hn
  have dv := Int.natAbs_dvd_natAbs.mpr (loss n hn)
  rw [Int.natAbs_natCast] at dv
  exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨dv,nz⟩,
    mem_Icc.mpr ⟨(hit n hn).right.prime.pos,(hit n hn).right.small⟩⟩

end
end PairBound.Law.Far
