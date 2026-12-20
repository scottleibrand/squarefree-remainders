import FormContent

/-! Full bounded-height version for arbitrary (possibly imprimitive)
integer solutions. The second coordinate is positive. -/
namespace Binary
open Finset

variable {ι : Type} {p : ι → Vec} {S : Finset ι} {F : Fn}
  {K : ℤ} {n J d : ℕ}

lemma content_dvd (hf : Hom n F) (dp : 0 < n) {x : Vec} (level : F x = K) :
    content x ∣ K.natAbs := by
  rw [← Int.natCast_dvd_natCast,Int.dvd_natAbs]
  exact dvd_mul_of_dvd_left (dvd_pow_self _ dp.ne') _ |>.trans
    (dvd_of_eq (content_level hf rfl level))

lemma common (hf : Hom n F) (dp : 0 < n) (ne : ¬Pure n F K) (kn : K ≠ 0)
    (vp : ∀ i ∈ S, 0 < (p i).2) (small : bounded p S J)
    (inj : Set.InjOn p ↑S) (level : ∀ i ∈ S, F (p i) = K)
    (g : ∀ i ∈ S, content (p i) = d) :
    S.card ≤ limit n J K.natAbs := by
  rcases S.eq_empty_or_nonempty with e|⟨i,hi⟩
  · simp [e]
  have dpos : 0 < d := (content_pos (vp i hi)).trans_eq (g i hi)
  have dn : (d:ℤ) ≠ 0 := by positivity
  let q := divideBy d ∘ p
  let k := F (q i)
  have e (j) (hj : j ∈ S) : (d:ℤ)^n*F (q j) = K :=
    content_level hf (g j hj) (level j hj)
  have l : (d:ℤ)^n*k = K := e i hi
  have nz : k ≠ 0 := right_ne_zero_of_mul (l.symm ▸ kn : (d:ℤ)^n*k ≠ 0)
  have pr (j) (hj : j ∈ S) := reduced (g j hj) (vp j hj)
  have diff : distinct q S := by
    intro a ha b hb h
    have z : q a = q b :=
      cross_same (pr a ha).1 (pr b hb).1 (pr a ha).2 (pr b hb).2 h
    apply inj ha hb
    exact (inflate (g a ha)).symm.trans
      ((congrArg (mulBy d) z).trans (inflate (g b hb)))
  have bd : bounded q S J := by
    intro a ha b hb
    apply lt_of_le_of_lt _ (small a ha b hb)
    rw [← reduce_wedge (g a ha) (g b hb),Int.natAbs_mul]
    exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr (pow_ne_zero _ dn))
  have no : ¬Pure n F k := fun h => ne (l ▸ pure_lift h d dpos)
  apply (thue (p:=q) hf dp no nz (fun i h => (pr i h).1) (fun i h => (pr i h).2)
    bd diff (fun j hj => mul_left_cancel₀ (pow_ne_zero _ dn) ((e j hj).trans l.symm))).trans
  have dv : k ∣ K := by rw [← l]; exact dvd_mul_left ..
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_le_card
    (Nat.divisors_subset_of_dvd (Int.natAbs_ne_zero.mpr kn) (Int.natAbs_dvd_natAbs.mpr dv))) n)

theorem thue_all (hf : Hom n F) (dp : 0 < n) (ne : ¬Pure n F K) (kn : K ≠ 0)
    (vp : ∀ i ∈ S, 0 < (p i).2) (small : bounded p S J)
    (inj : Set.InjOn p ↑S) (level : ∀ i ∈ S, F (p i) = K) :
    S.card ≤ (1+n^2)*(regions J)^n*K.natAbs.divisors.card^(n+1) := by
  have maps (i) (hi : i ∈ S) : content (p i) ∈ K.natAbs.divisors :=
    Nat.mem_divisors.mpr ⟨content_dvd hf dp (level i hi),Int.natAbs_ne_zero.mpr kn⟩
  rw [pow_succ K.natAbs.divisors.card,← mul_assoc]
  apply card_le_mul_card_image_of_maps_to maps
  intro d _
  have sub : (S.filter fun i => content (p i) = d) ⊆ S := filter_subset ..
  exact common hf dp ne kn (fun i hi => vp i (sub hi))
    (fun i hi j hj => small i (sub hi) j (sub hj))
    (fun _ hi _ hj => inj (sub hi) (sub hj)) (fun i hi => level i (sub hi))
    (d:=d) (fun _ h => (mem_filter.mp h).2)

end Binary
