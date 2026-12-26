import TwinOuter

/-! Uniform count of all ordered pairs of large square witnesses,
with multiplicity, at power cutoffs. -/
namespace PairBound.Twins
open Binary Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S T : Finset ι}
  {R X H D E Y M J Z n : ℕ} {h K N : ℤ} {A B F : Fn}
variable {k i j m w u : ℕ}
variable {x : Point}

def loc (R : ℕ) (x : Point) := (Nat.log R x.u.natAbs,Nat.log R x.v.natAbs)

lemma box (rp : 1 < R) (v : Volume X x) (e : loc R x = (i,m)) :
    Range (R^i) (R^m) R X x := by
  obtain ⟨a,b⟩ := Prod.mk.inj e
  have u := Nat.pow_log_le_self R (Int.natAbs_ne_zero.mpr v.up.ne')
  have w := Nat.pow_log_le_self R (Int.natAbs_ne_zero.mpr v.vp.ne')
  rw [← a,← b]
  refine ⟨v.up,v.vp,v.sp,v.rp,u,w,?_,?_,
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left u _)).trans v.left,
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left w _)).trans v.right⟩
  · rw [← pow_succ'];exact (Nat.lt_pow_succ_log_self rp _).le
  rw [← pow_succ'];exact (Nat.lt_pow_succ_log_self rp _).le

lemma logs (rp : 1 < R) (v : Volume (R^(42*k)) x) :
    loc R x ∈ range (21*k+1) ×ˢ range (21*k+1) := by
  have l (a : ℤ) (ap : 0 < a) (hi : a.natAbs ≤ R^(21*k)) :
      Nat.log R a.natAbs ∈ range (21*k+1) := by
    apply mem_range.mpr
    by_contra! hn
    have t := (Nat.pow_log_le_self R (Int.natAbs_ne_zero.mpr ap.ne')).trans hi
    exact t.not_gt (Nat.pow_lt_pow_right rp hn)
  exact mem_product.mpr ⟨l _ v.up v.coords.1,l _ v.vp v.coords.2⟩

theorem full (w : Setup k j R) (hn : h ≠ 0) (hr : h.natAbs ≤ R)
    (inj : Set.InjOn p ↑S) (eq : ∀ i ∈ S, eqn false (p i) = h)
    (vol : ∀ i ∈ S, Volume (R^(42*k)) (p i))
    (big : ∀ i ∈ S, R^(42*k) ≤ (R*((p i).u*(p i).v).natAbs)^2) :
    S.card ≤ R^(24*k+29) := by
  have large := w.large
  have rp : 1 < R := by omega
  let f (i) := (band h (p i),loc R (p i))
  have maps (i) (hi : i ∈ S) :
      f i ∈ range (R^3+1) ×ˢ range (21*k+1) ×ˢ range (21*k+1) :=
    mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (band_bound (vol i hi) hr (big i hi))),
      logs rp (vol i hi)⟩
  apply (card_le_mul_card_image_of_maps_to maps (R^(24*k+23)) ?_).trans
  · rw [card_product,card_product,card_range,card_range]
    have hi : R^3+1 ≤ R^4 := by
      rw [pow_succ' R 3]
      have c := Nat.mul_le_mul_right (R^3) (show 2 ≤ R by omega)
      have d : 0 < R^3 := by positivity
      omega
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul hi
      (Nat.mul_le_mul w.index_bound w.index_bound))).trans
    rw [← sq,← pow_add,← pow_add]
  rintro ⟨c,i,m⟩ ha
  have hb := (mem_product.mp ha).2
  obtain ⟨hi,hm⟩ := mem_product.mp hb
  let T := S.filter fun q => f q = (c,i,m)
  have sub : T ⊆ S := filter_subset ..
  have e (q) (hq : q ∈ T) : band h (p q) = c ∧ loc R (p q) = (i,m) :=
    Prod.mk.inj (mem_filter.mp hq).2
  have one : Set.InjOn (xy ∘ p) ↑T := by
    intro u a v b z
    exact inj (sub a) (sub b) (same_point (vol u (sub a)) (vol v (sub b)) hn
      (eq u (sub a)) (eq v (sub b)) z ((e u a).1.trans (e v b).1.symm))
  have d := make_data w hn hr (fun q hq => eq q (sub hq)) (fun q hq => vol q (sub hq)) one
  exact rectangle w d (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.le_of_lt_succ (mem_range.mp hm))
    (fun q hq => box rp (vol q (sub hq)) (e q hq).2)

end PairBound.Twins
