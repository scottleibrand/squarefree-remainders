import MixedOuter

/-! The large common factor does not increase the multiplicity
of a fixed pair of coordinates when both are units modulo it. -/
namespace PairBound.Mixed
open Twins Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S : Finset ι}
  {R k j s X G : ℕ} {h d : ℤ} {x y : Point}

lemma tags (e : h = G*d) (hn : h ≠ 0) (un : UnitPair G x)
    (vx : Volume X x) (vy : Volume X y) (ex : eqn false x = h) (ey : eqn false y = h)
    (same : xy x = xy y) (tag : band d x = band d y) : x = y := by
  have eq (z : Point) : mass h z = G*mass d z := by
    rw [e,mass,mass,Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul];ring
  have dv := repeat_dvd ex ey same
  rw [eq,eq,← mul_sub] at dv
  have dv' := (un.fst.mul_right un.snd).symm.pow_left.dvd_of_dvd_mul_left dv
  have ev : x.v = y.v := congrArg Prod.snd same
  have eu : x.u = y.u := congrArg Prod.fst same
  have nonneg (z : Point) (w : Volume X z) : 0 ≤ mass d z := by
    have sp := w.sp
    unfold mass
    positivity
  have m : mass d x = mass d y := by
    by_contra ne
    have le := Int.natAbs_le_of_dvd_ne_zero dv' (sub_ne_zero.mpr ne)
    rw [Int.natAbs_pow] at le
    unfold band at tag
    rw [← eu,← ev] at tag
    have u := vx.up
    have v := vx.vp
    exact (Modular.close (by positivity : 0 < (x.u*x.v).natAbs^2)
      (nonneg x vx) (nonneg y vy) tag).not_ge le
  apply same_point vx vy hn ex ey same
  rw [band,band,eq,eq,m,eu,ev]

theorem full (w : Setup k j R) (hn : h ≠ 0)
    (scale : s ≤ 42*k) (e : h = ↑(R^s:ℕ)*d) (small : d.natAbs ≤ R)
    (un : ∀ i ∈ S, UnitPair (R^s) (p i))
    (inj : Set.InjOn p ↑S) (eq : ∀ i ∈ S, eqn false (p i) = h)
    (vol : ∀ i ∈ S, Volume (R^(42*k)) (p i))
    (big : ∀ i ∈ S, R^(42*k) ≤ (R*((p i).u*(p i).v).natAbs)^2) :
    S.card ≤ R^(24*k+29) := by
  have large := w.large
  have rp : 1 < R := by omega
  rcases S.eq_empty_or_nonempty with z|⟨i,hi⟩
  · simp [z]
  have sz : h.natAbs ≤ R^(42*k) := by
    have a := vol i hi
    have v := eq i hi
    change (p i).u^2*(p i).s-(p i).v^2*(p i).r = h at v
    have l := a.left
    have r := a.right
    rw [← Int.natAbs_pow,← Int.natAbs_mul] at l r
    have s1 := a.sp
    have s2 := a.rp
    have lo : 0 ≤ (p i).u^2*(p i).s := by positivity
    have hi' : 0 ≤ (p i).v^2*(p i).r := by positivity
    omega
  let f (i) := (band d (p i),loc R (p i))
  have maps (i) (hi : i ∈ S) :
      f i ∈ range (R^3+1) ×ˢ range (21*k+1) ×ˢ range (21*k+1) :=
    mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (band_bound (vol i hi) small (big i hi))),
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
  have inCell (q) (hq : q ∈ T) : band d (p q) = c ∧ loc R (p q) = (i,m) :=
    Prod.mk.inj (mem_filter.mp hq).2
  have one : Set.InjOn (xy ∘ p) ↑T := by
    intro u a v b z
    exact inj (sub a) (sub b) (tags e hn (un u (sub a)) (vol u (sub a)) (vol v (sub b))
      (eq u (sub a)) (eq v (sub b)) z ((inCell u a).1.trans (inCell v b).1.symm))
  have h1 : h.natAbs ≤ R*R^s := by
    rw [e,Int.natAbs_mul,Int.natAbs_natCast,mul_comm];exact Nat.mul_le_mul_right _ small
  have recd := make_data w hn sz (fun q hq => eq q (sub hq)) (fun q hq => vol q (sub hq)) one
  exact rectangle w recd scale ⟨d,e⟩ h1 (fun i hi => un i (sub hi))
    (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.le_of_lt_succ (mem_range.mp hm))
    (fun q hq => box rp (vol q (sub hq)) (inCell q hq).2)

end PairBound.Mixed
