import Graph
import Triangle
open Finset
namespace Radar
def move (R : Sites) (x : ℕ) := R.image fun z => x+z
@[simp] theorem countMove (R : Sites) (x : ℕ) : (move R x).card = R.card :=
  card_image_of_injOn (fun _ _ _ _ e => Nat.add_left_cancel e)
def base (R : Sites) (L : ℕ) := R ∪ move R L
def link (R : Sites) (M L x y : ℕ) : Prop :=
  x ≠ y ∧ range M ⊆ base R L ∪ move R x ∪ move R y
instance (R : Sites) (M L : ℕ) : DecidableRel (link R M L) := fun x y => by
  unfold link; infer_instance
variable {R : Sites} {M L x y : ℕ}
theorem flipLink (h : link R M L x y) : link R M L y x :=
  ⟨h.1.symm,by intro z hz;simpa only [mem_union,or_assoc,or_left_comm,or_comm] using h.2 hz⟩
theorem sizeBase (R : Sites) (L) : (base R L).card ≤ 2*R.card := by
  simpa [base,two_mul] using card_union_le R (move R L)

theorem cyclic [NeZero M] (h : link R M L x y) (t : I → ZMod M) (i j : I)
    (a : t 0 = 0) (b : t 1 = L) (c : t i = x) (d : t j = y) :
    Covered (R.image (fun r : ℕ => (r : ZMod M))) t i j := by
  intro z
  rw [a,b,c,d,sub_zero]
  have aux (u : ℕ) (hu : z.val ∈ move R u) : z - u ∈ R.image (fun r : ℕ => (r : ZMod M)) := by
    obtain ⟨r,hr,eq⟩ := mem_image.mp hu
    refine mem_image.mpr ⟨r,hr,?_⟩
    have zz := congrArg (fun k : ℕ => (k : ZMod M)) eq
    simp only [Nat.cast_add,ZMod.natCast_zmod_val] at zz
    rw [← zz,add_sub_cancel_left]
  have u := h.2 (mem_range.mpr z.val_lt)
  simp only [base,mem_union] at u
  rcases u with ((hr|hr)|hr)|hr
  · exact Or.inl (mem_image.mpr ⟨_,hr,ZMod.natCast_zmod_val _⟩)
  · exact Or.inr (Or.inl (aux _ hr))
  · exact Or.inr (Or.inr (Or.inl (aux _ hr)))
  · exact Or.inr (Or.inr (Or.inr (aux _ hr)))

theorem noTri (big : 3*R.card < M) (S : Sites) (x : ℕ) :
    free (link R M L) (adj (link R M L) S x) := by
  have : NeZero M := ⟨by omega⟩
  intro y hy z hz yz
  let t : I → ZMod M := ![0,L,x,y,z]
  have w := triangle _ t (cyclic (mem_filter.mp hy).2 t 2 3 rfl rfl rfl rfl)
    (cyclic (mem_filter.mp hz).2 t 2 4 rfl rfl rfl rfl) (cyclic yz t 3 4 rfl rfl rfl rfl)
  have cc : (R.image (fun r : ℕ => (r : ZMod M))).card ≤ R.card := card_image_le
  omega

theorem differences (H P R : Sites) (nh : H.Nonempty) (np : P.Nonempty)
    (h : ∀ a ∈ H, ∀ b ∈ P, a ∈ move R b) : H.card + P.card ≤ R.card+1 := by
  let i := H.min' nh
  let j := P.min' np
  have ih : i ∈ H := min'_mem _ _
  have jp : j ∈ P := min'_mem _ _
  have sub (a) (ha : a ∈ H) (b) (hb : b ∈ P) : b ≤ a ∧ a-b ∈ R := by
    obtain ⟨k,hk,eq⟩ := mem_image.mp (h a ha b hb)
    rw [← eq]; simp [hk]
  let U := R.filter fun v => i-j ≤ v
  let W := R.filter fun v => ¬i-j ≤ v
  have c : H.card ≤ U.card := by
    apply card_le_card_of_injOn (fun a => a-j)
    · intro a ha
      have lt : i ≤ a := min'_le _ _ ha
      exact mem_filter.mpr ⟨(sub a ha _ jp).2,by dsimp only;omega⟩
    intro a ha b hb eq; dsimp only at eq
    have := (sub a ha _ jp).1
    have := (sub b hb _ jp).1
    omega
  have d : (P.erase j).card ≤ W.card := by
    apply card_le_card_of_injOn (fun b => i-b)
    · intro b hb
      obtain ⟨ne,bp⟩ := mem_erase.mp hb
      have lt : j ≤ b := min'_le _ _ bp
      have u := sub i ih b bp
      exact mem_filter.mpr ⟨u.2,by dsimp only;omega⟩
    intro a ha b hb eq; dsimp only at eq
    have := (sub i ih a (mem_erase.mp ha).2).1
    have := (sub i ih b (mem_erase.mp hb).2).1
    omega
  have e : U.card + W.card = R.card := card_filter_add_card_filter_not _
  have := card_erase_add_one jp
  omega

theorem exactUpper (R T : Sites) (M L : ℕ) (big : 3*R.card < M) :
    (edges (link R M L) T).card ≤ optimum T.card (4*R.card+1-M) := by
  classical
  let B := base R L
  have sz : B.card ≤ 2*R.card := sizeBase R L
  let gaps := range M \ B
  have ng : gaps.Nonempty := by
    have b : M ≤ gaps.card + B.card := by simpa [gaps] using
      (card_le_card_sdiff_add_card (s := range M) (t := B))
    exact card_pos.mp (by omega)
  let y := gaps.min' ng
  have gy : y ∈ gaps := min'_mem _ _
  obtain ⟨ym,yb⟩ := mem_sdiff.mp gy
  let g := link R M L
  let p (x : ℕ) := y ∈ move R x ∧ (adj g T x).Nonempty
  apply upper (p := p)
  constructor
  · exact fun _ _ => flipLink
  · exact fun S _ x _ => noTri big S x
  · intro S ss x hx v hv e
    obtain ⟨xs,px⟩ := mem_filter.mp hx
    obtain ⟨vs,pv⟩ := mem_filter.mp hv
    have z := e.2 ym
    simp only [mem_union] at z
    rcases z with (b|a)|a
    · exact yb b
    · exact px ⟨a,v,mem_filter.mpr ⟨ss vs,e⟩⟩
    · exact pv ⟨a,x,mem_filter.mpr ⟨ss xs,flipLink e⟩⟩
  intro S ss ne
  let X := S.filter p
  let x := X.min' ne
  have xx : x ∈ X := min'_mem _ _
  refine ⟨x,xx,?_⟩
  let H := range M \ (B ∪ move R x)
  have sz' : (B ∪ move R x).card ≤ B.card+R.card := by
    simpa using card_union_le B (move R x)
  have hm : M ≤ H.card + (B ∪ move R x).card := by
    simpa [H] using (card_le_card_sdiff_add_card (s := range M) (t := B ∪ move R x))
  have nh : H.Nonempty := card_pos.mp (by omega)
  have sub : (adj g S x).card ≤ (adj g T x).card :=
    card_le_card (filter_subset_filter _ ss)
  have diff := differences H (adj g T x) R nh (mem_filter.mp xx).2.2 (by
    intro a ha b hb
    obtain ⟨am,ab⟩ := mem_sdiff.mp ha
    exact (mem_union.mp ((mem_filter.mp hb).2.2 am)).resolve_left ab)
  have earlier : (X.erase x).card ≤ (B ∩ move R x).card := by
    have hit (z) (hz : z ∈ X) : z ≤ y ∧ y-z ∈ R := by
      obtain ⟨v,vr,ev⟩ := mem_image.mp (mem_filter.mp hz).2.1
      rw [← ev]; simp [vr]
    apply card_le_card_of_injOn (fun z => x+(y-z))
    · intro z hz
      obtain ⟨neq,zx⟩ := mem_erase.mp hz
      obtain ⟨zy,r⟩ := hit z zx
      have xz : x ≤ z := min'_le _ _ zx
      refine mem_inter.mpr ⟨?_,mem_image.mpr ⟨_,r,rfl⟩⟩
      by_contra bad
      change x+(y-z) ∉ B at bad
      have lo := mem_range.mp ym
      have below : x + (y-z) < y := by omega
      have mn : y ≤ x+(y-z) := min'_le gaps _ (mem_sdiff.mpr ⟨mem_range.mpr (by omega),bad⟩)
      omega
    intro u hu v hv eq
    have := (hit u (mem_erase.mp hu).2).1
    have := (hit v (mem_erase.mp hv).2).1
    dsimp only at eq
    omega
  have ct := card_union_add_card_inter B (move R x)
  rw [countMove] at ct
  have step := card_erase_add_one xx
  change (adj g S x).card + X.card ≤ _
  omega
end Radar
