import ModExceptional
import Mathlib.Data.Int.Interval

/-! The exceptional points cost one short code per integer over the
whole band. Remove them once, before splitting into bins or levels. -/
namespace PairBound.Modular
open Finset
open scoped Classical

variable {ι : Type} {p : ι → Point} {S : Finset ι}
  {R X Q V D L : ℕ} {h K : ℤ} {f : Form}

/-- The user of this lemma only needs that u and s determine the index. -/
theorem special_count (box : ∀ i ∈ S, Box R X Q V (p i))
    (one : ∀ i ∈ S, ∀ j ∈ S, (p i).u = (p j).u → (p i).s = (p j).s → i = j)
    (all : ∀ i ∈ S, special h R D (p i)) :
    S.card ≤ (2*D+1)*(4*R+1)*Q := by
  unfold special at all
  choose! b t hb ht tn c using all
  let key (i : ι) := ((b i,t i),(p i).u)
  let A := (Icc (-(D:ℤ)) D ×ˢ Icc (-(↑(2*R):ℤ)) ↑(2*R)) ×ˢ Icc (1:ℤ) Q
  have maps : Set.MapsTo key ↑S ↑A := by
    intro i hi
    have a := hb i hi
    have d := ht i hi
    have u := (box i hi).up
    have v := (box i hi).uq
    simp only [mem_coe,A,key,mem_product,mem_Icc]
    omega
  have inj : Set.InjOn key ↑S := by
    intro i hi j hj eq
    obtain ⟨⟨bb,tt⟩,uu⟩ : (b i = b j ∧ t i = t j) ∧ (p i).u = (p j).u := by
      simpa [key] using eq
    apply one i hi j hj uu
    apply mul_left_cancel₀ (pow_ne_zero 3 (tn j hj))
    have e := c i hi
    unfold code at e
    rw [bb,tt,uu] at e
    exact e.trans (c j hj).symm
  apply (card_le_card_of_injOn _ maps inj).trans
  simp only [A,card_product,Int.card_Icc]
  gcongr <;> omega

theorem regular_line (inj : simple p S) (rp : 1 ≤ R) (lp : 0 < L) (ql : Q ≤ R*L)
    (box : ∀ i ∈ S, Box R X Q V (p i)) (pr : ∀ i ∈ S, Primes L (p i))
    (enough : (2*R)^3*V ≤ D^2) (hn : h ≠ 0) (small : h.natAbs ≤ R)
    (reg : ∀ i ∈ S, ¬special h R D (p i))
    (kn : K ≠ 0) (level : ∀ i ∈ S, (f.cubic false).eval (p i).u (p i).v = K)
    (mm : ∀ i ∈ S, f.maps (p i)) (eq : ∀ i ∈ S, eqn false (p i) = h)
    (col : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, area (p i) (p j) (p k) = 0) :
    S.card ≤ (R+1)^2 := by
  by_contra! lots
  have many : 3 < S.card :=
    lt_of_lt_of_le (by decide : 3 < (1+1)^2)
      ((Nat.pow_le_pow_left (Nat.add_le_add_right rp 1) 2).trans lots.le)
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < S.card)
  obtain ⟨a,b,t,cop,al,bl,tn,line⟩ := short_line inj lots lp (fun j hj =>
    ⟨(box j hj).up.le,(box j hj).vp.le,(box j hj).uq.trans (Int.ofNat_le.mpr ql),
     (box j hj).vq.trans (Int.ofNat_le.mpr ql)⟩) col
  have d := on_line inj many (fun j hj => (box j hj).vp) kn level line mm eq i hi
  exact reg i hi (short_code (box i hi) (pr i hi) hn small enough cop al bl tn
    (line i hi) d.1 d.2)

end PairBound.Modular
