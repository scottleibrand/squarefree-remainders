import Rigidity.AtomInputs
import Rigidity.ConvAtoms

/-! A fibre obtained by fixing some pair differences. If a bit can vary,
it may be changed together with all coordinates forced equal to it.
This requires no tree hypothesis. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section

variable {k : ℕ} {X : Set (BitColumn k)} {i j a b : Fin k}
  {x y : BitColumn k}

def atomLinked (X : Set (BitColumn k)) (i j : Fin k) :=
  ∀ x ∈ X, x i = x j

def atomFree (X : Set (BitColumn k)) (i : Fin k) :=
  ∃ x ∈ X, ∃ y ∈ X, x i ≠ y i

def atomAlter (X : Set (BitColumn k)) (i : Fin k) (d : Bool) (x : BitColumn k) :=
  fun z => if atomLinked X i z then d else x z

def atomClosed (X : Set (BitColumn k)) :=
  ∀ i, atomFree X i → ∀ d, ∀ x ∈ X, atomAlter X i d x ∈ X

theorem atomLinked.symm (h : atomLinked X i j) : atomLinked X j i :=
  fun _ hx => (h _ hx).symm

theorem atomAlter_here (X : Set (BitColumn k)) (x : BitColumn k) (d : Bool) (i : Fin k) :
    atomAlter X i d x i = d := ite_eq_left fun _ _ => rfl

theorem atomAlter_cross (h : ¬ atomLinked X i j) (x : BitColumn k) (d : Bool) :
    atomAlter X i d x j = x j := ite_eq_right h

theorem atomAlter_same (hx : x ∈ X) (i : Fin k) :
    atomAlter X i (x i) x = x := by
  funext z
  unfold atomAlter
  split
  · exact ‹atomLinked X i z› x hx
  rfl

private theorem atom_edge_fixed (h : ∀ x ∈ X, ∀ y ∈ X,
    liftBits x b - liftBits x a = liftBits y b - liftBits y a)
    (hi : atomFree X i) (ha : atomLinked X i a) : atomLinked X i b := by
  obtain ⟨x,hx,y,hy,hn⟩ := hi
  have eq := h x hx y hy
  have hm : x a ≠ y a := fun e => hn ((ha x hx).trans (e.trans (ha y hy).symm))
  have hh : liftBits x b - liftBits x a = 0 := by
    unfold liftBits at eq ⊢
    cases h₁ : x a <;> cases h₂ : x b <;> cases h₃ : y a <;> cases h₄ : y b <;>
      simp [h₁,h₂,h₃,h₄] at hm eq ⊢
    all_goals linarith
  intro z hz
  have ez := (h z hz x hx).trans hh
  rw [ha z hz]
  cases h₁ : z a <;> cases h₂ : z b <;> simp [liftBits,h₁,h₂] at ez ⊢

theorem atomAlter_edge (h : ∀ x ∈ X, ∀ y ∈ X,
    liftBits x b - liftBits x a = liftBits y b - liftBits y a)
    (hi : atomFree X i) (hx : x ∈ X) (d : Bool) :
    liftBits (atomAlter X i d x) b - liftBits (atomAlter X i d x) a =
    liftBits x b - liftBits x a := by
  by_cases ha : atomLinked X i a
  · have hb := atom_edge_fixed h hi ha
    simp [liftBits,atomAlter,ha,hb,(hb x hx).symm,(ha x hx).symm]
  have hb : ¬atomLinked X i b :=
    fun he => ha (atom_edge_fixed (a := b) (b := a)
      (fun u hu v hv => by linarith [h u hu v hv]) hi he)
  simp [liftBits,atomAlter,ha,hb]

def atomPut (X : Set (BitColumn k)) (i j : Fin k) (a b : Bool) (x : BitColumn k) :=
  atomAlter X j b (atomAlter X i a x)

theorem atomPut_left (h : ¬atomLinked X i j) (a b : Bool) (x : BitColumn k) :
    atomPut X i j a b x i = a := by
  rw [atomPut,atomAlter_cross (show ¬atomLinked X j i from fun e => h e.symm),atomAlter_here]

theorem atomPut_right (X : Set (BitColumn k)) (i j : Fin k) (a b : Bool) (x : BitColumn k) :
    atomPut X i j a b x j = b := atomAlter_here ..

theorem atomPut_mem (hc : atomClosed X) (j i : Fin k) (hx : x ∈ X)
    (hy : y ∈ X) : atomPut X i j (y i) (y j) x ∈ X := by
  have hi : atomAlter X i (y i) x ∈ X := by
    by_cases he : x i = y i
    · rwa [←he,atomAlter_same hx]
    exact hc _ ⟨x,hx,y,hy,he⟩ _ _ hx
  unfold atomPut
  by_cases he : atomAlter X i (y i) x j = y j
  · rwa [←he,atomAlter_same hi]
  exact hc _ ⟨_,hi,y,hy,he⟩ _ _ hi

theorem atomPut_delta (hx : x ∈ X) (hy : y ∈ X) (hi : x i = y i) (hj : x j = y j)
    (u v : Bool) : liftBits (atomPut X i j u v x) - liftBits (atomPut X i j u v y) =
      liftBits x - liftBits y := by
  funext z
  by_cases hz : atomLinked X j z
  · have e := (hz x hx).symm.trans (hj.trans (hz y hy))
    simp [liftBits,atomPut,atomAlter,hz,e]
  by_cases hh : atomLinked X i z
  · have e := (hh x hx).symm.trans (hi.trans (hh y hy))
    simp [liftBits,atomPut,atomAlter,hz,hh,e]
  simp [liftBits,atomPut,atomAlter,hz,hh]

theorem atomPut_rectangle (X : Set (BitColumn k)) (i j : Fin k) (x : BitColumn k) (u v : Bool) :
    liftBits (atomPut X i j u v x) + liftBits (atomPut X i j (!u) (!v) x) =
    liftBits (atomPut X i j u (!v) x) + liftBits (atomPut X i j (!u) v x) := by
  funext z
  by_cases hz : atomLinked X j z
  · simp [liftBits,atomPut,atomAlter,hz,add_comm]
  simp [liftBits,atomPut,atomAlter,hz]


variable {W : RowSpace k} {z : BitColumn k}

theorem atomPut_same (hx : x ∈ X) (i j : Fin k) : atomPut X i j (x i) (x j) x = x := by
  rw [atomPut,atomAlter_same hx,atomAlter_same hx]

theorem atomPut_both (hc : atomClosed X) (hi : atomFree X i) (hj : atomFree X j)
    (hx : x ∈ X) (u v : Bool) : atomPut X i j u v x ∈ X := hc j hj _ _ (hc i hi _ _ hx)

theorem atom_bad_diff (hc : atomClosed X) (h : ¬atomLinked X i j)
    (hx : x ∈ X) (hbad : liftBits x ∉ W) (hy : y ∈ X) (hgood : liftBits y ∈ W)
    (hz : z ∈ X) (hp : ∀ s ∈ X, s i = z i → s j = z j → liftBits s ∈ W) :
    x i ≠ y i ∨ x j ≠ y j := by
  by_contra! hn
  have hu := hp _ (atomPut_mem hc j i hx hz) (atomPut_left h ..) (atomPut_right ..)
  have hv := hp _ (atomPut_mem hc j i hy hz) (atomPut_left h ..) (atomPut_right ..)
  have hd := W.sub_mem hu hv
  rw [atomPut_delta hx hy hn.1 hn.2] at hd
  exact hbad (by simpa using W.add_mem hd hgood)

theorem atom_bad_corner (i j : Fin k)
    (hx : x ∈ X) (hbad : liftBits x ∉ W) :
    liftBits (atomPut X i j (!(x i)) (!(x j)) x) ∉ W ∨
    liftBits (atomPut X i j (x i) (!(x j)) x) ∉ W ∨
    liftBits (atomPut X i j (!(x i)) (x j) x) ∉ W := by
  by_contra! hn
  have he := atomPut_rectangle X i j x (x i) (x j)
  rw [atomPut_same hx] at he
  have hmem := W.add_mem hn.2.1 hn.2.2
  rw [←he] at hmem
  exact hbad (by simpa using W.sub_mem hmem hn.1)

end
end Rigidity
