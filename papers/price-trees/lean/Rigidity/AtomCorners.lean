import Rigidity.AtomFibre

/-! In a history fibre the four endpoint assignments form a
parallelogram. Once one whole letter lies in the tested space, every
fixed pair of endpoint bits has constant membership. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section

variable {k : ℕ} {X : Set (BitColumn k)} {W : RowSpace k} {i j : Fin k}
  {x y z : BitColumn k}

def atomHit (X : Set (BitColumn k)) (W : RowSpace k) (E : BitColumn k → Prop) :=
  ∃ x ∈ X, E x ∧ liftBits x ∈ W

def atomPure (X : Set (BitColumn k)) (W : RowSpace k) (E : BitColumn k → Prop) :=
  ∀ x ∈ X, E x → liftBits x ∈ W

def atomSign (i j : Fin k) (b : Bool) (x : BitColumn k) := x i = b ∧ x j = !b
def atomEqual (i j : Fin k) (x : BitColumn k) := x i = x j

private theorem bad_square (hc : atomClosed X) (hn : ¬atomLinked X i j)
    (hi : atomFree X i) (hj : atomFree X j)
    (hx : x ∈ X) (hbad : liftBits x ∉ W) (hz : z ∈ X)
    (hp : ∀ s ∈ X, s i = z i → s j = z j → liftBits s ∈ W)
    (h : ∀ y ∈ X, y i ≠ x i ∨ y j ≠ x j →
      ∃ u ∈ X, liftBits u ∈ W ∧ u i = y i ∧ u j = y j) : False := by
  have g (a b) (he : a ≠ x i ∨ b ≠ x j) : liftBits (atomPut X i j a b x) ∈ W := by
    have hm := atomPut_both hc hi hj hx a b
    obtain ⟨u,hu,hu',he₁,he₂⟩ := h _ hm (by rw [atomPut_left hn,atomPut_right]; exact he)
    by_contra h'
    exact (atom_bad_diff hc hn hm h' hu hu' hz hp).elim (fun e => e he₁.symm) (fun e => e he₂.symm)
  exact (atom_bad_corner i j hx hbad).elim
    (fun e => e (g _ _ (.inl (by simp))))
    (fun he => he.elim (fun e => e (g _ _ (.inr (by simp)))) (fun e => e (g _ _ (.inl (by simp)))))

theorem atom_zero_pure (hc : atomClosed X) (hn : ¬atomLinked X i j)
    (hx : x ∈ X) (hbad : liftBits x ∉ W)
    (hz : atomHit X W (atomEqual i j)) (hp : atomPure X W (atomEqual i j)) :
    ¬atomHit X W (fun y => ¬ atomEqual i j y) := by
  obtain ⟨z,hz,hz',_⟩ := hz
  rintro ⟨y,hy,hy',hyw⟩
  have hb : x i ≠ x j := fun e => hbad (hp x hx e)
  have hzy : ∀ u ∈ X, u i = z i → u j = z j → liftBits u ∈ W :=
    fun u hu h₁ h₂ => hp u hu (h₁.trans ((show z i = z j from hz').trans h₂.symm))
  have he := atom_bad_diff hc hn hx hbad hy hyw hz hzy
  unfold atomEqual at hy'
  have hx₁ := Bool.eq_false_or_eq_true (x i)
  have hx₂ := Bool.eq_false_or_eq_true (x j)
  have hy₁ := Bool.eq_false_or_eq_true (y i)
  have hy₂ := Bool.eq_false_or_eq_true (y j)
  have hd : x i ≠ y i ∧ x j ≠ y j := by grind
  apply bad_square hc hn ⟨x,hx,y,hy,hd.1⟩ ⟨x,hx,y,hy,hd.2⟩ hx hbad hz hzy
  intro u hu h
  have hu₁ := Bool.eq_false_or_eq_true (u i)
  have hu₂ := Bool.eq_false_or_eq_true (u j)
  by_cases ht : u i = u j
  · exact ⟨u,hu,hp u hu ht,rfl,rfl⟩
  exact ⟨y,hy,hyw,by grind,by grind⟩

theorem atom_sign_pure {b : Bool} (hc : atomClosed X) (hn : ¬atomLinked X i j)
    (hx : x ∈ X) (hbad : liftBits x ∉ W)
    (hz : atomHit X W (atomSign i j b)) (hp : atomPure X W (atomSign i j b))
    (hy : atomHit X W (atomEqual i j)) :
    atomFree X i ∧ atomFree X j ∧ ¬atomHit X W (atomSign i j (!b)) := by
  obtain ⟨z,hz,⟨hz₁,hz₂⟩,hzw⟩ := hz
  obtain ⟨y,hy,hy',hyw⟩ := hy
  have hzy : ∀ u ∈ X, u i = z i → u j = z j → liftBits u ∈ W :=
    fun u hu h₁ h₂ => hp u hu ⟨h₁.trans hz₁,h₂.trans hz₂⟩
  have hd := atom_bad_diff hc hn hx hbad hy hyw hz hzy
  have hd' := atom_bad_diff hc hn hx hbad hz hzw hz hzy
  unfold atomEqual at hy'
  have hx₁ := Bool.eq_false_or_eq_true (x i)
  have hx₂ := Bool.eq_false_or_eq_true (x j)
  have hy₁ := Bool.eq_false_or_eq_true (y i)
  have hb := Bool.eq_false_or_eq_true b
  have hi : atomFree X i := by
    by_cases e : x i = y i
    · exact ⟨x,hx,z,hz,by grind⟩
    exact ⟨x,hx,y,hy,e⟩
  have hj : atomFree X j := by
    by_cases e : x j = y j
    · exact ⟨x,hx,z,hz,by grind⟩
    exact ⟨x,hx,y,hy,e⟩
  refine ⟨hi,hj,?_⟩
  rintro ⟨v,hv,⟨hv₁,hv₂⟩,hvw⟩
  have hd'' := atom_bad_diff hc hn hx hbad hv hvw hz hzy
  apply bad_square hc hn hi hj hx hbad hz hzy
  intro u hu h
  have hu₁ := Bool.eq_false_or_eq_true (u i)
  have hu₂ := Bool.eq_false_or_eq_true (u j)
  by_cases he : u i = u j
  · exact ⟨y,hy,hyw,by grind,by grind⟩
  by_cases e : u i = b
  · exact ⟨z,hz,hzw,by grind,by grind⟩
  exact ⟨v,hv,hvw,by grind,by grind⟩

end
end Rigidity
