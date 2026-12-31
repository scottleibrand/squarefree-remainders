import AiryFubini

/-! Transport a majorant across a segment in either direction. At the left
end this includes the identity of pairings and transfer of integrability. -/
noncomputable section
open Set Real MeasureTheory
namespace AiryODE.Smoothing
variable {X : Type*} [MeasurableSpace X] {ρ : Measure ℝ}
  {m : Model ρ X} {α A u v M h b c C : ℝ} {n k i : ℕ}
  {f g r : ℝ → ℝ} {j : ℕ → Jump m α A u v M}

def Moves (j : ℕ → Jump m α A u v M) (h : ℝ) (i n : ℕ) (f g : ℝ → ℝ) :=
  ∀ w : ℝ → ℝ, Measurable w → (∀ x, 0 ≤ w x) → Integrable (fun x => g x*w x) ρ →
    Integrable (fun x => f x*Jump.path j h w i n x) ρ ∧
      (∫ x, f x*Jump.path j h w i n x ∂ρ) = ∫ x, g x*w x ∂ρ

theorem Moves.add (a : Moves j h i n f g) (b : Moves j h (i+n) k g r) :
    Moves j h i (n+k) f r := by
  intro w mw nw iw
  obtain ⟨p,q⟩ := b w mw nw iw
  obtain ⟨x,y⟩ := a _ (Jump.path_meas j mw h _ _) (Jump.path_nn j nw h _ _) p
  rw [Jump.path_add]
  exact ⟨x,y.trans q⟩

def level (c : ℝ) (n k : ℕ) := (k:ℝ)*c/n
def grow (A h : ℝ) (k : ℕ) := exp (k*(3*A*h^2))

structure Phase (u h c : ℝ) (n : ℕ) : Prop where
  height : 0 < h
  pos : 0 < c
  le : c ≤ 1
  size : 0 < n
  enough : 2*c ≤ n*(u*h^2)

theorem Phase.range (p : Phase u h c n) (hk : k ≤ n) : level c n k ^ 2 ≤ 1 := by
  have a := p.pos
  have hp : (0:ℝ) < n := by exact_mod_cast p.size
  have r : level c n k ≤ 1 := by
    rw [level,div_le_iff₀ hp,one_mul]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) p.le).trans (by exact_mod_cast hk)
  have : 0 ≤ level c n k := by unfold level;positivity
  nlinarith

theorem Phase.inc (p : Phase u h c n) (k : ℕ) {d : ℝ} (hd : u ≤ d) :
    level c n k ≤ level c n (k+1) ∧ 2*(level c n (k+1)-level c n k) ≤ d*h^2 := by
  have hp : (0:ℝ) < n := by exact_mod_cast p.size
  have e : level c n (k+1) - level c n k = c/n := by
    simp only [level,Nat.cast_succ]
    ring
  rw [← sub_nonneg,e,← mul_div_assoc,div_le_iff₀ hp]
  refine ⟨div_nonneg p.pos.le hp.le,p.enough.trans ?_⟩
  rw [mul_comm (d*h^2)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (sq_nonneg _)) hp.le

theorem grow_step (A h : ℝ) (k : ℕ) :
    grow A h (k+1) = grow A h k * exp (3*A*h^2) := by
  simp only [grow,Nat.cast_succ,add_mul,one_mul,exp_add]

theorem Phase.forward (p : Phase u h c n) (ha : 0 < α) (hu : 0 < u)
    (hb : b^2 ≤ 1) (a : Bound h b 0 C f) (j : ℕ → Jump m α A u v M) (i : ℕ) :
    Bound h b c (C*grow A h n) (Jump.path j h f i n) := by
  have step (k : ℕ) (hk : k ≤ n) (i : ℕ) :
      Bound h b (level c n k) (C*grow A h k) (Jump.path j h f i k) := by
    induction k generalizing i with
    | zero => simpa [level,grow,Jump.path] using a
    | succ k ih =>
      obtain ⟨e,r⟩ := p.inc k (j i).charge.1
      rw [grow_step,← mul_assoc,Jump.path]
      exact (ih (by omega) (i+1)).forward (center ((j i).entry ha hu).law)
        m.meas hb p.height e (p.range hk) r
  have hp : (0:ℝ) < n := by exact_mod_cast p.size
  rw [← show level c n n = c by unfold level;field_simp]
  exact step n le_rfl i

variable [IsLocallyFiniteMeasure ρ] in
theorem Phase.reverse (p : Phase u h c n) (ha : 0 < α) (hu : 0 < u)
    (hb : b^2 ≤ 1) (a : Bound h b 0 C f) (j : ℕ → Jump m α A u v M) (i : ℕ) :
    ∃ g, Bound h b c (C*grow A h n) g ∧ Moves j h i n f g ∧ ∀ x < 0, g x = 0 := by
  have step (k : ℕ) (hk : k ≤ n) :
      ∃ g, Bound h b (level c n k) (C*grow A h k) g ∧ Moves j h i k f g ∧
        (0 < k → ∀ x < 0, g x = 0) := by
    induction k with
    | zero =>
      refine ⟨f,by simpa [level,grow] using a,?_,by omega⟩
      exact fun _ _ _ iw => ⟨iw,rfl⟩
    | succ k ih =>
      obtain ⟨g,ag,mv,_⟩ := ih (by omega)
      obtain ⟨e,r⟩ := p.inc k (j (i+k)).charge.1
      obtain ⟨z,bnd⟩ := ag.reverse (center ((j (i+k)).entry ha hu).law)
        m.meas hb p.height e (p.range (by omega)) r
      rw [grow_step,← mul_assoc]
      refine ⟨_,z,mv.add ?_,fun _ _ h => cut_left h _⟩
      intro w mw nw iw
      exact transpose m.meas m.shift ag.meas mw ag.nn nw bnd iw
  have hp : (0:ℝ) < n := by exact_mod_cast p.size
  rw [← show level c n n = c by unfold level;field_simp]
  obtain ⟨g,w,x,y⟩ := step n le_rfl
  exact ⟨g,w,x,y p.size⟩

#print axioms Moves.add
#print axioms Phase.forward
#print axioms Phase.reverse
end AiryODE.Smoothing

namespace AiryODE.Smoothing
variable {X : Type*} [MeasurableSpace X] {ρ : Measure ℝ}
  {m : Model ρ X} {α A u v M h c C : ℝ} {n : ℕ} {f : ℝ → ℝ}

theorem Bound.reset (b : Bound h c c C f) : Bound h 0 0 C f := by
  refine ⟨b.meas,b.nn,b.Cnn,?_⟩
  intro y hy
  rw [ramp_same]
  simpa only [ramp_same] using b.le y hy

theorem Phase.finish (p : Phase u h c n) (ha : 0 < α) (hu : 0 < u)
    (a : Bound h c 0 C f) (j : ℕ → Jump m α A u v M) (i : ℕ) :
    Bound h 0 c (C*grow A h n*grow A h n) (Jump.path j h f i (n+n)) ∧
      ∀ x < 0, Jump.path j h f i (n+n) x = 0 := by
  have r := p.forward ha hu (by nlinarith [p.le,p.pos]) a j (i+n)
  constructor
  · rw [Jump.path_add]
    exact p.forward ha hu (by norm_num) r.reset j i
  intro x hx
  have e : n+n = (n+n-1)+1 := by have := p.size;omega
  rw [e,Jump.path,kernel,cut_left hx]

variable [IsLocallyFiniteMeasure ρ] in
theorem Phase.start (p : Phase u h c n) (ha : 0 < α) (hu : 0 < u)
    (a : Bound h c 0 C f) (j : ℕ → Jump m α A u v M) (i : ℕ) :
    ∃ g, Bound h 0 c (C*grow A h n*grow A h n) g ∧
      Moves j h i (n+n) f g ∧ ∀ x < 0, g x = 0 := by
  obtain ⟨g,b,v,_⟩ := p.reverse ha hu (by nlinarith [p.le,p.pos]) a j i
  obtain ⟨w,y,l,z⟩ := p.reverse ha hu (by norm_num) b.reset j (i+n)
  exact ⟨w,y,v.add l,z⟩

#print axioms Phase.finish
#print axioms Phase.start
end AiryODE.Smoothing
