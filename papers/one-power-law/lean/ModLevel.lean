import ModPrime
import ModResidue

/-! Sum the residue classes in a single bin, for one nonzero level. -/
namespace PairBound.Modular
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {p : ι → Point} {S : Finset ι}
  {R X Q V D L Y Z A B t : ℕ} {h K : ℤ} {f : Form}

structure Parameters (R X Q V D L Y Z A B t : ℕ) : Prop where
  scale : Scale R X Q V Y
  lp : 0 < L
  ql : Q ≤ R*L
  enough : (2*R)^3*V ≤ D^2
  qz : 2*Q^2 ≤ Z
  vz : 2*V^2 ≤ Z
  rz : R ≤ Z
  tau : tauCap (Z^15) R
  tiny : 3*Q^2 ≤ A^3*Y^2
  ap : 0 < A
  budget : 2^(t+1)*A ≤ B
  ks : 3*Z^15 ≤ A^t

theorem mod_level (s : Parameters R X Q V D L Y Z A B t)
    (inj : simple p S) (box : ∀ i ∈ S, Box R X Q V (p i))
    (pr : ∀ i ∈ S, Primes L (p i)) (hn : h ≠ 0) (small : h.natAbs ≤ R)
    (reg : ∀ i ∈ S, ¬special h R D (p i)) (eq : ∀ i ∈ S, eqn false (p i) = h)
    (same : ∀ i ∈ S, ∀ j ∈ S, bucket Y (p i) = bucket Y (p j))
    (kn : K ≠ 0) (ks : K.natAbs ≤ Z^15)
    (level : ∀ i ∈ S, (f.cubic false).eval (p i).u (p i).v = K)
    (mm : ∀ i ∈ S, f.maps (p i)) :
    S.card ≤ (R+1)^2*(4*B) := by
  have good : (3*K).natAbs ≤ A^t := by
    rw [Int.natAbs_mul,show (3:ℤ).natAbs = 3 by decide]
    exact (Nat.mul_le_mul_left _ ks).trans s.ks
  obtain ⟨P,prime,lo,hi,cop,nz⟩ := auxiliary s.ap s.budget kn good
  let : Fact (Nat.Prime P) := ⟨prime⟩
  let key := residue P ∘ p
  have card : (S.image key).card ≤ 4*P := by
    apply residue_count (g:=f.cubic false) nz
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact agrees (level i hi)
  apply (card_le_mul_card_image_of_maps_to (fun i hi => mem_image_of_mem key hi)
    ((R+1)^2) ?_).trans
  · exact Nat.mul_le_mul_left _ (card.trans (Nat.mul_le_mul_left _ hi))
  intro x _
  let T := S.filter fun i => key i = x
  have sub : T ⊆ S := filter_subset ..
  have n (i) (hi : i ∈ T) (j) (hj : j ∈ T) : near P (p i) (p j) :=
    neighbors (P:=P) ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have rp : 1 ≤ R := le_trans (by decide) s.scale.large
  apply regular_line (p:=p) (S:=T) (fun i a j b => inj i (sub a) j (sub b))
    rp s.lp s.ql (fun i hi => box i (sub hi)) (fun i hi => pr i (sub hi))
    s.enough hn small (fun i hi => reg i (sub hi)) kn
    (f:=f) (fun i hi => level i (sub hi)) (fun i hi => mm i (sub hi))
    (fun i hi => eq i (sub hi))
  intro i a j b k c
  exact collinear s.scale (box i (sub a)) (box j (sub b)) (box k (sub c))
    (same i (sub a) j (sub b)) (same i (sub a) k (sub c)) s.tiny lo cop
    (level i (sub a)) (level j (sub b)) (level k (sub c)) (n i a j b) (n i a k c)

end
end PairBound.Modular
