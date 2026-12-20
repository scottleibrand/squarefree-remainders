import MixedDiv
import MixedReal

/-! Mixed determinant criterion. Only the product of the two
resolutions enters the final cost, exactly as in the real argument. -/
namespace PairBound.Mixed
open Twins Finset Matrix

variable {G N D E R X A : ℕ} {c b : ℤ}

theorem vanish6 {p : Fin 6 → Point}
    (s : ∀ i, Narrow G R X (D*E) A c (rescale D E A (p i)))
    (t : ∀ i, Pad G N b (p i)) (gp : 0 < G) (ap : 0 < A)
    (u : 5760*R^12*X^4 < (A*N)^7) :
    (Matrix.of (fun i => row6 (p i))).det = 0 := by
  let H := D*E
  have e := centered_bound6 _ s
  rw [integral6,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at e
  have hp : 0 < H := (s 0).hp
  have strict : 5760*R^12*H^12*A^5*X^4*G^2 < (A*H)^12*(G^2*N^7) := by
    calc
      _ = 5760*R^12*X^4*(H^12*A^5*G^2) := by ring
      _ < (A*N)^7*(H^12*A^5*G^2) := Nat.mul_lt_mul_of_pos_right u (by positivity)
      _ = _ := by unfold H; ring
  by_contra ne
  have ht := Int.natAbs_le_of_dvd_ne_zero (local6 t) ne
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at ht
  exact strict.not_ge ((Nat.mul_le_mul_left _ ht).trans e)

lemma singular6 {ι : Type} {S : Finset ι} {p : ι → Point}
    (s : ∀ i ∈ S, Narrow G R X (D*E) A c (rescale D E A (p i)))
    (t : ∀ i ∈ S, Pad G N b (p i)) (gp : 0 < G) (ap : 0 < A)
    (u : 5760*R^12*X^4 < (A*N)^7) : ShortKernel.singular S (row6 ∘ p) := by
  intro B h
  choose f hf he using h
  have e : B = Matrix.of fun i => row6 (p (f i)) := Matrix.ext (fun i j => congrFun (he i) j)
  rw [e]
  exact vanish6 (fun i => s _ (hf i)) (fun i => t _ (hf i)) gp ap u

theorem vanish4 {p : Fin 4 → Point}
    (s : ∀ i, Narrow G R X (D*E) A c (rescale D E A (p i)))
    (t : ∀ i, Pad G N b (p i)) (gp : 0 < G) (ap : 0 < A)
    (u : 192*R^7*X^3 < (D*E)^2*(A*N)^3) :
    (Matrix.of (fun i => row4 (p i))).det = 0 := by
  let H := D*E
  have e := centered_bound4 _ s
  rw [integral4,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at e
  have hp : 0 < H := (s 0).hp
  have strict : 192*R^7*H^4*A^3*X^3*G < (A*H)^6*(G*N^3) := by
    calc
      _ = 192*R^7*X^3*(H^4*A^3*G) := by ring
      _ < (D*E)^2*(A*N)^3*(H^4*A^3*G) := Nat.mul_lt_mul_of_pos_right u (by positivity)
      _ = _ := by unfold H; ring
  by_contra ne
  have ht := Int.natAbs_le_of_dvd_ne_zero (local4 t) ne
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at ht
  exact strict.not_ge ((Nat.mul_le_mul_left _ ht).trans e)

lemma singular4 {ι : Type} {S : Finset ι} {p : ι → Point}
    (s : ∀ i ∈ S, Narrow G R X (D*E) A c (rescale D E A (p i)))
    (t : ∀ i ∈ S, Pad G N b (p i)) (gp : 0 < G) (ap : 0 < A)
    (u : 192*R^7*X^3 < (D*E)^2*(A*N)^3) : ShortKernel.singular S (row4 ∘ p) := by
  intro B h
  choose f hf he using h
  have e : B = Matrix.of fun i => row4 (p (f i)) := Matrix.ext (fun i j => congrFun (he i) j)
  rw [e]
  exact vanish4 (fun i => s _ (hf i)) (fun i => t _ (hf i)) gp ap u

end PairBound.Mixed
