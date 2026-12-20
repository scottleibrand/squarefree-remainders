import TwinIntegral

/-! Actual vanishing of the two determinants. The relative sizes of
D and E are unrestricted. -/
namespace PairBound.Twins
open Finset Matrix

variable {D E R X M : ℕ} {c : ℤ}

theorem vanish6 {p : Fin 6 → Point}
    (small : ∀ i, Narrow R X (D*E) M c (rescale D E M (p i)))
    (budget : 5760*R^12*X^4 < M^7) :
    (Matrix.of (fun i => row6 (p i))).det = 0 := by
  let H := D*E
  have e := centered_bound6 _ small
  rw [integral6,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at e
  have hp : 0 < H := (small 0).hp
  have mp : 0 < M := Nat.pos_of_ne_zero (fun z => by rw [z] at budget; simp at budget)
  have strict : 5760*R^12*H^12*M^5*X^4 < (M*H)^12 := by
    calc
      _ = 5760*R^12*X^4*(H^12*M^5) := by ring
      _ < M^7*(H^12*M^5) := Nat.mul_lt_mul_of_pos_right budget (by positivity)
      _ = _ := by ring
  by_contra ne
  exact strict.not_ge ((Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr ne)).trans e)

theorem vanish4 {p : Fin 4 → Point}
    (small : ∀ i, Narrow R X (D*E) M c (rescale D E M (p i)))
    (budget : 192*R^7*X^3 < (D*E)^2*M^3) :
    (Matrix.of (fun i => row4 (p i))).det = 0 := by
  let H := D*E
  have e := centered_bound4 _ small
  rw [integral4,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at e
  have hp : 0 < H := (small 0).hp
  have mp : 0 < M := Nat.pos_of_ne_zero (fun z => by rw [z] at budget; simp at budget)
  have strict : 192*R^7*H^4*M^3*X^3 < (M*H)^6 := by
    calc
      _ = 192*R^7*X^3*(H^4*M^3) := by ring
      _ < H^2*M^3*(H^4*M^3) := Nat.mul_lt_mul_of_pos_right budget (by positivity)
      _ = _ := by ring
  by_contra ne
  exact strict.not_ge ((Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr ne)).trans e)

variable {ι : Type} {S : Finset ι} {p : ι → Point}

lemma singular6 (small : ∀ i ∈ S, Narrow R X (D*E) M c (rescale D E M (p i)))
    (budget : 5760*R^12*X^4 < M^7) : ShortKernel.singular S (row6 ∘ p) := by
  intro A h
  choose f hf he using h
  have e : A = Matrix.of fun i => row6 (p (f i)) := Matrix.ext (fun i j => congrFun (he i) j)
  rw [e]
  exact vanish6 (fun i => small _ (hf i)) budget

lemma singular4 (small : ∀ i ∈ S, Narrow R X (D*E) M c (rescale D E M (p i)))
    (budget : 192*R^7*X^3 < (D*E)^2*M^3) : ShortKernel.singular S (row4 ∘ p) := by
  intro A h
  choose f hf he using h
  have e : A = Matrix.of fun i => row4 (p (f i)) := Matrix.ext (fun i j => congrFun (he i) j)
  rw [e]
  exact vanish4 (fun i => small _ (hf i)) budget

end PairBound.Twins
