import PairFourierWindow
import PairCRTPeriodic

/-! Explicit unnormalized inversion with a squared Fourier window.
The input can be evaluated at negative differences by periodicity. -/
namespace PairFourier
open Finset PairCRT PairSieve
open scoped Classical
noncomputable section
variable {N e h p q L K : ℕ} [NeZero N] {t : ℤ} {W : Finset ℕ}

def ft (f : ZMod N → ℂ) (c : ZMod N) := ∑ v, f v * ZMod.stdAddChar (c*v)

lemma invert (f : ZMod N → ℂ) (x : ZMod N) :
    ∑ c, ft f c * ZMod.stdAddChar (c*(-x)) = N*f x := by
  simp only [ft,sum_mul,mul_assoc,← AddChar.map_add_eq_mul,← mul_add]
  rw [sum_comm]
  simp only [← mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N), ZMod.card]
  rw [sum_eq_single x]
  · simp [mul_comm]
  · intro v _ ne
    simp [← sub_eq_add_neg,sub_ne_zero.mpr ne]
  simp

lemma smooth (L : ℕ) (f : ZMod N → ℂ) :
    ∑ c, ft f c * (amp L c:ℂ) =
      (N:ℂ) * ∑ a ∈ range L, ∑ b ∈ range L, f ((a:ZMod N)-(b:ZMod N)) := by
  simp only [amp_eq,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro a _
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro b _
  simpa only [neg_sub] using invert f ((a:ZMod N)-(b:ZMod N))

lemma smooth2 (L K : ℕ) (f : ZMod N → ZMod N → ℂ) :
    (∑ d, (∑ c, ft (fun v => ft (f v) d) c * (amp L c:ℂ)) * (amp K d:ℂ)) =
      (N:ℂ)^2 * ∑ a ∈ range L, ∑ b ∈ range L,
        ∑ i ∈ range K, ∑ j ∈ range K,
          f ((a:ZMod N)-(b:ZMod N)) ((i:ZMod N)-(j:ZMod N)) := by
  simp_rw [smooth L]
  simp only [mul_assoc,sum_mul,← mul_sum,sq]
  congr 1
  rw [sum_comm]
  conv_rhs => rw [mul_sum]
  apply sum_congr rfl
  intro a _
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro b _
  exact smooth K _

lemma expand [NeZero (h*p*q)] (c d : ZMod (h*p*q)) (t : ℤ) :
    completed h p q t c d =
      ft (fun v => ft (fun j => (term h p q t v.val j.val:ℂ)) d) c := by
  simp only [ft,completed,AddChar.map_add_eq_mul,sum_mul]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro j _
  ring

theorem pair_invert [NeZero (h*p*q)] (t : ℤ) (L K : ℕ) :
    (∑ d : ZMod (h*p*q), (∑ c, completed h p q t c d * (amp L c:ℂ)) * (amp K d:ℂ)) =
      ((h:ℂ)*p*q)^2 * (tent h p q t L K:ℂ) := by
  simp_rw [expand]
  rw [smooth2]
  simp only [tent,Complex.ofReal_sum,Nat.cast_mul]
  congr 1
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simpa only [Int.cast_sub,Int.cast_natCast] using
    congrArg Complex.ofReal (term_periodic (h:=h) (p:=p) (q:=q) t ((a:ℤ)-b) ((i:ℤ)-j))

#print axioms pair_invert
end
end PairFourier
