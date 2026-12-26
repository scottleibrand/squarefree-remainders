import HolePairs
namespace FuturePair.Cooperate
open Finset ShiftGap Strip Envelope
noncomputable section
set_option maxHeartbeats 2600000

variable {v u s : Finset ℕ} {r a b n D K : ℕ}
theorem distanceTotal (X : ℕ → ℕ) (strict : StrictMono X)
    (periodic : ∀ i, X (i+K) = X i + D) (i j : ℕ) (ij : i ≤ j) :
    ∑ k ∈ range K, (X (k+j)-X (k+i)) = D*(j-i) := by
  have shift (t : ℕ) : ∑ k ∈ range K, X (k+t) = (∑ k ∈ range K, X k) + D*t := by
    induction t with
    | zero => simp
    | succ t ih =>
      have e := sum_range_succ' (fun k => X (k+t)) K
      rw [sum_range_succ,ih,add_comm K t,periodic] at e
      simp only [zero_add,add_assoc,add_comm 1 t] at e
      rw [Nat.mul_succ]
      omega
  have eq : (∑ k ∈ range K, (X (k+j)-X (k+i))) + (∑ k ∈ range K, X (k+i)) =
      ∑ k ∈ range K, X (k+j) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun k _ => Nat.sub_add_cancel (strict.monotone (Nat.add_le_add_left ij k)))
  rw [shift,shift] at eq
  rw [Nat.mul_sub]
  omega

theorem triangle (m : ℕ) :
    6*(∑ j ∈ range m, ∑ i ∈ range j, (j-i)) + m = m^3 := by
  have aux (j : ℕ) : 2*(∑ i ∈ range j, (j-i)) = j*(j+1) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ']
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      nlinarith
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    nlinarith [aux m]

lemma pairSum (m w : ℕ) :
    2*(∑ j ∈ range m, ∑ _i ∈ range j, w) = w*(m*m-m) := by
  have aux (j : ℕ) : 2*(∑ i ∈ range j, ∑ _k ∈ range i, w) + w*j = w*(j*j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ,sum_const,card_range,smul_eq_mul]
      nlinarith
  rw [Nat.mul_sub]
  have := aux m
  omega

theorem budget {t : ℕ} (hs : Good s) (cover : Covers s n) (pr : r.Prime)
    (sub : u ⊆ active s r) (big : ∀ p ∈ u, 2^b ≤ p)
    (inc : v ⊆ u) (large : ∀ p ∈ v, 2^(b+a) ≤ p)
    (bonus : t = 0 ∨ (t = 1 ∧ a = 0 ∧ shortCap u r b))
    (X : ℕ → ℕ) (strict : StrictMono X)
    (holes : ∀ i, hole s r n (r*X i)) (periodic : ∀ i, X (i+K) = X i + D) (m : ℕ) :
    12*(b+a)*K*(m*r) + 3*K*t*(r+1)*(m*m-m) ≤ 12*b*K*(u.card+m*(active s r \ u).card) +
      12*a*K*(v.card+m*(active s r \ v).card) + (r+t)*D*(m^3-m) := by
  have total : (∑ k ∈ range K, ∑ j ∈ range m, ∑ i ∈ range j, (X (k+j)-X (k+i))) =
      D*(∑ j ∈ range m, ∑ i ∈ range j, (j-i)) := by
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm,mul_sum]
    exact sum_congr rfl (fun i hi => distanceTotal X strict periodic i j (mem_range.mp hi).le)
  have h := sum_le_sum (s:=range K) fun k _ => window hs cover pr sub big inc large bonus X strict holes k m
  rw [sum_const,sum_add_distrib,sum_const,← mul_sum,total,card_range,
      smul_eq_mul,smul_eq_mul] at h
  rw [← triangle m,Nat.add_sub_cancel]
  have add := congrArg (fun x : ℕ => 3*K*x) (pairSum m (t*(r+1)))
  nlinarith only [h,add]

#print axioms budget
end
end FuturePair.Cooperate
