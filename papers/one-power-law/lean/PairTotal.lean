import PairLevels
import PairBins

/-! Sum the per-level bound over rational bins and denominators.
The dyadic harmonic estimate uses only natural numbers. -/
namespace PairBound
open Finset
open scoped Classical
noncomputable section

lemma dyadic_sum (W m : ℕ) :
    ∑ b ∈ Ioc 0 (2^m:ℕ), W/b ≤ (m+1)*W := by
  induction m with
  | zero => simp [show Ioc (0:ℕ) 1 = {1} by decide]
  | succ m ih =>
    let y := (2:ℕ)^m
    have yp : 0 < y := by unfold y;positivity
    rw [pow_succ,← sum_Ioc_consecutive (fun b => W/b) (Nat.zero_le y) (by omega)]
    apply (Nat.add_le_add ih (show ∑ b ∈ Ioc y (y*2), W/b ≤ W from ?_)).trans
    · rw [add_mul (m+1) 1,one_mul]
    calc
      _ ≤ ∑ _ ∈ Ioc y (y*2), W/y := sum_le_sum
        (fun _ hb => Nat.div_le_div_left (mem_Ioc.mp hb).1.le yp)
      _ = W/y*y := by
        rw [sum_const,smul_eq_mul,Nat.card_Ioc,show y*2-y=y by omega,mul_comm]
      _ ≤ _ := Nat.div_mul_le_self W y

lemma bin_sum {m Y : ℕ} (W : ℕ) (power : Y = 2^m) :
    ∑ b ∈ Ioc 0 Y, ((2*(2*W/Y)+1)*3 + (W/b+1)) ≤ 4*Y+(m+13)*W := by
  have d : ∑ b ∈ Ioc 0 Y, W/b ≤ (m+1)*W := power ▸ dyadic_sum W m
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    Nat.card_Ioc,Nat.sub_zero]
  linarith [Nat.div_mul_le_self (2*W) Y]

variable {ι : Type} {p : ι → Point} {S : Finset ι} {h : ℤ} {W Y K Z R m : ℕ} {rev : Bool}

def group (Y : ℕ) (p : ι → Point) (S : Finset ι) (i : ℕ) :=
  S.filter (fun j => bucket Y (p j) = i)

theorem total (inj : simple p S) (inj' : simple (Point.swap ∘ p) S)
    (f : ∀ i, flat p (group Y p S i)) (g : wedges p S Z)
    (nz : h ≠ 0) (small : h.natAbs ≤ Z) (eq : ∀ i ∈ S, eqn rev (p i) = h)
    (rp : 1 ≤ R) (τ : tauCap (Z^15) R) (power : Y = 2^m)
    (rangeV : ∀ i ∈ S, 0 < (p i).v ∧ (p i).v ≤ W)
    (rangeU : ∀ i ∈ S, 0 ≤ (p i).U ∧ (p i).U ≤ K) :
    S.card ≤ 9*(K+1)*Y*(2*R)*(4*Y+(m+13)*W) := by
  have yp : 0 < Y := by rw [power];positivity
  have togrid (j : ι) (hj : j ∈ S) : bucket Y (p j) ∈ grid K Y := by
    apply mem_Icc.mpr
    refine ⟨Nat.zero_le _,?_⟩
    have n := (rangeU j hj).1
    have le := Nat.floor_le (show 0 ≤ (Y:ℝ)^2*(p j).U by positivity)
    have t := le.trans (mul_le_mul_of_nonneg_left (rangeU j hj).2 (sq_nonneg _))
    rw [mul_comm _ (K:ℝ)] at t
    unfold bucket
    exact_mod_cast t
  have per (i : ℕ) :
      (group Y p S i).card ≤ 2*R*((2*(2*W/Y)+1)*3 + (W/(approx Y i).den+1)) := by
    let T := group Y p S i
    have sub : T ⊆ S := filter_subset ..
    exact levels (p:=p) (fun a ha b hb => inj a (sub ha) b (sub hb))
      (fun a ha b hb => inj' a (sub ha) b (sub hb)) (f i)
      (fun a ha b hb => g a (sub ha) b (sub hb)) nz small
      (fun a ha => eq a (sub ha)) rp τ (approx Y i).den_pos (reduced _)
      (fun j hj => ⟨(rangeV j (sub hj)).1.le,(rangeV j (sub hj)).2⟩)
      (fun j hj => line_bound yp (good yp i) (rangeV j (sub hj)).1
        (rangeV j (sub hj)).2 (rangeU j (sub hj)).1 (mem_filter.mp hj).2)
  have map (i : ℕ) (_ : i ∈ grid K Y) : (approx Y i).den ∈ Ioc 0 Y :=
    mem_Ioc.mpr ⟨(approx Y i).den_pos,(good yp i).1⟩
  rw [card_eq_sum_card_fiberwise (f:=fun j => bucket Y (p j)) (t:=grid K Y)
    (fun j hj => togrid j hj)]
  change ∑ i ∈ grid K Y, (group Y p S i).card ≤ _
  rw [← sum_fiberwise_of_maps_to map]
  apply le_trans _ (Nat.mul_le_mul_left (9*(K+1)*Y*(2*R)) (bin_sum W power))
  rw [mul_sum]
  apply sum_le_sum
  intro b hb
  have cnt := layer_count K (mem_Ioc.mp hb).1 (mem_Ioc.mp hb).2
  apply le_trans (b:=∑ _ ∈ layer K Y b, 2*R*((2*(2*W/Y)+1)*3+(W/b+1)))
  · apply sum_le_sum
    intro i hi
    rw [← (mem_filter.mp hi).2]
    exact per i
  rw [sum_const,smul_eq_mul,mul_assoc (9*(K+1)*Y)]
  exact Nat.mul_le_mul_right _ cnt

end
end PairBound
