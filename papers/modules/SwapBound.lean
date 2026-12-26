import SwapCost

/-! Uniform comparison. The threshold is independent of the ambient size
and the chosen one-way family. -/
namespace SwapCounts
open Finset
noncomputable section
variable {F G : Family} {U A B : Finset ℕ} {k l K t : ℕ} {δ η : ℝ}

lemma enough (hk : k+l = U.card) (need : 2 ≤ δ^2 * (K:ℝ)) (lo : K ≤ k) (hi : K ≤ l) :
    (U.card:ℝ) ≤ δ^2 * (k*l:ℝ) := by
  have kl := mul_le_mul_of_nonneg_left (show (K:ℝ) ≤ k by exact_mod_cast lo) (sq_nonneg δ)
  have ll := mul_le_mul_of_nonneg_left (show (K:ℝ) ≤ l by exact_mod_cast hi) (sq_nonneg δ)
  rw [← hk,Nat.cast_add]
  linarith only [mul_le_mul_of_nonneg_right (need.trans kl) (Nat.cast_nonneg (α:=ℝ) l),
    mul_le_mul_of_nonneg_right (need.trans ll) (Nat.cast_nonneg (α:=ℝ) k)]

theorem one_step (dp : 0 < δ) (hk : k+l = U.card) (kp : 0 < k) (lp : 0 < l)
    (a : A ⊆ U) (b : B ⊆ U) (am : U.card ≤ t*A.card) (bm : U.card ≤ t*B.card)
    (size : (U.card:ℝ) ≤ δ^2 * (k*l:ℝ))
    (f : F ⊆ powersetCard k U) (g : G ⊆ powersetCard k U) (flow : sends F G A B) :
    (F.card:ℝ) ≤ G.card + 2 * δ * (t:ℝ)^2 * (powersetCard k U).card := by
  have ap : 0 < A.card := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at am;omega)
  have bp : 0 < B.card := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at bm;omega)
  have s : 0 < scale k l A B := by unfold scale;positivity
  rw [add_comm,← sub_le_iff_le_add]
  apply le_of_mul_le_mul_right _ s
  refine (imbalance dp hk a b size f g flow).trans ?_
  have main : (U.card:ℝ)^2 ≤ (t:ℝ)^2 * (A.card*B.card:ℝ) := by
    rw [sq,sq,mul_mul_mul_comm]
    exact_mod_cast Nat.mul_le_mul am bm
  unfold err scale
  calc
    _ ≤ 2 * (((powersetCard k U).card:ℝ)*δ*(k*l:ℝ)*((t:ℝ)^2*(A.card*B.card:ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left main (by positivity)) (by positivity)
    _ = _ := by ring

theorem threshold (tp : 0 < t) (ep : 0 < η) :
    ∃ K : ℕ, 0 < K ∧ ∀ {U A B : Finset ℕ} {F G : Family} {k : ℕ},
      A ⊆ U → B ⊆ U → U.card ≤ t*A.card → U.card ≤ t*B.card →
      K ≤ k → k+K ≤ U.card → F ⊆ powersetCard k U → G ⊆ powersetCard k U →
      sends F G A B → (F.card:ℝ) ≤ G.card + η * (powersetCard k U).card := by
  let d := η / (2 * (t:ℝ)^2)
  have dp : 0 < d := by unfold d;positivity
  obtain ⟨K,h⟩ := exists_nat_gt (2/d^2)
  have pos : 0 < K := by exact_mod_cast (show (0:ℝ) < K from lt_trans (by positivity) h)
  have need : 2 ≤ d^2*(K:ℝ) := by rw [mul_comm];exact ((div_lt_iff₀ (by positivity)).mp h).le
  have eq : 2*d*(t:ℝ)^2 = η := by unfold d;field_simp
  refine ⟨K,pos,?_⟩
  intro U A B F G k a b am bm lo hi f g flow
  have e : k+(U.card-k) = U.card := by omega
  have bound := one_step dp e (pos.trans_le lo) (by omega) a b am bm
    (enough e need lo (by omega)) f g flow
  rwa [eq] at bound

#print axioms threshold
end
end SwapCounts
