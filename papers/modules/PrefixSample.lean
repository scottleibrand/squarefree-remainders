import PrefixLocal

/-! Any cell that permutes the residues in each complete period has a single incomplete-period error. -/
namespace Stopping
open BinaryLayer hiding block
open Finset Representation Spread PowerStatement JointStatement ScreenStatement DyadicStatement
open PrefixStatement Filter
open DyadicEdge (box)
open scoped Topology Classical
noncomputable section
variable {h k B C i j n t r m T d L b w N M : ℕ} {s : Finset ℕ}
variable {x y : ℕ} {a z ε η δ R : ℝ}
variable {f : ℝ → ℝ} {g : ℕ → ℝ}

open DyadicLaw (avg)
variable {P : ℕ → ℕ → ℝ} {u : ℕ → ℕ} {v : ℕ → ℝ}

lemma permutes (m : 0 < M) (ok : ∀ i < 2^w, 0 ≤ v i ∧ v i ≤ 1)
    (bd : 0 ≤ a ∧ a ≤ 1)
    (e : ∀ t, t+M ≤ 2^w → ∑ i ∈ range M, v (t+i) = M*a) :
    |box w v - a| ≤ (M:ℝ)/2^w := by
  rw [box,div_sub' (by positivity : (2:ℝ)^w ≠ 0),abs_div,
    abs_of_pos (by positivity : 0 < (2:ℝ)^w)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← show ((2^w:ℕ):ℝ) = 2^w by push_cast;rfl]
  exact DyadicEdge.partial_sum m bd.1 bd.2 ok e

lemma falling (g : ℕ → ℝ) (B : ℕ)
    (ok : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (eq : ∀ x, g x = g (x%modulus B))
    (lt : b < 2^d) (w : ℕ) :
    |cell g d b w - avg (modulus B) g| ≤ (modulus B:ℝ)/2^w := by
  have p := modulus_pos B
  refine permutes p (fun _ _ => ok _) (DyadicEdge.in_avg p (fun i _ => ok i)) ?_
  intro t fit
  rw [avg,mul_div_cancel₀ _ (show (modulus B:ℝ) ≠ 0 from Nat.cast_ne_zero.mpr p.ne')]
  refine DyadicEdge.permute (u:=fun j => input (w+d) (b*2^w+(t+j))) p ?_ (fun _ _ => eq _)
  intro i hi j hj match'
  have back (z : ℕ) (l : z < modulus B) :
      input (w+d) (b*2^w+(t+z)) + 2*z = input (w+d) (b*2^w+t) := by
    have a := NoHit.slice_fit lt (show t+z < 2^w by omega) rfl
    rw [input,input,pow_succ,pow_succ];omega
  have same : 2*i ≡ 2*j [MOD modulus B] :=
    Nat.ModEq.add_left_cancel match' (by rw [back i hi,back j hj])
  exact (Nat.ModEq.cancel_left_of_coprime (modulus_odd B).symm same).eq_of_lt_of_lt hi hj

lemma through (lt : b < 2^d) (ap : ∀ ε : ℝ, 0 < ε →
    ∃ P : ℕ → ℕ → ℝ, ∃ y A : ℝ, |a-y| ≤ ε ∧
      (∀ᶠ h in atTop, discrepancy g P h ≤ ε) ∧
      ∀ᶠ w in atTop, |view P d b w-y| ≤ A/(2:ℝ)^w) :
    Tendsto (cell g d b) atTop (𝓝 a) := by
  refine transfer lt (fun ε ep => ?_)
  obtain ⟨P,y,A,s,t,u⟩ := ap (ε/2) (half_pos ep)
  refine ⟨P,t.mono fun _ q => q.trans (half_le_self ep.le),?_⟩
  filter_upwards [u,NoHit.powDecay A (half_pos ep)] with w h v
  exact (abs_sub_le _ y _).trans ((add_le_add (h.trans v.le)
    ((abs_sub_comm _ _).le.trans s)).trans_eq (add_halves _))

#print axioms through
#print axioms falling

end
end Stopping
