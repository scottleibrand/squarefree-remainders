import PrefixSection

/-! If every Q consecutive steps meet a forbidden residue then the lost fraction for an adjacent intersection is at least the surviving fraction divided by Q. -/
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
variable {Q v : ℕ} {u : ℕ → ℝ}

lemma rotate (g : ℕ → ℝ) (mp : 0 < M) (per : ∀ x, g x = g (x%M)) (c : ℕ) :
    ∑ x ∈ range M, g (x+c) = ∑ x ∈ range M, g x := by
  refine DyadicEdge.permute (u:=fun i => i+c) mp ?_ (fun _ _ => per _)
  intro i hi j hj eq
  exact (Nat.ModEq.add_right_cancel' _ eq).eq_of_lt_of_lt hi hj

lemma across (qp : 0 < Q) (step : v.Coprime Q) (x y : ℕ) :
    ∃ j < Q, y+j*v ≡ x [MOD Q] := by
  let f (j : ℕ) := (y+j*v)%Q
  have ok : Set.MapsTo f (range Q) (range Q) := fun _ _ => mem_range.mpr (Nat.mod_lt _ qp)
  have inj : Set.InjOn f (range Q) := by
    intro i hi j hj eq
    have cmp : i*v ≡ j*v [MOD Q] := Nat.ModEq.add_left_cancel' y eq
    exact (Nat.ModEq.cancel_right_of_coprime step.symm cmp).eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)
  have sur := surjOn_of_injOn_of_card_le _ ok inj le_rfl
  obtain ⟨j,m,e⟩ := sur (show x%Q ∈ range Q from mem_range.mpr (Nat.mod_lt _ qp))
  exact ⟨j,mem_range.mp m,e⟩

lemma walk_one (step : v.Coprime Q) (qp : 0 < Q) (pin : ∀ y, y ≡ x [MOD Q] → g y = 1)
    (pair : ∀ i, u i ≤ g i ∧ u i ≤ g (i+v)) (y : ℕ) :
    1 - g y ≤ ∑ j ∈ range Q, (g (y+(j+1)*v) - u (y+j*v)) := by
  let F j := g (y+(j+1)*v) - u (y+j*v)
  have eq (j : ℕ) : y+(j+1)*v = (y+j*v)+v := by rw [Nat.succ_mul,Nat.add_assoc]
  have nn (j : ℕ) : 0 ≤ F j := by unfold F;rw [eq];exact sub_nonneg.mpr (pair _).2
  have path (j : ℕ) : g (y+j*v) - g y ≤ ∑ i ∈ range j, F i := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ]
      unfold F at *
      linarith only [ih,(pair (y+j*v)).1]
  obtain ⟨j,lt,a⟩ := across qp step x y
  have z := path j
  rw [pin _ a] at z
  exact z.trans (sum_le_sum_of_subset_of_nonneg (range_mono lt.le) (fun i _ _ => nn i))

lemma walk (mp : 0 < M) (step : v.Coprime Q) (qp : 0 < Q)
    (pin : ∀ y, y ≡ x [MOD Q] → g y = 1)
    (pg : ∀ x, g x = g (x%M)) (pu : ∀ x, u x = u (x%M))
    (pair : ∀ i, u i ≤ g i ∧ u i ≤ g (i+v)) :
    1-avg M g ≤ Q*(avg M g-avg M u) := by
  have a := sum_le_sum (s:=range M) (fun y _ => walk_one step qp pin pair y)
  rw [sum_sub_distrib,sum_scale,size,card_range,mul_one,sum_comm] at a
  simp_rw [sum_sub_distrib,rotate g mp pg,rotate u mp pu] at a
  rw [sum_scale,size,card_range,sum_scale,size,card_range,← mul_sub] at a
  have p : (0:ℝ) < M := by positivity
  rw [avg,avg,← sub_div,← mul_div_assoc,sub_div' p.ne',one_mul]
  exact div_le_div_of_nonneg_right a p.le

#print axioms walk

end
end Stopping
