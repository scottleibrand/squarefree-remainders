import DyadicRotate

/-! Complete periods have a common sum even when the starting point and direction change. -/
namespace DyadicEdge
open BinaryLayer hiding block
open Finset Representation Spread PowerStatement JointStatement
open ScreenStatement DyadicStatement DyadicLaw TerminalStatement
open Filter
open scoped Topology
open scoped Classical
noncomputable section
variable {h k B i j n t a r m T : ℕ} {s : Finset ℕ} {η δ : ℝ}
variable {f : ℝ → ℝ} {L : ℝ} {x y : ℕ}

variable {N M : ℕ} {A : ℝ} {g : ℕ → ℝ}

lemma interval_sum (N : ℕ) (bound : ∀ j < N, 0 ≤ g j ∧ g j ≤ 1) :
    0 ≤ ∑ j ∈ range N, g j ∧ ∑ j ∈ range N, g j ≤ (N:ℝ) := by
  refine ⟨sum_nonneg (fun j hj => (bound j (mem_range.mp hj)).1),?_⟩
  exact (sum_le_sum (fun j hj => (bound j (mem_range.mp hj)).2)).trans_eq (by simp)

lemma in_avg (p : 0 < N) (bound : ∀ j < N, 0 ≤ g j ∧ g j ≤ 1) :
    0 ≤ avg N g ∧ avg N g ≤ 1 := by
  have a := interval_sum N bound
  exact ⟨div_nonneg a.1 (by positivity),(div_le_one (by positivity)).mpr a.2⟩

lemma permute {u : ℕ → ℕ} {F G : ℕ → ℝ}
    (mp : 0 < M) (inj : ∀ i < M, ∀ j < M, u i ≡ u j [MOD M] → i = j)
    (eq : ∀ i < M, F i = G (u i % M)) :
    ∑ j ∈ range M, F j = ∑ j ∈ range M, G j := by
  let v i := u i % M
  have ok : Set.MapsTo v (range M) (range M) := fun _ _ => mem_range.mpr (Nat.mod_lt _ mp)
  have uniq : Set.InjOn v (range M) := fun i hi j hj e =>
    inj i (mem_range.mp hi) j (mem_range.mp hj) e
  exact sum_nbij v (fun _ h => ok h) uniq (surjOn_of_injOn_of_card_le _ ok uniq le_rfl)
    (fun i hi => eq i (mem_range.mp hi))

lemma partial_sum (mp : 0 < M) (low : 0 ≤ A) (high : A ≤ 1)
    (ok : ∀ j < N, 0 ≤ g j ∧ g j ≤ 1)
    (per : ∀ u, u+M ≤ N → ∑ i ∈ range M, g (u+i) = M * A) :
    |(∑ j ∈ range N, g j) - N*A| ≤ M := by
  have loop (a : ℕ) (fit : M*a ≤ N) : ∑ j ∈ range (M*a), g j = ((M*a:ℕ):ℝ)*A := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.mul_succ] at fit ⊢
      rw [sum_range_add,ih (by omega),per _ fit,Nat.cast_add,add_mul]
  let K := M*(N/M)
  let d := N%M
  have e : K+d=N := Nat.div_add_mod N M
  have rem := interval_sum (g:=fun j => g (K+j)) d (fun j l => ok _ (by omega))
  have u : (d:ℝ) ≤ M := Nat.cast_le.mpr (Nat.mod_lt _ mp).le
  have v : (N:ℝ) = K + (d:ℝ) := by exact_mod_cast e.symm
  have full : (∑ j ∈ range N, g j) = (K:ℝ)*A + ∑ j ∈ range d, g (K+j) := by
    have z : (∑ j ∈ range K, g j) = (K:ℝ)*A := loop _ (Nat.mul_div_le ..)
    rw [← e,sum_range_add,z]
  rw [full,v,abs_le]
  have a : 0 ≤ (d:ℝ)*A := by positivity
  have b : (d:ℝ)*A ≤ M := (mul_le_of_le_one_right (Nat.cast_nonneg d) high).trans u
  constructor <;> linarith only [a,b,rem.1,rem.2,u]

lemma lower_unit (cy : cycle B T) (ok : good f L) (r : ℕ) :
    0 ≤ lowerModel B T r f ∧ lowerModel B T r f ≤ 1 := by
  rw [lowerModel,Terminal.product_eq]
  refine in_avg (modulus_pos _) fun i _ => ?_
  exact ok.2.1 _ (model_range cy.1 B r i).1 (model_range cy.1 B r i).2

lemma terms_unit (cy : cycle B T) (rp : 0 < t) (r x : ℕ) :
    0 ≤ avg t (term B T r x) ∧ avg t (term B T r x) ≤ 1 :=
  in_avg rp (fun _ _ => model_range cy.1 ..)

lemma length_unit (cy : cycle B T) (ok : good f L) (p : 0 < t) (r : ℕ) :
    0 ≤ atLength B T r t f ∧ atLength B T r t f ≤ 1 := by
  rw [atLength,Terminal.product_eq]
  refine in_avg (modulus_pos _) fun i _ => ?_
  exact ok.2.1 _ (terms_unit cy p r i).1 (terms_unit cy p r i).2

#print axioms partial_sum

end
end DyadicEdge
