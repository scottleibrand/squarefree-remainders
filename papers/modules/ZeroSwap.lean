import ZeroUniform

/-! A band of d full periods has an unused representative for any digit to be replaced in a d-element set. -/
namespace NoHit
open BinaryLayer hiding block
open Finset Representation Spread PowerStatement JointStatement ScreenStatement DyadicStatement
open ZeroStatement (miss)
open Filter
open DyadicLaw (avg)
open scoped Topology Classical
noncomputable section
variable {h k B C i j n t a r m T : ℕ} {s : Finset ℕ} {η δ : ℝ}
variable {f : ℕ → ℕ} {x y p : ℕ}

variable {q d H : ℕ}

lemma step (cy : cycle B T) (e : i ≡ j [MOD T]) (pr : p.Prime)
    (odd : 2 < p) (le : p ≤ B) : 2^i ≡ 2^j [MOD p^2] := by
  have go (u v : ℕ) (z : u ≤ v) (f : u ≡ v [MOD T]) : 2^u ≡ 2^v [MOD p^2] := by
    obtain ⟨a,m⟩ := (Nat.modEq_iff_dvd' z).mp f
    have eq : v = u + T*a := by omega
    rw [eq,pow_add,pow_mul]
    simpa using (Nat.ModEq.mul_left ((2:ℕ)^u) ((cy.2 _ pr odd le).pow a)).symm
  rcases le_total i j with a|a
  · exact go i j a e
  exact (go j i a e.symm).symm

lemma spare_position (tp : 0 < T) (q : ℕ) (inS : i ∈ s) (sz : s.card = d) :
    ∃ j, q < j ∧ j ≤ q+d*T ∧ j ∉ s.erase i ∧ i ≡ j [MOD T] := by
  let start := q+1
  let raw := i + start*T - start
  let base := start + raw%T
  have limit : raw%T < T := Nat.mod_lt _ tp
  have eq : base ≡ i [MOD T] := by
    have w : start ≤ start*T := Nat.le_mul_of_pos_right start tp
    have a : start + raw = i + start*T := by unfold raw;omega
    refine ((Nat.mod_modEq raw T).add_left start).trans ?_
    rw [a]
    simp [Nat.ModEq]
  let g (u : ℕ) := base + u*T
  have inj : Function.Injective g := fun _ _ e => Nat.eq_of_mul_eq_mul_right tp
    (Nat.add_left_cancel e)
  have enough : ¬(range d).image g ⊆ s.erase i := by
    intro sub
    have b := card_le_card sub
    rw [card_image_of_injective _ inj,card_range] at b
    have := card_erase_lt_of_mem inS
    omega
  obtain ⟨j,m,free⟩ := not_subset.mp enough
  obtain ⟨u,h,rfl⟩ := mem_image.mp m
  have a := Nat.mul_le_mul_right T (mem_range.mp h)
  rw [Nat.succ_mul] at a
  refine ⟨_,?_,?_,free,eq.symm.trans ?_⟩
  · unfold g base start;omega
  · unfold g base start;omega
  simp [g,Nat.ModEq]

lemma swap (cy : cycle B T) (m : s ∈ page B H d x)
    (inS : i ∈ s) (fit : q+d*T ≤ H) :
    ∃ j, q < j ∧ j ≤ q+d*T ∧ insert j (s.erase i) ∈ page B H d x ∧
      value (insert j (s.erase i)) + 2^i = value s + 2^j := by
  obtain ⟨l,h⟩ := mem_filter.mp m
  obtain ⟨u,w⟩ := layer_mem.mp l
  obtain ⟨j,a,b,n,e⟩ := spare_position cy.1 q inS w
  have left : value (insert j (s.erase i)) = 2^j + value (s.erase i) := sum_insert n
  have right : value s = 2^i + value (s.erase i) := (add_sum_erase _ _ inS).symm
  refine ⟨j,a,b,mem_filter.mpr ⟨layer_mem.mpr ⟨insert_subset
    (slots_mem.mpr ⟨by omega,b.trans fit⟩) ((erase_subset ..).trans u),?_⟩,?_⟩,by omega⟩
  · rw [card_insert_of_notMem n,card_erase_add_one inS,w]
  intro p pr odd le hit
  apply h p pr odd le
  rw [left] at hit
  rw [right]
  exact ((step cy e pr odd le).add_right _).trans hit

#print axioms swap

end
end NoHit
