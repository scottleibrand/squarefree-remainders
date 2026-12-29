import Rigidity.SharpThreeHex

/-! A concrete two-stage cube flag. The same lifts serve for the seven
difference symbols and for the three symbols on the first face. -/
namespace Rigidity
open Finset Module Real
open scoped Classical
noncomputable section

def sharpThreeColumn : Fin 7 → BitColumn 3 :=
  ![![false,false,false], ![true,false,false], ![false,true,true],
    ![false,true,false], ![true,false,true], ![false,false,true], ![true,true,false]]

def sharpThreeSmall (j : Fin 3) := sharpThreeColumn ⟨j.val, by omega⟩

private def e₀ := liftBits (sharpThreeColumn 1)
private def e₁ := liftBits (sharpThreeColumn 3)
private def e₂ := liftBits (sharpThreeColumn 5)

private theorem basis_three (v : Fin 3 → ℚ) :
    v = v 0 • e₀ + v 1 • e₁ + v 2 • e₂ := by
  funext i
  fin_cases i <;> norm_num [e₀,e₁,e₂,sharpThreeColumn,liftBits]

def sharpThreePlane : RowSpace 3 where
  carrier := {x | x 1 = x 2}
  add_mem' := by
    intro x y hx hy
    change x 1 = x 2 at hx
    change y 1 = y 2 at hy
    simp [hx,hy]
  zero_mem' := rfl
  smul_mem' := by
    intro c x hx
    change x 1 = x 2 at hx
    simp [hx]

theorem sharpThree_between : diagonalLine 3 < sharpThreePlane ∧ sharpThreePlane < ⊤ := by
  constructor
  · apply lt_of_le_not_ge
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (by rfl))
    intro h
    have he : e₀ ∈ diagonalLine 3 := h (by rfl)
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp he
    have a := congrFun hc 0
    have b := congrFun hc 1
    norm_num [e₀,sharpThreeColumn,liftBits] at a b
    linarith
  apply lt_of_le_not_ge le_top
  intro h
  have he : e₁ 1 = e₁ 2 := (show e₁ ∈ sharpThreePlane from h trivial)
  norm_num [e₁,sharpThreeColumn,liftBits] at he

theorem sharpThree_dims :
    finrank ℚ (diagonalLine 3) = 1 ∧ finrank ℚ sharpThreePlane = 2 ∧
    finrank ℚ (⊤ : RowSpace 3) = 3 := by
  have hd : finrank ℚ (diagonalLine 3) = 1 := finrank_span_singleton (fun e => by
    have := congrFun e 0
    norm_num at this)
  have ht : finrank ℚ (⊤ : RowSpace 3) = 3 := by simp
  have h1 := Submodule.finrank_lt_finrank_of_lt sharpThree_between.1
  have h2 := Submodule.finrank_lt_finrank_of_lt sharpThree_between.2
  exact ⟨hd,by omega,ht⟩

theorem sharpThree_generated {V : RowSpace 3} (h : V = sharpThreePlane ∨ V = ⊤) :
    Submodule.span ℚ (Set.range (@liftBits 3) ∩ (V : Set (Fin 3 → ℚ))) = V := by
  let S := Submodule.span ℚ (Set.range (@liftBits 3) ∩ (V : Set (Fin 3 → ℚ)))
  have hv (i : Fin 7) (hi : liftBits (sharpThreeColumn i) ∈ V) :
      liftBits (sharpThreeColumn i) ∈ S :=
    Submodule.subset_span ⟨⟨_,rfl⟩,hi⟩
  apply le_antisymm (Submodule.span_le.mpr fun x hx => hx.2)
  intro v h'
  change v ∈ S
  rw [basis_three v]
  have h0 : e₀ ∈ S := hv 1 (by rcases h with h|h <;> rw [h];rfl;trivial)
  rcases h with h|h
  · have he : e₁ + e₂ = liftBits (sharpThreeColumn 2) := by
      funext i
      fin_cases i <;> norm_num [e₁,e₂,sharpThreeColumn,liftBits]
    have h12 : e₁ + e₂ ∈ S := he.symm ▸ hv 2 (by rw [h]; rfl)
    rw [h] at h'
    change v 1 = v 2 at h'
    rw [add_assoc,h',←smul_add]
    exact S.add_mem (S.smul_mem _ h0) (S.smul_mem _ h12)
  have h1 : e₁ ∈ S := hv 3 (by rw [h];trivial)
  have h2 : e₂ ∈ S := hv 5 (by rw [h];trivial)
  exact S.add_mem (S.add_mem (S.smul_mem _ h0) (S.smul_mem _ h1)) (S.smul_mem _ h2)


def sharpThreeLaw {n : ℕ} (q : Fin n → BitColumn 3) : BitColumn 3 → ℝ :=
  finitePush q (fun _ => 1/(n:ℝ))

private theorem q_total {Y : Type} [Fintype Y] {n : ℕ} (hn : 0 < n) (q : Fin n → Y) :
    ∑ x, finitePush q (fun _ => 1/(n:ℝ)) x = 1 := by
  have h : (n:ℝ) ≠ 0 := by positivity
  unfold finitePush
  rw [sum_fiberwise univ q (fun _ => 1/(n:ℝ))]
  simp [h]

theorem sharpThree_total {n : ℕ} (hn : 0 < n) (q : Fin n → BitColumn 3) :
    ∑ x, sharpThreeLaw q x = 1 := q_total hn q

private theorem q_support {Y : Type} [Fintype Y] {n : ℕ} {q : Fin n → Y} {x : Y}
    (hx : ∀ i, q i ≠ x) : finitePush q (fun _ => 1/(n:ℝ)) x = 0 := by
  unfold finitePush
  exact sum_eq_zero fun i hi => (hx i (mem_filter.mp hi).2).elim

theorem sharpThree_plane_support (x : BitColumn 3) (hx : liftBits x ∉ sharpThreePlane) :
    sharpThreeLaw sharpThreeSmall x = 0 := by
  refine q_support (q:=sharpThreeSmall) (x:=x) ?_
  rintro i rfl
  exact hx (by fin_cases i <;> rfl)

theorem sharpThree_project (W : RowSpace 3) (hd : diagonalLine 3 ≤ W) (ht : W < ⊤) :
    1 < partitionEntropy (sharpThreeLaw sharpThreeColumn)
      (fun x y => liftBits x - liftBits y ∈ W) := by
  obtain ⟨f,hf,hW⟩ := W.exists_le_ker_of_lt_top ht
  let a := f e₀
  let b := f e₁
  let c := f e₂
  have hs : a+b+c = 0 := by
    change f e₀ + f e₁ + f e₂ = 0
    rw [←map_add,←map_add]
    apply LinearMap.mem_ker.mp
    apply hW
    apply hd
    apply Submodule.mem_span_singleton.mpr
    exact ⟨1,by funext i; fin_cases i <;> norm_num [e₀,e₁,e₂,liftBits,sharpThreeColumn]⟩
  have hn : ¬ (a = 0 ∧ b = 0 ∧ c = 0) := by
    rintro ⟨ha,hb,hc⟩
    apply hf
    apply LinearMap.ext
    intro v
    rw [basis_three v]
    simp [show f e₀ = 0 from ha,show f e₁ = 0 from hb,show f e₂ = 0 from hc]
  have hv (i : Fin 7) : f (liftBits (sharpThreeColumn i)) = ![0,a,-a,b,-b,c,-c] i := by
    rw [basis_three (liftBits (sharpThreeColumn i))]
    simp only [map_add,map_smul]
    change _ • a + _ • b + _ • c = _
    fin_cases i <;> norm_num [liftBits,sharpThreeColumn] <;> linarith
  unfold sharpThreeLaw
  rw [partitionEntropy_push]
  norm_num
  refine sharpThree_image_entropy (sharpThree_mass a b c hs hn)
    ((coset_equiv W).comap sharpThreeColumn) ?_
  intro i j h
  rw [←hv i,←hv j,←sub_eq_zero,←map_sub]
  exact LinearMap.mem_ker.mp (hW h)


private theorem entropy_diag {n : ℕ} (hn : 0 < n) (q : Fin n → BitColumn 3)
    (hin : ∀ i j, (∀ t, liftBits (q i) t - liftBits (q j) t =
      liftBits (q i) 0 - liftBits (q j) 0) → i = j) :
    partitionEntropy (sharpThreeLaw q) (fun x y => liftBits x - liftBits y ∈ diagonalLine 3)
      = log n := by
  unfold sharpThreeLaw
  rw [partitionEntropy_push]
  have he (i j : Fin n) : liftBits (q i) - liftBits (q j) ∈ diagonalLine 3 ↔ i = j := by
    constructor
    · intro h
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
      refine hin i j fun t => ?_
      change (liftBits (q i) - liftBits (q j)) t = (liftBits (q i) - liftBits (q j)) 0
      rw [←hc]
      rfl
    rintro rfl
    simp
  have h : (n:ℝ) ≠ 0 := by positivity
  simp [partitionEntropy,blockMass,he,log_inv,h]

theorem sharpThree_small_entropy :
    partitionEntropy (sharpThreeLaw sharpThreeSmall)
      (fun x y => liftBits x - liftBits y ∈ diagonalLine 3) = log 3 := by
  simpa using entropy_diag (by decide) sharpThreeSmall (by decide +kernel)

theorem sharpThree_full_entropy :
    partitionEntropy (sharpThreeLaw sharpThreeColumn)
      (fun x y => liftBits x - liftBits y ∈ diagonalLine 3) = log 7 := by
  simpa using entropy_diag (by decide) sharpThreeColumn (by decide +kernel)

end
end Rigidity
