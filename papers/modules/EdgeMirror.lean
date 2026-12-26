import EdgeStable

/-! Near the start of a binary block every viable word has exactly the same largest omission. Its target can realize any prescribed odd residue. -/
namespace EdgeLaw
open Finset Real Filter BinaryLayer Representation Spread PowerStatement JointStatement
open scoped Classical
noncomputable section
variable {h L k r n B T x y : ℕ} {δ η z : ℝ} {s t : Finset ℕ}

open EdgeStatement Terminal
variable {u : ℕ}

lemma single (odd : Odd n) (ht : H n = h+1)
    (lt : r+1 < h) (small : u ≤ 2^(h-r-1)) (form : n = 2^(h+1)+u)
    (B T : ℕ) (half : h+1 < 2*(h-r)) :
    prediction B T (h-r) n = model B T r (TerminalStatement.opposite B (u+2)) := by
  let k := h-r
  have kr : k+r=h := Nat.sub_add_cancel (by omega)
  have eq : viable (h+1) k n = layer h k := Buffer.mirror_layer lt small form
  have whole : slots h ∈ layer (h+1) (k+r) :=
    layer_mem.mpr ⟨slots_mono (by omega),by rw [slots_card,kr]⟩
  have allkids (t : Finset ℕ) (v : t ∈ viable (h+1) k n) :
      belongs (h+1) (slots h) t := by
    rw [eq] at v
    exact ⟨(layer_mem.mp v).1,sdiff_subset.trans (slots_mono
      (within (by omega) (Subset.refl (slots h))))⟩
  have part_eq : part (h+1) (viable (h+1) k n) (slots h) = viable (h+1) k n :=
    filter_true_of_mem allkids
  have zero (s) (xs : s ∈ layer (h+1) (k+r)) (ne : s ≠ slots h) :
      size (part (h+1) (viable (h+1) k n) s) = 0 := by
    have empty : part (h+1) (viable (h+1) k n) s = ∅ :=
      eq_empty_of_forall_notMem (fun t ht => ne
        (unique xs whole (mem_filter.mp ht).2 (allkids t (mem_filter.mp ht).1)))
    simp [size,empty]
  have keyeq : target B n (slots h) = TerminalStatement.opposite B (u+2) := by
    have a := WeightCounts.whole h
    have b := (WeightCounts.full_info h).1
    rw [target,ite_eq_left (by omega : value (slots h) < n),show n-value (slots h)=u+2 by omega]
  have vp : 0 < size (viable (h+1) k n) := by
    rw [size,← ht,← Buffer.possible odd]
    exact Nat.cast_pos.mpr (Screen.positive odd (by omega))
  rw [formula _ _ _ _ (by omega),estimate,ht,ite_eq_right (by omega : ¬2*(h-r) ≤ h+1),
    show h+1-(h-r)-1=r by omega,predict,mix]
  change (∑ s ∈ layer (h+1) (k+r), model B T r (target B n s) *
    size (part (h+1) (viable (h+1) k n) s)) / size (viable (h+1) k n) = _
  rw [sum_eq_single_of_mem (slots h) whole (fun s m ne => by rw [zero s m ne,mul_zero]),
    part_eq,keyeq,mul_div_cancel_right₀ _ vp.ne']

lemma reflect (dv : modulus B ∣ u+2+x) (T r : ℕ) :
    model B T r (TerminalStatement.opposite B (u+2)) = model B T r x := by
  apply periodic
  exact Nat.ModEq.add_left_cancel' (u+2) ((Terminal.zero ..).trans dv.modEq_zero_nat.symm)

#print axioms single
#print axioms reflect
end
end EdgeLaw
