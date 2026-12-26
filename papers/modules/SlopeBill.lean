import SlopeErase

/-! The number of active lines is small relative to the number of legal
choices. There can be at most one line that straddles the cutoff. -/
namespace Slope
open Finset BinaryLayer Spread EdgeLaw Terminal TerminalStatement
open scoped Classical
noncomputable section
variable {h k K n q W : ℕ} {s : Finset ℕ} {a δ : ℝ}

lemma bill (fit : k+2 ≤ h) (lo : 2^h ≤ n) :
    size (live h k 1 n) * ((k:ℝ)+1) ≤ size (viable h k n) * ((↑(h-k) : ℝ)+1) := by
  let F := viable h (k+1) n
  let G := (layer h (k+1)).filter (crosses h k n)
  have cut : live h k 1 n ⊆ F ∪ G := by
    intro s xs
    obtain ⟨m,z⟩ := mem_filter.mp xs
    rcases lt_or_ge (value s) n with l|l
    · exact mem_union_left _ (mem_filter.mpr ⟨m,l⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨m,l,z⟩)
  have cap : size (live h k 1 n) ≤ size F + 1 := by
    have t := (card_le_card cut).trans ((card_union_le ..).trans
      (Nat.add_le_add_left (one_split h k 1 n) _))
    unfold size
    exact_mod_cast t
  have e : size F * ((k:ℝ)+1) ≤ size (viable h k n) * ((↑(h-k) : ℝ)) := by
    have v := PlusRow.upper (F:=F) (T:=viable h k n) (H:=h) (k:=k) (j:=1)
      (filter_subset ..) (filter_subset ..)
    rw [show F = viable h (k+1) n from rfl,PlusRow.all_incidence] at v
    simpa [F] using v
  have i : layer (k+1) k ⊆ viable h k n := by
    intro t ht
    obtain ⟨inc,len⟩ := layer_mem.mp ht
    exact mem_filter.mpr ⟨layer_mem.mpr ⟨inc.trans (slots_mono (by omega)),len⟩,
      (small_value inc).trans_le ((Nat.pow_le_pow_right (by decide) fit).trans lo)⟩
  have z : (k:ℝ)+1 ≤ size (viable h k n) := by
    have sub := size_mono i
    rw [size,layer_card,Nat.choose_symm_of_eq_add (show k+1=k+1 from rfl)] at sub
    simpa [size] using sub
  exact (mul_le_mul_of_nonneg_right cap (by positivity)).trans (by
    rw [add_mul,one_mul,mul_add (size (viable h k n)),mul_one]
    exact add_le_add e z)

lemma charge_lines (big : 4*K ≤ h) (fit : k+2 ≤ h) (thin : h-k ≤ K) (lo : 2^h ≤ n) :
    size (live h k 1 n) * h ≤ 2 * ((K:ℝ)+1) * size (viable h k n) := by
  have v := bill fit lo
  have f : (h:ℝ) ≤ 2 * (k+1:ℝ) := by exact_mod_cast (show h ≤ 2*(k+1) by omega)
  have b : ((↑(h-k) : ℝ)+1) ≤ K+1 := by exact_mod_cast Nat.succ_le_succ thin
  linarith only [v,mul_le_mul_of_nonneg_left f (size_nonneg (live h k 1 n)),
    mul_le_mul_of_nonneg_left b (size_nonneg (viable h k n))]

#print axioms bill
#print axioms charge_lines
end
end Slope
