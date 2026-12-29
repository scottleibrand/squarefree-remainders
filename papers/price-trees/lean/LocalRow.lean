import Projection

/-! The explicit price derivative in a finite branch differs from the
full-tree derivative by at most twice the ratio of the two prices.
Only ancestor terms can account for the difference. -/
namespace Ties
open Finset
noncomputable section
variable {p : Word → ℝ} {r i v : Word} {B : ℕ}

theorem surplus_diff (p f : Word → ℝ) (r : Word) (l : List Word) :
    surplus p f l - surplus p f (branch r l) =
      ∑ u ∈ l.toFinset \ cut r l.toFinset, (freeTerm p f u + sweep p f 0 l u) := by
  rw [surplus,surplus,branch_set,sum_sdiff_eq_sub (show cut r l.toFinset ⊆ l.toFinset from filter_subset _ _)]
  congr 1
  apply sum_congr rfl
  intro u hu
  rw [projected p f r l u (mem_cut.mp hu).2]

theorem local_slope (H : Growth p) (h : r <+: i) (l : List Word) :
    |row p l i - row p (branch r l) i| ≤ 2*p r/p i := by
  rw [row,row,←sub_div,abs_div,abs_of_pos (H.pos i)]
  apply div_le_div_of_nonneg_right _ (H.pos i).le
  rw [←Prod.snd_sub,surplus_diff,Prod.snd_sum]
  let S := l.toFinset \ cut r l.toFinset
  let F := fun u => (freeTerm p (bump p i) u + sweep p (bump p i) 0 l u).2
  have out (u : Word) (e : u ∈ S) : ¬ r <+: u :=
    fun a => (mem_sdiff.mp e).2 (mem_cut.mpr ⟨(mem_sdiff.mp e).1,a⟩)
  have eq : ∑ u ∈ S, F u = ∑ u ∈ S with earlier u r, F u := by
    symm
    apply sum_subset (filter_subset _ _)
    intro u eu no
    have nn := out u eu
    have ui : ¬ i <+: u := fun a => nn (h.trans a)
    have iu : ¬ u <+: i := by
      intro g
      rcases List.prefix_or_prefix_of_prefix g h with a|a
      · exact no (mem_filter.mpr ⟨eu,earlier_iff.mpr ⟨a,by rintro rfl; exact nn (List.prefix_refl _)⟩⟩)
      exact nn a
    rw [show F u = _ from Prod.snd_add _ _,free_off _ ui,other_branch p l ui iu,add_zero]
  change |∑ u ∈ S, F u| ≤ _
  rw [eq]
  have sub : S.filter (fun u => earlier u r) ⊆ sectionAt r 0 r.length :=
    fun _ e => (mem_section le_rfl).mpr ⟨(mem_filter.mp e).2,Nat.zero_le _⟩
  calc
    _ ≤ ∑ u ∈ S with earlier u r, |F u| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ S with earlier u r, 3*p u := by
      apply sum_le_sum
      intro u eu
      have ui : ¬ i <+: u := fun a => out u (mem_filter.mp eu).1 (h.trans a)
      unfold F
      rw [Prod.snd_add,free_off _ ui,zero_add]
      exact (Safe.at_end H i l).vel u
    _ ≤ ∑ u ∈ sectionAt r 0 r.length, 3*p u :=
      sum_le_sum_of_subset_of_nonneg sub (fun u _ _ => mul_nonneg (by norm_num) (H.pos u).le)
    _ ≤ _ := by
      rw [←mul_sum,←part_sum le_rfl]
      linarith [H.price_sum r]

theorem buffer_error {D : ℕ} (H : Growth p) (h : center p r B D <+: i) (l : List Word) :
    |row p l i - row p (branch r l) i| ≤ outsideBound B := by
  have ha := H.mono h
  have e : p r ≤ (2/5)^B*p (center p r B D) := by
    simpa [center,offset_length] using (H.stretch r (offsetWord p r B D)).1
  apply (local_slope H ((ball_mem.mp (center_mem p r B D)).1.trans h) l).trans
  rw [outsideBound,div_le_iff₀ (H.pos _),mul_assoc]
  exact mul_le_mul_of_nonneg_left (e.trans (mul_le_mul_of_nonneg_left ha (by positivity))) (by norm_num)

#print axioms local_slope
#print axioms buffer_error
end
end Ties
