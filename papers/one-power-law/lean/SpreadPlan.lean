import SpreadSum

/-! Fix a common number of preliminary exponents. For large orders the
initial block of r steps suffices. Only the small orders need all m steps. -/
namespace Spread.Binary
open Finset Real Filter ShiftGap ShiftGap.Orders
open scoped Classical Pointwise
noncomputable section
variable {S : Finset ℕ} {B q r m : ℕ}

def shortSet (B : ℕ) := (range (2^B)).filter (fun q => exceptional q ∧ ord q ≤ B)
lemma shortMem : q ∈ shortSet B ↔ exceptional q ∧ ord q ≤ B := by
  rw [shortSet,mem_filter]
  exact ⟨And.right,fun h => ⟨mem_range.mpr
    ((q_bound h.1).trans_le (Nat.pow_le_pow_right (by decide) h.2)),h⟩⟩

def low (m q : ℕ) : Prop := ∀ (_ : Fact q.Prime), ∀ z, walk (law q) m z ≤ 2/(q:ℝ)^2
def high (r q : ℕ) : Prop := ∀ (_ : Fact q.Prime), ∀ z, walk (law q) r z ≤ bound q

lemma fix_small (r B : ℕ) : ∃ m ≥ r, ∀ q ∈ shortSet B, low m q := by
  have ex (q : ℕ) (hq : q ∈ shortSet B) : ∃ j, low j q := by
    have h := (shortMem.mp hq).1
    let _ : Fact q.Prime := ⟨h.1.1⟩
    obtain ⟨j,hj⟩ := law_small h
    exact ⟨j,fun _ => hj⟩
  choose! j hj using ex
  refine ⟨max r ((shortSet B).sup j),le_max_left ..,?_⟩
  intro q hq _
  exact upper (prob (shortMem.mp hq).1) ((le_sup (f:=j) hq).trans (le_max_right ..))
    (hj q hq inferInstance)

def profile (r B q : ℕ) := if ord q ≤ B then 4/(q:ℝ)^2 else (2:ℝ)^r*bound q

lemma prof_nn (r B q : ℕ) : 0 ≤ profile r B q := by
  have := ceiling_nn (Nat.cast_nonneg (α:=ℝ) (ord q)) (q:ℝ)
  unfold profile bound
  split <;> positivity

structure Plan (r m B : ℕ) : Prop where
  rp : 0 < r
  rm : r ≤ m
  sm : ∀ q ∈ shortSet B, low m q
  big : ∀ q, exceptional q → B < ord q → high r q
  total : ∀ S : Finset ℕ, (∀ q ∈ S, exceptional q) → ∑ q ∈ S, profile r B q ≤ 17/32

lemma initial (hs : ∀ q ∈ S, exceptional q) : ∑ q ∈ S, 4/(q:ℝ)^2 ≤ 1/2 := by
  have inc : S ⊆ Ioc 8 (S.sup id) := fun q hq =>
    mem_Ioc.mpr ⟨large (hs q hq),le_sup (f:=id) hq⟩
  have b := (sum_le_sum_of_subset_of_nonneg (f:=wt) inc
    (fun _ _ _ => by unfold wt;positivity)).trans (tail 8 _ (by decide))
  rw [sum_congr rfl (g:=fun q => 4*wt q) (fun q _ => by unfold wt;ring),← mul_sum]
  norm_num at b
  linarith

theorem plan : ∃ r m B : ℕ, Plan r m B := by
  obtain ⟨r,T,rp,_,flat⟩ := flatten
  obtain ⟨B,TB,tail⟩ := choose_tail r T
  obtain ⟨m,rm,sm⟩ := fix_small r B
  refine ⟨r,m,B,rp,rm,sm,?_,?_⟩
  · intro q hq hi _
    have eq : size (powers q) = (ord q:ℝ) := by rw [size,card_powers hq]
    rw [bound,← eq]
    exact flat q _ _ (regular hq) (eq.symm ▸ TB.trans (by exact_mod_cast hi.le : (B:ℝ) ≤ ord q))
  intro S hs
  rw [← sum_filter_add_sum_filter_not S (fun q => ord q ≤ B)]
  have lo : ∑ q ∈ S with ord q ≤ B, profile r B q ≤ 1/2 := by
    apply le_trans _ (initial (S:=S.filter (fun q => ord q ≤ B))
      (fun q hq => hs q (mem_filter.mp hq).1))
    exact sum_le_sum fun q hq => le_of_eq (ite_eq_left (mem_filter.mp hq).2)
  have hi : ∑ q ∈ S with ¬ord q ≤ B, profile r B q ≤ 1/32 := by
    apply le_trans _ (tail (S.filter (fun q => ¬ord q ≤ B))
      (fun q hq => ⟨hs q (mem_filter.mp hq).1,lt_of_not_ge (mem_filter.mp hq).2⟩))
    exact sum_le_sum fun q hq => le_of_eq (ite_eq_right (mem_filter.mp hq).2)
  exact (add_le_add lo hi).trans_eq (by norm_num)

end
end Spread.Binary
