import ZeroSelect

/-! Only one candidate must survive. Minimize before the size cut so the selected sum depends solely on the residue. -/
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

def blank (B h k n : ℕ) : ℝ := flag (¬(screened B (h+1) k n).Nonempty)
def raw (k n : ℕ) : ℝ := flag (U k n = 0)
def page (B H k x : ℕ) := (layer H k).filter (test B x)

lemma test_eq (m : x ≡ y [MOD modulus B]) (s : Finset ℕ) : test B x s ↔ test B y s := by
  have eq (p) (pr : p.Prime) (odd : 2 < p) (le : p ≤ B) :
      x ≡ y [MOD p^2] := Nat.ModEq.of_dvd (divides ⟨pr,odd⟩ le) m
  exact ⟨fun g p pr o le z => g p pr o le (z.trans (eq p pr o le).symm),
    fun g p pr o le z => g p pr o le (z.trans (eq p pr o le))⟩

lemma small_choice (B h k : ℕ) : ∃ f : ℕ → ℕ, ∀ n, (screened B (h+1) k n).Nonempty →
    ∃ s ∈ screened B (h+1) k n, value s = f (n%modulus B) := by
  have choose (x : ℕ) : ∃ s : Finset ℕ, ∀ t ∈ page B (h+1) k x,
      s ∈ page B (h+1) k x ∧ value s ≤ value t := by
    by_cases ne : (page B (h+1) k x).Nonempty
    · obtain ⟨s,m,z⟩ := exists_min_image _ value ne
      exact ⟨s,fun t ht => ⟨m,z t ht⟩⟩
    exact ⟨∅,fun t ht => (ne ⟨t,ht⟩).elim⟩
  choose g spec using choose
  refine ⟨fun x => value (g x),fun n ⟨t,ht⟩ => ?_⟩
  obtain ⟨v,a⟩ := mem_filter.mp ht
  obtain ⟨l,b⟩ := mem_filter.mp v
  have eq := Nat.mod_modEq n (modulus B)
  obtain ⟨z,e⟩ := spec _ t (mem_filter.mpr ⟨l,(test_eq eq t).mpr a⟩)
  obtain ⟨w,q⟩ := mem_filter.mp z
  exact ⟨_,mem_filter.mpr ⟨mem_filter.mpr ⟨w,e.trans_lt b⟩,(test_eq eq _).mp q⟩,rfl⟩

lemma account_blank (B h k : ℕ) : ∃ f : ℕ → ℕ, ∀ i < 2^h,
    blank B h k (input h i) ≤ raw k (input h i) ∧
    raw k (input h i) ≤ blank B h k (input h i) + flag (miss B f (input h i)) := by
  obtain ⟨f,ok⟩ := small_choice B h k
  refine ⟨f,fun i hi => ?_⟩
  let n := input h i
  have eq : U k n = 0 ↔ ¬(good (h+1) k n).Nonempty := by
    rw [JointStatement.same,LayerStatement.wins_eq,DyadicEdge.ht hi,
      card_eq_zero,not_nonempty_iff_eq_empty]
  by_cases hit : (screened B (h+1) k n).Nonempty
  · rw [blank,no (not_not.mpr hit),raw,zero_add]
    refine ⟨nn _,?_⟩
    by_cases fail : U k n = 0
    · obtain ⟨s,m,v⟩ := ok n hit
      have a := (mem_filter.mp (mem_filter.mp m).1).2
      have w : s ∈ omitted B (h+1) k n :=
        mem_sdiff.mpr ⟨m,fun u => eq.mp fail ⟨s,u⟩⟩
      obtain ⟨p,gt,pr,_,d⟩ := missed (DyadicEdge.bounds hi).2.2 w
      have bad : miss B f n := by
        rw [miss,same,← v]
        exact ⟨a,p,gt,pr,(Nat.modEq_iff_dvd' a.le).mp d⟩
      rw [yes bad]
      exact flag_le_one _
    rw [no fail]
    exact nn _
  have zero : U k n = 0 := eq.mpr (fun y => hit (y.mono (sub_screened ..)))
  rw [blank,yes hit,raw,yes zero]
  exact ⟨le_rfl,le_add_of_nonneg_right (nn _)⟩

#print axioms small_choice
#print axioms account_blank

end
end NoHit
