import PrefixWalk

/-! The second largest omitted digit gives another test on half of the binary slices. The two translated tests are a single power of two apart. -/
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

open NoHit (possible silent bottom upper frequency)
open DyadicLaw (avg)
variable {q j : ℕ}

lemma top_digit (cy : cycle C T) (le : j ≤ L) (enough : r*T < j)
    (lt : b < 2^j) (x : ℕ) :
    upper C L (r+1) b (x+2^j) ≤ silent C r x := by
  by_cases ok : possible C r x
  · obtain ⟨s,m⟩ := (NoHit.compressed cy).mp ok
    obtain ⟨l,t⟩ := mem_filter.mp m
    obtain ⟨sub,w⟩ := layer_mem.mp l
    have n : j ∉ s := fun z => enough.not_ge (slots_mem.mp (sub z)).2
    have v : value (insert j s) = value s + 2^j := by rw [add_comm];exact sum_insert n
    have h : ∃ t ∈ NoHit.page C L (r+1) (x+2^j), b < value t := by
      refine ⟨insert j s,mem_filter.mpr ⟨layer_mem.mpr ⟨insert_subset
        (slots_mem.mpr ⟨by omega,le⟩) (sub.trans (slots_mono (by omega))),
        by rw [card_insert_of_notMem n,w]⟩,?_⟩,by omega⟩
      intro p pr o u e
      rw [v] at e
      exact t p pr o u (Nat.ModEq.add_right_cancel' _ e)
    rw [NoHit.upper,no (not_not.mpr h)]
    exact nn _
  rw [silent,yes ok]
  exact flag_le_one _

lemma persist (c : ¬possible B r x) (le : B ≤ C) (y : ℕ) (z : y ≡ x [MOD modulus B]) :
    silent C r y = 1 := by
  apply yes
  rintro ⟨s,m,p,v⟩
  exact c ((NoHit.poss_eq r z).mp ⟨s,m,p,
    fun q pr o lt => v q pr o (lt.trans le)⟩)

lemma double (c : ¬possible B r x) (le : B ≤ C) (cy : cycle C T)
    (room : r*T<q) (lt : b < 2^q) :
    1-bottom C r ≤ (modulus B:ℝ) * (bottom C r-frequency C (q+1) (r+1) b) := by
  let u := upper C (q+1) (r+1) b
  have pg (y) : silent C r y = silent C r (y%modulus C) := by
    rw [silent,silent,NoHit.poss_eq r (Nat.mod_modEq _ _)]
  have pu (y) : u y = u (y%modulus C) := NoHit.upper_mod _ _ _ (Nat.mod_modEq _ _).symm
  have pv (y) : u (y+2^(q+1)) = u (y%modulus C+2^(q+1)) :=
    NoHit.upper_mod _ _ _ ((Nat.mod_modEq _ _).symm.add_right _)
  have w (y) : u (y+2^(q+1)) ≤ silent C r y ∧
      u (y+2^(q+1)) ≤ silent C r (y+2^q) := by
    refine ⟨top_digit cy le_rfl (by omega) (by rw [pow_succ];omega) y,?_⟩
    rw [pow_succ,Nat.mul_two,← add_assoc]
    exact top_digit cy (Nat.le_succ _) room lt _
  have a := walk (modulus_pos C) ((modulus_odd B).pow_left q)
    (modulus_pos B) (persist c le) pg pv w
  have e : avg (modulus C) (fun y => u (y+2^(q+1))) = frequency C (q+1) (r+1) b := by
    rw [avg,rotate u (modulus_pos C) pu];rfl
  rw [e] at a
  exact a

#print axioms double

end
end Stopping
