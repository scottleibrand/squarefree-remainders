import BudgetStatement
import TerminalTargets

/-! To insert an exponent i, translate the modular target by minus 2^i.
Only old sets already containing i must be discarded. Summing over i
charges exactly r losses per old set and counts each new set r+1 times. -/
namespace Budget.Grow
open Finset BinaryLayer Spread BudgetStatement
open ShiftGap.Envelope (Good)
open TerminalStatement (opposite)
open scoped Classical
noncomputable section
variable {P s : Finset ℕ} {F : Finset (Finset ℕ)} {h r n i : ℕ} {b : ℝ}

def through (F : Finset (Finset ℕ)) (i : ℕ) := F.filter fun s => i ∈ s

lemma incidence (sub : F ⊆ layer h r) :
    ∑ i ∈ slots h, size (through F i) = size F * r := by
  have e (i) : size (through F i) = ∑ s ∈ F, flag (i ∈ s) := (flag_sum ..).symm
  simp_rw [e]
  rw [sum_comm]
  refine (sum_congr rfl (g:=fun _ => (r:ℝ)) ?_).trans (sum_scale ..)
  intro s hs
  obtain ⟨inc,sz⟩ := layer_mem.mp (sub hs)
  have same : (slots h).filter (· ∈ s) = s := by
    ext i
    rw [mem_filter]
    exact ⟨And.right,fun m => ⟨inc m,m⟩⟩
  rw [flag_sum,same,size,sz]

lemma translated (pr : Good P) (out : i ∉ s)
    (ok : safe P (n + opposite (P.sup id) (2^i)) s) :
    safe P n (insert i s) := by
  intro p hp hit
  have m : value s + 2^i ≡ n [MOD p^2] := by
    rw [value,sum_insert out,add_comm] at hit
    exact hit
  have zero := ((Terminal.zero (P.sup id) (2^i)).of_dvd
    (Representation.divides (pr p hp) (le_sup (f:=id) hp))).add_left (value s)
  rw [add_zero] at zero
  apply ok p hp
  exact zero.symm.trans (by rw [← add_assoc];exact m.add_right _)

lemma fixed (pr : Good P) (hi : i ∈ slots h) (rh : r ≤ h)
    (lower : ∀ x, b ≤ score P x h r) (n : ℕ) :
    b * (h.choose r:ℝ) ≤ size (through ((layer h (r+1)).filter (safe P n)) i) +
      size (through (layer h r) i) := by
  let x := n + opposite (P.sup id) (2^i)
  let A := (layer h r).filter (safe P x)
  let F := (layer h (r+1)).filter (safe P n)
  have initial : b * (h.choose r:ℝ) ≤ size A :=
    (le_div_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos rh) : 0 < (h.choose r:ℝ))).mp (lower x)
  have newsets : (A.filter (fun s => i ∉ s)).card ≤ (through F i).card := by
    apply card_le_card_of_injOn (fun s => insert i s)
    · intro s hs
      obtain ⟨m,out⟩ := mem_filter.mp hs
      obtain ⟨u,ok⟩ := mem_filter.mp m
      obtain ⟨inc,sz⟩ := layer_mem.mp u
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨layer_mem.mpr ⟨insert_subset hi inc,?_⟩,
        translated pr out ok⟩,mem_insert_self ..⟩
      rw [card_insert_of_notMem out,sz]
    intro s hs t ht eq
    have e := congrArg (fun z : Finset ℕ => z.erase i) eq
    simpa only [erase_insert (mem_filter.mp hs).2,erase_insert (mem_filter.mp ht).2] using e
  have oldsets : (through A i).card ≤ (through (layer h r) i).card :=
    card_le_card (filter_subset_filter _ (filter_subset ..))
  apply initial.trans
  have bill := Nat.add_le_add oldsets newsets
  unfold through at bill
  rw [card_filter_add_card_filter_not,add_comm] at bill
  unfold size through
  exact_mod_cast bill

lemma step_bound (pr : Good P) (rh : r < h)
    (lower : ∀ x, b ≤ score P x h r) (n : ℕ) :
    (h:ℝ) * (b * h.choose r) ≤ score P n h (r+1) * (h.choose r * (h:ℝ)) +
      r * (h.choose r:ℝ) := by
  let F := (layer h (r+1)).filter (safe P n)
  have sum := sum_le_sum (s:=slots h) (fun i hi => fixed pr hi rh.le lower n)
  rw [sum_scale,size,slots_card,sum_add_distrib,
    incidence (F:=F) (filter_subset ..),incidence (Subset.refl (layer h r)),
    show size (layer h r) = (h.choose r:ℝ) by rw [size,layer_card]] at sum
  have pos : 0 < (h.choose (r+1):ℝ) := Nat.cast_pos.mpr (Nat.choose_pos rh)
  have count : size F = score P n h (r+1) * h.choose (r+1) := by
    rw [score,div_mul_cancel₀ _ pos.ne']
    rfl
  have ratio : (h.choose (r+1):ℝ) * (↑(r+1:ℕ):ℝ) ≤ h.choose r * (h:ℝ) := by
    exact_mod_cast (Nat.choose_succ_right_eq h r).trans_le
      (Nat.mul_le_mul_left _ (Nat.sub_le h r))
  rw [count,mul_assoc (score P n h (r+1)),mul_comm (h.choose r:ℝ) (r:ℝ)] at sum
  exact sum.trans (add_le_add (mul_le_mul_of_nonneg_left ratio (by unfold score; positivity)) le_rfl)

#print axioms step_bound

end
end Budget.Grow
