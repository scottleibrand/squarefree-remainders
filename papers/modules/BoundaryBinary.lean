import BoundaryCharge
import LayerDigits

/-! When the input includes the top power of two, every selection
omitting that power is affordable. Deleting the top power embeds
unaffordable targets into affordable sources. -/
namespace Boundary
open Finset BinaryLayer
open scoped Classical
noncomputable section

variable {w : ℕ → ℕ} {H k n : ℕ}

lemma total (w : ℕ → ℕ) (U : Finset ℕ) (k n : ℕ) :
    (moves w U k n).card = (below w U k n).card * (U.card-k) := by
  rw [moves,card_sigma]
  refine (sum_congr rfl (g:=fun _ => U.card-k) ?_).trans ?_
  · intro s hs
    have h := mem_powersetCard.mp (mem_filter.mp hs).1
    rw [card_sdiff_of_subset h.1,h.2]
  rw [sum_const,smul_eq_mul]

lemma safe (w : ℕ → ℕ) (U : Finset ℕ) (k n : ℕ) :
    ((moves w U k n).filter (fun x => ¬crosses w n x)).card =
      (below w U (k+1) n).card * (k+1) := by
  let F := below w U (k+1) n
  have eq : (F.sigma fun s => s).card = F.card * (k+1) := by
    rw [card_sigma]
    refine (sum_congr rfl (g:=fun _ => k+1) ?_).trans ?_
    · exact fun s hs => (mem_powersetCard.mp (mem_filter.mp hs).1).2
    rw [sum_const,smul_eq_mul]
  rw [← eq]
  apply card_bij' (fun x _ => ⟨target x,x.2⟩) (fun y _ => ⟨y.1.erase y.2,y.2⟩)
  · intro x hx
    simp only [target,erase_insert (move_mem.mp (mem_filter.mp hx).1).2.2]
  · intro y hy
    simp only [target,insert_erase (mem_sigma.mp hy).2]
  · intro x hx
    obtain ⟨m,no⟩ := mem_filter.mp hx
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨(target_ok m).1,lt_of_not_ge no⟩,mem_insert_self ..⟩
  · intro y hy
    obtain ⟨h,mem⟩ := mem_sigma.mp hy
    obtain ⟨u,lt⟩ := mem_filter.mp h
    obtain ⟨sub,len⟩ := mem_powersetCard.mp u
    simp only [mem_filter,move_mem]
    have le : cost w (y.1.erase y.2) ≤ cost w y.1 :=
      sum_le_sum_of_subset_of_nonneg (erase_subset ..) (fun _ _ _ => Nat.zero_le _)
    refine ⟨⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset ..).trans sub,?_⟩,
      le.trans_lt lt⟩,sub mem,by simp⟩,?_⟩
    · have := card_erase_add_one mem
      omega
    simpa only [crosses,target,insert_erase mem,not_le] using lt

theorem split (w : ℕ → ℕ) (U : Finset ℕ) (k n : ℕ) :
    (below w U k n).card * (U.card-k) =
    (failed w U k n).card + (below w U (k+1) n).card*(k+1) := by
  rw [← total,← safe,failed,card_filter_add_card_filter_not]

lemma top_below (low : 2^H ≤ n) {s : Finset ℕ} (sub : s ⊆ slots H) (out : H ∉ s) :
    value s < n := by
  cases H with
  | zero =>
    have e : s = ∅ := by simpa [slots] using sub
    simpa [e,value] using (show 0 < n by rw [pow_zero] at low;omega)
  | succ H => exact (small_value (lower_slots sub out)).trans_le low

def binary (i : ℕ) := 2^i
lemma binary_sep : separated binary := by
  intro i j h
  rw [binary,binary,← pow_succ']
  exact Nat.pow_le_pow_right (by decide) h

lemma erase_top (low : 2^H ≤ n) (k : ℕ) :
    (above binary (slots H) (k+1) n).card ≤ (viable H k n).card := by
  have top (s) (h : s ∈ above binary (slots H) (k+1) n) : H ∈ s := by
    obtain ⟨g,hi⟩ := mem_filter.mp h
    exact by_contra fun no => hi.not_gt (top_below low (mem_powersetCard.mp g).1 no)
  apply card_le_card_of_injOn (fun s => s.erase H)
  · intro s hs
    obtain ⟨sub,len⟩ := mem_powersetCard.mp (mem_filter.mp hs).1
    have inc := (erase_subset H s).trans sub
    have sz := card_erase_add_one (top s hs)
    exact mem_filter.mpr ⟨layer_mem.mpr ⟨inc,show (s.erase H).card = k by omega⟩,top_below low inc (by simp)⟩
  intro s hs t ht h
  exact (insert_erase (top s hs)).symm.trans
    ((congrArg (insert H) h).trans (insert_erase (top t ht)))

theorem binary_step (low : 2^H ≤ n) (k : ℕ) :
    let V := (viable H k n).card
    let T := (viable H (k+1) n).card
    T*(k+1) ≤ V*(H-k) ∧ V*(H-k) ≤ T*(k+1)+2*V := by
  have eq := split binary (slots H) k n
  rw [slots_card] at eq
  have h := (charge binary_sep (slots H) k n).trans (Nat.add_le_add_left (erase_top low k) _)
  change (viable H k n).card*(H-k) = _ + (viable H (k+1) n).card*(k+1) at eq
  change (failed binary (slots H) k n).card ≤ (viable H k n).card + (viable H k n).card at h
  dsimp
  constructor <;> omega

#print axioms binary_step
end
end Boundary
