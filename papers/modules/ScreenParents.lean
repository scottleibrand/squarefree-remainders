import ScreenUp

/-! Average over eligible choices of k+j powers. Every one has the
same number of k-subsets. The fraction with a large square hit may
be bounded before correcting for multiplicity. -/
namespace Screen
open Finset BinaryLayer Representation Spread Filter
open PlusRow (incidence marked all_incidence)
open scoped Classical
noncomputable section
variable {h n B r R k j : ℕ} {s : Finset ℕ} {δ : ℝ}

lemma alphabet (half : h ≤ 2*k) (j : ℕ) :
    (h:ℝ)^j ≤ (2:ℝ)^j * ((k+j).descFactorial j:ℝ) := by
  have a : k^j ≤ (k+j).descFactorial j :=
    (Nat.pow_le_pow_left (by omega) j).trans (Nat.pow_sub_le_descFactorial ..)
  have u := Nat.pow_le_pow_left half j
  rw [mul_pow] at u
  exact_mod_cast u.trans (Nat.mul_le_mul_left _ a)

def row_OK (B h r : ℕ) (δ : ℝ) :=
  ∀ y, 0 < y → y ≤ 2^(h+1) → ¬PlusRow.unusual B δ h r y →
    total h (r+1) (up B y) ≤ 12*δ*(h:ℝ)^(r+1)

lemma ready (t : Tail r B δ) (dp : 0 < δ) (b : 2 ≤ B) :
    ∀ᶠ h : ℕ in atTop, row_OK B h r δ := by
  obtain ⟨R,rp,sm⟩ := choose_R dp
  filter_upwards [eventually_ge_atTop (2^(2*R)),eventually_ge_atTop (r+2)] with h big cap
  exact fun _ yp le good => plus_hits t b rp sm dp big cap yp le good

lemma one (dp : 0 < δ) (half : h ≤ 2*k) (hi : n < 2^(h+1)) (ok : row_OK B h r δ)
    (xs : s ∈ viable h (k+(r+1)) n) :
    size ((large B h k n).filter (· ⊆ s)) ≤
      (12*δ*(2:ℝ)^(r+1)+flag (marked B δ h r n s))*((k+(r+1)).choose (r+1):ℝ) := by
  have len := (layer_mem.mp (mem_filter.mp xs).1).2
  have lt := (mem_filter.mp xs).2
  by_cases bad : marked B δ h r n s
  · rw [yes bad]
    have sub : (large B h k n).filter (· ⊆ s) ⊆ powersetCard k s := by
      intro t ht
      obtain ⟨m,a⟩ := mem_filter.mp ht
      exact mem_powersetCard.mpr ⟨a,(layer_mem.mp (mem_filter.mp (mem_filter.mp m).1).1).2⟩
    refine (size_mono sub).trans ?_
    rw [size,card_powersetCard,len,Nat.choose_symm_of_eq_add (show k+(r+1)=k+(r+1) from rfl)]
    exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left (by positivity))
  rw [no bad,add_zero]
  have d := (extend xs B).trans (ok _ (by omega) ((Nat.sub_le ..).trans hi.le)
    (fun e => bad ⟨lt,e⟩))
  have l := d.trans (mul_le_mul_of_nonneg_left (alphabet half (r+1)) (by positivity))
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul] at l
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((r+1).factorial:ℝ))
  exact l.trans_eq (by ring)

theorem parents (dp : 0 < δ) (half : h ≤ 2*k) (ht : Nat.log 2 n = h)
    (lt : k+(r+1) < h) (ok : row_OK B h r δ) (few : ¬PlusRow.rare B δ δ r n) :
    let F := viable h (k+(r+1)) n
    incidence F (large B h k n) ≤
      ((12*(2:ℝ)^(r+1)+1)*δ) * incidence F (viable h k n) := by
  intro F
  have up := Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) n
  rw [ht] at up
  have small : PlusRow.bill B δ h r n (k+(r+1)) ≤ δ*size F := by
    by_contra! bad
    apply few
    rw [PlusRow.rare,ht]
    exact ⟨_,ht,lt,bad⟩
  have pay : (∑ s ∈ F, flag (marked B δ h r n s)) ≤ δ*size F := by
    rw [flag_sum]
    exact (size_mono (filter_subset_filter _ (filter_subset ..))).trans small
  unfold F
  rw [all_incidence,PlusRow.incidence]
  refine (sum_le_sum fun _ hs => one dp half up ok hs).trans ?_
  rw [← sum_mul,sum_add_distrib,sum_scale]
  refine (mul_le_mul_of_nonneg_right
    (add_le_add_right pay (size F * (12*δ*(2:ℝ)^(r+1)))) (by positivity)).trans_eq ?_
  unfold F
  ring

#print axioms parents
end
end Screen
