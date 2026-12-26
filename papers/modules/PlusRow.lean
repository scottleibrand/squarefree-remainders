import ShiftRate

/-! An encoded row 2^L + y with 1 ≤ y < 2^L tests y + 2^(i+1).
The common center of a block is changed once, not once per prime.
Reflecting within each block keeps the old large-square estimate applicable. -/
namespace PlusRow
open Finset ShiftGap ShiftGap.Rankin ShiftGap.Branch PairBound PairBound.Triple.Scaled
open scoped Classical
noncomputable section
variable {H z i j k n q : ℕ}

def reflected (H : ℕ) (i : ℕ) := 2^H - powers i
def width (H j z : ℕ) := 2^(min j (H-j*z))
def center (H j z n : ℕ) := n-2^H + (2^j)^z*width H j z
def smallOffset (H j z i : ℕ) := width H j z - powers (i%j)

lemma fit (lt : i < H) : powers i ≤ 2^H :=
  Nat.pow_le_pow_right (by decide) (by omega : 1+i ≤ H)

lemma width_le (H j z : ℕ) : width H j z ≤ 2^j :=
  Nat.pow_le_pow_right (by decide) (min_le_left ..)

lemma room (jp : 0 < j) (e : i/j = z) (lt : i < H) :
    j*z ≤ H ∧ powers (i%j) ≤ width H j z := by
  have t := Nat.mod_add_div i j
  rw [e] at t
  have a := Nat.mod_lt i jp
  exact ⟨by omega,Nat.pow_le_pow_right (by decide) (by omega : 1+i%j ≤ min j (H-j*z))⟩

lemma center_le (h : 2^H < n) (l : j*z ≤ H) : center H j z n ≤ n := by
  have e : (2^j)^z*width H j z ≤ 2^H := by
    rw [width,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold center
  omega

lemma transport (jp : 0 < j) (e : i/j = z) (lt : i < H) (h : 2^H < n)
    (hit : obstructs (reflected H) n q i) :
    (2^j)^z*smallOffset H j z i < center H j z n ∧
    (2^j)^z*smallOffset H j z i ≡ center H j z n [MOD q^2] := by
  have le := fit lt
  have rt := (room jp e lt).2
  have p : (2^j)^z*powers (i%j) = powers i := by rw [← e];exact Full.part.symm
  have eq : (2^j)^z*smallOffset H j z i + powers i = (2^j)^z*width H j z := by
    unfold smallOffset
    rw [← p,← mul_add,Nat.sub_add_cancel rt]
  constructor
  · unfold center
    omega
  have t := hit.add_left ((2^j)^z*smallOffset H j z i + powers i)
  unfold reflected at t
  apply Nat.ModEq.add_left_cancel' (2^H)
  unfold center
  convert t using 1 <;> omega

def major (k j H n : ℕ) := (range H).filter fun i =>
  ∃ q, q.Prime ∧ (2^j)^(137*k) < q ∧ obstructs (reflected H) n q i

def crowded (k j H n : ℕ) := ∃ z < 709*k, j*z ≤ H ∧
  298*k < (danger k (2^j) z (center H j z n)).card

theorem major_bound (jp : 0 < j) (hi : H ≤ j*(709*k)) (h : 2^H < n)
    (no : ¬crowded k j H n) : (major k j H n).card ≤ (298*k)*(709*k) := by
  let F := major k j H n
  let idx := fun i : ℕ => i/j
  have maps (i : ℕ) (m : i ∈ F) : idx i ∈ range (709*k) := by
    apply mem_range.mpr
    unfold idx
    rw [Nat.div_lt_iff_lt_mul jp,mul_comm]
    exact (mem_range.mp (mem_filter.mp m).1).trans_le hi
  apply (card_le_mul_card_image_of_maps_to maps (298*k) ?_).trans_eq
  · rw [card_range]
  intro z hz
  by_cases le : j*z ≤ H
  · refine le_trans ?_ (le_of_not_gt (fun e => no ⟨z,mem_range.mp hz,le,e⟩))
    apply card_le_card_of_injOn (smallOffset H j z)
    · intro i m
      obtain ⟨u,e⟩ := mem_filter.mp m
      obtain ⟨r,q,pr,a,t⟩ := mem_filter.mp u
      obtain ⟨l,b⟩ := transport jp e (mem_range.mp r) h t
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,
        (Nat.sub_le ..).trans (width_le ..)⟩,l,q,pr,a,b⟩
    intro i m u p eq
    have info (a : ℕ) (b : a ∈ F.filter (fun i => idx i = z)) :
        (2^j)^z*smallOffset H j z a + powers a = (2^j)^z*width H j z := by
      obtain ⟨t,e⟩ := mem_filter.mp b
      have l := (room jp e (mem_range.mp (mem_filter.mp t).1)).2
      have v : (2^j)^z*powers (a%j) = powers a := by
        change a/j=z at e
        rw [← e];exact Full.part.symm
      rw [smallOffset,← v,← mul_add,Nat.sub_add_cancel l]
    have a := info i m
    rw [eq] at a
    have g := Nat.add_left_cancel (a.trans (info u p).symm)
    exact powers_inj H (mem_filter.mp (mem_filter.mp m).1).1
      (mem_filter.mp (mem_filter.mp p).1).1 g
  have em : F.filter (fun i => idx i = z) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i m
    obtain ⟨t,e⟩ := mem_filter.mp m
    exact le (room jp e (mem_range.mp (mem_filter.mp t).1)).1
  rw [em,card_empty]
  exact Nat.zero_le _

#print axioms major_bound
end
end PlusRow
