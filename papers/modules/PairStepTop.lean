import PairStepData
import Mathlib.Tactic.Ring

/-! Distinct leading degrees of the univariate trial functions. -/
namespace PairStep
open Polynomial Finset
variable {K : Type*} [Field K] {p n I S q : ℕ}

private theorem block_degree {c : K} (nz : c ≠ 0) (b : K) {u : ℕ} (h : u ≤ I) :
    (block I u c b).natDegree = 2*I + u := by
  have deg : (C c*X^3 + C b).natDegree = 3 := by
    have hi : (C c*X^3).natDegree = 3 := by rw [natDegree_C_mul nz, natDegree_X_pow]
    rw [natDegree_add_eq_left_of_natDegree_lt, hi]
    rw [natDegree_C, hi]
    decide
  have non : C c*X^3 + C b ≠ 0 := ne_zero_of_natDegree_gt (by rw [deg]; exact Nat.zero_lt_succ _)
  rw [block, natDegree_mul_X_pow _ (pow_ne_zero _ non), natDegree_pow, deg]
  omega

theorem numerator_degree (hp : 1 < p) (hn : 0 < n) {c : K} (nz : c ≠ 0) (b a : K) :
    (numerator p n (p^(n-1)) c b a).natDegree = 3*p^(n-1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let I := p^r
  have ip : 0 < I := pow_pos (by omega) _
  have low : (∑ i ∈ range r, block I (p^i) c b).natDegree ≤ 3*I-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    have lt : p^i < I := Nat.pow_lt_pow_right hp (mem_range.mp hi)
    rw [block_degree nz b lt.le]
    omega
  have hi : (block I (p^r) c b).natDegree = 3*I := by
    rw [block_degree nz b (le_refl I)]
    omega
  have small : (C a * X^(2*I)).natDegree ≤ 2*I :=
    by simpa using natDegree_mul_le_of_le (natDegree_C a).le (natDegree_X_pow (R := K) (2*I)).le
  have all : (∑ i ∈ range (r+1), block I (p^i) c b).natDegree = 3*I := by
    rw [sum_range_succ, natDegree_add_eq_right_of_natDegree_lt (low.trans_lt (by omega)), hi]
  have lt : (C a * X^(2*I)).natDegree < (∑ i ∈ range (r+1), block I (p^i) c b).natDegree :=
    small.trans_lt (by rw [all]; omega)
  exact (natDegree_sub_eq_left_of_natDegree_lt lt).trans all

private def place (z : Index I p S) : ℕ := z.1.val + I*(z.2.1.val + p*z.2.2.val)

private theorem join_lt {i j u v : ℕ} (hi : i < u) (hj : j < v) :
    i + u*j < u*v := by
  have h := Nat.mul_le_mul_left u hj
  rw [Nat.mul_succ] at h
  omega

private theorem place_lt (hq : q = I*p) (z : Index I p S) : place z < q*S := by
  rw [hq, Nat.mul_assoc]
  exact join_lt z.1.isLt (join_lt z.2.1.isLt z.2.2.isLt)

private theorem join_eq {i j u k l : ℕ} (hi : i < u) (hk : k < u)
    (h : i+u*j=k+u*l) : i=k ∧ j=l := by
  have e := congrArg (fun n => n%u) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hk] at e
  subst k
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel h)⟩

private theorem place_injective : Function.Injective (place (I := I) (p := p) (S := S)) := by
  intro x y eq
  obtain ⟨a,h⟩ := join_eq x.1.isLt y.1.isLt eq
  obtain ⟨b,c⟩ := join_eq x.2.1.isLt y.2.1.isLt h
  exact Prod.ext (Fin.ext a) (Prod.ext (Fin.ext b) (Fin.ext c))

private theorem trial_degree (hi : 0 < I) (hq : q = I*p) {F : K[X]}
    (deg : F.natDegree = 3*I) (z : Index I p S) :
    (trial q F z).natDegree = 2*q + place z := by
  have nz : F ≠ 0 := ne_zero_of_natDegree_gt (show 0 < F.natDegree by omega)
  unfold trial place
  rw [← pow_add, natDegree_X_pow_mul _ (pow_ne_zero _ nz), natDegree_pow, deg, hq]
  have e := Nat.sub_add_cancel z.2.1.isLt.le
  conv_rhs => lhs; rhs; rhs; rw [← e]
  ring

private theorem combine_top {ι : Type*} [Fintype ι] (F : ι → K[X]) (w : ι → K)
    (pos : ∀ z, 0 < (F z).natDegree)
    (inj : Function.Injective fun z => (F z).natDegree)
    (nw : w ≠ 0) : ∃ z, (combine F w).natDegree = (F z).natDegree := by
  classical
  let s := univ.filter fun i => w i ≠ 0
  have somew : s.Nonempty := by
    by_contra emp
    apply nw
    funext i
    by_contra h
    exact emp ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩⟩
  obtain ⟨z, hz, high⟩ := s.exists_max_image (fun i => (F i).natDegree) somew
  have nz : w z ≠ 0 := (mem_filter.mp hz).2
  have small : (∑ i ∈ univ.erase z, C (w i)*F i).natDegree ≤ (F z).natDegree-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    by_cases h : w i = 0
    · simp [h]
    rw [natDegree_C_mul h]
    have le := high i (mem_filter.mpr ⟨mem_univ _, h⟩)
    have ne : (F i).natDegree ≠ (F z).natDegree :=
      fun eq => (mem_erase.mp hi).1 (inj eq)
    omega
  refine ⟨z, ?_⟩
  have pp := pos z
  unfold combine
  rw [← sum_erase_add _ _ (mem_univ z), natDegree_add_eq_right_of_natDegree_lt,
    natDegree_C_mul nz]
  rw [natDegree_C_mul nz]
  omega

theorem combine_degree (hi : 0 < I) (hq : q = I*p) {F : K[X]}
    (deg : F.natDegree = 3*I) {w : Index I p S → K} (nw : w ≠ 0) :
    combine (trial q F) w ≠ 0 ∧ (combine (trial q F) w).natDegree ≤ q*S+2*q := by
  have pos (z : Index I p S) : 0 < (trial q F z).natDegree := by
    rw [trial_degree hi hq deg]
    have ht : 0 < q := hq.symm ▸ Nat.mul_pos hi (Nat.zero_lt_of_lt z.2.1.isLt)
    omega
  have inj : Function.Injective fun z : Index I p S => (trial q F z).natDegree := by
    intro x y eq
    simp only [trial_degree hi hq deg] at eq
    exact place_injective (Nat.add_left_cancel eq)
  obtain ⟨z, top⟩ := combine_top (trial q F) w pos inj nw
  refine ⟨ne_zero_of_natDegree_gt (top.symm ▸ pos z), ?_⟩
  rw [top, trial_degree hi hq deg]
  have := place_lt hq z
  omega

#print axioms PairStep.combine_degree
end PairStep
