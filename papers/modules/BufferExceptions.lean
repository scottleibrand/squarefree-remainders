import BufferBlocks

/-! A fixed positive proportion in all long binary blocks cannot be
absorbed by the power-saving exceptional set, even allowing a finite
initial segment. -/
namespace Buffer
open Finset PowerStatement JointStatement RangeStatement BufferStatement Real
open scoped Classical
noncomputable section
variable {η : ℝ} {g : ℕ → ℕ} {P : ℕ → Prop}

lemma not_few (samples : often g η) (N : ℕ)
    (inc : ∀ n : ℕ, N ≤ H n → below g η n → P n) : ¬few P := by
  rintro f
  obtain ⟨d,dense⟩ := samples
  obtain ⟨C,_,cost⟩ := f (2/3-423/709) (by norm_num)
  obtain ⟨a,ha⟩ := exists_nat_gt C
  let b := a+N
  let m := b+(b+d+1)*2
  let X := 2^(m+d+1)
  have xp : 0 < X := by unfold X;positivity
  have u := cost X xp
  rw [show (423:ℝ)/709+(2/3-423/709)=2/3 by ring] at u
  have sub : (Ico (2^(m+d)) X).filter (below g η) ⊆ (Ioc 0 X).filter P := by
    intro n hn
    obtain ⟨h,s⟩ := mem_filter.mp hn
    obtain ⟨low,high⟩ := mem_Ico.mp h
    have ht : H n = m+d := Nat.log_eq_of_pow_le_of_lt_pow low high
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨s.1.pos,high.le⟩,inc n (by unfold m b at ht;omega) s⟩
  have bound := (Nat.cast_le (α:=ℝ) |>.mpr ((dense m).trans (card_le_card sub))).trans u
  have e : (X:ℝ)^((2:ℝ)/3) = ((2:ℝ)^(b+d+1))^2 := by
    have t : X = (2^(b+d+1))^3 := by
      unfold X
      rw [← pow_mul,show m+d+1=(b+d+1)*3 by unfold m;omega]
    rw [t,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
      ← Real.rpow_natCast_mul (by positivity),show (↑(3:ℕ):ℝ)*(2/3)=↑(2:ℕ) by norm_num,
      Real.rpow_natCast]
  rw [e,Nat.cast_pow,Nat.cast_ofNat,show m=b+(b+d+1)*2 by rfl,pow_add,pow_mul] at bound
  have too : C < (2:ℝ)^b := ha.trans (by
    exact_mod_cast (show a < 2^b from lt_of_le_of_lt (Nat.le_add_right ..) Nat.lt_two_pow_self))
  exact too.not_ge (le_of_mul_le_mul_right bound (by positivity))

theorem lower_limit (samples : both) : required := by
  intro K J kp jp η sparse
  constructor
  · by_contra! sm
    refine not_few (samples K kp η sm).1 (K+J) (P:=miss (fun _ _ => 8/π^2) K J η)
      (fun n h a => ?_) sparse
    have lo : fraction K n + η < 8/π^2 := a.2.2
    exact ⟨K,le_rfl,h,Or.inr (lt_of_lt_of_le (by linarith only [lo]) (neg_le_abs _))⟩
  · by_contra! sm
    have o := (samples (J-1) (by omega) η sm).2
    rw [Nat.sub_add_cancel (by omega : 1 ≤ J)] at o
    refine not_few o (K+J) (P:=miss (fun _ _ => 8/π^2) K J η) (fun n h a => ?_) sparse
    have lo : fraction (H n-J) n + η < 8/π^2 := a.2.2
    exact ⟨H n-J,by omega,by omega,Or.inr (lt_of_lt_of_le (by linarith only [lo]) (neg_le_abs _))⟩

theorem profile_limit (samples : both) : upper := by
  intro F limit K J jp η sparse
  by_contra! sm
  let ε := (gap (J-1)-η)/2
  have ep : 0 < ε := by unfold ε;linarith
  obtain ⟨L,near⟩ := limit ε ep
  have o := (samples (J-1) (by omega) (η+ε) (by unfold ε;linarith)).2
  rw [Nat.sub_add_cancel (by omega : 1 ≤ J)] at o
  refine not_few o (K+L+J) (P:=miss F K J η) (fun n h a => ?_) sparse
  have lo : fraction (H n-J) n + (η+ε) < 8/π^2 := a.2.2
  have hi := (abs_le.mp (near (H n-J) (by omega) n a.1.pos)).1
  exact ⟨H n-J,by omega,by omega,
    Or.inr (lt_of_lt_of_le (by linarith only [lo,hi]) (neg_le_abs _))⟩

#print axioms lower_limit
#print axioms profile_limit
end
end Buffer
