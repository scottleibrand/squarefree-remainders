import BufferLow

/-! Use a full arithmetic progression in a short interval at the start
of each binary block. Its width may depend on the fixed order. -/
namespace Buffer
open Finset PowerStatement JointStatement Representation BufferStatement Real
open scoped Classical
noncomputable section
variable {h r u M b B a m d N : ℕ} {η : ℝ}

lemma window (mp : 0 < M) (odd : Odd a) (big : 2*M+a < 2^d) (m x : ℕ) :
    ∃ f : ℕ → ℕ, Function.Injective f ∧ ∀ i < 2^m,
      x ≤ f i ∧ f i < x+2^(m+d) ∧ Odd (f i) ∧ f i ≡ a [MOD M] := by
  let f := fun i => 2*M*(x/(2*M)+1+i)+a
  have p : 0 < 2*M := by omega
  refine ⟨f,?_,?_⟩
  · intro i j eq
    exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left p (Nat.add_right_cancel eq))
  intro i lt
  have t := Nat.mod_lt x p
  have z := Nat.mod_add_div x (2*M)
  have e : f i = 2*M*(x/(2*M))+2*M*(i+1)+a := by unfold f;ring
  have low := Nat.mul_le_mul_left (2*M) (by omega : 1 ≤ i+1)
  have u := Nat.mul_le_mul_left (2*M) (by omega : i+1 ≤ 2^m)
  have v : a ≤ a*2^m := Nat.le_mul_of_pos_right _ (by positivity)
  have w : (2*M+a)*2^m < 2^(m+d) := by
    rw [add_comm m d,pow_add]
    exact Nat.mul_lt_mul_of_pos_right big (by positivity)
  rw [add_mul] at w
  rw [mul_one] at low
  refine ⟨by omega,by omega,((even_two.mul_right _).mul_right _).add_odd odd,?_⟩
  have dv : M ∣ 2*M*(x/(2*M)+1+i) := dvd_mul_of_dvd_left (dvd_mul_left ..) _
  simpa only [zero_add] using dv.modEq_zero_nat.add_right a

lemma in_block {f : ℕ → ℕ} (inj : Function.Injective f)
    {P : ℕ → Prop} [DecidablePred P]
    (all : ∀ i < 2^m, 2^h ≤ f i ∧ f i < 2^(h+1) ∧ P (f i)) :
    2^m ≤ ((Ico (2^h) (2^(h+1))).filter P).card := by
  have sub : (range (2^m)).image f ⊆ (Ico (2^h) (2^(h+1))).filter P := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    obtain ⟨lo,up,p⟩ := all i (mem_range.mp hi)
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,up⟩,p⟩
  simpa only [card_image_of_injective _ inj,card_range] using card_le_card sub

def uniform (B b N r : ℕ) (η : ℝ) :=
  ∀ h ≥ N, ∀ k n : ℕ, bound B b h r k n →
    0 < D k n ∧ fraction k n + η < 8/π^2

lemma at_start (bo : Odd b) (large : r+1 < N) (law : uniform B b N r η) :
    often (fun _ => r) η := by
  let M := modulus B
  let d := 2*M+b+N
  have big : 2*M+b < 2^d := (Nat.le_add_right ..).trans_lt Nat.lt_two_pow_self
  refine ⟨d,fun m => ?_⟩
  let h := m+d
  have nh : N ≤ h := by unfold h d;omega
  obtain ⟨f,inj,terms⟩ := window (modulus_pos B) bo big m (2^h)
  refine in_block inj fun i li => ?_
  obtain ⟨lo,up,odd,congr⟩ := terms i li
  have high : f i < 2^(h+1) := by change _ < 2^h+2^h at up;rw [pow_succ];omega
  have ht : H (f i) = h := Nat.log_eq_of_pow_le_of_lt_pow lo high
  exact ⟨lo,high,odd,law h nh _ _ (start (by omega) odd ht congr r)⟩

lemma negative (mp : 0 < M) (bo : Odd b) : ∃ a : ℕ, Odd a ∧ M ∣ a+2+b := by
  let a := 2*M*(b+2)-(b+2)
  have le : b+2 ≤ 2*M*(b+2) := Nat.le_mul_of_pos_left _ (by omega)
  have e : a+2+b = 2*M*(b+2) := by unfold a;omega
  refine ⟨a,?_,by rw [e];exact dvd_mul_of_dvd_left (dvd_mul_left ..) _⟩
  rw [Nat.odd_iff] at bo ⊢
  rw [mul_assoc] at e
  omega

lemma at_finish (bo : Odd b) (large : r+1 < N) (law : uniform B b N r η) :
    often (fun h => h-(r+1)) η := by
  let M := modulus B
  obtain ⟨a,ao,dv⟩ := negative (modulus_pos B) bo
  let d := 2*M+a+N
  have big : 2*M+a < 2^d := (Nat.le_add_right ..).trans_lt Nat.lt_two_pow_self
  refine ⟨d+r+1+1,fun m => ?_⟩
  let h := m+(d+r+1)
  have nh : N ≤ h := by unfold h d;omega
  have eq : m+(d+r+1+1) = h+1 := by unfold h;omega
  rw [eq]
  obtain ⟨f,inj,terms⟩ := window (modulus_pos B) ao big m 0
  let g := fun i => 2^(h+1)+f i
  have gi : Function.Injective g := fun _ _ e => inj (Nat.add_left_cancel e)
  refine in_block gi fun i li => ?_
  obtain ⟨_,up,odd,congr⟩ := terms i li
  rw [zero_add] at up
  have small : f i ≤ 2^(h-r-1) := by rw [show h-r-1=m+d by unfold h;omega];exact up.le
  have lo : 2^(h+1) ≤ g i := Nat.le_add_right ..
  have high : g i < 2^(h+1+1) := by
    have l := up.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
      (show m+d ≤ h+1 by unfold h;omega))
    rw [pow_succ _ (h+1)]
    unfold g
    omega
  have ht : H (g i) = h+1 := Nat.log_eq_of_pow_le_of_lt_pow lo high
  have go : Odd (g i) := by unfold g;rw [pow_succ];exact (even_two.mul_left _).add_odd odd
  have dvd := Nat.modEq_zero_iff_dvd.mp (((congr.add_right 2).add_right b).trans dv.modEq_zero_nat)
  refine ⟨lo,high,go,?_⟩
  simp only [ht,show h+1-(r+1)=h-r by omega]
  exact law h nh _ _ (finish (by omega) small rfl go ht dvd)

theorem both_ends : both := by
  intro r rp η sm
  obtain ⟨B,b,N,bo,large,law⟩ := common rp sm
  exact ⟨at_start bo large law,at_finish bo large law⟩

#print axioms both_ends
end
end Buffer
