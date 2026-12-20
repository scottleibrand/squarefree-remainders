import SpreadCombine

/-! Elementary finite probability laws, with no dependence on a measure space. -/
namespace Spread
open Finset
open scoped Classical Pointwise
noncomputable section
variable {G : Type*} [Fintype G]

structure Prob (f : G → ℝ) : Prop where
  pos : ∀ x, 0 ≤ f x
  mass : ∑ x, f x = 1

variable {f g r : G → ℝ} {M : ℝ}

lemma Prob.part (h : Prob f) (S : Finset G) : ∑ x ∈ S, f x ≤ 1 :=
  (sum_le_univ_sum_of_nonneg h.pos).trans_eq h.mass

lemma Prob.positive (h : Prob f) : ∃ x, 0 < f x := by
  by_contra! a
  have z := sum_nonpos (s:=univ) (fun x _ => a x)
  rw [h.mass] at z
  norm_num at z

lemma Prob.maximum (h : Prob f) : ∃ M : ℝ, 0 < M ∧ (∀ x, f x ≤ M) ∧ ∃ x, f x = M := by
  obtain ⟨x,hx⟩ := h.positive
  obtain ⟨y,_,hi⟩ := exists_max_image univ f ⟨x,mem_univ _⟩
  exact ⟨_,hx.trans_le (hi x (mem_univ _)),fun z => hi z (mem_univ _),y,rfl⟩

variable [AddCommGroup G]

def mix (f g : G → ℝ) (z : G) := ∑ x, f x * g (z-x)

lemma Prob.mix (h : Prob f) (k : Prob g) : Prob (Spread.mix f g) := by
  refine ⟨fun z => sum_nonneg fun x _ => mul_nonneg (h.pos x) (k.pos _),?_⟩
  unfold Spread.mix
  rw [sum_comm]
  have a (x : G) : ∑ z, g (z-x) = 1 := (Equiv.subRight x).sum_comp g |>.trans k.mass
  simp_rw [← mul_sum,a,mul_one]
  exact h.mass

lemma mix_bound (h : Prob f) (bd : ∀ y, g y ≤ M) (z : G) : mix f g z ≤ M := by
  calc
    _ ≤ ∑ x, f x * M := sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (bd _) (h.pos x))
    _ = _ := by rw [← sum_mul,h.mass,one_mul]

lemma mix_comm (f g : G → ℝ) : mix f g = mix g f := by
  funext z
  apply Fintype.sum_equiv (Equiv.subLeft z)
  intro x
  change f x * g (z-x) = g (z-x) * f (z-(z-x))
  rw [sub_sub_cancel,mul_comm]

lemma mix_pair (f g r : G → ℝ) (z : G) :
    mix (mix f g) r z = ∑ x, ∑ y, f x * g y * r (z-(x+y)) := by
  unfold mix
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  symm
  apply Fintype.sum_equiv (Equiv.addLeft x)
  intro y
  change _ = f x * g (x+y-x)*r (z-(x+y))
  rw [add_sub_cancel_left]

lemma mix_assoc (f g r : G → ℝ) : mix (mix f g) r = mix f (mix g r) := by
  funext z
  rw [mix_pair]
  unfold mix
  simp_rw [mul_sum,mul_assoc,sub_add_eq_sub_sub]

def atom (x y : G) := flag (x = y)

omit [AddCommGroup G] in
lemma atom_prob (x : G) : Prob (atom x) :=
  ⟨fun _ => nn _,sum_eq_flag (mem_univ _)⟩

lemma atom_left (g : G → ℝ) : mix (atom 0) g = g := by
  funext z
  simp [mix,atom,flag,ite_mul]

def walk (f : G → ℝ) : ℕ → G → ℝ
  | 0 => atom 0
  | m+1 => mix f (walk f m)

lemma walk_one (f : G → ℝ) : walk f 1 = f := by
  rw [walk,walk,mix_comm,atom_left]

lemma Prob.walk (h : Prob f) (m : ℕ) : Prob (Spread.walk f m) := by
  induction m with
  | zero => exact atom_prob _
  | succ _ ih => exact h.mix ih

lemma walk_add (f : G → ℝ) (n m : ℕ) :
    walk f (n+m) = mix (walk f n) (walk f m) := by
  induction n with
  | zero => rw [zero_add,show walk f 0 = atom 0 from rfl,atom_left]
  | succ n ih => rw [Nat.succ_add,walk,ih,show walk f (n+1) = mix f (walk f n) from rfl,mix_assoc]

def quad (f : G → ℝ) := mix (mix f f) (mix f f)

lemma walk_four (f : G → ℝ) (m : ℕ) :
    walk f (m*4) = quad (walk f m) := by
  rw [show m*4 = m+m+(m+m) by omega,walk_add,walk_add,quad]

lemma quad_bound (h : Prob f) (bd : ∀ y, f y ≤ M) (z : G) : quad f z ≤ M :=
  mix_bound (h.mix h) (mix_bound h bd) z

end
end Spread
