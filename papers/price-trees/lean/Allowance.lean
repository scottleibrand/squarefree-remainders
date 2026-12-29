import Interior

/-! Square loss decays geometrically at successive splits in the
branch. Each outside split costs zero. -/
namespace Ties
open Finset Real
noncomputable section
variable {p f : Word → ℝ} {r j : Word} {k : ℕ} {l : List Word}

def difference (p f : Word → ℝ) (l : List Word) (r j : Word) (k : ℕ) :=
  (pathInput (mask r p) 0 (sweep (mask r p) 0 0 l) j k).1 -
  (pathInput p f (sweep p f 0 l) j k).1

lemma difference_first (H : Growth p) (f) (g : ParentsFirst (l++[r])) (k) :
    |difference p f l r r k| ≤ p r/2 := by
  have e := exterior H f g.init r k
  rw [g.empty,List.length_nil,decay,pow_zero,mul_one] at e
  obtain ⟨a,b⟩ := H.bonus_limits r
  have c := H.pos r
  rw [difference,root_input H,zero_sub,abs_neg,pathInput,Prod.fst_add,abs_le]
  change -_ ≤ bonus p r + _ ∧ bonus p r + _ ≤ _
  constructor <;> nlinarith [e.1,e.2,log_two_lt_d9]

lemma difference_next (H : Growth p) (f) (g : ParentsFirst l) (e : earlier r j) (k) :
    |difference p f l r j k| ≤ p r * decay (branch r l).length := by
  have a := inside p f r l
  rcases lt_or_ge r.length k with h|h
  · rw [difference,a.input p f e h,sub_self,abs_zero]
    exact mul_nonneg (H.pos _).le (decay_pos _).le
  obtain ⟨b,c⟩ := (Capped.masked H r).decays 0 g r
  rw [mask_on _ (List.prefix_refl r)] at b
  obtain ⟨u,v⟩ := H.capped.decays f g r
  obtain ⟨m,n⟩ := exterior H f g r k
  rw [difference,split_at _ _ _ e h,split_at _ _ _ e h,masked_ext H,add_zero,
    Prod.fst_add,Prod.fst_add,Prod.fst_add,a.input p f e (Nat.lt_succ_self _),abs_le]
  constructor <;> linarith

def reserve (m : ℕ) : ℝ := if m = 0 then 1/12 else (decay m)^2/6

lemma reserve_pos (m) : 0 < reserve m := by
  have := decay_pos m
  unfold reserve
  split <;> positivity

lemma reserve_start : reserve 0 - reserve 1 = 1/24 := by norm_num [reserve,decay]
lemma reserve_later {m} (e : m ≠ 0) : reserve m - reserve (m+1) = (decay m)^2/8 := by
  simp only [reserve,e,ite_false,Nat.succ_ne_zero,decay_succ]
  ring

lemma small_square {u t x y d : ℝ} (hu : 0 < u) (h : u ≤ t)
    (e : |y-x| ≤ u*d) : loss t y (x/t) ≤ u*(d^2/8) := by
  have ht := hu.trans_le h
  apply (loss_le ht).trans
  have eq : (y-x)^2 ≤ (u*d)^2 := by
    rw [←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) e _
  rw [div_le_iff₀ (by positivity)]
  apply eq.trans
  nlinarith [mul_le_mul_of_nonneg_right h (mul_nonneg hu.le (sq_nonneg d))]

def spending (p : Word → ℝ) (r : Word) (l : List Word) :=
  p r * (1/12 - reserve (branch r l).length)

lemma spends_first (H : Growth p) (g : ParentsFirst (l++[r])) (k) :
    penaltyAt p (mask r p) (sweep p (mask r p) 0 l) (sweep (mask r p) 0 0 l) r k ≤
      spending p r (l++[r]) - spending p r l := by
  have e := difference_first H (mask r p) g k
  rw [div_eq_mul_one_div] at e
  unfold difference at e
  rw [penaltyAt,phaseAt,mask_on _ (List.prefix_refl r)]
  apply (small_square (H.pos r) le_rfl e).trans
  simp only [spending,branch_in _ (List.prefix_refl r),g.empty,List.length_nil]
  linarith [congrArg (fun x => p r * x) reserve_start,H.pos r]

lemma spends_next (H : Growth p) (g : ParentsFirst l) (e : earlier r j)
    (m : r ∈ l) (k) :
    penaltyAt p (mask r p) (sweep p (mask r p) 0 l) (sweep (mask r p) 0 0 l) j k ≤
      spending p r (l++[j]) - spending p r l := by
  have ne : (branch r l).length ≠ 0 := by
    have a : r ∈ branch r l := branch_mem.mpr ⟨m,List.prefix_refl r⟩
    intro h; rw [List.length_eq_zero_iff.mp h] at a; simp at a
  have d := difference_next H (mask r p) g e k
  unfold difference at d
  rw [penaltyAt,phaseAt,mask_on _ e.1]
  apply (small_square (H.pos r) (H.mono e.1) d).trans
  rw [spending,spending,branch_in _ e.1,←reserve_later ne]
  exact le_of_eq (by ring)

#print axioms spends_first
#print axioms spends_next
end
end Ties
