import Rigidity.NecDual
namespace Rigidity
open Finset Filter Real Module Submodule
open scoped Classical Topology
noncomputable section
variable {k r n : ℕ}

variable {v : Fin (r+1) → BitColumn k} {t : Fin (r+1) → ℝ}
    {W : Fin (r+1) → RowSpace k} {b T C : ℝ} {A A' : Finset ℕ}


theorem nec_zero_diag {V : RowSpace k} (hd : diagonalLine k ≤ V)
    {f : (Fin k → ℚ) →ₗ[ℚ] ℚ}
    (hf : ∀ y z, liftBits y - liftBits z ∈ V → f (liftBits y) = f (liftBits z))
    (x : Fin k → ℚ) (hx : x ∈ diagonalLine k) : f x = 0 := by
  have h1 : (fun _ : Fin k => (1:ℚ)) ∈ diagonalLine k := subset_span (Set.mem_singleton _)
  have e1 : liftBits (fun _ : Fin k => true) = (fun _ => (1:ℚ)) := by ext; simp [liftBits]
  have e0 : liftBits (fun _ : Fin k => false) = 0 := by ext; simp [liftBits]
  have h := hf (fun _ => true) (fun _ => false) (by rw [e1,e0,sub_zero]; exact hd h1)
  rw [e1,e0,map_zero] at h
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp hx
  rw [map_smul,h,smul_zero]

theorem nec_zero_ledger (w : NecSample v t b T A) (f : (Fin k → ℚ) →ₗ[ℚ] ℚ)
    (hf : ∀ x ∈ diagonalLine k, f x = 0) :
    (∑ m ∈ necRest w, (m:ℝ)*(f (liftBits (w.x m)):ℝ)) +
    (∑ j, (w.a j:ℝ)*(f (liftBits (v j)):ℝ)) = 0 := by
  have hs : univ.image w.a ⊆ A := image_subset_iff.mpr (fun p _ => w.active p)
  have e := hf _ w.balance
  rw [map_sum,← sum_sdiff hs,sum_image w.inj.injOn] at e
  simp only [map_smul,smul_eq_mul,w.index] at e
  unfold necRest
  exact_mod_cast e

private theorem nec_unit_error {u z a b C R : ℝ} (hu : |u| ≤ C) (hz : |z| ≤ C)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hR : 0 ≤ R)
    (h : a*u = b*z ∨ a ≤ R ∧ b ≤ R) :
    |a*u - b*z| ≤ 2*R*C := by
  have hc := (abs_nonneg u).trans hu
  rcases h with h|⟨h1,h2⟩
  · rw [h,sub_self,abs_zero]; positivity
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  linarith [mul_le_mul h1 hu (abs_nonneg u) hR,mul_le_mul h2 hz (abs_nonneg z) hR]

theorem nec_decode_pivot (hc : necDualBound k C)
    (ht : Antitone t) (ht0 : 0 ≤ t (Fin.last r)) (hT : 0 < T)
    (hw : Monotone W) (hd : ∀ i, diagonalLine k ≤ W i)
    (w : NecSample v t b T A) (w' : NecSample v t b T A')
    (hB : necRest w = necRest w')
    (hage : ∀ m ∈ necRest w, ∀ i, necCell t b T i m →
      liftBits (w.x m) - liftBits (w'.x m) ∈ W i)
    (p : Fin (r+1)) (hprev : ∀ j < p, w.a j = w'.a j) :
    |(w.a p:ℝ) - w'.a p| ≤
      2 * ((necRest w).card + (r:ℝ) + 1) * C * exp (T*(t p-necCharge v W t p)) := by
  have hC := hc.1
  rcases nec_alive_cost (v := v) (W := W) ht ht0 p with hz|⟨i,⟨hp,hi⟩,hi'⟩
  · rw [hz,sub_zero]
    have hu : 1 ≤ 2 * ((necRest w).card + (r:ℝ) + 1) * C := by
      have hn : 1 ≤ 2 * ((necRest w).card + (r:ℝ) + 1) := by
        linarith [Nat.cast_nonneg (α:=ℝ) (necRest w).card,Nat.cast_nonneg (α:=ℝ) r]
      exact one_le_mul_of_one_le_of_one_le hn hC
    refine le_trans ?_ (le_mul_of_one_le_left (exp_pos _).le hu)
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (by positivity)).trans (w.upper p),
      (sub_le_self _ (by positivity)).trans (w'.upper p)⟩
  obtain ⟨f,hp1,hf,hu⟩ := hc.2 _ _ hi
  have hdi : diagonalLine k ≤ necTail v W i (p.val+1) := (hd i).trans le_sup_left
  have hf0 := nec_zero_diag hdi hf
  let R := exp (T*(t p-necCharge v W t p))
  have hr : exp (T*necNext t 0 i) ≤ R :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi' hT.le)
  have hr0 : 0 ≤ R := (exp_pos _).le
  have h1 := nec_zero_ledger w f hf0
  have h2 := nec_zero_ledger w' f hf0
  rw [← hB] at h2
  let g (m : ℕ) := (m:ℝ)*(f (liftBits (w.x m)):ℝ) - m*(f (liftBits (w'.x m)):ℝ)
  let l (j : Fin (r+1)) := (w.a j:ℝ)*(f (liftBits (v j)):ℝ) -
    w'.a j*(f (liftBits (v j)):ℝ)
  have eq : (∑ m ∈ necRest w, g m) + (∑ j ∈ univ.erase p, l j) +
      ((w.a p:ℝ) - w'.a p) = 0 := by
    have ep : (w.a p:ℝ)-w'.a p = l p := by simp [l,hp1]
    rw [ep,add_assoc,sum_erase_add _ _ (mem_univ p)]
    simp only [l,g,sum_sub_distrib]; linarith
  have hg (m : ℕ) (hm : m ∈ necRest w) : |g m| ≤ 2*R*C := by
    refine nec_unit_error (hu _) (hu _) (by positivity) (by positivity) hr0 ?_
    by_cases hmr : (m:ℝ) ≤ R
    · exact Or.inr ⟨hmr,hmr⟩
    left
    have ha : m ∈ A := (mem_sdiff.mp hm).1
    have ha' : m ∈ A' := (mem_sdiff.mp (hB ▸ hm : m ∈ necRest w')).1
    by_cases hlt : (m:ℝ) ≤ exp (T*b)
    · rw [hf0 _ (w.low m ha hlt),hf0 _ (w'.low m ha' hlt)]
    by_cases hgt : exp (T*t 0) < m
    · rw [hf0 _ (w.high m ha hgt),hf0 _ (w'.high m ha' hgt)]
    have hn : exp (T*necNext t b i) < m := by
      unfold necNext at hr ⊢
      split
      next h => rw [dite_eq_left h] at hr; exact hr.trans_lt (lt_of_not_ge hmr)
      next => exact lt_of_not_ge hlt
    obtain ⟨j,hj,hj'⟩ := nec_cell_above (le_of_not_gt hgt) hn
    rw [hf _ _ ((show W j ≤ necTail v W i (p.val+1) from (hw hj).trans le_sup_left) (hage m hm j hj'))]
  have hl (j : Fin (r+1)) (hj : j ∈ univ.erase p) : |l j| ≤ 2*R*C := by
    refine nec_unit_error (hu _) (hu _) (by positivity) (by positivity) hr0 ?_
    rcases lt_or_gt_of_ne (mem_erase.mp hj).1 with h|h
    · exact Or.inl (by rw [hprev j h])
    by_cases hji : j ≤ i
    · have hmem : liftBits (v j) ∈ necTail v W i (p.val+1) :=
        mem_sup_right (subset_span ⟨j,⟨h,hji⟩,rfl⟩)
      have hzero := hf (v j) (fun _ => false) (by
        rw [show liftBits (fun _ : Fin k => false) = 0 by ext; simp [liftBits],sub_zero]; exact hmem)
      rw [show liftBits (fun _ : Fin k => false) = 0 by ext; simp [liftBits],map_zero] at hzero
      exact Or.inl (by simp [hzero])
    have hu' : exp (T*t j) ≤ R :=
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (nec_next_upper ht (lt_of_not_ge hji)) hT.le)).trans hr
    exact Or.inr ⟨(w.upper j).trans hu',(w'.upper j).trans hu'⟩
  have e := eq_neg_of_add_eq_zero_left eq
  rw [← abs_neg,← e]
  refine (abs_add_le _ _).trans (le_trans
    (add_le_add ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hg))
      ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hl))) ?_)
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have hcard : ((univ.erase p).card:ℝ) ≤ (r:ℝ)+1 := by
    exact_mod_cast (card_le_univ (univ.erase p) |>.trans (le_of_eq (Fintype.card_fin _)))
  change _ ≤ 2*_ * C * R
  nlinarith only [mul_le_mul_of_nonneg_right hcard (show 0 ≤ 2*R*C by positivity)]


def necMod (v : Fin (r+1) → BitColumn k) (t : Fin (r+1) → ℝ)
    (W : Fin (r+1) → RowSpace k) (T C : ℝ) (p : Fin (r+1)) :=
  ⌊2*(2*T+(r:ℝ)+1)*C*exp (T*(t p-necCharge v W t p))⌋₊+1

def necKey (w : NecSample v t b T A) (W : Fin (r+1) → RowSpace k)
    (C : ℝ) : ∀ p, Fin (necMod v t W T C p) :=
  fun p => ⟨w.a p % necMod v t W T C p,Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem nec_recover (hc : necDualBound k C)
    (ht : Antitone t) (ht0 : 0 ≤ t (Fin.last r)) (hT : 0 < T)
    (hw : Monotone W) (hd : ∀ i, diagonalLine k ≤ W i)
    (w : NecSample v t b T A) (w' : NecSample v t b T A')
    (hs : (A.card:ℝ) ≤ 2*T)
    (hB : necRest w = necRest w') (hK : necKey w W C = necKey w' W C)
    (hage : ∀ m ∈ necRest w, ∀ i, necCell t b T i m →
      liftBits (w.x m) - liftBits (w'.x m) ∈ W i) : A = A' := by
  have he : ∀ p, w.a p = w'.a p := by
    intro p; induction p using WellFoundedLT.induction with
    | ind p ih =>
      have e := nec_decode_pivot hc ht ht0 hT hw hd w w' hB hage p ih
      have hn : ((necRest w).card:ℝ) ≤ 2*T := (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans hs
      have hm : w'.a p ≡ w.a p [MOD necMod v t W T C p] :=
        (congrArg Fin.val (congrFun hK p)).symm
      symm
      apply hm.eq_of_abs_lt
      have hC := hc.1
      have hh : |(w.a p:ℝ)-w'.a p| < (necMod v t W T C p:ℝ) := by
        rw [necMod,Nat.cast_add,Nat.cast_one]
        apply lt_of_le_of_lt _ (Nat.lt_floor_add_one _)
        exact e.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) (exp_pos _).le)
      exact_mod_cast hh
  have e (F : Finset ℕ) (u : NecSample v t b T F) :
      necRest u ∪ univ.image u.a = F :=
    sdiff_union_of_subset (image_subset_iff.mpr fun j _ => u.active j)
  exact (e _ w).symm.trans ((congrArg₂ (· ∪ ·) hB
    (congrArg (fun f => univ.image f) (funext he))).trans (e _ w'))

def necFee (k : ℕ) (T C : ℝ) := ((k:ℝ)+1)*(2+log (2*(2*T+k+1)*C+1))

theorem nec_key_card (hc : necDualBound k C) (hr : r ≤ k)
    (ht : Antitone t) (ht0 : 0 ≤ t (Fin.last r)) (hT : 0 < T)
    (v : Fin (r+1) → BitColumn k) (W : Fin (r+1) → RowSpace k) :
    (Fintype.card (∀ p, Fin (necMod v t W T C p)):ℝ) ≤
      exp (necFee k T C + ∑ p, ((T*t p-2) - T*necCharge v W t p)) := by
  let Y := 2*(2*T+k+1)*C+1
  have hC := hc.1
  have hy : 1 ≤ Y := by
    have : 0 ≤ C := by linarith
    exact le_add_of_nonneg_left (by positivity)
  have hh : (∑ _ : Fin (r+1), (2+log Y)) ≤ necFee k T C := by
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hr 1)
      (add_nonneg (by norm_num) (log_nonneg hy))
  apply le_trans _ (exp_le_exp.mpr (add_le_add_left hh _))
  rw [Fintype.card_pi,Nat.cast_prod,← sum_add_distrib,exp_sum]
  apply prod_le_prod₀ (by intros; positivity)
  intro p _
  have he : 0 ≤ t p-necCharge v W t p := by
    rcases nec_alive_cost (v:=v) (W:=W) ht ht0 p with e|⟨i,_,hi⟩
    · rw [e,sub_zero]; exact ht0.trans (ht (Fin.le_last _))
    exact (nec_next_bounds ht ht0 i).1.trans hi
  have eq : (2 + log Y + (T*t p-2 - T*necCharge v W t p)) =
      log Y + T*(t p-necCharge v W t p) := by ring
  rw [eq,exp_add,exp_log (zero_lt_one.trans_le hy),Fintype.card_fin,necMod,Nat.cast_add,Nat.cast_one]
  let Z := exp (T*(t p-necCharge v W t p))
  have hz : 1 ≤ Z := one_le_exp (mul_nonneg hT.le he)
  have hc0 : 0 ≤ C := by linarith
  have hu : 2 * (2*T+r+1) * C ≤ Y-1 := by
    unfold Y; rw [add_sub_cancel_right]
    exact mul_le_mul_of_nonneg_right (by linarith [show (r:ℝ) ≤ k from Nat.cast_le.mpr hr]) hc0
  apply le_trans (add_le_add_left (Nat.floor_le (by positivity)) 1)
  linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ Z by linarith),hz]
end
end Rigidity
