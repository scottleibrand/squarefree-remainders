import Endpoint

/-! A quantitative finite approximation at each height n. The number
of states is fixed in advance. The accuracy estimate uses one good
tree at level n, and no information on the maximizing laws. -/
namespace Ties
open Real Finset
noncomputable section
variable {n : ℕ} {p : Word → ℝ} {s d : ℝ}

def ceilingTrial (n : ℕ) (d : ℝ) : Prop :=
  ∃ p, Growth p ∧ p [] = 1 ∧ LocalTests p ∧ 1 ≤ levelSum p n d

def resetFloor (n : ℕ) (d : ℝ) :=
  (log 2 + n*d*log (5/2)) / (log 15 + n*log (5/2))

lemma floor_pos (hd : 0 < d) (n) : 0 < resetFloor n d := by
  have h := log_pos (by norm_num : (1:ℝ) < 5/2)
  have f := log_pos (by norm_num : (1:ℝ) < 15)
  have g := log_pos (by norm_num : (1:ℝ) < 2)
  unfold resetFloor
  positivity

lemma floor_id (n : ℕ) (d : ℝ) :
    (15:ℝ)^(resetFloor n d)/2 = ((5/2:ℝ)^(d-resetFloor n d))^n := by
  have h := log_pos (by norm_num : (1:ℝ) < 5/2)
  have f := log_pos (by norm_num : (1:ℝ) < 15)
  have u : 0 < log 15 + n*log (5/2) := by positivity
  have e : resetFloor n d * (log 15 + n*log (5/2)) = log 2 + n*d*log (5/2) :=
    div_mul_cancel₀ _ u.ne'
  rw [←exp_log (by positivity : 0 < (15:ℝ)^(resetFloor n d)/2),
    ←exp_log (by positivity : 0 < ((5/2:ℝ)^(d-resetFloor n d))^n),exp_eq_exp,
    log_div (by positivity) (by norm_num),log_rpow (by norm_num),log_pow,log_rpow (by norm_num)]
  linarith

lemma floor_lt (n : ℕ) : resetFloor n blockExponent < blockExponent := by
  have h := log_pos (by norm_num : (1:ℝ) < 5/2)
  have f := log_pos (by norm_num : (1:ℝ) < 15)
  have e := (div_lt_iff₀ (log_pos (by norm_num : (1:ℝ)<5))).mp Achievable.first.strict
  have y := mul_lt_mul_of_pos_left (log_lt_log (by norm_num : (0:ℝ)<5)
    (by norm_num : (5:ℝ)<15)) benchmark_pos
  rw [resetFloor,div_lt_iff₀ (by positivity)]
  linarith

def LoopAt (n : ℕ) (s : ℝ) :=
  ∃ p, Ready p n ∧ 0 < s ∧ LoopTree.weight p n [] s = 1

theorem LoopAt.achievable (h : LoopAt n s) : Achievable s := by
  obtain ⟨p,A,w,m⟩ := h
  exact ⟨w,LoopTree.Addr n,inferInstance,_,LoopTree.graph p n,LoopTree.growth A.G n,
    LoopTree.tests A,_,LoopTree.vector_pos A s,LoopTree.eigen A m⟩

theorem accuracy (h : ceilingTrial n blockExponent) :
    ∃ s, resetFloor n blockExponent ≤ s ∧ s < blockExponent ∧ LoopAt n s := by
  obtain ⟨p,H,o,X,g⟩ := h
  let u := resetFloor n blockExponent
  have pos : 0 < u := floor_pos benchmark_pos _
  have b₀ : Block [] (([] : Word).length+n) p := ⟨nodes_mem.mpr (by simp),H,o,fun _ _ => X [] _⟩
  have a : TopTests p n := by simpa [show restrictPrice p [] = p by ext i; simp [restrictPrice]] using b₀.top
  obtain ⟨q,B,w⟩ := power_transfer H a pos
  have b : (15:ℝ)^u/2 ≤ (3:ℝ)^u * resetMass q n u := by
    rw [floor_id]
    apply le_trans _ ((grow_sum H o n (floor_lt n)).trans w)
    exact le_mul_of_one_le_right (by positivity) g
  rw [show (15:ℝ) = 3*5 by norm_num,mul_rpow (by norm_num) (by norm_num),mul_div_assoc] at b
  have m := le_of_mul_le_mul_left b (by positivity)
  have goal : 1 ≤ LoopTree.weight q n [] u := by
    rw [LoopTree.weight_root B,rpow_neg (by norm_num : (0:ℝ) ≤ 5),
      mul_assoc,←div_eq_inv_mul,←mul_div_assoc,one_le_div (by positivity)]
    linarith
  have r : ∃ s ≥ u, LoopTree.weight q n [] s = 1 := by
    rcases goal.eq_or_lt with e|e
    · exact ⟨_,le_rfl,e.symm⟩
    obtain ⟨s,i,_,v⟩ := LoopTree.bigger_root B e
    exact ⟨s,i.le,v⟩
  obtain ⟨s,i,v⟩ := r
  have k : LoopAt n s := ⟨q,B,pos.trans_le i,v⟩
  exact ⟨s,i,k.achievable.strict,k⟩

#print axioms floor_id
#print axioms LoopAt.achievable
#print axioms accuracy
end
end Ties
