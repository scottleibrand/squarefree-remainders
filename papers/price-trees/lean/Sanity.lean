import Identify

/-! Nonvacuity, using an explicit admissible one-state tree. -/
namespace Ties
open Real Finset
noncomputable section

def fives (w : Word) := (5:ℝ)^w.length

lemma fives_next (a : Word) (b : Bool) : fives (a++[b]) = 5*fives a := by
  simp [fives,pow_succ']

theorem fives_growth : Growth fives := by
  have u (a) : 0 < fives a := by unfold fives; positivity
  refine ⟨u,?_,fun a b => (fives_next a b).le⟩
  intro a b
  rw [fives_next]; linarith [u a]

theorem fives_floor {r : Word} {V : Finset Word} (h : Rooted r V) (v : V.Nonempty) :
    cost fives {r} ≤ cost fives V := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    by_cases g : V = {r}
    · exact (congrArg (cost fives) g).ge
    obtain ⟨i,b,m,ne,bot,k,_⟩ := last_site h v g (C:=∅)
      (by simp) (by simp [Nested])
    have w := ih _ (erase_ssubset m) (h.erase bot) ⟨i,k⟩
    apply w.trans
    have j := upper_ratio fives_growth (S:=V.erase (i++[b])) (i:=i) (b:=b) (by
      intro j hj t
      obtain ⟨x,u⟩ := mem_erase.mp hj
      exact x (bot _ u t).symm) (fives_next i b)
    rwa [insert_erase m] at j

theorem fives_tests : LocalTests fives :=
  fun _ _ h v _ => masked_lower fives_growth h v (fives_floor h v)

def fives_graph : Presentation Unit fives where
  state _ := ()
  child _ _ := ()
  rate _ _ := 5
  orient _ := false
  root := by simp [fives]
  next _ _ := rfl
  price w b := (fives_next w b).trans (mul_comm _ _)

theorem fives_eigen : fives_graph.Eigen (log 2 / log 5) (fun _ => 1) := by
  have hz : 0 < log 5 := log_pos (by norm_num)
  have r : (5:ℝ)^(log 2 / log 5) = 2 := by
    rw [rpow_def_of_pos (by norm_num : (0:ℝ)<5),mul_div_cancel₀ _ hz.ne',
      exp_log (by norm_num)]
  intro a
  change (5:ℝ)^(-(log 2 / log 5)) * 1 + 5^(-(log 2 / log 5)) * 1 = 1
  rw [rpow_neg (by norm_num : (0:ℝ)≤5),r]
  norm_num

theorem positive_benchmark : log 2 / log 5 < blockExponent :=
  eigenvalue_gap fives_graph fives_growth fives_tests
    (div_pos (log_pos (by norm_num)) (log_pos (by norm_num))) _ (fun _ => one_pos) fives_eigen

#print axioms fives_tests
#print axioms positive_benchmark
end
end Ties
