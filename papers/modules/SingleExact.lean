import PrefixConclusion

/-! With no residual digits, every group is empty or a singleton. Its finite test is already the complete-period model. -/
namespace SingleOmission
open Stopping
open BinaryLayer hiding block good
open Finset Representation Spread PowerStatement JointStatement ScreenStatement DyadicStatement
open PrefixStatement Filter
open DyadicEdge DyadicLaw
open scoped Topology Classical
noncomputable section
variable {h k B C i j n t r m T d L b w N M : ℕ} {s : Finset ℕ}
variable {x y : ℕ} {a z ε η δ R : ℝ}
variable {f : ℝ → ℝ} {g : ℕ → ℝ}

open EdgeLaw

lemma flag0 (B T x : ℕ) : model B T 0 x = flag (test B x ∅) := by
  rw [model_eq,Representation.total,tuples,sum_singleton,pow_zero,div_one]
  simp only [Representation.safe,shift_nil,test,value,sum_empty]

lemma eval0 {F : Finset (Finset ℕ)} (B T x : ℕ) (zero : ∀ s ∈ F, s.card = 0) :
    EdgeLaw.count B x F = model B T 0 x * size F := by
  rw [EdgeLaw.count,← flag_sum,flag0,mul_comm,← sum_scale]
  exact sum_congr rfl (fun s m => by rw [card_eq_zero.mp (zero s m)])

lemma initial (odd : Odd n) (B T : ℕ) : truncated B 0 n = model B T 0 n := by
  have eq : viable (H n) 0 n = {∅} := by
    ext s
    rw [mem_singleton,viable,mem_filter,layer_mem]
    exact ⟨fun y => card_eq_zero.mp y.1.2,fun w => by simp [w,value,odd.pos]⟩
  rw [literal odd]
  change EdgeLaw.count _ _ _ / _ = _
  rw [eval0 (F:=viable (H n) 0 n) B T n (fun _ h => (layer_mem.mp (mem_filter.mp h).1).2),eq]
  simp [size]

lemma last (odd : Odd n) (B T : ℕ) (le : k ≤ H n) :
    truncated B k n = EdgeLaw.predict B T (H n) k 0 n := by
  rw [literal odd,EdgeLaw.predict]
  congr 1
  unfold EdgeLaw.mix
  rw [← Terminal.partition (F:=screened B (H n) k n) (k:=k) (j:=0)
    ((filter_subset ..).trans (filter_subset ..)) le]
  refine sum_congr rfl (fun s hs => ?_)
  rw [group_count hs,group_size hs]
  apply eval0
  intro t m
  rw [EdgeLaw.choices] at m
  split at m
  · exact (layer_mem.mp m).2
  exact (layer_mem.mp (mem_filter.mp m).1).2

lemma weights (tp : 0 < T) (B h : ℕ) :
    box h (fun i => |EdgeLaw.predict B T (h+1) h 0 (input h i) - guess B T h 0 i|) ≤
      slack h 0 := by
  have a := sum_le_sum (s:=range (2^h)) (fun i hi =>
    guess_error (show h=h+0 by rfl) tp (mem_range.mp hi) B)
  have b := account h h
  simp only [Nat.choose_self,Nat.cast_one,shortfall,Nat.choose_zero_right,sub_self,
    sum_const_zero,mul_zero,add_zero,mul_one] at a b
  rw [Nat.choose_succ_self_right,Nat.cast_add,Nat.cast_one] at b
  rw [box,slack,Nat.cast_zero,mul_zero,zero_div,add_zero]
  exact div_le_div_of_nonneg_right (a.trans b) (by positivity)

#print axioms last
#print axioms weights

end
end SingleOmission
