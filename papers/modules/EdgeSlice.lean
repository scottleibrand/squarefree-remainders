import EdgeMasks

/-! At any numerical cutoff the transition word has one possible leading position. The estimate uses the size of the full layer. -/
namespace EdgeLaw
open Finset Real Filter BinaryLayer Representation Spread PowerStatement JointStatement
open scoped Classical
noncomputable section
variable {h L k r n B T x y : ℕ} {δ η z : ℝ} {s t : Finset ℕ}

def low (L r A : ℕ) := (layer L r).filter fun t => value t ≤ A
def high (L r A : ℕ) := (layer L r).filter fun t => A < value t

lemma between (L r A : ℕ) :
    ∃ a ≤ L, layer (a-1) r ⊆ low L r A ∧ low L r A ⊆ layer a r := by
  let a := min L (Nat.log 2 A)
  have al : a ≤ L := min_le_left _ _
  refine ⟨a,al,?_,?_⟩
  · intro t ht
    obtain ⟨inc,len⟩ := layer_mem.mp ht
    refine mem_filter.mpr ⟨layer_mem.mpr ⟨inc.trans (slots_mono (by omega)),len⟩,?_⟩
    by_cases az : a = 0
    · rw [az] at inc
      have : t = ∅ := eq_empty_of_forall_notMem fun i mem => by
        have h' := slots_mem.mp (inc mem)
        omega
      simp [this,value]
    have z : A ≠ 0 := by
      intro e
      simp [a,e] at az
    have v := small_value inc
    rw [Nat.sub_add_cancel (by omega : 1 ≤ a)] at v
    exact v.le.trans ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (min_le_right ..)).trans
      (Nat.pow_log_le_self 2 z))
  intro t ht
  obtain ⟨m,l⟩ := mem_filter.mp ht
  obtain ⟨sub,sz⟩ := layer_mem.mp m
  refine layer_mem.mpr ⟨fun i hi => ?_,sz⟩
  obtain ⟨p,b⟩ := slots_mem.mp (sub hi)
  have term : 2^i ≤ value t := single_le_sum (f:=fun j : ℕ => (2:ℕ)^j)
    (fun _ _ => Nat.zero_le _) hi
  exact slots_mem.mpr ⟨p,le_min b (Nat.le_log_of_pow_le (by decide) (term.trans l))⟩

lemma one_bit {a : ℕ} (le : a ≤ h) (m : ℕ) :
    size (layer a (m+1)) - size (layer (a-1) (m+1)) ≤ (h:ℝ)^m := by
  cases a with
  | zero => simp [size,layer_card]
  | succ a =>
    rw [size,size,layer_card,layer_card,Nat.succ_sub_one,Nat.choose, Nat.cast_add]
    have u : (a.choose m:ℝ) ≤ (h:ℝ)^m := by
      exact_mod_cast (Nat.choose_le_pow a m).trans (Nat.pow_le_pow_left (by omega : a ≤ h) m)
    linarith only [u]

lemma minus_low (L r A B T x : ℕ) :
    deviation B T r x (high L r A) =
      deviation B T r x (layer L r) - deviation B T r x (low L r A) := by
  have add (f : Finset ℕ → ℝ) : ∑ s ∈ low L r A, f s + ∑ s ∈ high L r A, f s =
      ∑ s ∈ layer L r, f s := by
    simpa only [low,high,not_le] using sum_filter_add_sum_filter_not (layer L r)
      (fun t => value t ≤ A) f
  have c := add fun s => flag (test B x s)
  have u := add fun _ => 1
  simp only [flag_sum] at c
  simp only [sum_size] at u
  unfold deviation count
  rw [← c,← u]
  ring

lemma slices {m : ℕ} (cy : cycle B T) (samp : Terminal.sampling B T h (m+1) δ)
    (fac : ((m+1).factorial:ℝ) ≤ δ*h) (le : L ≤ h) (x A : ℕ) :
    ((m+1).factorial:ℝ)*|deviation B T (m+1) x (high L (m+1) A)| ≤
      5*δ*(h:ℝ)^(m+1) := by
  obtain ⟨a,al,i,j⟩ := between L (m+1) A
  have u := (compare cy j (m+1) x).trans (add_le_add le_rfl
    ((sub_le_sub_left (size_mono i) _).trans (one_bit (al.trans le) m)))
  have d := mul_le_mul_of_nonneg_left
    ((abs_sub _ _).trans (add_le_add le_rfl u :
      |deviation B T (m+1) x (layer L (m+1))| + _ ≤ _))
    (show 0 ≤ ((m+1).factorial:ℝ) by positivity)
  have v := mul_le_mul_of_nonneg_right fac (show 0 ≤ (h:ℝ)^m by positivity)
  rw [minus_low]
  refine d.trans ?_
  rw [mul_add,mul_add]
  have w : ((m+1).factorial:ℝ)*(h:ℝ)^m ≤ δ*(h:ℝ)^(m+1) := v.trans_eq (by ring)
  linarith only [basic cy samp le x,basic cy samp (al.trans le) x,w]

#print axioms between
#print axioms slices
end
end EdgeLaw
