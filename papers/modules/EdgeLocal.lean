import EdgeBill

/-! A common comparison for all odd inputs at both fixed ends of the range. Small prime squares only. -/
namespace EdgeLaw
open Finset Real Filter BinaryLayer Representation Spread PowerStatement JointStatement
open scoped Classical
noncomputable section
variable {h L k r n B T x y : ℕ} {δ η z : ℝ} {s t : Finset ℕ}

open ScreenStatement

lemma literal (odd : Odd n) (B k : ℕ) : truncated B k n =
    size (screened B (H n) k n) / size (viable (H n) k n) := by
  have eq : (eligibleSets k n).filter (fun s => ∀ p ≤ B, ¬hits (n-value s) p)
      = screened B (H n) k n := by
    ext s
    rw [eligibleSets,LayerStatement.trials_eq,screened,mem_filter,mem_filter,mem_filter]
    constructor
    · rintro ⟨⟨v,_⟩,ok⟩
      exact ⟨v,fun p pr _ le l => ok p le ⟨pr,(Nat.modEq_iff_dvd'
        (mem_filter.mp v).2.le).mp l⟩⟩
    rintro ⟨v,ok⟩
    have t := Nat.Odd.sub_even (mem_filter.mp v).2.le odd
      (even_value s (layer_mem.mp (mem_filter.mp v).1).1)
    rw [Nat.odd_iff] at t
    refine ⟨⟨v,by change ¬4 ∣ n-value s; omega⟩,?_⟩
    rintro p le ⟨pr,dv⟩
    have gt : 2 < p := by
      by_contra! l
      rw [le_antisymm l pr.two_le] at dv
      norm_num at dv
      omega
    exact ok p pr gt le ((Nat.modEq_iff_dvd' (mem_filter.mp v).2.le).mpr dv)
  rw [truncated,Screen.integral,flag_sum,eq,Buffer.possible odd]
  rfl

lemma ratio {a b v : ℝ} (vp : 0 < v) (d : |a-b| ≤ η*v) : |a/v-b/v| ≤ η := by
  rwa [← sub_div,abs_div,abs_of_pos vp,div_le_iff₀ vp]

def predict (B T h k r n : ℕ) := mix B T h k r n / size (viable h k n)

lemma primary {m : ℕ} (cy : cycle B T) (samp : Terminal.sampling B T h (m+1) δ)
    (fac : ((m+1).factorial:ℝ) ≤ δ*h)
    (lo : 2^h ≤ n) (hp : 0 < h) :
    ((m+1).factorial:ℝ)*|deviation B T (m+1) n (viable h (m+1) n)| ≤
      3*δ*(h:ℝ)^(m+1) := by
  have sub : layer (h-1) (m+1) ⊆ viable h (m+1) n := by
    intro s hs
    obtain ⟨inc,len⟩ := layer_mem.mp hs
    exact mem_filter.mpr ⟨layer_mem.mpr ⟨inc.trans (slots_mono (by omega)),len⟩,
      (small_value inc).trans_le (by rwa [Nat.sub_add_cancel hp])⟩
  have u := (compare (F:=viable h (m+1) n) (G:=layer h (m+1))
    cy (filter_subset ..) (m+1) n).trans (add_le_add le_rfl
      ((sub_le_sub_left (size_mono sub) _).trans (one_bit le_rfl m)))
  have v := mul_le_mul_of_nonneg_right fac (show 0 ≤ (h:ℝ)^m by positivity)
  have w : ((m+1).factorial:ℝ)*(h:ℝ)^m ≤ δ*(h:ℝ)^(m+1) := v.trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left u (by positivity)).trans ?_
  rw [mul_add]
  linarith only [basic cy samp le_rfl n,w]

theorem local_ends (cy : cycle B T) (rp : 0 < r) (ep : 0 < η) :
    ∃ N, ∀ n, Odd n → N ≤ H n →
      |truncated B r n - model B T r n| ≤ η ∧
      ∀ k, H n = k+r+1 → |truncated B k n - predict B T (H n) k r n| ≤ η := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero rp.ne'
  let r := m+1
  let C := (2:ℝ)^r * (((r+1).choose r:ℝ)+1)
  have cp : 0 < C := by unfold C;positivity
  let δ := η/(5*C)
  have dp : 0 < δ := by unfold δ;positivity
  have pay : 5*δ*C = η := by unfold δ;field_simp
  obtain ⟨J,per⟩ := eventually_atTop.mp (Terminal.local_period cy dp m)
  obtain ⟨L,lf⟩ := exists_nat_gt ((r.factorial:ℝ)/δ)
  refine ⟨J+L+2*r+2,fun n odd hn => ?_⟩
  let h := H n
  have big : 2*r+2 ≤ h := by unfold h;omega
  have lo : 2^h ≤ n := Nat.pow_log_le_self 2 odd.pos.ne'
  have fac : (r.factorial:ℝ) ≤ δ*h := by
    rw [mul_comm,← div_le_iff₀ dp]
    exact lf.le.trans (by exact_mod_cast show L ≤ h by unfold h;omega)
  have samp := per h (by unfold h;omega)
  have pos (k : ℕ) (l : k < h) : 0 < size (viable h k n) := by
    rw [size,← Buffer.possible odd]
    exact Nat.cast_pos.mpr (Screen.positive odd l)
  constructor
  · rw [literal odd,div_sub' (pos r (by omega)).ne',abs_div,abs_of_pos (pos r (by omega)),
        div_le_iff₀ (pos r (by omega)),mul_comm (size (viable h r n))]
    change |deviation B T r n (viable h r n)| ≤ η * size (viable h r n)
    have z := primary cy samp fac lo (by omega)
    have a : (h:ℝ)^r ≤ (2:ℝ)^r * (r.factorial:ℝ) * size (viable h r n) := by
      have x := (Nat.pow_le_pow_left (show h ≤ 2*(h-r) by omega) r)
      rw [mul_pow] at x
      have u := x.trans (Nat.mul_le_mul_left _ (JointCounts.size_bounds (by omega) lo r).1)
      rw [← mul_assoc] at u
      unfold size
      exact_mod_cast u
    have s : 3*δ*(2:ℝ)^r ≤ η := by
      rw [← pay]
      unfold C
      have : 0 ≤ δ*(2:ℝ)^r*((r+1).choose r:ℝ) := by positivity
      linarith only [this, show 0 ≤ δ*(2:ℝ)^r by positivity]
    apply le_of_mul_le_mul_left _ (show 0 < (r.factorial:ℝ) by positivity)
    refine z.trans ((mul_le_mul_of_nonneg_left a (by positivity)).trans ?_)
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right s (size_nonneg (viable h r n))) (Nat.cast_nonneg r.factorial))
  intro k eq
  rw [literal odd,predict]
  apply ratio (pos k (by omega))
  have a := total_cost cy dp samp fac (by omega : h ≤ 2*k) eq lo
  exact a.trans_eq (by rw [← pay];unfold C r;ring)

#print axioms literal
#print axioms local_ends
end
end EdgeLaw
