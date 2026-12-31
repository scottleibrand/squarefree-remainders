import StefGrid
namespace StefGrid
open Real Filter Topology StefOrder StefWalk
noncomputable section

lemma mass_le {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) (k : ℕ) :
    mass (b0*v) k ≤ exp b0 * mass b0 k := by
  have b := bpos
  rw [mass,mass,← mul_div_assoc,← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← one_mul (b0^k)]
  exact mul_le_mul (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg b.le hv.1)))
    (pow_le_pow_left₀ (mul_nonneg b.le hv.1) (mul_le_of_le_one_right b.le hv.2) _)
    (pow_nonneg (mul_nonneg b.le hv.1) _) zero_le_one

lemma chunk_cont (n : ℕ) :
    ContinuousOn (Function.uncurry (chunk n)) {p | p.1 ∈ Set.Icc (0:ℝ) 1} := by
  change ContinuousOn (fun p : ℝ × ℝ => chunk n p.1 p.2) _
  unfold chunk
  refine continuousOn_tsum ?_ ((law b0).summable.mul_left (exp b0)) ?_
  · intro k
    apply Continuous.continuousOn
    apply Continuous.mul
    · unfold mass;fun_prop
    exact (path_cont n).comp (show Continuous (fun p : ℝ × ℝ =>
      (loc p.1 p.2 k,top p.2 p.2)) by unfold loc top;fun_prop)
  intro k p hp
  have h : p.1 ∈ Set.Icc (0:ℝ) 1 := hp
  have u := path_bds n (loc p.1 p.2 k) (top p.2 p.2)
  have q := mn (mul_nonneg bpos.le h.1) k
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg q u.1.le)]
  exact (mul_le_of_le_one_right q u.2).trans (mass_le h k)

def test (t y : ℝ) := chunk ⌊t⌋₊ (max 0 (t-⌊t⌋₊)) y

lemma freeze {t : ℝ} (ht : t ≤ 0) (y : ℝ) : test t y = chunk 0 0 y := by
  rw [test,Nat.floor_eq_zero.mpr (lt_of_le_of_lt ht zero_lt_one)]
  simp [max_eq_left ht]

lemma at_time {n : ℕ} {t : ℝ} (l : n ≤ t) (u : t ≤ (n:ℝ)+1) (y : ℝ) :
    test t y = chunk n (t-n) y := by
  rcases lt_or_eq_of_le u with h|h
  · rw [test,(Nat.floor_eq_iff ((Nat.cast_nonneg _).trans l)).mpr ⟨l,h⟩,
      max_eq_right (sub_nonneg.mpr l)]
  have e : t = ((n+1:ℕ):ℝ) := by simpa using h
  rw [test,e,Nat.floor_natCast,sub_self,max_self,Nat.cast_add_one,add_sub_cancel_left,seam]

lemma continuous_test : Continuous (Function.uncurry test) := by
  have on (n : ℕ) : ContinuousOn (Function.uncurry test) {p : ℝ × ℝ | p.1 ≤ n} := by
    induction n with
    | zero =>
      refine (chunk_cont 0).comp (f:=fun p : ℝ × ℝ => ((0:ℝ),p.2))
        (by fun_prop) (fun _ _ => show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
        |>.congr ?_
      intro p hp
      exact freeze (by simpa using (show p.1 ≤ (↑(0:ℕ):ℝ) from hp)) _
    | succ n ih =>
      let U := {p : ℝ × ℝ | p.1 ≤ n}
      let W := {p : ℝ × ℝ | p.1 ∈ Set.Icc (n:ℝ) (n+1)}
      have h : ContinuousOn (Function.uncurry test) W := by
        apply ContinuousOn.congr ((chunk_cont n).comp
          (f:=fun p : ℝ × ℝ => (p.1-n,p.2)) (by fun_prop) ?_)
        · exact fun p hp => at_time hp.1 hp.2 p.2
        intro p hp
        change p.1 ∈ Set.Icc (n:ℝ) (n+1) at hp
        exact show p.1-n ∈ Set.Icc (0:ℝ) 1 from ⟨by linarith [hp.1],by linarith [hp.2]⟩
      apply ContinuousOn.mono (ih.union_of_isClosed h (isClosed_le continuous_fst continuous_const)
        (isClosed_Icc.preimage continuous_fst))
      intro p hp
      change p.1 ≤ ((n+1:ℕ):ℝ) at hp
      rw [Nat.cast_add_one] at hp
      exact (le_total p.1 n).imp_right fun e => ⟨e,hp⟩
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨n,h⟩ := exists_nat_gt p.1
  exact (on n).continuousAt ((continuous_fst.tendsto p).eventually (ge_mem_nhds h))

lemma test_shift (t y z : ℝ) : test t y ≤ exp (2/1000*|z-y|) * test t z :=
  chunk_shift _ (le_max_left _ _) _ _

lemma test_bound (n : ℕ) {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) :
    chunk n v 0 ≤ (exp b0 * exp (2/1000)) * path (n+1) 0 0 := by
  rw [chunk,path,← tsum_mul_left]
  have s := (weighted bpos.le (fun k => path_bds n (loc 1 0 k) (top 0 0))).1
  refine (path_sum _ hv.1 _ _).tsum_le_tsum ?_ (s.mul_left _)
  intro k
  rw [mul_mul_mul_comm (exp _)]
  have q : path n (loc v 0 k) (top 0 0) ≤ exp (2/1000)*path n (loc 1 0 k) (top 0 0) := by
    rw [show (2:ℝ)/1000 = 1/1000*(1+1) by norm_num]
    apply path_cmp n zero_le_one zero_le_one
    · rw [abs_le];unfold loc;constructor <;> linarith [hv.1,hv.2]
    · unfold loc;linarith [hv.2]
    · have r : 0 ≤ top (loc v 0 k) (top 0 0) := le_max_left _ _
      simpa [top] using (show (0:ℝ) ≤ top (loc v 0 k) (top 0 0)+1 by linarith)
  exact mul_le_mul (mass_le hv k) q (path_bds n _ _).1.le
    (mul_nonneg (exp_pos _).le (mn bpos.le _))

def Decay : Prop := ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
  path n 0 0 ≤ C/(n:ℝ)^((3:ℝ)/2)

lemma decay (h : Decay) (y : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop,
    test t y ≤ C/t^((3:ℝ)/2) := by
  obtain ⟨C,hc,d⟩ := h
  let K := exp (2/1000*|0-y|) * (exp b0 * exp (2/1000))
  have kp : 0 < K := by unfold K;positivity
  refine ⟨K*C,by positivity,?_⟩
  obtain ⟨m,hm⟩ := eventually_atTop.mp d
  filter_upwards [eventually_ge_atTop (m:ℝ),eventually_gt_atTop 0] with t ht tp
  let n := ⌊t⌋₊
  have l : (n:ℝ) ≤ t := Nat.floor_le tp.le
  have u : t ≤ (n:ℝ)+1 := (Nat.lt_floor_add_one t).le
  have e := test_shift t y 0
  have v : t-n ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  rw [at_time l u 0] at e
  have j := hm (n+1) ((Nat.le_floor ht).trans (Nat.le_succ _))
  have z : t ≤ ((n+1:ℕ):ℝ) := by simpa using u
  apply e.trans
  rw [mul_div_assoc]
  unfold K
  rw [mul_assoc (exp _)]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply (test_bound n v).trans
  exact mul_le_mul_of_nonneg_left (j.trans (div_le_div_of_nonneg_left hc.le (by positivity)
    (rpow_le_rpow tp.le z (by norm_num)))) (by positivity)
end
end StefGrid
#print axioms StefGrid.continuous_test
#print axioms StefGrid.decay
