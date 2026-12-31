import AiryBlocks

/-! Form a full chain of blocks plus a remainder, using total variation only. -/
noncomputable section
open Set Real MeasureTheory
namespace AiryODE

structure Partition (n m : ℕ) where
  N : ℕ
  k : ℕ → ℕ
  len : ℕ → ℕ
  start : k 0 = 0
  last : k N = n
  mono : Monotone k
  link : ∀ i < N, k (i+1) = k i + len i
  short : ∀ i < N, len i ≤ m
  full : ∀ i, i+1 < N → len i = m

def split (n m : ℕ) (hm : 0 < m) : Partition n m where
  N := n/m+1
  k i := min (m*i) n
  len i := min (m*(i+1)) n - min (m*i) n
  start := by simp
  last := min_eq_right (Nat.lt_mul_div_succ n hm).le
  mono := fun i j h => min_le_min (Nat.mul_le_mul_left m h) le_rfl
  link i _ := (Nat.add_sub_of_le
    (min_le_min (Nat.mul_le_mul_left m (Nat.le_succ i)) le_rfl)).symm
  short i _ := by rw [Nat.mul_succ]; omega
  full i hi := by
    have h : i+1 ≤ n/m := Nat.le_of_lt_succ hi
    have h' := (Nat.mul_le_mul_left m h).trans (Nat.mul_div_le n m)
    rw [Nat.mul_succ] at *
    omega

theorem split_count {h T : ℝ} {n m : ℕ} (hm : 0 < m)
    (hh : 0 < h) (hu : h ≤ 1) (lo : 1/2 ≤ m*h^2) (time : n*h^3 ≤ T) :
    (split n m hm).N*h ≤ 2*T+1 := by
  have e : (m:ℝ)*↑(n/m) ≤ n := by exact_mod_cast Nat.mul_div_le n m
  have r := mul_le_mul_of_nonneg_right e (pow_nonneg hh.le 3)
  have a := mul_le_mul_of_nonneg_left lo (show 0 ≤ (↑(n/m) : ℝ)*h by positivity)
  change ((↑(n/m+1 : ℕ)):ℝ)*h ≤ _
  rw [Nat.cast_succ]
  linarith only [r,a,time,hu]

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure ℝ} {μ : Measure Ω}
  {l b A M h Q η : ℝ} [IsProbabilityMeasure μ] [ρ.InnerRegularCompactLTTop]
  [IsLocallyFiniteMeasure ρ] {m n : ℕ}

def Contract (j : ℕ → Step ρ μ l b A M) (hh : 0 < h) (v : Space ρ)
    (n m : ℕ) (η : ℝ) :=
  ∀ k, k+m ≤ n → score j hh v k ≤ η * ‖orbit j hh v k‖ →
    2*‖orbit j hh v (k+m)‖ ≤ ‖orbit j hh v k‖

namespace Data

def chain (d : Data Ω l b A M) (grid : Grid ρ) (mesh : Mesh h b A)
    (j : ℕ → Step ρ μ l b A M) (v : Space ρ) (hv : Nonneg v)
    (small : exp (h*unitCost b A M/2) ≤ 2)
    (step : d.rate Q*h^3 ≤ 1) (size : m*h^2 ≤ 1)
    (c : Contract j mesh.pos v n m η) (p : Partition n m) :
    NoGap.Chain ρ p.N (fun i => score j mesh.pos v (p.k i))
      (fun i => ‖orbit j mesh.pos v (p.k i)‖)
      (fun i => d.L * tv j (p.k i)) d.budget η Q (d.rate Q*h) := by
  have time (i : ℕ) (hi : i < p.N) : (p.len i:ℝ)*h^3 ≤ h := by
    have a : (p.len i:ℝ)*h^2 ≤ 1 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (p.short i hi)) (sq_nonneg h)).trans size
    linarith only [mul_le_mul_of_nonneg_right a mesh.pos.le]
  refine {
    m := p.len
    p := fun i t => score j mesh.pos v (p.k i+t)
    v := fun i => d.blockVar j (p.k i)
    t := fun _ => d.blockTime h Q
    piece := fun i hi => d.segment grid mesh j v hv small step (p.k i) (p.len i) (time i hi)
    left := fun _ _ => rfl
    right := fun i hi => by rw [p.link i hi]
    link := ?_
    cost := ?_
    pos := fun _ => norm_nonneg _
    growth := ?_
    small := ?_
    init := by simp [p.start,tv]
    inc := fun _ _ hle => mul_le_mul_of_nonneg_left (tv_mono j (p.mono hle)) d.Lpos.le }
  · intro i hi
    rw [p.link i hi]
    unfold blockVar
    ring
  · intro i hi
    unfold blockTime
    linarith only [mul_le_mul_of_nonneg_left (time i hi) (d.rate_pos Q).le]
  · intro i hi
    have a : i < p.N := Nat.lt_of_succ_lt hi
    rw [p.link i a]
    exact local_growth j mesh d.unit_pos.le small v _ _ (time i a)
  · intro i hi r
    have a : p.k (i+1) = p.k i + m := by rw [p.link i (Nat.lt_of_succ_lt hi),p.full i hi]
    rw [a]
    exact c _ (by rw [← a];exact (p.mono hi.le).trans_eq p.last) r

#print axioms chain
end Data
end AiryODE

namespace AiryODE.Data
variable {Ω : Type*} [MeasurableSpace Ω] {l b A M η V T h : ℝ}
variable (d : Data Ω l b A M)

def barrier (η : ℝ) := d.budget + 4/η
def cap (η V : ℝ) := exp (d.L*V) * (d.barrier η + 1)
def factor (η V : ℝ) := exp (d.L*V) * d.rate (d.cap η V)
def retained (η V T : ℝ) :=
  exp (d.barrier η - d.barrier η*exp (d.L*V) - (2*T+1)*d.factor η V)

theorem barrier_pos (he : 0 < η) : 0 < d.barrier η :=
  add_pos d.budget_pos (by positivity)

theorem base (he : 0 < η) : 4*exp (d.budget-d.barrier η) ≤ η := by
  rw [barrier,show d.budget-(d.budget+4/η) = -(4/η) by ring,
    exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_comm η]
  exact (div_le_iff₀ he).mp (by linarith [add_one_le_exp (4/η)])

structure Fine (d : Data Ω l b A M) (η V h : ℝ) : Prop where
  mesh : Mesh h b A
  growth : exp (h*unitCost b A M/2) ≤ 2
  eps : d.rate (d.cap η V)*h ≤ 1
  retention : exp (d.factor η V*h) ≤ 2

theorem eventually_fine (η V : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h ∈ Ioc (0:ℝ) δ, d.Fine η V h := by
  obtain ⟨r,hr,bnd⟩ := eventually_mesh b A
  let w := fun x : ℝ => max (exp (x*unitCost b A M/2))
    (max (d.rate (d.cap η V)*x + 1) (exp (d.factor η V*x)))
  have c : Continuous w := by unfold w;fun_prop
  have e : w 0 < 2 := by simp [w]
  obtain ⟨s,hs,q⟩ := Metric.eventually_nhds_iff.mp
    (c.continuousAt (x := 0) |>.eventually (gt_mem_nhds e))
  refine ⟨min r (s/2),by positivity,?_⟩
  intro t ht
  have a := le_min_iff.mp ht.2
  have f : w t < 2 := q (show dist t 0 < s by rw [Real.dist_eq,sub_zero,abs_of_pos ht.1]; linarith [a.2])
  have y := max_le_iff.mp f.le
  have z := max_le_iff.mp y.2
  exact ⟨bnd _ ⟨ht.1,a.1⟩,y.1,by linarith [z.1],z.2⟩

theorem step_cost (fine : d.Fine η V h) : d.rate (d.cap η V)*h^3 ≤ 1 := by
  have e : h^3 ≤ h := by
    simpa using (pow_le_pow_of_le_one fine.mesh.pos.le fine.mesh.unit (by decide : 1 ≤ 3))
  exact (mul_le_mul_of_nonneg_left e (d.rate_pos _).le).trans fine.eps

variable {ρ : Measure ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [ρ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ρ] {m n : ℕ}

theorem retain (grid : Grid ρ) (fine : d.Fine η V h) (he : 0 < η)
    (j : ℕ → Step ρ μ l b A M) (v : Space ρ) (hv : Nonneg v)
    (start : η*‖v‖ ≤ score j fine.mesh.pos v 0)
    (hm : 0 < m) (lo : 1/2 ≤ m*h^2) (size : m*h^2 ≤ 1)
    (time : n*h^3 ≤ T) (var : tv j n ≤ V)
    (c : Contract j fine.mesh.pos v n m η) :
    d.retained η V T * score j fine.mesh.pos v 0 ≤ score j fine.mesh.pos v n := by
  let p := split n m hm
  let s := d.chain grid fine.mesh j v hv fine.growth (d.step_cost fine) size c p
  have total : d.L * tv j (p.k p.N) ≤ d.L * V := by
    rw [p.last]; exact mul_le_mul_of_nonneg_left var d.Lpos.le
  have q : exp (d.L*V)*(d.barrier η+d.rate (d.cap η V)*h) ≤ d.cap η V :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl fine.eps) (exp_pos _).le
  have small : exp (exp (d.L*V)*(d.rate (d.cap η V)*h)) ≤ 2 := by
    rw [← mul_assoc]; exact fine.retention
  have dsum : (p.N:ℝ)*(exp (d.L*V)*(d.rate (d.cap η V)*h)) ≤ (2*T+1)*d.factor η V := by
    have count : (p.N:ℝ)*h ≤ 2*T+1 :=
      split_count hm fine.mesh.pos fine.mesh.unit lo time
    rw [← mul_assoc (exp _),← mul_assoc, mul_right_comm]
    exact mul_le_mul_of_nonneg_right count (mul_nonneg (exp_pos _).le (d.rate_pos _).le)
  have first : exp (d.budget-d.barrier η) * ‖orbit j fine.mesh.pos v (p.k 0)‖ ≤
      score j fine.mesh.pos v (p.k 0) := by
    rw [p.start]
    exact (mul_le_mul_of_nonneg_right
      (show exp (d.budget-d.barrier η) ≤ η by linarith [d.base he]) (norm_nonneg v)).trans start
  have w := NoGap.survive s (d.barrier_pos he).le total q small dsum (d.base he) first
  simpa only [p.start,p.last,retained] using w

#print axioms eventually_fine
#print axioms retain
end AiryODE.Data
