import DyadicApprox

/-! A common finite calculation at each accuracy makes both empirical sequences Cauchy. -/
namespace DyadicEdge
open BinaryLayer hiding block
open Finset Representation Spread PowerStatement JointStatement
open ScreenStatement DyadicStatement DyadicLaw TerminalStatement
open Filter
open scoped Topology
open scoped Classical
noncomputable section
variable {h k B i j n t a r m T : ℕ} {s : Finset ℕ} {η δ : ℝ}
variable {f : ℝ → ℝ} {L : ℝ} {x y : ℕ}

variable {a₁ b₁ : ℝ}

def control (r : ℕ) (f : ℝ → ℝ) (L a b : ℝ) :=
  ∀ B T m, 0 < B → cycle B T →
    |a - lowerModel B T r f| ≤ 5*L/B ∧
    |b - upperModel B T r m f| ≤ 5*L/B + 1/(2:ℝ)^m

lemma converges (g : ℕ → ℝ) (ap : ∀ ε : ℝ, 0 < ε →
    ∃ c : ℝ, ∀ᶠ n in atTop, |g n-c| ≤ ε) :
    ∃ x : ℝ, Tendsto g atTop (𝓝 x) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε ep
  obtain ⟨c,m⟩ := ap (ε/3) (by positivity)
  obtain ⟨N,z⟩ := eventually_atTop.mp m
  refine ⟨N,fun i hi j hj => ?_⟩
  rw [Real.dist_eq]
  exact (abs_sub_le _ c _).trans_lt (by rw [abs_sub_comm c];linarith only [z i hi,z j hj,ep])

lemma cutoff (L : ℝ) (ep : 0 < η) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ 5*L/n < η ∧ (1:ℝ)/2^n < η := by
  have a := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop (5*L)
  have b := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).const_div_atTop 1
  exact (eventually_ge_atTop 2).and ((a.eventually (gt_mem_nhds ep)).and
    (b.eventually (gt_mem_nhds ep)))

lemma exist (ok : good f L) (rp : 0 < r) : ∃ a b, laws r f a b ∧ control r f L a b := by
  have ap (ε : ℝ) (ep : 0 < ε) :
      ∃ c d, ∀ᶠ h in atTop, |early r h f-c| ≤ ε ∧ |late r h f-d| ≤ ε := by
    obtain ⟨N,ge,u,v⟩ := (cutoff L (show 0 < ε/3 by positivity)).exists
    refine ⟨lowerModel N (modulus N).totient r f,upperModel N (modulus N).totient r N f,?_⟩
    filter_upwards [approximation ok rp (show 0 < N by omega) (common_cycle N) N
      (show 0 < ε/3 by positivity)] with h m
    exact ⟨m.1.trans (by linarith only [u,ep]),m.2.trans (by linarith only [u,v])⟩
  obtain ⟨a,ha⟩ := converges (fun h => early r h f) (by
    intro ε ep
    obtain ⟨c,d,b⟩ := ap ε ep
    exact ⟨c,b.mono fun _ t => t.1⟩)
  obtain ⟨b,hb⟩ := converges (fun h => late r h f) (by
    intro ε ep
    obtain ⟨c,d,b⟩ := ap ε ep
    exact ⟨d,b.mono fun _ t => t.2⟩)
  refine ⟨a,b,⟨ha,hb⟩,fun B T m bp cy => ?_⟩
  constructor
  · exact le_of_forall_pos_le_add fun ε ep =>
      le_of_tendsto (ha.sub_const (lowerModel B T r f)).abs
        ((approximation ok rp bp cy m ep).mono fun _ t => t.1)
  exact le_of_forall_pos_le_add fun ε ep =>
    le_of_tendsto (hb.sub_const (upperModel B T r m f)).abs
      ((approximation ok rp bp cy m ep).mono fun _ t => t.2)

def lowerSeq (r : ℕ) (f : ℝ → ℝ) (n : ℕ) :=
  lowerModel n (modulus n).totient r f
def upperSeq (r : ℕ) (f : ℝ → ℝ) (n : ℕ) :=
  upperModel n (modulus n).totient r n f

lemma limits (c : control r f L a₁ b₁) :
    Tendsto (lowerSeq r f) atTop (𝓝 a₁) ∧ Tendsto (upperSeq r f) atTop (𝓝 b₁) := by
  constructor <;> rw [Metric.tendsto_nhds] <;> intro ε ep
  · filter_upwards [cutoff L ep] with n s
    rw [Real.dist_eq,abs_sub_comm]
    exact (c n _ n (by have := s.1;omega) (common_cycle _)).1.trans_lt s.2.1
  filter_upwards [cutoff L (half_pos ep)] with n s
  rw [Real.dist_eq,abs_sub_comm]
  exact (c n _ n (by have := s.1;omega) (common_cycle _)).2.trans_lt
    (by linarith only [s.2.1,s.2.2])

#print axioms exist
#print axioms limits

end
end DyadicEdge
