import TripleCentreTiles
import TripleUnmarked
namespace TripleCount
open Real Filter Finset TripleEntropy Occupation
noncomputable section

def heightScale (N : ℕ) := (T N)^((1:ℝ)/3)

lemma heightLimit : Tendsto heightScale atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tLimit

lemma cube {N : ℕ} (p : 0 ≤ T N) : heightScale N ^ 3 = T N := by
  unfold heightScale
  rw [← Real.rpow_mul_natCast p]
  norm_num

/-- The only arithmetic conditions on an adjusted mesh. The two slope
conditions give the refund and the support condition protects the cap. -/
structure Adjusted (v ε ξ R : ℝ) (N K : ℕ) (d : ℕ → ℝ) : Prop where
  last : (d (bendIndex v K))⁻¹ = v
  anti : Antitone d
  lo : ∀ i, 1 ≤ v*d i
  hi : ∀ i, d i ≤ 4
  shift : ∃ (j : ℕ) (z : ℕ → ℝ),
    j ≤ bendIndex v K ∧
    (∀ i < bendIndex v K, reference K i-d i = z (i+1)-z i) ∧
    z 0 = 0 ∧ z j = L N/2 ∧ z (bendIndex v K) = 0 ∧
    (∀ i < j, ((d i)⁻¹-(1/log 3+ε/2))*(reference K i-d i) ≤ 0) ∧
    (∀ i ∈ Ico j (bendIndex v K), ((d i)⁻¹-(v-ε/2))*(reference K i-d i) ≤ 0) ∧
    (∀ i ≤ bendIndex v K, R < z i → (3/2+ξ)*K ≤ (i:ℝ) ∧ z i ≤ R+log i/2)

def Centred (v cost : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ ξ R : ℝ, 0 < ξ ∧ ξ ≤ 1/10 ∧
    ∀ᶠ N : ℕ in atTop, ∀ K, near v (duration N) K →
      ∃ d, Adjusted v ε ξ R N K d ∧
        exp (bendPrice cost ε N) ≤
          weightIntegral d (paths d (bendIndex v K) (Set.Icc (heightScale N) (2*heightScale N)))

theorem centredUnmarked {v cost : ℝ} (hv : v ∈ Set.Ioo (1/log 3) 1)
    (eq : equation v = 0) (h : Centred v cost) : Unmarked v cost := by
  have g := gp0
  have vp : 0 < v := lt_trans (by positivity : 0 < 1/log 3) hv.1
  have wc : 0 ≤ width v := by unfold width;linarith [(centreRange hv eq).1]
  refine ⟨2,width v,1/10,log 3,1/4,heightScale,by norm_num,wc,by norm_num,le_rfl,
    by norm_num,heightLimit,?_⟩
  intro ε he
  obtain ⟨ξ,R,px,sx,big⟩ := h ε he
  refine ⟨ξ,R,px,sx,?_⟩
  filter_upwards [big,durationBounds] with N ok t
  obtain ⟨ht,low,high⟩ := t
  have pc := cube (by linarith : 0 ≤ T N)
  refine ⟨counts v (duration N),countsEnough ht low,?_⟩
  intro n hn
  obtain ⟨K,q,rfl⟩ := countsNear hv eq ht hn
  obtain ⟨pk,pr,ar,p,u,round⟩ := slotBounds hv eq ht q
  obtain ⟨d,a,mass⟩ := ok K q
  obtain ⟨j,z,jr,step,init,peak,zero,early,late,supp⟩ := a.shift
  refine ⟨K,bendIndex v K,slot v (duration N) K,j,d,z,pr,pk,rfl,ar,by linarith,
    by rw [pc];linarith,by rw [pc];linarith,round,residual hv eq ht q,jr,?_,a.last,step,init,
    peak,zero,early,late,supp,a.anti,a.lo,a.hi,mass⟩
  intro i _
  exact pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one (a.lo i)) vp.le

theorem centredLower {v cost : ℝ} (hv : v ∈ Set.Ioo (1/log 3) 1)
    (eq : equation v = 0) (h : Centred v cost) :
    Lower (TripleCount.price (leadingCost v) cost (polynomial v)) L :=
  unmarkedLower hv eq (centredUnmarked hv eq h)
end
end TripleCount
#print axioms TripleCount.centredUnmarked
#print axioms TripleCount.centredLower
