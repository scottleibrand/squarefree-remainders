import TripleTentScale
namespace TripleCount.Tent
open Real TripleEntropy Filter Occupation
noncomputable section
variable {v ε w : ℝ} {N K : ℕ}

lemma straight (hv : v ∈ Set.Ioo (1/log 3) 1) (eq : equation v = 0) (hk : 0 < K)
    {i : ℕ} (hi : i ≤ straightEnd K) : baseline v K i = log 3 := by
  have g := gp0
  have vp : 0 < v := lt_trans (by positivity : 0 < 1/log 3) hv.1
  have j : 3/2 < TripleEntropy.join v := (join_range vp eq).1
  have k : (0:ℝ) < K := by positivity
  have a : 2*(i+1) ≤ 3*K := by unfold straightEnd at hi;omega
  have b : ((i+1:ℕ):ℝ) ≤ 3/2*K := by
    have e : 2*((i+1:ℕ):ℝ) ≤ 3*K := by exact_mod_cast a
    linarith
  have d : i < bendIndex v K := by
    apply Nat.le_floor
    rw [hingeJoin] at j
    rw [div_eq_mul_one_div,mul_comm (K:ℝ)]
    exact b.trans (mul_le_mul_of_nonneg_right j.le k.le)
  have f : flatBend (node K (i+1)) = log 3 := by
    rw [flatBend,node,max_eq_left ((div_le_iff₀ k).mpr b),bot]
  apply le_antisymm (baseBand hv hk i).2
  simp only [baseline,d,↓reduceIte,baseBefore hv eq hk d]
  exact f.ge.trans (meanEdges hk i).1

structure Witness (v ε ξ : ℝ) (N K : ℕ) (s : ℕ → ℝ) : Prop where
  shift : Adjusted v ε ξ (slack v) N K s
  flat : ∀ i ≤ straightEnd K, s i = log 3
  band : ∀ i, s i ∈ Set.Icc (1/v) (log 3)
  close : ∀ i, |s i - baseline v K i| ≤ 1/heightScale N
  charges : ∀ i, fee s i ≤ (1+1/heightScale N)^3 * fee (baseline v K) i

theorem realize (hv : v ∈ Set.Ioo (1/log 3) 1) (eq : equation v = 0) (he : 0 < ε) :
    ∃ w ξ : ℝ, 0 < w ∧ 0 < ξ ∧ ξ ≤ 1/10 ∧
      ∀ᶠ N : ℕ in atTop, ∀ K, near v (duration N) K →
        Witness v ε ξ N K (schedule v w N K) := by
  have g := gp0
  have vp : 0 < v := lt_trans (by positivity : 0 < 1/log 3) hv.1
  have q : 1 ≤ 1/v := (le_div_iff₀ vp).mpr (by linarith [hv.2])
  have pc := (centreRange hv eq).2.1
  obtain ⟨w,pw,sw,gap,se⟩ := narrow hv he
  obtain ⟨ξ,M,px,sx,pm,big⟩ := localization hv eq pw gap
  refine ⟨w,ξ,pw,px,sx,?_⟩
  filter_upwards [windowLarge pc _ big,durationBounds,
    heightLimit.eventually (eventually_ge_atTop 1),
    heightLimit.eventually (eventually_ge_atTop (6/(M*centre v))),
    lLimit.eventually (eventually_ge_atTop 0)] with N ok dt ph large hl
  intro K h
  obtain ⟨loc,a,b⟩ := ok K h
  have pk := (slotBounds hv eq dt.1 h).1
  have pt : 0 < T N := by linarith [dt.1,dt.2.2]
  have m := sizes pc pm pk hl ph large (by rw [cube pt.le];exact dt.2.1) pt.le h a b
  have pu : 0 ≤ firstSize v w N K := div_nonneg (by positivity) loc.first.le
  have pv : 0 ≤ lastSize v w N K := div_nonneg (by positivity) loc.last.le
  have t : Tight w (1/v) (log 3) (firstSize v w N K) (lastSize v w N K) ε :=
    ⟨q,pw.le,gap,se,pu,pv,m.trans (one_div_le_one_div_of_le zero_lt_one ph |>.trans (by norm_num))⟩
  have band (i) := t.bounds (baseBand hv pk i)
  refine ⟨adjusted hv eq pk pt hl dt.2.1 h px loc t,?_,band,?_,?_⟩
  · intro i hi
    rw [schedule,straight hv eq pk hi,t.right]
  · intro i
    exact (deviation pw.le pu pv).trans ((mul_le_of_le_one_right (add_nonneg pu pv) sw).trans m)
  · intro i
    have r := baseMono pk v (Nat.le_succ i)
    have x := q.trans (baseBand hv pk i).1
    have y := q.trans (baseBand hv pk (i+1)).1
    have l := chargeRatio pw.le sw pu pv x y r (q.trans (band i).1) (q.trans (band (i+1)).1)
    refine l.trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · exact pow_le_pow_left₀ (by positivity) (add_le_add le_rfl m) _
    · exact sub_nonneg.mpr ((inv_le_inv₀ (by linarith) (by linarith)).mpr r)
end
end TripleCount.Tent
#print axioms TripleCount.Tent.straight
#print axioms TripleCount.Tent.realize
