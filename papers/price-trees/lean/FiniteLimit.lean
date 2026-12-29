import PowerLoss

/-! The strict finite gap has no positive uniform lower bound.
At the same time every admissible critical current can be matched
to arbitrary accuracy by systems from single repeatable blocks. -/
namespace Ties
open Real Finset
noncomputable section
variable {p μ : Word → ℝ} {r : Word} {n : ℕ} {s d lo hi : ℝ}

lemma volume_mass (b : Block r (r.length+n) p) (v : 1 < volume 8 r (r.length+n) p s) :
    (8:ℝ)^s < ∑ i ∈ level n, (restrictPrice p r i)^(-s) := by
  rw [volume,hang_level,sum_hang] at v
  simp_rw [mul_rpow (by norm_num : (0:ℝ) ≤ 8) (b.grows.pos _).le] at v
  rw [←mul_sum,rpow_neg (by norm_num : (0:ℝ) ≤ 8),←div_eq_inv_mul,
    one_lt_div (by positivity)] at v
  exact v

theorem competitor_to_loop (e : s ∈ competitors) (h : 0 < s) :
    ∃ n q, Ready q n ∧ 1 < LoopTree.weight q n [] s := by
  have a : s ≤ 1 := by
    obtain ⟨r,n,p,b,v⟩ := e
    by_contra! z
    apply v.not_ge
    have est : LevelPacking 1 ((8:ℝ)^(1:ℝ)) := by
      intro k x m q H o _
      have w := level_inv H (nodes_mem.mp m)
      rw [o,inv_one] at w
      simp_rw [rpow_neg_one,rpow_one]
      exact w.trans (by norm_num)
    exact at_most est b z.le
  obtain ⟨r,m,p,b,v⟩ := e
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (nodes_mem.mp b.depth)
  obtain ⟨q,A,k⟩ := power_transfer (b.grows.restrictPrice r) b.top h
  have j := (transfer_enough a).trans_lt ((volume_mass b v).trans_le k)
  exact ⟨n,q,A,LoopTree.weight_large A (lt_of_mul_lt_mul_left j (by positivity))⟩

theorem beats_competitor (e : s ∈ competitors) : ∃ t > s, Achievable t := by
  rcases le_or_gt s 0 with z|z
  · exact ⟨_,z.trans_lt Achievable.first.1,Achievable.first⟩
  obtain ⟨n,q,A,m⟩ := competitor_to_loop e z
  obtain ⟨t,u,_,v⟩ := LoopTree.bigger_root A m
  exact ⟨t,u,z.trans u,LoopTree.Addr n,inferInstance,_,LoopTree.graph q n,
    LoopTree.growth A.G n,LoopTree.tests A,_,LoopTree.vector_pos A t,LoopTree.eigen A v⟩

theorem finite_supremum :
    IsLUB {s | Achievable s} blockExponent ∧ ¬ Achievable blockExponent := by
  refine ⟨⟨fun _ h => (Achievable.strict h).le,?_⟩,fun h => (lt_irrefl _ h.strict)⟩
  intro b hb
  have e : competitors.Nonempty := by
    obtain ⟨hd,α,i,p,L,H,X,f,u,v⟩ := Achievable.first
    obtain ⟨_,_,_,G⟩ := L.current H hd f u v
    exact ⟨0,G.competitor H X L.root hd⟩
  apply csSup_le e
  intro s h
  obtain ⟨t,z,k⟩ := beats_competitor h
  exact z.le.trans (hb k)

theorem approach (h : s < blockExponent) : ∃ t > s, t < blockExponent ∧ Achievable t := by
  by_contra! bad
  apply h.not_ge
  exact finite_supremum.1.2 (fun t m => le_of_not_gt fun e =>
    bad t e (Achievable.strict m) m)

theorem current_approximated (H : Growth p) (X : LocalTests p) (o : p [] = 1)
    (G : Current p μ d lo hi) (v : s < d) : ∃ t > s, Achievable t :=
  beats_competitor (G.competitor H X o v)

theorem sharp_at_critical (H : Growth p) (X : LocalTests p) (o : p [] = 1)
    (G : Current p μ d lo hi) (A : LevelPacking d ((8:ℝ)^d)) :
    IsLUB {s | Achievable s} d ∧ ¬ Achievable d := by
  exact (identify H X o G A) ▸ finite_supremum

#print axioms competitor_to_loop
#print axioms finite_supremum
#print axioms approach
#print axioms current_approximated
#print axioms sharp_at_critical
end
end Ties
