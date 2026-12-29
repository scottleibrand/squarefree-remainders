import BlockExponent

/-! The finite-block benchmark is sharp at every exponent admitting
both a normalized critical tree and the stated finite level estimate.
The factor eight is deliberately larger than the connector cost. -/
namespace Ties
open Real Finset
noncomputable section
variable {p μ : Word → ℝ} {d s lo hi : ℝ}

theorem Current.competitor (G : Current p μ d lo hi) (H : Growth p)
    (X : LocalTests p) (o : p [] = 1) (lt : s < d) : s ∈ competitors := by
  obtain ⟨n,hu⟩ := pow_unbounded_of_one_lt ((8:ℝ)^s * hi)
    (one_lt_rpow (by norm_num : (1:ℝ) < 5/2) (sub_pos.mpr lt))
  refine ⟨[],n,p,⟨nodes_mem.mpr (Nat.zero_le n),H,o,fun _ _ => X [] _⟩,?_⟩
  have h : cut [] (level n) = level n := by ext; simp
  rw [volume,h,←G.unit n]
  apply sum_lt_sum_of_nonempty
  · exact ⟨List.replicate n false,level_mem.mpr (by simp)⟩
  intro i hi'
  have a := (H.stretch [] i).1
  rw [o,List.nil_append,level_mem.mp hi'] at a
  have v : (5/2:ℝ)^n ≤ p i := by
    rw [show (5/2:ℝ) = (2/5:ℝ)⁻¹ by norm_num,inv_pow,←one_div]
    exact (div_le_iff₀' (by positivity)).mpr a
  rw [←rpow_mul_natCast (by norm_num : 0 ≤ (5/2:ℝ)),mul_comm (d-s),
    rpow_natCast_mul (by norm_num : 0 ≤ (5/2:ℝ))] at hu
  have j := hu.trans_le (rpow_le_rpow (by positivity) v (sub_nonneg.mpr lt.le))
  apply (G.above i).trans_lt
  rw [mul_rpow (by norm_num : (0:ℝ) ≤ 8) (H.pos _).le,
    rpow_neg (by norm_num : (0:ℝ) ≤ 8),←div_eq_inv_mul,lt_div_iff₀' (by positivity),←mul_assoc]
  apply (mul_lt_mul_of_pos_right j (rpow_pos_of_pos (H.pos i) (-d))).trans_eq
  rw [←rpow_add (H.pos _),show d-s + -d = -s by ring]

lemma at_most (A : LevelPacking d ((8:ℝ)^d)) {r n} (B : Block r n p) (e : d ≤ s) :
    volume 8 r n p s ≤ 1 := by
  apply le_trans (b:=volume 8 r n p d)
  · apply sum_le_sum
    intro i hi
    have h := B.grows.mono (mem_cut.mp hi).2
    rw [B.root] at h
    exact rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg e)
  have k := A n r B.depth p B.grows B.root B.tests
  rw [volume]
  simp_rw [mul_rpow (by norm_num : (0:ℝ) ≤ 8) (B.grows.pos _).le]
  rw [←mul_sum,rpow_neg (by norm_num : (0:ℝ) ≤ 8),←div_eq_inv_mul]
  exact (div_le_one (by positivity)).mpr k

theorem identify (H : Growth p) (X : LocalTests p) (o : p [] = 1)
    (G : Current p μ d lo hi) (A : LevelPacking d ((8:ℝ)^d)) :
    blockExponent = d := by
  apply le_antisymm
  · apply csSup_le (Set.nonempty_of_mem (G.competitor H X o G.dpos))
    rintro s ⟨r,n,q,b,k⟩
    exact le_of_not_gt fun v => k.not_ge (at_most A b v.le)
  · exact le_of_forall_lt_imp_le_of_dense
      (fun _ u => le_csSup competitors_bounded (G.competitor H X o u))

#print axioms Current.competitor
#print axioms identify
end
end Ties
