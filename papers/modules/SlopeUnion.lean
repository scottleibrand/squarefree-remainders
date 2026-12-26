import SlopeUnionList
import SlopeLines

/-! Charge one exceptional set for all edge choices, all admissible
line lengths, and every possible start of the moving digit. -/
namespace Slope
open Finset Real Filter
open Probe (band)
open scoped Classical Topology
noncomputable section
variable {R : ℕ → Prop}
variable {h : ℕ} {a δ B : ℝ}

lemma union_bound (K : ℕ) (nn : 0 ≤ B)
    (cost : ∀ W : ℕ, δ*h ≤ (W:ℝ) → W ≤ h → ∀ S : Finset ℕ, line S W →
      band (shortfall R a W S) h ≤ B) :
    band (fun n => ¬prepared R a δ h K n) h ≤ 2*((h:ℝ)+1)^(K+3)*B := by
  let t := Ioc (2^h : ℕ) (2^(h+1))
  let F (r : Request) := t.filter (faulty R a δ h r)
  generalize eq : (fun n => ¬prepared R a δ h K n) = P
  have sub : t.filter P ⊆ (catalogue h K).biUnion F := by
    intro n hn
    obtain ⟨m,no⟩ := mem_filter.mp hn
    rw [← eq] at no
    obtain ⟨r,inside,yes⟩ := detected no
    exact mem_biUnion.mpr ⟨r,inside,mem_filter.mpr ⟨m,yes⟩⟩
  have each (r : Request) (hr : r ∈ catalogue h K) : ((F r).card:ℝ) ≤ B := by
    by_cases hit : (F r).Nonempty
    · obtain ⟨n,hn⟩ := hit
      obtain ⟨width,shape,_⟩ := (mem_filter.mp hn).2
      have w := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hr).1)
      refine le_trans ?_ (cost r.1 width w (shifts r) shape)
      apply Nat.cast_le.mpr
      apply card_le_card
      intro i hi
      obtain ⟨u,_,_,bad⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨u,bad⟩
    rwa [not_nonempty_iff_eq_empty.mp hit,card_empty,Nat.cast_zero]
  have b := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card sub).trans card_biUnion_le)
  rw [Nat.cast_sum] at b
  have c := sum_le_sum each
  rw [sum_const,nsmul_eq_mul] at c
  have cap : ((catalogue h K).card:ℝ) ≤ 2*((h:ℝ)+1)^(K+3) := by
    exact_mod_cast catalogue_size h K
  exact b.trans (c.trans (mul_le_mul_of_nonneg_right cap nn))

lemma absorb (m : ℕ) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ h : ℕ in atTop, ((h:ℝ)+1)^m ≤ ((2:ℝ)^h)^ε := by
  have gt := one_lt_rpow (by norm_num : (1:ℝ) < 2) ep
  have p : 0 < (2:ℝ)^ε := by positivity
  obtain ⟨M,t⟩ := eventually_atTop.mp ((tendsto_pow_const_div_const_pow_of_one_lt m gt).eventually
    (gt_mem_nhds (by positivity : 0 < 1/(2:ℝ)^ε)))
  filter_upwards [eventually_ge_atTop M] with h large
  have b : (↑(h+1:ℕ):ℝ)^m / ((2:ℝ)^ε)^(h+1) < 1/(2:ℝ)^ε := t (h+1) (by omega)
  rw [div_lt_div_iff₀ (by positivity) p,pow_succ,one_mul,Nat.cast_add,Nat.cast_one] at b
  rw [← rpow_natCast_mul (by positivity),mul_comm (h:ℝ),rpow_mul_natCast (by positivity)]
  exact (lt_of_mul_lt_mul_right b p.le).le


theorem combine_lines {ε : ℝ} (K : ℕ) (ep : 0 < ε)
    (pay : ∀ τ : ℝ, 0 < τ →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ h : ℕ in atTop, ∀ W : ℕ, δ*h ≤ (W:ℝ) → W ≤ h →
        ∀ S : Finset ℕ, line S W →
          band (shortfall R a W S) h ≤ C*((2:ℝ)^h)^(28/43+τ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h : ℕ in atTop,
      band (fun n => ¬prepared R a δ h K n) h ≤ C*((2:ℝ)^h)^(28/43+ε) := by
  obtain ⟨C,cp,pay⟩ := pay _ (half_pos ep)
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [pay,absorb (K+3) (half_pos ep)] with h cost reserve
  apply (union_bound K (by positivity) cost).trans
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left reserve (by norm_num : (0:ℝ) ≤ 2)) (by positivity)).trans_eq
  conv_rhs => rw [show (28:ℝ)/43+ε=ε/2+(28/43+ε/2) by ring,rpow_add (by positivity)]
  ring

theorem many {δ a ε : ℝ} (K : ℕ) (dp : 0 < δ) (small : a < ShiftGap.Envelope.θ)
    (ep : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h : ℕ in atTop,
      band (fun n => ¬ready a δ h K n) h ≤ C*((2:ℝ)^h)^(28/43+ε) := by
  exact combine_lines (R:=Squarefree) (a:=a) (δ:=δ) K ep (fun _ p => by simpa only [squarefree_shortfall] using lines dp small p)

#print axioms combine_lines
#print axioms union_bound
#print axioms absorb
#print axioms many

end
end Slope
