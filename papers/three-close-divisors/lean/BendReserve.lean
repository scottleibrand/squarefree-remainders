import BendPath
namespace TripleBend
open Real Set MeasureTheory Finset Tangent AiryClock
noncomputable section
variable {l : Rates} {s r : ℝ} {i n : ℕ}

/-- Under the comparison rate, the remaining product has mass at most one.
The last rate must differ from that rate by exactly the terminal tilt. -/
theorem meterBound (hr : 0 < r) (p : ∀ k, 0 < l k) (last : l (i+n) = r+s) (y : ℝ) :
    meter r l i n y * walk l s n i y ≤ 1 := by
  induction n generalizing i y with
  | zero =>
    rw [walk,meter,←exp_add]
    simp only [Nat.add_zero] at last
    rw [last,show cost r (slide l i) 0 = 0 by simp [cost],
      show -(0:ℝ)+(r-(r+s))*y+s*y = 0 by ring,exp_zero]
  | succ n ih =>
    rw [walk,←integral_const_mul]
    let t := max (1/l i-y) 0
    have ht : 0 ≤ t := le_max_right _ _
    have b : (∫ z in Ioi t, gap r z) ≤ 1 := by
      rw [tail hr]
      exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) ht)
    refine le_trans (integral_mono_of_nonneg ?_ (integ hr t) ?_) b
    · exact Filter.Eventually.of_forall fun z => mul_nonneg (exp_pos _).le
        (mul_nonneg (nn (p _) z) (mul_nonneg (exp_pos _).le (walkNN p _ _ _ _)))
    refine Filter.Eventually.of_forall fun z => ?_
    have a := ih (i:=i+1) (by rw [show i+1+n=i+(n+1) by omega];exact last) (y+(z-1/l i))
    have b' := mul_le_mul_of_nonneg_left a (nn hr z)
    rw [←mul_assoc,meterStep hr p,mul_one] at b'
    simpa only [mul_assoc] using b'

lemma comparison (hr : 0 < r) (p : ∀ k, 0 < l k) (last : l (i+n) = r+s) (y : ℝ) :
    walk l s n i y ≤ exp (cost r (slide l i) n + (l i-r)*y) := by
  apply le_of_mul_le_mul_left _ (show 0 < meter r l i n y from exp_pos _)
  refine (meterBound hr p last y).trans_eq ?_
  rw [meter,←exp_add,show -cost r (slide l i) n + (r-l i)*y +
    (cost r (slide l i) n + (l i-r)*y) = 0 by ring,exp_zero]

lemma localPrice {u δ : ℝ} (hr : 1/4 ≤ r) (hu : 1/2 ≤ u) (near : |u-r| ≤ δ) :
    entropy r u ≤ 8*δ^2 := by
  have p : 0 < r := by linarith
  have q : 0 < u := by linarith
  have j := log_le_sub_one_of_pos (div_pos q p)
  rw [show u/r = (r/u)⁻¹ by rw [inv_div],log_inv] at j
  refine le_trans (b:=(u-r)^2/(r*u)) ?_ ?_
  · apply le_trans (b:=r/u-1+(u/r-1))
    · unfold entropy;rw [inv_div] at j; linarith
    field_simp
    exact le_of_eq (by ring)
  rw [div_le_iff₀ (mul_pos p q)]
  have e := mul_le_mul hr hu (by norm_num) p.le
  have a := pow_le_pow_left₀ (abs_nonneg (u-r)) near 2
  rw [sq_abs] at a
  linarith only [a,mul_le_mul_of_nonneg_right e (sq_nonneg δ)]

lemma packPrice {δ : ℝ} (hr : 1/4 ≤ r) (lo : ∀ k, 1/2 ≤ l k)
    (near : ∀ k, i ≤ k → k < i+n → |l k-r| ≤ δ) :
    cost r (slide l i) n ≤ n * (8*δ^2) := by
  rw [cost]
  apply sum_le_card_nsmul _ _ _ (fun j hj => localPrice hr (lo (i+j))
    (near (i+j) (by omega) (Nat.add_lt_add_left (mem_range.mp hj) i))) |>.trans
  rw [card_range,nsmul_eq_mul]

end
end TripleBend
#print axioms TripleBend.comparison
#print axioms TripleBend.packPrice
