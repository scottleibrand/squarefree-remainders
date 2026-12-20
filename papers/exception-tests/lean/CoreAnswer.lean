import CoreFree

namespace ShiftGap.Price.Shortlist
open Finset Real Filter Branch Early
open scoped Classical Topology
noncomputable section
variable {s t v : Finset ℕ} {n L q y : ℕ} {δ : ℝ}

def admissible (L : ℕ) (s : Finset ℕ) :=
  Envelope.Good s ∧ ∀ q ∈ s, cutoff L < q →
    Orders.W q ∧ log q * (period q:ℝ) ≤ L*(log L)^2

theorem sandwich (dp : 0 < δ) :
    ∀ᶠ L : ℕ in atTop,
      (∀ s, Envelope.Good s → ∀ n, value L ≤ (1+δ)*(net L n s + δ*L)) ∧
      ∃ s n, admissible L s ∧ net L n s ≤ (1+2*δ)*value L + 2*δ*L := by
  filter_upwards [fill dp,negligible dp,prune dp] with L f e w
  obtain ⟨s,n,h,g,b⟩ := w
  refine ⟨fun t ht m => (f t ht m).trans ?_,s,n,⟨h,?_⟩,((discount L n s h).1.trans b)⟩
  · exact mul_le_mul_of_nonneg_left ((discount L m t ht).2.trans
      (add_le_add le_rfl e)) (by positivity)
  exact fun q hq high => (g q hq).resolve_left (not_le.mpr high)

lemma price_linear : saving ↔ ∃ a : ℝ, 0 < a ∧ ∀ᶠ L : ℕ in atTop, a*L ≤ value L := by
  rw [test]
  have lg : 0 < log 2 := log_pos (by norm_num)
  have eq (L : ℕ) (b : ℝ) : size L b ≤ (least L:ℝ) ↔ b*log 2*L ≤ value L := by
    have p := Price.pos L
    rw [← Real.log_le_log_iff (size_pos L b) (by positivity : 0 < (least L:ℝ))]
    unfold size value
    rw [log_rpow (by positivity),log_pow]
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨a,ap,k⟩
    exact ⟨a*log 2,by positivity,k.mono fun L h => (eq L a).mp h⟩
  rintro ⟨a,ap,k⟩
  refine ⟨a/log 2,by positivity,k.mono fun L h => (eq L _).mpr ?_⟩
  rwa [div_mul_cancel₀ _ lg.ne']

/-- Only the efficient large Wieferich primes are charged. All small prime
    squares are free and the unblocked sites are priced at log L each. -/
theorem criterion :
    saving ↔ ∃ a : ℝ, 0 < a ∧ ∀ᶠ L : ℕ in atTop,
      ∀ s, admissible L s → ∀ n, a*L ≤ net L n s := by
  rw [price_linear]
  constructor
  · rintro ⟨a,ap,k⟩
    let d := min (a/4) 1
    have dp : 0 < d := by unfold d; positivity
    have d1 : d ≤ 1 := min_le_right ..
    have da : d ≤ a/4 := min_le_left ..
    refine ⟨a/4,by positivity,?_⟩
    filter_upwards [k,sandwich dp] with L lo m
    intro s hs n
    have z : 0 ≤ net L n s := add_nonneg (bill_pos _) (mul_nonneg (by positivity) (log_natCast_nonneg L))
    have u := (lo.trans (m.1 s hs.1 n)).trans
      (mul_le_mul_of_nonneg_right (show 1+d ≤ 2 by linarith) (add_nonneg z (by positivity)))
    linarith only [u,mul_le_mul_of_nonneg_right da (Nat.cast_nonneg (α:=ℝ) L)]
  rintro ⟨a,ap,k⟩
  refine ⟨(a/2)/(1+2*(a/4)),by positivity,?_⟩
  filter_upwards [k,sandwich (by positivity : 0 < a/4)] with L lo m
  obtain ⟨s,n,h,b⟩ := m.2
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [b,lo s h n]

theorem candidate (hq : Allowed q)
    (w : log q * (period q:ℝ) ≤ L*(log L)^2) :
    2*(log q)^2 ≤ log 2 * L*(log L)^2 := by
  have ordq : 2^(period q) ≡ 1 [MOD q^2] := Orders.ord_iff.mp (dvd_refl (Orders.ord (q^2)))
  have p : 0 < period q := (finOrder hq).orderOf_pos
  have big := one_lt_pow₀ (by decide : 1 < (2:ℕ)) p.ne'
  have dvd := (Nat.modEq_iff_dvd' big.le).mp ordq.symm
  have ub := (Nat.le_of_dvd (by omega : 0 < 2^(period q)-1) dvd).trans (Nat.sub_le ..)
  have qp := hq.1.pos
  have a := log_le_log (by positivity : (0:ℝ)<(q:ℝ)^2)
    (show (q:ℝ)^2 ≤ (2:ℝ)^period q by exact_mod_cast ub)
  rw [log_pow,log_pow,Nat.cast_ofNat] at a
  linarith only [mul_le_mul_of_nonneg_left a (log_natCast_nonneg q),
    mul_le_mul_of_nonneg_left w (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

#print axioms sandwich
#print axioms criterion
#print axioms candidate

end
end ShiftGap.Price.Shortlist
