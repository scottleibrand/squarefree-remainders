import PairSeriesStatement

/-! The two forbidden residues coincide exactly for p² dividing m.
We identify the full unordered product over primes with the familiar
limit through increasing integer cutoffs. -/
namespace PairSeries
open PairBound PairBound.Correlation PairBound.Law Finset Filter
open scoped Classical Topology
noncomputable section

theorem local_eq (m p : ℕ) : localFactor (mask 1 {0,m}) p = factor m p := by
  have eq : mask 1 {0,m} p = {0,m%p^2} := by simp [mask]
  rw [localFactor,factor,eq]
  by_cases d : p^2 ∣ m
  · rw [ite_eq_left d,Nat.mod_eq_zero_of_dvd d]
    simp
  · rw [ite_eq_right d,card_pair (Ne.symm (mt Nat.dvd_of_mod_eq_zero d))]
    norm_num

theorem model (m T : ℕ) :
    ideal 2 (mask 1 {0,m}) (primes T) blank = product m (primes T) := by
  rw [ideal_empty (mask_valid _ _ (primes_ok _)),product]
  exact prod_congr rfl fun p _ => local_eq m p

theorem factor_bounds (m : ℕ) {p : ℕ} (pr : p.Prime) :
    0 ≤ factor m p ∧ factor m p ≤ 1 :=
  (local_eq m p) ▸ factor_range {0,m} pr

theorem anti {P Q : Finset ℕ} (m : ℕ) (pr : Primes Q) (sub : P ⊆ Q) :
    product m Q ≤ product m P :=
  prod_le_prod_of_subset_of_le_one₀ sub (fun p hp => (factor_bounds m (pr p hp)).1)
    (fun p hp _ => (factor_bounds m (pr p hp)).2)

theorem below (m : ℕ) {P : Finset ℕ} (pr : Primes P) : density m ≤ product m P := by
  apply le_of_tendsto (converges m)
  filter_upwards [eventually_ge_atTop (P.sup id)] with T ge
  exact anti m (primes_ok T) fun p hp => covers ge p (pr p hp) (le_sup (f:=id) hp)

private def values (P : Finset Nat.Primes) : Finset ℕ := P.image (fun p => p.val)
private theorem vals_ok (P : Finset Nat.Primes) : Primes (values P) := by
  intro p hp
  obtain ⟨q,_,rfl⟩ := mem_image.mp hp
  exact q.2

private theorem vals_prod (P : Finset Nat.Primes) (m : ℕ) :
    ∏ p ∈ P, factor m p.val = product m (values P) := by
  unfold product values
  exact (prod_image (s:=P) (g:=fun p : Nat.Primes => p.val) (f:=factor m)
    (fun _ _ _ _ h => Subtype.ext h)).symm

theorem convergent (m : ℕ) : HasProd (fun p : Nat.Primes => factor m p.val) (density m) := by
  change Tendsto (fun P : Finset Nat.Primes => ∏ p ∈ P, factor m p.val) atTop (𝓝 (density m))
  simp_rw [vals_prod]
  apply tendsto_order.mpr
  constructor
  · intro r hr
    exact Eventually.of_forall fun P => hr.trans_le (below m (vals_ok P))
  intro r hr
  obtain ⟨T,lt⟩ := ((converges m).eventually (gt_mem_nhds hr)).exists
  let Q : Finset Nat.Primes := (primes T).attach.image (fun p => ⟨p.val,primes_ok T _ p.2⟩)
  filter_upwards [eventually_ge_atTop Q] with P ge
  apply lt_of_le_of_lt _ lt
  apply anti m (vals_ok P)
  intro p hp
  have q : (⟨p,primes_ok T p hp⟩ : Nat.Primes) ∈ Q :=
    mem_image.mpr ⟨⟨p,hp⟩,mem_attach _ _,rfl⟩
  exact mem_image.mpr ⟨_,ge q,rfl⟩

theorem series_eq (m : ℕ) : series m = density m := (convergent m).tprod_eq

theorem series_lower (m : ℕ) : 1/8 ≤ series m := by
  rw [series_eq]
  exact density_lower m

theorem model_limit (m : ℕ) :
    Tendsto (fun T => ideal 2 (mask 1 {0,m}) (primes T) blank) atTop (𝓝 (series m)) := by
  simp only [model,series_eq]
  exact converges m

#print axioms series_eq
end
end PairSeries
