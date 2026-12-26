import EarlySupply

/-! Lower bounds on density, and the asymptotic for the minimum number
of distinct prime square witnesses needed in the window. -/
namespace ShiftGap.Early
open Finset Real Filter
open scoped Classical Topology
noncomputable section
variable {s t : Finset ℕ} {m L B : ℕ}

lemma D_bound (dis : Disjoint s t) (cap : ∀ q ∈ t, q ≤ B) :
    D (s ∪ t) ≤ D s * B^(2*t.card) := by
  rw [D,D,modulus,modulus,prod_union dis,← mul_assoc,pow_mul]
  apply Nat.mul_le_mul_left
  simpa only [prod_const] using prod_le_prod₀ (s:=t) (f:=fun q => q^2) (g:=fun _ => B^2)
    (fun _ _ => Nat.zero_le _) (fun q hq => Nat.pow_le_pow_left (cap q hq) _)

lemma bound_below (hs : Envelope.Good s) (ht : Envelope.Good t)
    (dis : Disjoint s t) (cap : ∀ q ∈ t, q ≤ B) {a : ℕ}
    (cnt : a ≤ (sample L (s ∪ t)).card) :
    (a:ℝ) ≤ α L * (D s * (B:ℝ)^(2*t.card)) := by
  have good := combine hs ht
  have den : 0 < D (s ∪ t) := D_pos good
  have b := (div_le_iff₀ (by positivity : 0 < (D (s ∪ t):ℝ))).mp (rate_le L good)
  have non : 0 ≤ α L := (Branch.freq_nn ..).trans (rate_le L good)
  exact ((Nat.cast_le.mpr cnt).trans b).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast D_bound dis cap) non)

lemma positive (L : ℕ) : 0 < α L := by
  obtain ⟨t,ht,dis,eq⟩ := fresh ∅ (vacancies L 0 ∅).card
  have hs : Envelope.Good ∅ := by simp [Envelope.Good]
  have c := at_least_one hs ht dis eq
  apply lt_of_lt_of_le _ (rate_le L (combine hs ht))
  have p : 0 < D (∅ ∪ t) := D_pos (combine hs ht)
  change 0 < ((sample L (∅ ∪ t)).card:ℝ) / D (∅ ∪ t)
  positivity

def feasible (L r : ℕ) : Prop := ∃ s : Finset ℕ, Envelope.Good s ∧ s.card = r ∧
  ∃ n, ∀ i < L, Blocks s n (1+i)

lemma completion (hs : Envelope.Good s) (m L : ℕ) : feasible L (s.card + Envelope.count s m L) := by
  obtain ⟨t,ht,dis,eq⟩ := fresh s (vacancies L m s).card
  obtain ⟨n,h,_⟩ := realize hs ht dis (bijection eq)
  exact ⟨s ∪ t,combine hs ht,by rw [card_union_of_disjoint dis,eq];rfl,n,(mem_filter.mp h).2.2⟩

lemma feasible_some (L : ℕ) : ∃ r, feasible L r := ⟨_,completion (s:=∅) (by simp [Envelope.Good]) 0 L⟩

def minimum (L : ℕ) := Nat.find (feasible_some L)
lemma min_spec (L : ℕ) : feasible L (minimum L) := Nat.find_spec (feasible_some L)
lemma min_le (hs : Envelope.Good s) (m L : ℕ) :
    minimum L ≤ s.card + Envelope.count s m L := Nat.find_min' _ (completion hs m L)

lemma margin (c : ℝ) {d : ℝ} (dp : 0 < d) :
    ∀ᶠ L : ℕ in atTop, c < L*d := by
  obtain ⟨N,hn⟩ := exists_nat_gt (c/d)
  filter_upwards [eventually_ge_atTop N] with L hl
  exact (div_lt_iff₀ dp).mp (hn.trans_le (Nat.cast_le.mpr hl))

theorem min_limit : Tendsto (fun L => (minimum L:ℝ)/L) atTop (𝓝 Envelope.θ) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨γ,lo,hi⟩ := exists_between ha
    filter_upwards [Envelope.witness_count hi,eventually_gt_atTop 0] with L h pos
    obtain ⟨s,hs,e,n,k⟩ := min_spec L
    have bd := h s hs n k
    rw [e] at bd
    apply lt_of_lt_of_le lo
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact bd
  intro b hb
  obtain ⟨s,m,hs,lt⟩ := Envelope.choose hb
  filter_upwards [margin ((s.card:ℝ)+Envelope.cycle s) (sub_pos.mpr lt),eventually_gt_atTop 0]
    with L h pos
  have bound : (minimum L:ℝ) ≤ s.card + (Envelope.count s m L:ℝ) := by exact_mod_cast min_le hs m L
  rw [div_lt_iff₀ (by positivity)]
  linarith [(Envelope.interval hs m L).2]

end
end ShiftGap.Early
