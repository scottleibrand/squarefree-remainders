import TripleMarks

namespace TripleCount
open Filter Real Finset
noncomputable section

def edge (l : ℝ) (i : ℕ) := l^4 + i * exp (-3*l)
def index (l y : ℝ) := ⌈(y-l^4)/exp (-3*l)⌉₊ - 1

lemma locate {l y : ℝ} (hy : l^4 < y) :
    edge l (index l y) < y ∧ y ≤ edge l (index l y + 1) := by
  have hd := exp_pos (-3*l)
  let z := (y-l^4)/exp (-3*l)
  have p : 0 < z := div_pos (by linarith) hd
  have sum : index l y + 1 = ⌈z⌉₊ := Nat.sub_add_cancel (Nat.ceil_pos.mpr p)
  have hh : (index l y : ℝ) < z := Nat.lt_ceil.mp (by omega)
  have hu := Nat.le_ceil z
  rw [← sum] at hu
  unfold z at hh hu
  unfold edge
  constructor
  · linarith [(lt_div_iff₀ hd).mp hh]
  · linarith [(div_le_iff₀ hd).mp hu]

lemma edge_mono (l : ℝ) : Monotone (edge l) := by
  intro i j h
  unfold edge
  gcongr

theorem grid (l : ℝ) : Mesh (edge l) (fun i => edge l (i+1)) (fun p => index l (log p)) l := by
  intro i
  have lo : l^4 ≤ edge l i := le_add_of_nonneg_right (by positivity)
  have width : edge l (i+1)-edge l i = exp (-3*l) := by unfold edge;push_cast;ring
  refine ⟨lo,by linarith [exp_pos (-3*l)],by linarith [exp_pos (-3*l)],?_⟩
  intro p hp
  obtain ⟨_,a,b⟩ := cellSpec hp
  have pos := (exp_pos _).trans a
  have x := (lt_log_iff_exp_lt pos).mpr a
  have y := (log_le_iff_le_exp pos).mpr b
  obtain ⟨u,v⟩ := locate (lo.trans_lt x)
  exact le_antisymm (le_of_not_gt fun h => (u.not_ge (y.trans (edge_mono l h))))
    (le_of_not_gt fun h => (x.not_ge (v.trans (edge_mono l h))))

/-- It suffices to supply one successful spatial witness per cell set
with total marked length at most one eighth of log N. -/
theorem witness {N : ℕ} (hn : 8 ≤ log N) (hl : 0 ≤ L N) {I : Tiles} {A : ℝ}
    (size : (I.card:ℝ) ≤ (exp (L N))^2) (f : ℕ → ℝ)
    (loc : ∀ i ∈ I, edge (L N) i < f i ∧ f i ≤ edge (L N) (i+1))
    (free : Free (log A + 1) I f)
    (small : ∑ i ∈ I, f i ≤ log N / 8) :
    good (edge (L N)) (fun i => edge (L N) (i+1)) A N (L N) I := by
  refine ⟨size,?_,f,fun i hi => ⟨(loc i hi).1.le,(loc i hi).2⟩,free⟩
  have cost : (I.card:ℝ)*exp (-3*L N) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right size (exp_pos _).le).trans ?_
    rw [← exp_nat_mul, ← exp_add,exp_le_one_iff]
    push_cast
    linarith
  have est : (∑ i ∈ I, edge (L N) (i+1)) ≤ ∑ i ∈ I, (f i + exp (-3*L N)) := by
    apply sum_le_sum
    intro i hi
    have eq : edge (L N) (i+1) = edge (L N) i + exp (-3*L N) := by
      unfold edge;push_cast;ring
    linarith [(loc i hi).1]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at est
  linarith

def Spatial (cost s : ℕ → ℝ) :=
  ∀ A : ℝ, 1 < A → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    ∃ F : Finset Tiles, (∀ I ∈ F, (I.card:ℝ) ≤ (exp (L N))^2 ∧
      ∃ f : ℕ → ℝ, (∀ i ∈ I, edge (L N) i < f i ∧ f i ≤ edge (L N) (i+1)) ∧
        Free (log A + 1) I f ∧ ∑ i ∈ I, f i ≤ log N / 8) ∧
    exp (-cost N - ε*s N) ≤ clockMass N (edge (L N)) (fun i => edge (L N) (i+1)) F

theorem spatialClock {cost s : ℕ → ℝ} (h : Spatial cost s) : ClockLower cost s := by
  intro A ha ε he
  filter_upwards [h A ha ε he,logLimit.eventually (eventually_ge_atTop 8),
    lLimit.eventually (eventually_ge_atTop 0)] with N hs hn hl
  obtain ⟨F,ok,w⟩ := hs
  refine ⟨_,_,_,F,grid _,?_,w⟩
  intro I hi
  obtain ⟨size,f,loc,free,small⟩ := ok I hi
  exact witness hn hl size f loc free small

theorem spatialPower {β C p : ℝ} (lo : Spatial (price β C p) L)
    (hi : Upper (price β C p) L) :
    Band exceptions (fun N => log N - price β C p N) L :=
  power (fromClock (Eventually.of_forall fun _ => le_rfl) (spatialClock lo)) hi

theorem spatialLeading {β : ℝ} (lo : Spatial (fun N => β*T N) T)
    (hi : Upper (fun N => β*T N) T) :
    Band exceptions (fun N => log N - β*T N) T := by
  have h : ∀ᶠ N : ℕ in atTop, L N ≤ T N := by
    filter_upwards [tLimit.eventually (eventually_gt_atTop 0)] with N hn
    exact (log_le_sub_one_of_pos hn).trans (by linarith)
  exact leading (fromClock h (spatialClock lo)) hi
end
end TripleCount
#print axioms TripleCount.grid
#print axioms TripleCount.spatialLeading
#print axioms TripleCount.spatialPower
