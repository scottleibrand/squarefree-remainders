import BudgetRecord

/-! The list of legal shifts increases by inclusion as the input grows.
On a fixed binary block, the largest legal shift identifies the entire list. -/
namespace Budget
open Finset Filter Real BinaryLayer PowerStatement JointStatement ExceptionQuestion BudgetStatement
open ShiftGap.Envelope (Good)
open RosterStatement (weight)
open Probe (band total)
open scoped Classical
noncomputable section
variable {r k K h n j X : ℕ} {P : Finset ℕ} {a b c γ δ η ε M : ℝ}

open TowellAllStatement (pool)
open RosterStatement (missed exceptions difficult)
variable {w : ℕ → ℕ}

def upto (h k : ℕ) (s : Finset ℕ) :=
  ((layer h k).image value).filter fun x => x ≤ value s

lemma wide_error (ep : 0 < η) (top : n ≤ X) (e : error γ η w n)
    (kdef : w (H n) = k) (g : M ≤ ((2:ℝ)^(H n))^γ) (m : 1 ≤ M) :
    0 < D k n ∧ n ∈ exceptions X (pool X) (shifts (H n) k n) η M := by
  obtain ⟨odd,err⟩ := e
  rw [kdef] at err
  have d : 0 < D k n := by
    by_contra! le
    have t := err ∅ (by simp [ShiftGap.Envelope.Good]) (by simpa [weight] using m.trans g)
    simp only [fraction,legalScore,show D k n = 0 by omega,Nat.cast_zero,div_zero,zero_add] at t
    exact t.not_ge ep.le
  refine ⟨d,mem_filter.mpr ⟨mem_Icc.mpr ⟨odd.pos,top⟩,odd,?_,?_⟩⟩
  · intro x mx
    obtain ⟨s,y,rfl⟩ := mem_image.mp mx
    exact (mem_filter.mp y).2
  intro P sub cost
  have pr : Good P := fun p hp => (TowellComparison.pool_mem.mp (sub hp)).2
  have bad := err P pr (cost.trans g)
  have pos : 0 < (D k n:ℝ) := by exact_mod_cast d
  have eq : (shifts (H n) k n).card = D k n := by
    rw [shifts,card_image_of_injOn injective,Buffer.possible odd]
  have inc := Nat.cast_le (α:=ℝ) |>.mpr (price_count odd top P k)
  rw [Nat.cast_add] at inc
  rw [fraction,legalScore,lt_div_iff₀ pos,add_mul,div_mul_cancel₀ _ pos.ne'] at bad
  rw [eq]
  linarith only [inc,bad]

lemma last_shift (odd : Odd n) (ht : H n = h) (dp : 0 < D k n) :
    ∃ s ∈ layer h k, shifts h k n = upto h k s := by
  rw [Buffer.possible odd,ht] at dp
  have non := (card_pos.mp dp).image value
  obtain ⟨s,hs,eq⟩ := mem_image.mp (max'_mem _ non)
  refine ⟨s,(mem_filter.mp hs).1,?_⟩
  ext v
  rw [upto,mem_filter,eq]
  constructor
  · intro m
    exact ⟨image_mono value (show viable h k n ⊆ layer h k from filter_subset ..) m,le_max' _ _ m⟩
  rintro ⟨m,le⟩
  obtain ⟨t,mt,rfl⟩ := mem_image.mp m
  exact mem_image.mpr ⟨t,mem_filter.mpr ⟨mt,le.trans_lt (by rw [← eq];exact (mem_filter.mp hs).2)⟩,rfl⟩

lemma by_prefix (ep : 0 < η) (g : M ≤ ((2:ℝ)^h)^γ) (m : 1 ≤ M) (w : ℕ → ℕ) :
    (Ioc (2^h) (2^(h+1))).filter (error γ η w) ⊆
      (layer h (w h)).biUnion (fun s =>
        exceptions (2^(h+1)) (pool (2^(h+1))) (upto h (w h) s) η M) := by
  intro n l
  obtain ⟨i,e⟩ := mem_filter.mp l
  have ht := Probe.actual_height i e.1
  obtain ⟨d,v⟩ := wide_error ep (mem_Ioc.mp i).2 e (congrArg w ht) (by rwa [ht]) m
  obtain ⟨s,ms,eq⟩ := last_shift e.1 ht d
  rw [ht,eq] at v
  exact mem_biUnion.mpr ⟨s,ms,v⟩

#print axioms wide_error
#print axioms last_shift
#print axioms by_prefix
end
end Budget
