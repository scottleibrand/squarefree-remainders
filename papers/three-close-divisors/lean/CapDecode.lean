import CapSigns
namespace CapHistory
open Finset PowerBoxes Real
noncomputable section
variable {a b : ℕ → ℝ} {P : Finset ℕ}

def Locates (P : Finset ℕ) (a b : ℕ → ℝ) (q : Trace) (r : ℕ → ℕ) : Prop :=
  ∀ j i, i ∈ P → |q.2 j| ∈ Set.Ioc (a i) (b i) → r j = i

/-- This map is used pointwise only. The integrated assignment count
uses no choice and is measurable even before imposing disjointness. -/
lemma locator (ord : ∀ i ∈ P, ∀ j ∈ P, i < j → b i ≤ a j) (q : Trace) :
    ∃ r, Locates P a b q r := by
  classical
  have one (j) : ∃ k, ∀ i ∈ P, |q.2 j| ∈ Set.Ioc (a i) (b i) → k = i := by
    by_cases h : ∃ k ∈ P, |q.2 j| ∈ Set.Ioc (a k) (b k)
    · obtain ⟨k,hk,x,y⟩ := h
      refine ⟨k,fun i hi z => ?_⟩
      rcases lt_trichotomy k i with h|h|h
      · exact ((not_lt.mpr (y.trans (ord _ hk _ hi h))) z.1).elim
      · exact h
      exact ((not_lt.mpr (z.2.trans (ord _ hi _ hk h))) x).elim
    exact ⟨0,fun i hi z => (h ⟨i,hi,z⟩).elim⟩
  exact ⟨fun j => Classical.choose (one j),fun j => Classical.choose_spec (one j)⟩

variable {q : Trace} {r : ℕ → ℕ}

theorem decode (loc : Locates P a b q r) (n : ℕ) {S : Finset ℕ} (sub : S ⊆ P)
    (size : S.card = n) (hit : 0 < assign a b n S q) :
    assign a b n S q = 1 ∧ (range n).image r = S ∧
      ∀ j ∈ range n, |q.2 j| ∈ Set.Ioc (a (r j)) (b (r j)) := by
  induction n generalizing S with
  | zero => simp [assign,card_eq_zero.mp size]
  | succ n ih =>
    rw [assign] at hit ⊢
    obtain ⟨i,hi,pi⟩ := (sum_pos_iff_of_nonneg (fun k (_ : k ∈ S) =>
      mul_nonneg ((inPay (a k) (b k)).nn (q.2 n)) ((assignPay a b n (S.erase k)).nn q))).mp hit
    have yi : |q.2 n| ∈ Set.Ioc (a i) (b i) := by
      by_contra h
      simp [inLabel,h] at pi
    have eq := loc n i (sub hi) yi
    simp only [inLabel,yi,ite_true,one_mul] at pi
    obtain ⟨m,e,v⟩ := ih ((erase_subset i S).trans sub)
      (by rw [card_erase_of_mem hi,size,Nat.add_sub_cancel]) pi
    have z (k) (hk : k ∈ S) (ne : k ≠ i) : inLabel (a k) (b k) (q.2 n) = 0 := by
      exact ite_eq_right (fun w => ne ((loc n k (sub hk) w).symm.trans eq))
    rw [sum_eq_single_of_mem i hi (fun k hk h => by rw [z k hk h,zero_mul]),m,
      range_add_one,image_insert,e,eq,insert_erase hi]
    refine ⟨by simp [inLabel,yi],rfl,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · rw [eq]; exact yi
    exact v j hj

theorem decodeFree {n : ℕ} {S : Finset ℕ} {W : ℝ} (loc : Locates P a b q r)
    (sub : S ⊆ P) (size : S.card = n) (ok : PowerBoxes.valid W a b S) (hit : 0 < assign a b n S q) :
    Free W (range n) q.2 := by
  obtain ⟨_,e,v⟩ := decode loc n sub size hit
  have inj : Set.InjOn r ↑(range n) := card_image_iff.mp (by rw [e,size,card_range])
  let f := fun i => |q.2 (Function.invFunOn r ↑(range n) i)|
  have eq (j) (hj : j ∈ range n) : f (r j) = |q.2 j| := by
    unfold f
    rw [inj.leftInvOn_invFunOn hj]
  apply signedFree
  apply freePull (image_subset_iff.mp e.subset) inj eq
  apply ok f
  intro i hi
  rw [← e] at hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  rw [eq j hj]
  exact v j hj
end
end CapHistory
#print axioms CapHistory.decode
#print axioms CapHistory.decodeFree
