import AtomBand

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

/-! The labels for a given prime are the powers of two in one
period. The second test uses the even indices i, i.e. the odd positive
exponents 1+i. It matters only at primes whose period is even. -/

def symbol (p i : ℕ) := 2^(1+i) % p^2
def allIdx (_ : ℕ) := True
def altIdx (i : ℕ) := i%2 = 0
def agrees (c : ℕ → Prop) (p : ℕ) :=
  ∀ i j : ℕ, i ≡ j [MOD period p] → (c i ↔ c j)
def labels (c : ℕ → Prop) (p : ℕ) :=
  ((range (period p)).filter c).image (symbol p)

variable {c : ℕ → Prop}

lemma symbol_eq (ap : Allowed p) {i j : ℕ} :
    symbol p i = symbol p j ↔ i ≡ j [MOD period p] := by
  change 2^(1+i) ≡ 2^(1+j) [MOD p^2] ↔ _
  rw [ShiftGap.periodic ap,Nat.ModEq.add_iff_left (Nat.ModEq.refl _)]

lemma label_mem (ap : Allowed p) (pc : agrees c p) (i : ℕ) :
    symbol p i ∈ labels c p ↔ c i := by
  constructor
  · intro h
    obtain ⟨a,ha,eq⟩ := mem_image.mp h
    exact (pc _ _ ((symbol_eq ap).mp eq)).mp (mem_filter.mp ha).2
  intro h
  have e := Nat.mod_modEq i (period p)
  exact mem_image.mpr ⟨i%period p,mem_filter.mpr ⟨mem_range.mpr
    (Nat.mod_lt _ (finOrder ap).orderOf_pos), (pc _ _ e).mpr h⟩,(symbol_eq ap).mpr e⟩

lemma label_sub (ap : Allowed p) (c : ℕ → Prop) : labels c p ⊆ range (p^2) := by
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact mem_range.mpr (Nat.mod_lt _ (pow_pos ap.1.pos _))

lemma label_size (ap : Allowed p) (c : ℕ → Prop) :
    size (labels c p) = size ((range (period p)).filter c) := by
  unfold labels size
  rw [card_image_of_injOn]
  intro i hi j hj eq
  exact ((symbol_eq ap).mp eq).eq_of_lt_of_lt
    (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1)

lemma all_agree (p : ℕ) : agrees allIdx p := fun _ _ _ => Iff.rfl

lemma alt_agree (even : 2 ∣ period p) : agrees altIdx p := by
  intro i j h
  unfold altIdx
  rw [show i%2 = j%2 from Nat.ModEq.of_dvd even h]

lemma all_size (ap : Allowed p) : size (labels allIdx p) = (period p:ℝ) := by
  rw [label_size ap]
  rw [show (range (period p)).filter allIdx = range (period p) by ext;simp [allIdx],size,card_range]

lemma count_alt (n : ℕ) : ((range (2*n)).filter altIdx).card = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,range_add_one,range_add_one,filter_insert,filter_insert]
    have ho : ¬altIdx (2*n+1) := by unfold altIdx;omega
    have he : altIdx (2*n) := by unfold altIdx;omega
    rw [ite_eq_right ho,ite_eq_left he,card_insert_of_notMem (by simp),ih]

lemma alt_size (ap : Allowed p) (even : 2 ∣ period p) :
    2*size (labels altIdx p) = (period p:ℝ) := by
  rw [label_size ap,size]
  obtain ⟨n,h⟩ := even
  rw [h,count_alt]
  push_cast
  rfl

lemma label_one (ap : Allowed p) (hc : c 0) : 1 ≤ size (labels c p) := by
  have : 0 < (labels c p).card :=
    card_pos.mpr ⟨symbol p 0,mem_image_of_mem _ (mem_filter.mpr
      ⟨mem_range.mpr (finOrder ap).orderOf_pos,hc⟩)⟩
  unfold size
  exact_mod_cast this

end
end LocalLaw
