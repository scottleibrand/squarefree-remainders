import LayerSieve

/-! The same bijection works for two remainder tests. The first is
squarefreeness. The second just discards remainders divisible by four. -/
namespace BinaryLayer
open Finset
open scoped Classical
noncomputable section
variable {k n m t : ℕ} {P : ℕ → Prop} {s : Finset ℕ}

def passes (P : ℕ → Prop) (k n : ℕ) :=
  (viable (Nat.log 2 n) k n).filter fun s => P (n-value s)
def pos (s : Finset ℕ) := ∀ i ∈ s, 0 < i
def compatible (P : ℕ → Prop) :=
  (∀ r, P r → ¬4 ∣ r) ∧ (∀ r : ℕ, Odd r → (P (2*r) ↔ P r))

lemma pass_mem : s ∈ passes P k n ↔ s.card = k ∧ pos s ∧ value s < n ∧ P (n-value s) := by
  rw [passes,mem_filter,viable,mem_filter,layer_mem]
  constructor
  · exact fun ⟨⟨⟨sub,c⟩,lt⟩,p⟩ => ⟨c,fun _ h => (slots_mem.mp (sub h)).1,lt,p⟩
  rintro ⟨c,h,lt,p⟩
  refine ⟨⟨⟨?_,c⟩,lt⟩,p⟩
  intro i hi
  have le : 2^i ≤ value s :=
    single_le_sum (f:=fun e : ℕ => (2:ℕ)^e) (fun _ _ => Nat.zero_le _) hi
  exact slots_mem.mpr ⟨h _ hi,Nat.le_log_of_pow_le (by decide) (le.trans lt.le)⟩

lemma square : compatible (fun r => Squarefree r) := by
  constructor
  · exact fun _ h => Nat.squarefree_iff_prime_squarefree.mp h 2 Nat.prime_two
  exact fun _ odd => ⟨fun h => (Nat.squarefree_mul_iff.mp h).2.2,fun h =>
    Nat.squarefree_mul_iff.mpr ⟨Nat.coprime_two_left.mpr odd,Nat.prime_two.squarefree,h⟩⟩

lemma possible : compatible (fun r => ¬4 ∣ r) := by
  refine ⟨fun _ h => h,fun r odd => ?_⟩
  rw [Nat.odd_iff] at odd
  omega

def lift (t : ℕ) (s : Finset ℕ) := s.image Nat.succ ∪ slots t
def down (s : Finset ℕ) := (s.erase 1).image Nat.pred
def unit (s : Finset ℕ) := if 1 ∈ s then 1 else 0

lemma unit_bound (s) : unit s ≤ 1 := by unfold unit;split <;> omega

lemma down_pos (h : pos s) : pos (down s) := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  obtain ⟨ne,js⟩ := mem_erase.mp hj
  have := h j js
  rw [Nat.pred_eq_sub_one]
  omega

lemma back (h : pos s) : lift (unit s) (down s) = s := by
  ext i
  simp only [lift,down,mem_union,mem_image,mem_erase,slots_mem,unit]
  constructor
  · rintro (⟨j,⟨x,⟨ne,hx⟩,rfl⟩,rfl⟩|⟨lo,hi⟩)
    · have := h x hx
      rwa [Nat.succ_pred_eq_of_pos this]
    split at hi
    · rwa [show i = 1 by omega]
    omega
  intro hi
  have p := h i hi
  by_cases e : i = 1
  · exact Or.inr ⟨p,by simp [e,show 1 ∈ s from e ▸ hi]⟩
  exact Or.inl ⟨i.pred,⟨i,⟨e,hi⟩,rfl⟩,Nat.succ_pred_eq_of_pos p⟩

lemma left (h : pos s) (small : t ≤ 1) : down (lift t s) = s := by
  ext i
  simp only [down,lift,mem_image,mem_erase,mem_union,slots_mem]
  constructor
  · rintro ⟨j,⟨ne,⟨a,ha,rfl⟩|⟨p,le⟩⟩,rfl⟩
    · exact ha
    omega
  intro hi
  exact ⟨i+1,⟨by have := h i hi;omega,Or.inl ⟨i,hi,rfl⟩⟩,rfl⟩

lemma lift_info (h : pos s) (small : t ≤ 1) :
    (lift t s).card = s.card+t ∧ pos (lift t s) ∧ value (lift t s) = 2*value s+2*t := by
  have dis : Disjoint (s.image Nat.succ) (slots t) := by
    apply disjoint_left.mpr
    intro i hi z
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    have := h a ha
    have := (slots_mem.mp z).2
    omega
  have val : value (slots t) = 2*t := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp small with rfl|rfl <;> decide +kernel
  unfold lift
  rw [card_union_of_disjoint dis,card_image_of_injective _ Nat.succ_injective,slots_card]
  refine ⟨rfl,?_,?_⟩
  · intro i hi
    rcases mem_union.mp hi with h|h
    · obtain ⟨a,_,rfl⟩ := mem_image.mp h
      omega
    exact (slots_mem.mp h).1
  rw [value,sum_union dis,sum_image Nat.succ_injective.injOn,← val]
  unfold value
  rw [mul_sum]
  exact congrArg (· + value (slots t)) (sum_congr rfl fun i _ => by rw [pow_succ,mul_comm])

lemma pos_even (h : pos s) : Even (value s) := by
  rw [even_iff_two_dvd]
  exact dvd_sum fun e he => dvd_pow_self _ (h e he).ne'

theorem parity (ok : compatible P) (odd : Odd m) (sm : t ≤ 1) (k : ℕ) :
    (passes P (k+t) (2*m+2*t)).card = (passes P k m).card := by
  have iff (s) (h : pos s) : lift t s ∈ passes P (k+t) (2*m+2*t) ↔ s ∈ passes P k m := by
    obtain ⟨len,ps,v⟩ := lift_info h sm
    rw [pass_mem,pass_mem,len,v,Nat.add_sub_add_right,← Nat.mul_sub]
    by_cases lt : value s < m
    · rw [ok.2 _ (Nat.Odd.sub_even lt.le odd (pos_even h))]
      simp [ps,h,lt]
    have nlt : ¬2*value s+2*t < 2*m+2*t := by omega
    simp [lt,nlt]
  have eq : passes P (k+t) (2*m+2*t) = (passes P k m).image (lift t) := by
    ext s
    rw [mem_image]
    constructor
    · intro w
      obtain ⟨_,ps,lt,r⟩ := pass_mem.mp w
      have no := ok.1 _ r
      have info := (lift_info (down_pos ps) (unit_bound s)).2.2
      rw [back ps] at info
      have ev := (even_iff_two_dvd.mp (pos_even (down_pos ps)))
      have uv := unit_bound s
      have := Nat.odd_iff.mp odd
      have e : t = unit s := by omega
      have z : lift t (down s) = s := by rw [e,back ps]
      exact ⟨down s,(iff _ (down_pos ps)).mp (z.symm ▸ w),z⟩
    rintro ⟨u,hu,rfl⟩
    exact (iff _ (pass_mem.mp hu).2.1).mpr hu
  rw [eq]
  exact card_image_of_injOn fun s hs u hu e =>
    (left (pass_mem.mp hs).2.1 sm).symm.trans
      ((congrArg down e).trans (left (pass_mem.mp hu).2.1 sm))

#print axioms parity
end
end BinaryLayer
