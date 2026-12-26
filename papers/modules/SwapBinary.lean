import SwapCycle
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.ModEq

/-! On binary digits, choosing the two classes in disjoint blocks makes
the modular step respect every upper cutoff on the represented number. -/
namespace BinaryLayer
open Finset SwapCounts
open scoped Classical
noncomputable section
variable {H k q T n a b M : ℕ} {s : Finset ℕ}

def slots (H : ℕ) := Ioc 0 H
def layer (H k : ℕ) := powersetCard k (slots H)
def value (s : Finset ℕ) := ∑ e ∈ s, (2:ℕ)^e
def viable (H k n : ℕ) := (layer H k).filter fun s => value s < n

@[simp] lemma slots_card (H : ℕ) : (slots H).card = H := by simp [slots]
@[simp] lemma layer_card (H k : ℕ) : (layer H k).card = H.choose k := by simp [layer]
lemma layer_mem : s ∈ layer H k ↔ s ⊆ slots H ∧ s.card = k := mem_powersetCard
lemma slots_mem : a ∈ slots H ↔ 0 < a ∧ a ≤ H := mem_Ioc
lemma slots_mono (h : k ≤ H) : slots k ⊆ slots H :=
  fun _ e => slots_mem.mpr ⟨(slots_mem.mp e).1,(slots_mem.mp e).2.trans h⟩

def high (T q : ℕ) := (range q).image (fun i => T*(q+i)+1)
def low (T q : ℕ) := (range q).image (fun i => T*(i+1))

lemma size_high (tp : 0 < T) (q : ℕ) : (high T q).card = q := by
  rw [high,card_image_of_injective _ (show Function.Injective _ from ?_),card_range]
  intro i j e
  exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left tp (Nat.add_right_cancel e))

lemma size_low (tp : 0 < T) (q : ℕ) : (low T q).card = q := by
  rw [low,card_image_of_injective _ (show Function.Injective _ from ?_),card_range]
  intro i j e
  exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left tp e)

lemma high_bounds (tp : 0 < T) (ha : a ∈ high T q) :
    T*q < a ∧ a ≤ q*(2*T) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  have lt := Nat.mul_lt_mul_of_pos_left (mem_range.mp hi) tp
  rw [mul_add,show q*(2*T)=T*q+T*q by ring]
  omega

lemma low_bounds (tp : 0 < T) (hb : b ∈ low T q) : 0 < b ∧ b ≤ T*q := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
  exact ⟨by positivity,Nat.mul_le_mul_left _ (mem_range.mp hi)⟩

lemma subslots (tp : 0 < T) (h : q*(2*T) ≤ H) :
    high T q ⊆ slots H ∧ low T q ⊆ slots H := by
  constructor
  · intro a ha
    obtain ⟨lo,hi⟩ := high_bounds tp ha
    exact slots_mem.mpr ⟨by omega,hi.trans h⟩
  intro b hb
  obtain ⟨lo,hi⟩ := low_bounds tp hb
  rw [show q*(2*T)=T*q+T*q by ring] at h
  exact slots_mem.mpr ⟨lo,by omega⟩

lemma shift (ha : a ∈ s) (hb : b ∉ s) :
    value (change s a b) + 2^a = value s + 2^b := by
  have eq := add_sum_erase s (fun e => (2:ℕ)^e) ha
  unfold value change
  rw [sum_insert (fun h => hb (mem_of_mem_erase h))]
  omega

lemma viable_send (tp : 0 < T) (h : q*(2*T) ≤ H) (k n : ℕ) :
    sends (viable H k n) (viable H k n) (high T q) (low T q) := by
  intro s hs a ha sa b hb sb
  obtain ⟨ls,lt⟩ := mem_filter.mp hs
  refine mem_filter.mpr ⟨swap_mem ls sa ((subslots tp h).2 hb) sb,?_⟩
  have le := Nat.pow_le_pow_right (by decide : 0 < 2)
    ((low_bounds tp hb).2.trans (high_bounds tp ha).1.le)
  have e := shift sa sb
  omega

lemma exchange (per : 2^T ≡ 1 [MOD M]) (ha : a ∈ high T q) (sa : a ∈ s)
    (hb : b ∈ low T q) (sb : b ∉ s) :
    (value (change s a b) : ZMod M) = (value s : ZMod M) - 1 := by
  have e : ((value (change s a b):ℕ):ZMod M) + (2:ZMod M)^a =
      (value s:ZMod M) + (2:ZMod M)^b := by
    simpa using congrArg (fun x : ℕ => (x:ZMod M)) (shift sa sb)
  have p : (2 : ZMod M)^T=1 := by
    simpa using (ZMod.natCast_eq_natCast_iff ..).mpr per
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp hb
  rw [pow_succ,pow_mul,pow_mul,p,one_pow,one_pow,one_mul] at e
  rw [eq_sub_iff_add_eq]
  apply add_right_cancel (b:= (1:ZMod M))
  rwa [add_assoc,one_add_one_eq_two]

lemma block (tp : 0 < T) (large : 2*T ≤ H) :
    ∃ q, q*(2*T) ≤ H ∧ H ≤ (4*T)*q := by
  let q := H / (2*T)
  have qp : 1 ≤ q := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa)
  have small : H < (q+1)*(2*T) := (Nat.div_lt_iff_lt_mul (by positivity)).mp
    (Nat.lt_succ_self q)
  refine ⟨q,(Nat.le_div_iff_mul_le (by positivity)).mp (le_refl q),small.le.trans ?_⟩
  have eq : (4*T)*q = (q+q)*(2*T) := by ring
  rw [eq]
  exact Nat.mul_le_mul_right _ (by omega)

theorem modular [NeZero M] (tp : 0 < T) (per : 2^T ≡ 1 [MOD M]) {η : ℝ} (ep : 0 < η) :
    ∃ K : ℕ, 0 < K ∧ ∀ H k n : ℕ, K ≤ k → k+K ≤ H → ∀ P : ZMod M → Prop,
      |(((viable H k n).filter (fun s => P (value s))).card:ℝ) -
        (viable H k n).card * average P| ≤ η * H.choose k := by
  obtain ⟨K,kp,h⟩ := cycle_law M (show 0 < 4*T by omega) ep
  refine ⟨K+2*T,by omega,?_⟩
  intro H k n lo hi P
  obtain ⟨q,u,w⟩ := block tp (show 2*T ≤ H by omega)
  obtain ⟨a,b⟩ := subslots tp u
  have est := h (k:=k) (fun s => (value s:ZMod M)) P a b
    (by rw [slots_card,size_high tp];exact w) (by rw [slots_card,size_low tp];exact w)
    (by omega) (by rw [slots_card];omega) (filter_subset ..) (viable_send tp u k n)
    (fun _ _ _ ha sa _ hb sb => exchange per ha sa hb sb)
  simpa only [viable,layer,card_powersetCard,slots_card] using est

#print axioms modular
end
end BinaryLayer
