import AtomLoss

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

/-! The distribution on input residues at one common exponent period. -/

variable {c : ℕ → Prop}

def passesAt (S : Finset ℕ) (c : ℕ → Prop) (n i : ℕ) :=
  c i ∧ ∀ p ∈ S, symbol p i ≠ n % p^2

def score (B T : ℕ) (c : ℕ → Prop) (n : ℕ) :=
  portion T (passesAt (primes B) c n)

lemma score_eq (B T n : ℕ) : score B T allIdx n = model B T 1 n := by
  rw [model_eq,total,tuples_sum,pow_one,score,portion]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [tuples,sum_singleton]
  congr 1
  apply propext
  simp only [passesAt,allIdx,true_and,safe,shift_cons,shift_nil,add_zero]
  exact ⟨fun ok q pr o le => ok q (prime_mem.mpr ⟨⟨pr,o⟩,le⟩),
    fun ok q h => ok q (prime_mem.mp h).1.1 (prime_mem.mp h).1.2 (prime_mem.mp h).2⟩

lemma delete_p (hp : p ∈ primes B) {u : ℕ → ℕ} (sl : slice B p u)
    (c : ℕ → Prop) (T : ℕ) {x : ℕ} (hx : x ∈ range (p^2)) :
    let h := passesAt ((primes B).erase p) c (u 0)
    score B T c (u x) = portion T h - loss T p h x := by
  intro h
  have eq (i) : passesAt (primes B) c (u x) i ↔ h i ∧ symbol p i ≠ x := by
    constructor
    · rintro ⟨ok,r⟩
      refine ⟨⟨ok,fun q hq => ?_⟩,by simpa [sl.1 x hx] using r p hp⟩
      have v := mem_erase.mp hq
      exact (show (u x)%q^2 = (u 0)%q^2 from sl.2 q v.2 v.1 x) ▸ r q v.2
    rintro ⟨⟨ok,r⟩,ne⟩
    refine ⟨ok,fun q hq => ?_⟩
    by_cases cp : q = p
    · subst q; rwa [sl.1 x hx]
    rw [show (u x)%q^2 = (u 0)%q^2 from sl.2 q hq cp x]
    exact r q (mem_erase.mpr ⟨cp,hq⟩)
  rw [score,loss,portion,portion,portion,← sub_div,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [eq]
  by_cases hi : symbol p i = x <;> simp [hi,flag]

lemma div_period (hp : p ∈ primes B) (per : cycle B T) : period p ∣ T :=
  Orders.ord_iff.mpr (per.2 p (prime_mem.mp hp).1.1 (prime_mem.mp hp).1.2 (prime_mem.mp hp).2)

theorem score_cells (hp : p ∈ primes B) (pc : agrees c p) (hc : c 0)
    (per : cycle B T) : controls B p (labels c) (score B T c) := by
  intro u sl
  let h := passesAt ((primes B).erase p) c (u 0)
  have ap := (prime_mem.mp hp).1
  have imp : ∀ i, h i → c i := fun _ e => e.1
  have sub := label_sub ap c
  have eq (i) (hi : i ∈ range (p^2)) : score B T c (u i) =
      portion T h - loss T p h i := delete_p hp sl c T hi
  refine ⟨portion T h,sub,label_one ap hc,?_,?_,?_,?_⟩
  · intro i hi out
    rw [eq i hi,loss_zero ap pc imp out,sub_zero]
  · intro i hi
    rw [eq i (sub hi)]
    exact sub_le_self _ (loss_nn ..)
  · intro i hi
    rw [eq i (sub hi),sub_sub_cancel]
    have le : size (labels c p) ≤ (period p:ℝ) := by
      rw [label_size ap]
      exact (size_mono (filter_subset ..)).trans_eq (by simp [size])
    exact (mul_le_mul_of_nonneg_left le (loss_nn ..)).trans
      (loss_cap ap per.1 (div_period hp per) h i)
  refine (sum_congr rfl (g:=fun i => loss T p h i) ?_).trans (loss_sum ap pc imp T)
  intro i hi
  rw [eq i (sub hi),sub_sub_cancel]

end
end LocalLaw
