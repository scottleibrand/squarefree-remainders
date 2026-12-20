import LawTuples
import EarlyRate

/-! The first L legal failures for odd n, encoded as a bounded test of square residues. -/
namespace PairBound.Law
open Finset Real WeightedGap Correlation
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}

open Triple
variable {R j q r n n' a c i w l : ℕ} {S H : Finset ℕ}

open ShiftGap Early Filter
open scoped Topology
namespace Runs
variable {L M : ℕ} {ε γ : ℝ}

def cuts (L : ℕ) := insert 0 (insert 2 ((range L).image (fun i : ℕ => (2:ℕ)^(1+i))))
def rejected (L : ℕ) (s : Record) :=
  (2,0) ∉ s ∧ (2,2) ∉ s ∧ ∀ i < L, ∃ p > 2, (p,2^(1+i)%(p^2)) ∈ s
def score (L : ℕ) : Test := fun s => if rejected L s then 1 else 0
def forecast (L T : ℕ) := ideal 2 (mask 1 (cuts L)) (primes T) (score L)

lemma score_ok (L : ℕ) : Bounded (score L) 1 := by
  intro s
  unfold score
  split <;> norm_num

lemma member (ha : a ∈ H) :
    (p,a%(p^2)) ∈ emit 2 (mask 1 H) P n ↔ p ∈ P ∧ a ≡ n [MOD p^2] := by
  rw [emit,mem_image]
  constructor
  · rintro ⟨q,hq,e⟩
    obtain ⟨rfl,w⟩ := Prod.mk.inj e
    exact ⟨(mem_filter.mp hq).1,w.symm⟩
  rintro ⟨hp,e⟩
  exact ⟨p,mem_filter.mpr ⟨hp,mem_image.mpr ⟨a,ha,by rw [one_mul];exact e⟩⟩,
    Prod.ext rfl (Eq.symm e)⟩

lemma pow_cut (hi : i < L) : 2^(1+i) ∈ cuts L := by
  exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ (mem_range.mpr hi)))

lemma correct (tp : 2 ≤ T) (lo : 2^L < n) (nt : n ≤ T) :
    rejected L (emit 2 (mask 1 (cuts L)) (primes T) n) ↔ actual L n := by
  have e : (2,0) ∈ emit 2 (mask 1 (cuts L)) (primes T) n ↔ n%4 = 0 :=
    (member (p:=2) (n:=n) (P:=primes T) (show 0 ∈ cuts L by simp [cuts])).trans
      (by rw [and_iff_right (covers tp 2 Nat.prime_two le_rfl)];exact eq_comm)
  have d : (2,2) ∈ emit 2 (mask 1 (cuts L)) (primes T) n ↔ n%4 = 2 :=
    (member (p:=2) (n:=n) (P:=primes T) (show 2 ∈ cuts L by simp [cuts])).trans
      (by rw [and_iff_right (covers tp 2 Nat.prime_two le_rfl)];exact eq_comm)
  rw [rejected,e,d]
  constructor
  · rintro ⟨a,b,h⟩
    refine forces (pool_good T) ⟨Nat.odd_iff.mpr (by omega),fun i hi => ?_⟩ lo
    obtain ⟨p,gt,hp⟩ := h i hi
    obtain ⟨u,v⟩ := (member (pow_cut hi)).mp hp
    have pt := (mem_Icc.mp (mem_filter.mp u).1).2
    exact ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega),primes_ok T p u,gt⟩,v⟩
  intro h
  have odd := Nat.odd_iff.mp h.1
  refine ⟨by omega,by omega,fun i hi => ?_⟩
  obtain ⟨lt,sf⟩ := h.2 i hi
  obtain ⟨p,hp,hit,dv⟩ := primeWitness h.1 (by omega) lt sf
  have pt := (Nat.le_of_dvd (by omega : 0 < n-2^(1+i))
    ((dvd_pow_self p (by decide : 2 ≠ 0)).trans dv)).trans ((Nat.sub_le _ _).trans nt)
  exact ⟨p,hp.2,(member (pow_cut hi)).mpr ⟨covers le_rfl p hp.1 pt,hit⟩⟩

end Runs

end
end PairBound.Law
