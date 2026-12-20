import FarTurn

/-! At n congruent to 1 modulo 4, exponent zero already fails. At residue 3 it needs an odd prime-square witness. -/
namespace PairBound.Law.Far
open Finset Real WeightedGap Correlation Filter
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}
variable {R j q r n n' a c i w l : ℕ} {S H : Finset ℕ}

open ShiftGap Early Runs
open scoped Topology
variable {L M : ℕ} {ε : ℝ} {D E : Record}


def shape (j b M L : ℕ) := j=1 ∧ b=1 ∧ M=L ∨ j=3 ∧ b=0 ∧ M=L+1
def omits (j n : ℕ) := n%4 = j ∧ UniversalFailure n
def rangeSet (L : ℕ) := insert 1 (insert 3 (cuts L))

lemma shape.info (h : shape j b M L) :
    j ∈ rangeSet L ∧ j < 4 ∧ 1 ≤ j ∧ (∀ i < M, 2^(b+i) ∈ rangeSet L) := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact ⟨by simp [rangeSet],by decide,by decide,
      fun i hi => mem_insert_of_mem (mem_insert_of_mem (pow_cut hi))⟩
  refine ⟨by simp [rangeSet],by decide,by decide,?_⟩
  rintro (_|i) lt
  · simp [rangeSet]
  rw [show 0+(i+1)=1+i by omega]
  exact mem_insert_of_mem (mem_insert_of_mem (pow_cut (by omega : i < L)))

lemma shape.model (h : shape j b M L) (tp : 2 ≤ T) :
    ideal 2 (mask 1 (rangeSet L)) (primes T) (oneClass j b M) = forecast M T / 2 := by
  obtain ⟨m,u,_,v⟩ := h.info
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact rotated tp m u v (c:=1) rfl (fun _ _ _ => Nat.coprime_one_left _)
  exact rotated tp m u v (c:=2) rfl (fun p hp gt => (coprime_two ⟨hp,gt⟩).pow_right 2)

lemma witness (nr : n%4 = j) (h : shape j b M L)
    (lt : 2^(b+i) < n) (no : UniversalFailure n) :
    ∃ q, Allowed q ∧ Hit q n (b+i) ∧ q^2 ∣ n-2^(b+i) := by
  have odd : Odd n := Nat.odd_iff.mpr (by unfold shape at h;omega)
  rcases eq_zero_or_pos (b+i) with eq|pos
  · have r : n%4=3 := by unfold shape at h;omega
    rw [eq]
    have v := no 0 (by rwa [eq] at lt)
    rw [Nat.squarefree_iff_prime_squarefree] at v
    push Not at v
    obtain ⟨p,pr,dv⟩ := v
    rw [← pow_two] at dv
    have ne : p ≠ 2 := by
      rintro rfl
      norm_num at dv
      omega
    have pl := pr.two_le
    exact ⟨p,⟨pr,by omega⟩,(Nat.modEq_iff_dvd' (by rw [eq] at lt;exact lt.le)).mpr dv,dv⟩
  exact primeWitness odd pos lt (no _ lt)

lemma class_correct (h : shape j b M L) (tp : 2 ≤ T)
    (lo : 2^L < n) (hi : n ≤ 2^(L+1)) (nt : n ≤ T) :
    oneClass j b M (emit 2 (mask 1 (rangeSet L)) (primes T) n) =
      if omits j n then 1 else 0 := by
  obtain ⟨jm,js,_,ps⟩ := h.info
  have jtest : (2,j) ∈ emit 2 (mask 1 (rangeSet L)) (primes T) n ↔ n%4 = j := by
    have w := member (p:=2) (n:=n) (P:=primes T) jm
    rw [and_iff_right (covers tp 2 Nat.prime_two le_rfl),Nat.ModEq,
      show (2:ℕ)^2=4 by decide,Nat.mod_eq_of_lt js] at w
    exact w.trans eq_comm
  have good (i : ℕ) (lt : i < M) : 2^(b+i) < n :=
    (Nat.pow_le_pow_right (by decide) (show b+i ≤ L by unfold shape at h;omega)).trans_lt lo
  unfold oneClass
  apply if_congr _ rfl rfl
  simp only [jtest]
  constructor
  · rintro ⟨r,w⟩
    refine ⟨r,fun e lt clean => ?_⟩
    have low := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp (lt.trans_le hi)
    by_cases eq : e < b
    · have g : n%4=1 ∧ e=0 := by unfold shape at h;omega
      rw [g.2,pow_zero] at clean
      exact Nat.squarefree_iff_prime_squarefree.mp clean 2 Nat.prime_two (by omega)
    obtain ⟨p,_,hit⟩ := w (e-b) (by unfold shape at h;omega)
    obtain ⟨hp,hv⟩ := (member (ps _ (by unfold shape at h;omega : e-b < M))).mp hit
    rw [Nat.add_sub_of_le (by omega : b ≤ e)] at hv
    have dv := (Nat.modEq_iff_dvd' lt.le).mp hv
    exact Nat.squarefree_iff_prime_squarefree.mp clean p (primes_ok T p hp) (by rwa [← pow_two])
  rintro ⟨r,no⟩
  refine ⟨r,fun i lt => ?_⟩
  obtain ⟨p,pr,hit,dv⟩ := witness r h (good i lt) no
  have pt := (Nat.le_of_dvd (Nat.sub_pos_of_lt (good i lt))
    ((dvd_pow_self p (by decide : 2 ≠ 0)).trans dv)).trans ((Nat.sub_le ..).trans nt)
  exact ⟨p,pr.2,(member (ps _ lt)).mpr ⟨covers le_rfl p pr.1 pt,hit⟩⟩

end
end PairBound.Law.Far
