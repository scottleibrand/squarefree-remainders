import Hughes.CertKernel
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases

/-! Finite prime covering problem of Tyler B. Hughes.
Strict covers forbid a prime from covering itself. The upper bound
allows self-coverage. All moduli are the odd primes at most y. -/
namespace Endpoint
open GoldbachResidueCoverings.Cert

def OddPrime (q : ℕ) := 3 ≤ q ∧ q.Prime

def Possible (strict : Bool) (y z : ℕ) : Prop :=
  ∃ a : ℕ → ℕ, ∀ p : ℕ, OddPrime p → p ≤ z →
    ∃ q, OddPrime q ∧ q ≤ y ∧ (strict = true → q ≠ p) ∧ p % q = a q % q

def Exact (y z : ℕ) := OddPrime z ∧
    ∀ strict : Bool, Possible strict y z ∧
      ∀ t : ℕ, OddPrime t → Possible strict y t → t ≤ z

def Fails (live qs : List ℕ) : Prop :=
  ∀ a, ¬ Compatible false live (qs.map fun q => (q, [])) a

theorem leaf {live qs : List ℕ} (tree : RefuteCert)
    (h : checkRefute false live (qs.map fun q => (q, [])) tree = true) :
    Fails live qs := fun _ => checkRefute_sound h

theorem branch {live qs : List ℕ} {q : ℕ} (pos : 0 < q)
    (h : ∀ r < q, Fails (live.filter fun p => p % q != r) qs) :
    Fails live (q :: qs) := by
  intro a ha
  apply h (a q % q) (Nat.mod_lt _ pos) a
  constructor
  · intro b B hb
    exact ha.1 b B (List.mem_cons_of_mem _ hb)
  · intro p hp
    obtain ⟨hp,hn⟩ := List.mem_filter.mp hp
    obtain ⟨b,B,hb,hc⟩ := ha.2 p hp
    rw [List.map_cons,List.mem_cons] at hb
    rcases hb with e|e
    · have eq : b = q := congrArg Prod.fst e
      subst b
      exact False.elim ((bne_iff_ne.mp hn) ((covers_eq_true _ _ _ _).mp hc).2)
    exact ⟨b,B,e,hc⟩

def primeCheck (x : ℕ) : Bool :=
  decide (3 ≤ x) && (List.range (x.sqrt+1)).all fun i => decide (i < 2 ∨ ¬ i ∣ x)

theorem primeCheck_iff (x : ℕ) : primeCheck x = true ↔ OddPrime x := by
  simp only [primeCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]
  refine ⟨fun h => ⟨h.1,Nat.prime_def_le_sqrt.mpr ⟨by omega,?_⟩⟩,fun h => ⟨h.1,?_⟩⟩
  · intro i hi he
    exact (h.2 i (by omega)).resolve_left (by omega)
  · intro i hi
    exact or_iff_not_imp_left.mpr (fun ge =>
      (Nat.prime_def_le_sqrt.mp h.2).2 i (by omega) (by omega))

def primes (t : ℕ) := (List.range (t+1)).filter primeCheck

theorem mem (x t : ℕ) : x ∈ primes t ↔ OddPrime x ∧ x ≤ t := by
  simp only [primes,List.mem_filter,List.mem_range,primeCheck_iff,Nat.lt_succ_iff,and_comm]

theorem close {y z t : ℕ} {ps qs : List ℕ} (qa : List (ℕ × ℕ))
    (zprime : primeCheck z = true) (_ht : z < t)
    (adj : (List.range t).all (fun p => !primeCheck p || decide (p ≤ z)) = true)
    (hp : primes t = ps) (hq : primes y = qs)
    (keys : qa.map Prod.fst = qs) (nodup : (qa.map Prod.fst).Nodup)
    (hit : checkWitness true qa (primes z) = true)
    (neg : Fails ps qs) : Exact y z := by
  refine ⟨(primeCheck_iff _).mp zprime, ?_⟩
  intro strict
  constructor
  · refine ⟨evalVec qa,?_⟩
    intro p h le
    obtain ⟨q,r,hqr,neq,eq⟩ := checkWitness_sound hit p ((mem _ _).mpr ⟨h,le⟩)
    have hq' : q ∈ primes y := by
      rw [hq,← keys]
      exact List.mem_map.mpr ⟨(q,r),hqr,rfl⟩
    have hq0 := (mem _ _).mp hq'
    refine ⟨q,hq0.1,hq0.2,fun _ => neq rfl,?_⟩
    rw [evalVec_eq_of_nodup nodup hqr,← eq,Nat.mod_mod]
  · rintro k hk ⟨a,cover⟩
    by_cases e : k < t
    · have ok := List.all_eq_true.mp adj k (List.mem_range.mpr e)
      simpa [(primeCheck_iff _).mpr hk] using ok
    exfalso
    apply neg a
    constructor
    · intro q B h
      obtain ⟨v,_,eq⟩ := List.mem_map.mp h
      have eb : B = [] := (congrArg Prod.snd eq).symm
      simp [eb]
    · intro p h
      rw [← hp] at h
      obtain ⟨h1,h2⟩ := (mem _ _).mp h
      obtain ⟨q,u,v,_,eq⟩ := cover p h1 (by omega)
      have em : q ∈ qs := hq ▸ (mem _ _).mpr ⟨u,v⟩
      exact ⟨q,[],List.mem_map.mpr ⟨q,em,rfl⟩,
        (covers_eq_true _ _ _ _).mpr ⟨by simp,eq⟩⟩

#print axioms close
end Endpoint
