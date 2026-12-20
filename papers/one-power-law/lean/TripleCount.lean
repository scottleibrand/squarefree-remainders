import TripleExtract
import PairLevels

/-! Count graphs without any precondition on the factorization or
leading coefficient of the denominator. -/
namespace PairBound.Triple
open Matrix Finset
open scoped Classical

variable {ι : Type} {S T : Finset ι} {x y : ι → ℤ}
  {d e U W R L Z H M k j i : ℕ} {m z : ℤ}
open Polynomial
variable {K : Type} [CommRing K]
variable {q : ℕ} {a b : ℤ} {F G : Coeff d}

def Constant (F : Coeff d) := ∃ a, ∀ t, val F t = a

lemma const_case (o : Observed q m z x y S) (ok : F ≠ 0 ∨ G ≠ 0)
    (l : ∀ i ∈ S, val G (x i) = val F (x i)*y i) (c : Constant F) :
    S.card ≤ d+2 := by
  obtain ⟨a,e⟩ := c
  by_cases nz : a ≠ 0
  · exact flat o nz (G:=G) (fun i hi => by rw [l i hi,e])
  have t : a = 0 := not_not.mp nz
  by_contra! many
  have zero : F = 0 := identically o.one (fun _ _ => (e _).trans t) (by omega)
  have zero' : G = 0 := identically o.one (fun i hi => by rw [l i hi,e,t,zero_mul]) (by omega)
  exact ok.elim (fun h => h zero) (fun h => h zero')

lemma level_size (o : Observed q m z x y S) (nc : ¬ Constant F) (t : ℤ)
    (lev : ∀ i ∈ S, val F (x i) = t) : S.card ≤ d := by
  by_contra! h
  exact nc ⟨t,constant_value o.one lev h⟩

lemma level_count (o : Observed q m z x y S) (nc : ¬ Constant F)
    {N : ℤ} (nn : N ≠ 0) (cp : N.natAbs.divisors.card ≤ R) (dv : ∀ i ∈ S, val F (x i) ∣ N) :
    S.card ≤ d*(2*R) := by
  have maps (i) (hi : i ∈ S) := onlist nn (dv i hi)
  apply (card_le_mul_card_image_of_maps_to (f:=fun i => val F (x i)) maps d ?_).trans
  · exact Nat.mul_le_mul_left _ ((signed_card _).trans (Nat.mul_le_mul_left 2 cp))
  intro t _
  exact level_size (o.sub (filter_subset ..)) nc t (fun _ h => (mem_filter.mp h).2)

def detBound (d H : ℕ) := (Size d).factorial*
  ((Size (d+1)).factorial*(H^(d+1+1))^(Size (d+1)))^(Size d)

def cap (d H R : ℕ) := ∀ e, e < d → tauCap (detBound e H) R

def bill (d R : ℕ) := (d+2)^2*(2*R)

lemma bill_big (d : ℕ) (rp : 0 < R) : d+2 ≤ bill d R :=
  (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Nat.le_mul_of_pos_right _ (by positivity))

theorem graph_count (o : Observed q m z x y S) (g : Graph x y S d) (hp : 0 < H) (rp : 0 < R)
    (b : ∀ i ∈ S, (x i).natAbs ≤ H ∧ (y i).natAbs ≤ H) (cp : cap d H R) :
    S.card ≤ bill d R := by
  induction d generalizing S with
  | zero =>
    obtain ⟨F,G,ok,l⟩ := g
    have c : Constant F := ⟨F 0,fun t => by simp [val]⟩
    exact (const_case o ok l c).trans (bill_big 0 rp)
  | succ d ih =>
    obtain ⟨F,G,ok,l,f,u⟩ := g.short hp b
    by_cases con : Constant F
    · exact (const_case o ok l con).trans (bill_big _ rp)
    by_cases zero : (syl F G).det = 0
    · let P (i) := val F (x i) = 0
      let A := S.filter P
      let B := S.filter (fun i => ¬P i)
      have sub : B ⊆ S := filter_subset ..
      have a : A.card ≤ d+1 := level_size (o.sub (filter_subset ..)) con 0
        (fun _ h => (mem_filter.mp h).2)
      have g' := descend zero (S:=B) (x:=x) (y:=y) (fun i hi => l i (sub hi))
        (fun _ h => (mem_filter.mp h).2)
      have h := ih (o.sub sub) g' (fun i hi => b i (sub hi)) (fun e he => cp e (by omega))
      rw [← card_filter_add_card_filter_not (s:=S) P]
      apply (Nat.add_le_add a h).trans
      unfold bill
      nlinarith [Nat.mul_le_mul_left (d+1) rp]
    have cost := cp d (by omega) _ (Int.natAbs_ne_zero.mpr zero) (small_syl f u)
    apply (level_count o con zero cost (fun i hi => divides (l i hi))).trans
    exact Nat.mul_le_mul_right _ (by nlinarith)

end PairBound.Triple
