import BufferMirror
import BufferStatement

/-! At the two ends we compare with the same finite set of forbidden
residues. The sign of the target changes. The sieve only needs to
supply an upper bound, so even very small fixed orders are covered. -/
namespace Buffer
open Finset BinaryLayer PowerStatement JointStatement Representation Spread
open JointCounts (orders order_mem forget)
open scoped Classical
noncomputable section
variable {h r n u b B k : ℕ}

def bound (B b h r k n : ℕ) : Prop :=
  (h-r)^r ≤ r.factorial * D k n ∧ r.factorial * D k n ≤ h^r ∧
  U k n ≤ D k n ∧
  (r.factorial:ℝ) * U k n ≤ total h r (safe B b)

lemma smaller (odd : Odd n) (k : ℕ) : U k n ≤ D k n := by
  rw [same,LayerStatement.wins_eq,possible odd]
  exact card_filter_le ..

lemma screened_orders (F : Finset (Finset ℕ)) (sub : F ⊆ layer h r)
    (ok : ∀ s ∈ F, test B b s) :
    (r.factorial:ℝ)*F.card ≤ total h r (safe B b) := by
  have contain : F.biUnion orders ⊆ (tuples h r).filter (safe B b) := by
    intro w hw
    obtain ⟨s,hs,p⟩ := mem_biUnion.mp hw
    have allw : w ∈ tuples h r := PlusRow.contained (Subset.refl (slots h)) r
      (mem_biUnion.mpr ⟨s,sub hs,p⟩)
    have nd := (order_mem.mp p).nodup_iff.mpr (nodup_toList _)
    have eq : shift w = value s := by
      rw [value,← forget p,List.sum_toFinset _ nd]
      rfl
    refine mem_filter.mpr ⟨allw,?_⟩
    rw [safe,eq]
    exact ok s hs
  have dis : (↑F : Set (Finset ℕ)).PairwiseDisjoint orders :=
    fun _ _ _ _ ne => disjoint_left.mpr fun _ x y => ne ((forget x).symm.trans (forget y))
  have ct : (F.biUnion orders).card = r.factorial * F.card := by
    rw [card_biUnion dis]
    calc
      _ = ∑ _ ∈ F, r.factorial := sum_congr rfl fun s hs => by
        rw [PlusRow.order_size,(layer_mem.mp (sub hs)).2]
      _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]
  rw [total,flag_sum,size,← Nat.cast_mul,Nat.cast_le]
  exact ct.ge.trans (card_le_card contain)

lemma start (hp : 0 < h) (odd : Odd n) (ht : H n = h)
    (congr : n ≡ b [MOD modulus B]) (r : ℕ) : bound B b h r r n := by
  have low : 2^h ≤ n := ht ▸ Nat.pow_log_le_self 2 odd.pos.ne'
  obtain ⟨a,c⟩ := JointCounts.size_bounds hp low r
  rw [← ht,← possible odd] at a c
  rw [ht] at a c
  refine ⟨a,c,smaller odd _,?_⟩
  rw [same,LayerStatement.wins_eq,ht]
  refine screened_orders _ (fun s hs => (mem_filter.mp (mem_filter.mp hs).1).1) ?_
  intro s hs p pr gt le hit
  have ok := (mem_filter.mp (sub_screened B h r n hs)).2
  exact ok p pr gt le (hit.trans (Nat.ModEq.of_dvd (divides ⟨pr,gt⟩ le) congr.symm))

lemma finish (lt : r+1 < h) (small : u ≤ 2^(h-r-1)) (form : n = 2^(h+1)+u)
    (odd : Odd n) (ht : H n = h+1) (dv : modulus B ∣ u+2+b) :
    bound B b h r (h-r) n := by
  obtain ⟨d,w⟩ := opposite lt small form odd ht
  have len : (h-r)^r ≤ h.descFactorial r :=
    (Nat.pow_le_pow_left (by omega : h-r ≤ h+1-r) _).trans (Nat.pow_sub_le_descFactorial ..)
  refine ⟨?_,?_,smaller odd _,?_⟩
  · rwa [d,← Nat.descFactorial_eq_factorial_mul_choose]
  · rw [d,← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow ..
  rw [w]
  refine screened_orders _ (fun s hs => (mem_filter.mp hs).1) ?_
  intro s hs p pr gt le hit
  have sf := (mem_filter.mp hs).2
  apply Nat.squarefree_iff_prime_squarefree.mp sf p pr
  rw [← sq]
  exact Nat.modEq_zero_iff_dvd.mp ((hit.add_left (u+2)).trans
    ((divides ⟨pr,gt⟩ le).trans dv).modEq_zero_nat)

#print axioms start
#print axioms finish
end
end Buffer
