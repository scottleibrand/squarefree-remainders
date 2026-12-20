import FibreTransfer

namespace PairBound.Law.Link
open Finset Real WeightedGap Correlation Filter
open scoped Classical Topology
noncomputable section
open ShiftGap Early Runs Far
variable {P H : Finset ℕ} {p t z u c i j L X T n : ℕ} {D E : Record}

def high (P : Finset ℕ) := ∀ p ∈ P, 3 < p
def both (P : Finset ℕ) := P ∪ {3,2}
def pad (c L : ℕ) := insert (c%9) (insert (c%4) (insert 1 (cuts L)))
def A (c L : ℕ) := mask 1 (pad c L)
def B (L : ℕ) := mask 1 (cuts (L+6))

def admissible (c L : ℕ) (D : Record) :=
  (2,c%4) ∈ D ∧ (3,c%9) ∈ D ∧ ¬shown D 0 ∧ ∀ j ≤ L, shown D (2^j)
def pay (c L : ℕ) : Test := fun D => if admissible c L D then 1 else 0
def ready (u L : ℕ) (E : Record) :=
  ∀ j < L+6, shown E (2^(1+j)) ∨ 2^(1+j) ≡ u [MOD 9]
def slice (u L : ℕ) : Test := fun E => if ready u L E then 1 else 0
def ok (c L : ℕ) (D : Record) :=
  ¬shown D 0 ∧ ∀ j ≤ L, shown D (2^j) ∨ 2^j ≡ c [MOD 9]

lemma inpad (c : ℕ) (hj : j ≤ L) : 2^j ∈ pad c L := by
  cases j with
  | zero => simp [pad]
  | succ j =>
    rw [add_comm j 1]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (pow_cut (by omega))))

lemma pad0 (c L : ℕ) : 0 ∈ pad c L := by simp [pad,cuts]

lemma posIdeal {F : Test} (pr : Primes P) (nn : ∀ D, 0 ≤ F D) :
    0 ≤ ideal 2 (mask 1 H) P F := by
  induction P using induction_on_max generalizing F with
  | empty => rw [ideal_zero];exact nn _
  | insert p P top ih =>
    rw [full (pr p (mem_insert_self ..)) ((mask_valid 1 H pr).2 _ (mem_insert_self ..)) top]
    exact div_nonneg (sum_nonneg fun _ _ => ih (pr.sub (subset_insert ..)) (fun _ => nn _))
      (sq_nonneg _)

lemma pick {F : Test} (pr : Primes (insert p P)) (top : ∀ q ∈ P, q < p)
    (nn : ∀ D, 0 ≤ F D) (lt : t < p^2) :
    ideal 2 (mask 1 H) P (after F (draw (mask 1 H) p t D)) ≤
      (p:ℝ)^2*ideal 2 (mask 1 H) (insert p P) (after F D) := by
  have hp := (pr p (mem_insert_self ..)).pos
  rw [full (pr p (mem_insert_self ..)) ((mask_valid 1 H pr).2 _ (mem_insert_self ..)) top,
    mul_div_cancel₀ _ (by positivity : (p:ℝ)^2 ≠ 0)]
  simp_rw [joined]
  exact single_le_sum (f:=fun i => ideal 2 (mask 1 H) P (after F (draw (mask 1 H) p i D)))
    (fun _ _ => posIdeal (pr.sub (subset_insert ..)) (fun _ => nn _)) (mem_range.mpr lt)

lemma base (c L : ℕ) (hc : c.Coprime 36) (D : Record) (h : ok c L D) :
    (1:ℝ) ≤ 36*ideal 2 (A c L) (both ∅) (after (pay c L) D) := by
  have pr : Primes ({3,2} : Finset ℕ) := by
    intro p hp
    simp at hp
    rcases hp with rfl|rfl
    · exact Nat.prime_three
    · exact Nat.prime_two
  let W := draw (A c L) 3 (c%9) D
  let V := draw (A c L) 2 (c%4) W
  have good : pay c L V = 1 := by
    unfold pay
    refine ite_eq_left ?_
    have m3 : (3,c%9) ∈ W := by
      have v := mark (q:=3) (p:=3) (W:=D) (H:=pad c L)
        (mem_insert_self ..) (show c%9<3^2 by omega)
      rw [Nat.mod_eq_of_lt (show c%9<3^2 by omega)] at v
      exact v.mpr (.inr ⟨rfl,Nat.ModEq.refl _⟩)
    refine ⟨?_,?_,?_,?_⟩
    · have v := mark (q:=2) (p:=2) (W:=W) (H:=pad c L)
        (mem_insert_of_mem (mem_insert_self ..)) (show c%4<2^2 by omega)
      rw [Nat.mod_eq_of_lt (show c%4<2^2 by omega)] at v
      exact v.mpr (.inr ⟨rfl,Nat.ModEq.refl _⟩)
    · unfold V draw
      split <;> simp [m3]
    · unfold V W A
      rw [drawn (pad0 ..) (show c%4<2^2 by omega),drawn (pad0 ..) (show c%9<3^2 by omega)]
      simp only [Nat.ModEq]
      have h0 := h.1
      have hn : c%9 ≠ 0 := by
        intro he
        have v := hc.of_dvd_right (by decide : 9 ∣ 36)
        rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec,he] at v
        contradiction
      norm_num
      exact ⟨h0,Ne.symm hn⟩
    · intro j hj
      unfold V W A
      rw [drawn (inpad c hj) (show c%4<2^2 by omega),drawn (inpad c hj) (show c%9<3^2 by omega)]
      rcases h.2 j hj with hs|hs
      · exact .inl (.inl hs)
      exact .inl (.inr ⟨by decide,hs.trans (Nat.ModEq.symm (Nat.mod_mod ..))⟩)
  have nn (s) : 0 ≤ pay c L s := by unfold pay;split <;> norm_num
  have b := pick (H:=pad c L) (D:=D) (p:=3) (P:={2}) pr (by simp) nn (show c%9<3^2 by omega)
  have a := pick (H:=pad c L) (D:=W) (p:=2) (P:=∅)
    (by intro q hq; simp at hq; exact hq.symm ▸ Nat.prime_two)
    (by simp) nn (show c%4<2^2 by omega)
  rw [ideal_zero,after,union_empty] at a
  change pay c L V ≤ _ at a
  rw [good] at a
  rw [both,empty_union]
  unfold W A at a
  unfold A
  norm_num at a b
  linarith

end
end PairBound.Law.Link
