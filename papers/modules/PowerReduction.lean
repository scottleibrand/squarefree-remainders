import AllMultipleLift

/-! Every valid list at an even input descends to a unique list at an odd input.
The forward maps occur in AllMultipleLift. No asymptotic hypotheses are used. -/

namespace PowerCounts
open MultipleQuestion AllMultipleQuestion
variable {k n m : ℕ} {w u : List ℕ}

private lemma lower (high : ∀ e ∈ w, 1 < e) :
    ∃ u, raiseAll u = w ∧ ∀ i ∈ u, 0 < i := by
  refine ⟨w.map Nat.pred,?_,?_⟩
  · unfold raiseAll
    rw [List.map_map]
    conv => rhs; rw [← List.map_id w]
    exact List.map_congr_left fun e he => by
      have := high e he
      simp only [Function.comp_apply,id_eq,Nat.pred_eq_sub_one]
      omega
  intro i hi
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
  have := high e he
  rw [Nat.pred_eq_sub_one]
  omega

private lemma unscale (pos : ∀ i ∈ u, 0 < i)
    (h : valid k (2*m) (raiseAll u)) : valid k m u := by
  obtain ⟨len,ord,_,lt,sq⟩ := h
  rw [doubled] at lt sq
  rw [← Nat.mul_sub] at sq
  exact ⟨by simpa [raiseAll] using len,
    (List.pairwise_map.mp ord).imp (fun a => Nat.lt_of_succ_lt_succ a),
    pos,by omega,(Nat.squarefree_mul_iff.mp sq).2.2⟩

private lemma split_one (h : valid k n w) (one : 1 ∈ w) :
    ∃ u, w = u ++ [1] ∧ ∀ i ∈ u, 1 < i := by
  obtain ⟨u,t,rfl⟩ := List.append_of_mem one
  obtain ⟨_,ord,cross⟩ := List.pairwise_append.mp h.2.1
  cases t with
  | nil => exact ⟨u,rfl,fun i hi => cross i hi 1 (by simp)⟩
  | cons j t =>
    have a : 1 > j := (List.pairwise_cons.mp ord).1 j (by simp)
    have b := h.2.2.1 j (by simp)
    omega

lemma omit_one (odd : Odd m) (h : valid k (2*m) w) : 1 ∉ w := by
  intro one
  obtain ⟨u,rfl,high⟩ := split_one h one
  have dv : 4 ∣ value u := sum_dvd (d:=2) high
  have eq : value (u ++ [1]) = value u + 2 := by simp [value]
  have := Nat.odd_iff.mp odd
  exact Nat.squarefree_iff_prime_squarefree.mp h.2.2.2.2 2 Nat.prime_two (by omega)

theorem twice (odd : Odd m) :
    valid k (2*m) w ↔ ∃ u, valid k m u ∧ raiseAll u = w := by
  refine ⟨fun h => ?_,by rintro ⟨u,h,rfl⟩; exact scaled odd h⟩
  have high (e) (he : e ∈ w) : 1 < e := by
    have := h.2.2.1 e he
    have ne : e ≠ 1 := by rintro rfl; exact omit_one odd h he
    omega
  obtain ⟨u,rfl,pos⟩ := lower high
  exact ⟨u,unscale pos h,rfl⟩

theorem twice_add_two (odd : Odd m) :
    valid (k+1) (2*m+2) w ↔ ∃ u, valid k m u ∧ attach u = w := by
  refine ⟨fun h => ?_,by rintro ⟨u,h,rfl⟩; exact attached odd h⟩
  have := Nat.odd_iff.mp odd
  obtain ⟨t,rfl,high⟩ := split_one h (forced (by omega) h)
  obtain ⟨u,rfl,pos⟩ := lower high
  refine ⟨u,unscale pos ?_,rfl⟩
  obtain ⟨len,ord,positive,lt,sq⟩ := h
  have eq : value (raiseAll u ++ [1]) = value (raiseAll u) + 2 := by simp [value]
  rw [eq,Nat.add_sub_add_right] at sq
  exact ⟨by simpa using len,(List.pairwise_append.mp ord).1,
    fun e he => positive e (List.mem_append_left _ he),by omega,sq⟩

def core (n : ℕ) := if Odd n then n else if 4 ∣ n then n/2-1 else n/2

theorem cases_core (hn : 0 < n) : Odd (core n) ∧
    (n = core n ∧ ¬4 ∣ n ∨ n = 2*core n ∧ ¬4 ∣ n ∨ n = 2*core n+2 ∧ 4 ∣ n) := by
  unfold core
  simp only [Nat.odd_iff]
  split_ifs <;> omega

#print axioms twice
#print axioms twice_add_two
end PowerCounts
