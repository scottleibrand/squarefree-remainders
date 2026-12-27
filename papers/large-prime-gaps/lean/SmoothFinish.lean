import SmoothBuild

namespace Protected.Plant
open Finset
open scoped Classical
noncomputable section

def result (y : ℕ) (v : ℝ) :=
  ∃ (F : Finset ℕ) (a : ℕ → ℕ) (H : ℕ), 0 < H ∧ Protected.Minimal F a ∧
    (∀ d ∈ F, d ∣ H) ∧ v = (Moment.leftOver id a F y H : ℝ) / H

def maximum (y : ℕ) := sSup {v | result y v}

lemma upper (y : ℕ) : BddAbove {v | result y v} := by
  refine ⟨1,fun v hv => ?_⟩
  obtain ⟨F,a,H,pos,_,_,rfl⟩ := hv
  have le : Moment.leftOver id a F y H ≤ H := (card_filter_le ..).trans_eq (card_range _)
  rw [div_le_iff₀ (by positivity : (0:ℝ) < H),one_mul]
  exact Nat.cast_le.mpr le

variable {y B q : ℕ} {T S : Finset ℕ} {a : ℕ → ℕ}

theorem finish (h : Block B T S a) (pr : q.Prime) (cop : q.Coprime B)
    (room : q ≤ T.card) (big : y ≤ q) :
    ∃ v, result y v ∧ (B:ℝ)⁻¹ ≤ v := by
  obtain ⟨F,b,moduli,sep,g⟩ := plant h pr cop ((card_range q).trans_le room)
  have c : Covers F b := by
    intro x
    by_contra! bad
    obtain ⟨u,_,miss⟩ := (g x).mp bad
    exact miss (u%q) (mem_range.mpr (Nat.mod_lt u pr.pos)) (by simp [Nat.ModEq])
  obtain ⟨R,sub,mn⟩ := minimal_part (fun _ hd => (moduli _ hd).1) c
  have H := Nat.mul_pos h.pos pr.pos
  refine ⟨_,⟨R,b,B*q,H,mn,fun d hd => (moduli d (sub hd)).2,rfl⟩,?_⟩
  have count : q ≤ Moment.leftOver id b R y (B*q) := by
    refine (card_range q).symm.le.trans ?_
    apply card_le_card_of_injOn (fun u => B*u)
    · intro u hu
      rw [mem_coe,mem_filter]
      refine ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hu) h.pos),?_⟩
      intro d hd sm hit
      have nd : ¬q ∣ d := by
        intro dv
        have hp : q ∈ d.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨pr,dv,(Nat.zero_lt_of_lt (mn.1 d hd)).ne'⟩
        exact (in_past.mp (sm hp)).1.not_ge big
      obtain ⟨hs,eq⟩ := sep d (sub hd) nd
      rw [eq] at hit
      exact (h.gap _).mpr (dvd_mul_right B u) d hs hit
    exact fun _ _ _ _ => Nat.eq_of_mul_eq_mul_left h.pos
  have pb := Nat.cast_pos (α:=ℝ) |>.mpr h.pos
  rw [le_div_iff₀ (Nat.cast_pos.mpr H),Nat.cast_mul,←mul_assoc,
    inv_mul_cancel₀ pb.ne',one_mul]
  exact Nat.cast_le.mpr count

theorem wrap {k : ℕ} (pr : q.Prime) (big : y ≤ q) (hi : q ≤ 2^k)
    (free' : ∀ i < k, P i < q) : ∃ v, result y v ∧ ((base k:ℝ))⁻¹ ≤ v := by
  obtain ⟨_,_,_,s,h⟩ := build k
  exact finish h pr (free pr free') (hi.trans_eq s.symm) big

#print axioms wrap
end
end Protected.Plant
