import SmoothPlant

namespace Protected.Plant
open Finset
open scoped Classical
noncomputable section
variable {B p : ℕ} {T S : Finset ℕ} {a : ℕ → ℕ}

lemma twice (h : Block B T S a) (pr : p.Prime) (cop : p.Coprime B) :
    ∃ T' : Finset ℕ, T'.card = 2*T.card ∧ ∀ t ∈ T', t ∣ B*p := by
  refine ⟨T ∪ T.image (p * ·), ?_, ?_⟩
  · have dis : Disjoint T (T.image (p * ·)) := by
      refine disjoint_left.mpr fun t ht hu => ?_
      obtain ⟨u,_,rfl⟩ := mem_image.mp hu
      exact pr.coprime_iff_not_dvd.mp cop ((dvd_mul_right ..).trans (h.tokens _ ht))
    rw [card_union_of_disjoint dis,card_image_of_injective _ (fun _ _ => Nat.eq_of_mul_eq_mul_left pr.pos),two_mul]
  intro t ht
  rcases mem_union.mp ht with u|v
  · exact (h.tokens t u).trans (dvd_mul_right ..)
  obtain ⟨w,hw,rfl⟩ := mem_image.mp v
  rw [mul_comm B]
  exact Nat.mul_dvd_mul_left p (h.tokens w hw)

lemma avoid_nonzero (pr : p.Prime) (u : ℕ) :
    (∀ i ∈ (range p).erase 0, ¬ u ≡ i [MOD p]) ↔ p ∣ u := by
  constructor
  · intro f
    apply Nat.dvd_of_mod_eq_zero
    by_contra ng
    have lt := Nat.mod_lt u pr.pos
    exact f (u%p) (mem_erase.mpr ⟨ng,mem_range.mpr lt⟩)
      (by simp [Nat.ModEq])
  intro dv i hi e
  obtain ⟨ne,h⟩ := mem_erase.mp hi
  unfold Nat.ModEq at e
  rw [Nat.mod_eq_zero_of_dvd dv,Nat.mod_eq_of_lt (mem_range.mp h)] at e
  exact ne e.symm

theorem grow (h : Block B T S a) (pr : p.Prime) (cop : p.Coprime B)
    (room : p-1 ≤ T.card) :
    ∃ T' S' a', T'.card = 2*T.card ∧ Block (B*p) T' S' a' := by
  have enough : ((range p).erase 0).card ≤ T.card := by
    rw [card_erase_of_mem (mem_range.mpr pr.pos),card_range]
    exact room
  obtain ⟨R,b,moduli,_,g⟩ := plant h pr cop enough
  obtain ⟨T',eq,valid⟩ := twice h pr cop
  refine ⟨T',R,b,eq,Nat.mul_pos h.pos pr.pos,valid,moduli,fun x => ?_⟩
  rw [g]
  constructor
  · rintro ⟨u,rfl,good⟩
    exact Nat.mul_dvd_mul_left B ((avoid_nonzero pr u).mp good)
  rintro ⟨u,rfl⟩
  exact ⟨p*u,mul_assoc ..,(avoid_nonzero pr _).mpr (dvd_mul_right ..)⟩

lemma minimal_part (pos : ∀ d ∈ S, 1 < d) (h : Covers S a) :
    ∃ R ⊆ S, Protected.Minimal R a := by
  let A := S.powerset.filter fun s => Covers s a
  have mem : S ∈ A := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h⟩
  obtain ⟨R,r,low⟩ := exists_min_image A Finset.card ⟨S,mem⟩
  have sub := mem_powerset.mp (mem_filter.mp r).1
  refine ⟨R,sub,fun d hd => pos d (sub hd),(mem_filter.mp r).2,fun X x c => ?_⟩
  exact (card_lt_card x).not_ge (low X (mem_filter.mpr ⟨mem_powerset.mpr
    (Subset.trans x.1 sub),c⟩))

#print axioms grow
#print axioms minimal_part
end
end Protected.Plant
