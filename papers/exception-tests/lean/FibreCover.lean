import FibreTrim

/-! A union bound over trimmed, aligned residues. The factor 432 allows six shifts, modulus 36 and endpoint rounding. -/
namespace ShiftGap.Price.Fibre
open Finset Real Branch Filter Early PairBound Law.Far
open scoped Classical Topology
noncomputable section

variable {s t u Q A F : Finset ℕ} {n m X T L B q p j a b r d c i k : ℕ} {ε δ β C : ℝ} {S : ℕ → Prop}

lemma union {ι : Type} (O : Finset ι) (R : ι → ℕ → Prop) (g : ι → ℝ)
    (cov : ∀ n ∈ A, ∃ i ∈ O, R i n)
    (per : ∀ i ∈ O, ∀ B ⊆ A, (∀ n ∈ B, R i n) → (B.card:ℝ) ≤ g i) :
    (A.card:ℝ) ≤ ∑ i ∈ O, g i := by
  let f := fun i => A.filter (R i)
  have sub : A ⊆ O.biUnion f := by
    intro n hn
    obtain ⟨i,hi,h⟩ := cov n hn
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hn,h⟩⟩
  have b := (card_le_card sub).trans card_biUnion_le
  have e : (A.card:ℝ) ≤ ∑ i ∈ O, ((f i).card:ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast b
  exact e.trans (sum_le_sum fun i hi => per i hi _ (filter_subset ..)
    (fun _ h => (mem_filter.mp h).2))

lemma original_aux (hc : c.Coprime 36) (pr : Envelope.Good Q)
    (size : ∀ s ∈ menu T, s ⊆ Q → modulus s ≤ X)
    (hx : ∀ n ∈ A, n ≤ X) (small : ∀ n ∈ A, low (L+6) T Q n) :
    (A.card:ℝ) ≤ 432*(X:ℝ)*mass c L T := by
  rw [mass,Finset.mul_sum]
  apply union (menu T)
    (fun s n => s ⊆ Q ∧ ∃ i < 6, ∃ a ∈ G c L s, 2^(1+i)*a ≡ n [MOD modulus s])
    _ (fun n h => trim hc pr (small n h))
  intro s hs B ba ok
  have ps := (mem hs).1
  have value : (6:ℝ)*((G c L s).card*(2*X/(modulus s:ℝ))) =
      432*(X:ℝ)*((G c L s).card/M s) := by
    rw [M,Nat.cast_mul]
    norm_num
    ring
  rw [← value,show (6:ℝ)*((G c L s).card*(2*X/(modulus s:ℝ))) =
    ∑ _ ∈ range 6, ∑ _ ∈ G c L s, 2*X/(modulus s:ℝ) by simp]
  apply union (range 6) (fun i n => ∃ a ∈ G c L s, 2^(1+i)*a ≡ n [MOD modulus s]) _
    (fun n hn => by
      obtain ⟨_,i,hi,h⟩ := ok n hn
      exact ⟨i,mem_range.mpr hi,h⟩)
  intro i _ F fb hit
  apply union (G c L s) (fun a n => 2^(1+i)*a ≡ n [MOD modulus s]) _ hit
  intro a _ U uf same
  by_cases u : U.Nonempty
  · obtain ⟨b,hb⟩ := u
    have sub := (ok b (fb (uf hb))).1
    have l := size s hs sub
    apply classSize ps.1 (fun n hn => hx n (ba (fb (uf hn)))) _ l
    exact fun n hn m hm p hp => ((same n hn).symm.trans
      (same m hm)).of_dvd (dvd_prod_of_mem (fun q => q^2) hp)
  rw [not_nonempty_iff_eq_empty.mp u,card_empty,Nat.cast_zero]
  positivity

lemma original (hc : c.Coprime 36) (pr : Envelope.Good Q)
    (hx : ∀ n ∈ A, n ≤ D Q) (small : ∀ n ∈ A, low (L+6) T Q n) :
    (A.card:ℝ) ≤ 432*(D Q:ℝ)*mass c L T := by
  apply original_aux hc pr _ hx small
  intro s _ sub
  have v : P s ≤ P Q :=
    prod_le_prod_of_subset_of_one_le sub (fun q hq _ => (pr q hq).1.pos)
  rw [D,mod_eq,mod_eq]
  exact (Nat.pow_le_pow_left v 2).trans (Nat.le_mul_of_pos_left _ (by decide))

end
end ShiftGap.Price.Fibre
