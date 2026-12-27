import OddRunOdd
import OddRunParity

/-! Sharp bound with an arbitrary threshold on the number of rows
divisible by a given power of two. -/
namespace OddRun
open Finset
open scoped Classical
set_option maxHeartbeats 1600000
variable {Q R F K : Finset ℕ} {f : ℕ → Finset ℕ}
variable {p q r t k d i j x y b n a L N M : ℕ}
variable {ι : Type*} {S : Finset ι} {m b₀ : ι → ℕ} {w : ℕ}

lemma stretch (a n : ℕ) : width (n+a) ≤ 2^a * width n := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [← add_assoc,pow_succ',mul_assoc]
    exact (width_step _).2.trans (Nat.mul_le_mul_left _ ih)

lemma levels_zero (h : levels S m 0) : ∀ i ∈ S, ¬2 ∣ m i := by
  obtain ⟨j,w⟩ := h
  have : j=0 := by omega
  subst j
  intro i hi dv
  have s := card_pos.mpr
    (show (S.filter fun i => 2^(0+1) ∣ m i).Nonempty from
      ⟨i,mem_filter.mpr ⟨hi,by simpa using dv⟩⟩)
  omega

theorem initial (pos : ∀ i ∈ S, 0 < m i) (miss : avoids S m b₀ w)
    (money : S.card ≤ r) (binary : a ≤ r) (avail : levels S m a ∨ a=r) :
    ∃ j < 2^a*width (r-a), avoids S m b₀ j := by
  induction a generalizing S m b₀ w r with
  | zero =>
    have odd : ∀ i ∈ S, ¬2 ∣ m i := by
      rcases avail with h|h
      · exact levels_zero h
      intro i hi
      have := card_pos.mpr (show S.Nonempty from ⟨i,hi⟩)
      omega
    simpa using odd_start pos odd miss money
  | succ a ih =>
    by_cases e : ∃ i ∈ S, 2 ∣ m i
    · obtain ⟨y,good,i,hi,dv,ne⟩ := alternate miss e
      have smaller := (drops hi dv ne).2
      have next : levels (retained S m b₀ 2 (y%2))
          (fun i => reducePeriod 2 (m i)) a ∨ a=r-1 := by
        rcases avail with h|h
        · exact .inl (down h hi dv ne)
        exact .inr (by omega)
      obtain ⟨b',eq⟩ := pull_system S m b₀ (y%2) Nat.prime_two
      have z := (eq (y/2)).mpr (by rwa [Nat.mod_add_div])
      obtain ⟨j,hj,v⟩ := ih (r := r-1)
        (fun i h => reduce_pos (by decide) (pos i (retained_sub S m b₀ 2 (y%2) h))) z
        (by omega) (by omega) next
      refine ⟨y%2+2*j,block_room (Nat.mod_lt y (by decide : 0<2)) hj ?_,(eq j).mp v⟩
      rw [show r-1-a=r-(a+1) by omega,pow_succ',mul_assoc]
    push Not at e
    obtain ⟨j,wj,g⟩ := odd_start pos e miss money
    have z := stretch (a+1) (r-(a+1))
    rw [Nat.sub_add_cancel binary] at z
    exact ⟨j,wj.trans_le z,g⟩

lemma translate (pos : ∀ i ∈ S, 0 < m i) (miss : avoids S m b₀ w) (x : ℕ) :
    ∃ b' : ι → ℕ, (∃ y, avoids S m b' y) ∧ ∀ j, avoids S m b' j ↔ avoids S m b₀ (x+j) := by
  let P := ∏ i ∈ S, m i
  have ep : 0 < P := Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr (fun i hi => (pos i hi).ne'))
  have le : x ≤ x*P := Nat.le_mul_of_pos_right _ ep
  let t := x*P-x
  have eq (i) (hi : i ∈ S) : x+t ≡ 0 [MOD m i] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    rw [show x+t=x*P by unfold t; omega]
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem m hi) _
  let b' (i : ι) := b₀ i+t
  have both (j : ℕ) : avoids S m b' j ↔ avoids S m b₀ (x+j) := by
    have rel (i) (hi : i ∈ S) : x+b' i ≡ b₀ i [MOD m i] := by
      simpa [b',add_assoc,add_left_comm,add_comm] using (eq i hi).add_left (b₀ i)
    constructor
    · intro h i hi v
      exact h i hi (Nat.ModEq.add_left_cancel' _ (v.trans (rel i hi).symm))
    intro h i hi v
    exact h i hi ((v.add_left x).trans (rel i hi))
  refine ⟨b',⟨w+t,(both _).mpr ?_⟩,both⟩
  intro i hi v
  have z : x+(w+t) ≡ w [MOD m i] := by
    simpa [add_assoc,add_comm,add_left_comm] using (eq i hi).add_left w
  exact miss i hi (z.symm.trans v)

theorem mixed (pos : ∀ i ∈ S, 0 < m i) (miss : avoids S m b₀ w)
    (money : S.card ≤ r) (binary : a ≤ r) (avail : levels S m a ∨ a=r) (x : ℕ) :
    ∃ j < 2^a*width (r-a), avoids S m b₀ (x+j) := by
  obtain ⟨b',⟨y,ny⟩,eq⟩ := translate pos miss x
  obtain ⟨j,l,z⟩ := initial pos ny money binary avail
  exact ⟨j,l,(eq j).mp z⟩

theorem odd (pos : ∀ i ∈ S, 0 < m i) (od : ∀ i ∈ S, ¬2 ∣ m i) (miss : avoids S m b₀ w)
    (money : S.card ≤ r) (x : ℕ) : ∃ j < width r, avoids S m b₀ (x+j) := by
  obtain ⟨b',⟨y,ny⟩,eq⟩ := translate pos miss x
  obtain ⟨j,l,z⟩ := odd_start pos od ny money
  exact ⟨j,l,(eq j).mp z⟩

theorem unrestricted (pos : ∀ i ∈ S, 0 < m i) (miss : avoids S m b₀ w)
    (money : S.card ≤ r) (x : ℕ) : ∃ j < 2^r, avoids S m b₀ (x+j) := by
  simpa [width] using mixed pos miss money le_rfl (Or.inr rfl) x

#print axioms odd
#print axioms mixed
#print axioms unrestricted
end OddRun
