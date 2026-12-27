import BoxPlace
import BoxLaw

namespace Protected
open Finset
open scoped Classical
noncomputable section

def Reads (A : Axis) (p n : ℕ) (D : Law ℕ) : Prop :=
  D.E (fun _ => 1) = 1 ∧ D.prob (clean A p n) = 1 ∧
    ∀ k ≤ n, ∀ a, D.prob (fun v => v ≡ a [MOD p^k]) ≤ mass p A k

def extend (D : Law ℕ) (A : Axis) (p n : ℕ) :=
  D.bind (fun x => (Law.uniform (allowed A p n)).map (append p n x))

lemma avg_cap {u : ℕ} {S : Finset ℕ} {P : ℕ → Prop} (f : ℕ → ℕ)
    (h : ∀ a ∈ S, P (f a) → a = u) :
    ((Law.uniform S).map f).prob P ≤ (S.card:ℝ)⁻¹ := by
  have one : (S.filter fun a => P (f a)).card ≤ 1 := by
    refine card_le_one.mpr (fun i hi j hj => ?_)
    obtain ⟨a,b⟩ := mem_filter.mp hi
    obtain ⟨c,d⟩ := mem_filter.mp hj
    exact (h i a b).trans (h j c d).symm
  simp only [Law.prob,Law.map,Law.uniform,flag,sum_boole]
  exact mul_le_of_le_one_right (by positivity) (by exact_mod_cast one)

lemma extend_one {A : Axis} {p n : ℕ} {D : Law ℕ} (ha : Legal A p) (hd : Reads A p n D) :
    (extend D A p n).E (fun _ => 1) = 1 := by
  have e (x) : ((Law.uniform (allowed A p n)).map (append p n x)).E (fun _ => 1) = 1 :=
    Law.uniform_one (allowed_nonempty ha n)
  change D.E (fun x => ((Law.uniform (allowed A p n)).map (append p n x)).E (fun _ => 1)) = _
  simp only [e,hd.1]

lemma extend_clean {A : Axis} {p n : ℕ} {D : Law ℕ} (ha : Legal A p) (hd : Reads A p n D) :
    (extend D A p n).prob (clean A p (n+1)) = 1 := by
  apply le_antisymm
  · exact ((extend D A p n).mono (fun _ => flag_le _)).trans_eq (extend_one ha hd)
  rw [←hd.2.1]
  apply D.mono
  intro x
  change flag (clean A p n x) ≤
    ((allowed A p n).card:ℝ)⁻¹ * ∑ i ∈ allowed A p n, flag (clean A p (n+1) (append p n x i))
  by_cases g : clean A p n x
  · have z (i) (hi : i ∈ allowed A p n) :=
      flag_yes (paste_clean hi g)
    rw [flag_yes g,sum_congr rfl z]
    exact (Law.uniform_one (allowed_nonempty ha n)).symm.le
  rw [flag_no g]
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => flag_nonneg _)

lemma extend_old {A : Axis} {p n k : ℕ} {D : Law ℕ} (ha : Legal A p) (hd : Reads A p n D)
    (hk : k ≤ n) (a : ℕ) :
    (extend D A p n).prob (fun v => v ≡ a [MOD p^k]) ≤ mass p A k := by
  refine le_trans ?_ (hd.2.2 k hk a)
  apply D.mono
  intro x
  let U := Law.uniform (allowed A p n)
  change U.E (fun i => flag (append p n x i ≡ a [MOD p^k])) ≤ flag (x ≡ a [MOD p^k])
  have z (i) : (append p n x i ≡ a [MOD p^k]) ↔ (x ≡ a [MOD p^k]) := by
    have g := mod_down hk (paste_mod p n x i)
    exact ⟨fun t => g.symm.trans t,fun t => g.trans t⟩
  simp_rw [z]
  rw [show (fun _ : ℕ => flag (x ≡ a [MOD p^k])) =
    fun _ : ℕ => flag (x ≡ a [MOD p^k]) * 1 by simp, U.scale]
  exact le_of_eq (by rw [show U.E (fun _ => 1) = 1 from Law.uniform_one (allowed_nonempty ha n),mul_one])

lemma extend_new {A : Axis} {p n : ℕ} {D : Law ℕ} (ha : Legal A p) (hd : Reads A p n D)
    (a : ℕ) : (extend D A p n).prob (fun v => v ≡ a [MOD p^(n+1)]) ≤ mass p A (n+1) := by
  rw [mass_succ,mul_comm,←allowed_card ha]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hd.2.2 n le_rfl a) (by positivity))
  unfold Law.prob
  rw [←D.scale]
  apply D.mono
  intro x
  let P (v : ℕ) := v ≡ a [MOD p^(n+1)]
  let f := append p n x
  change (((Law.uniform (allowed A p n)).map f).prob P) ≤ _ * flag (x ≡ a [MOD p^n])
  by_cases g : x ≡ a [MOD p^n]
  · rw [flag_yes g,mul_one]
    apply avg_cap (u := digit p n a)
    intro i hi h
    rw [← digit_eq (Nat.lt_succ_self n) h]
    exact (paste_digit (mem_range.mp (mem_sdiff.mp hi).1)).symm
  have z (i) : ¬P (f i) := fun hi =>
    g ((paste_mod p n x i).symm.trans (mod_down (Nat.le_succ n) hi))
  rw [flag_no g,mul_zero]
  simp only [Law.prob,Law.map,flag_no (z _),Law.zero,le_refl]

theorem axis_law {p : ℕ} {A : Axis} (ha : Legal A p) (n : ℕ) : ∃ D, Reads A p n D := by
  induction n with
  | zero =>
    exact ⟨Law.point 0,rfl,flag_yes (by simp [clean]),fun k hk _ => by
      rw [show k = 0 by omega,mass_zero]
      exact flag_le _⟩
  | succ n ih =>
    obtain ⟨D,hd⟩ := ih
    refine ⟨extend D A p n,extend_one ha hd,extend_clean ha hd,fun k hk a => ?_⟩
    rcases eq_or_lt_of_le hk with rfl|h
    · exact extend_new ha hd a
    exact extend_old ha hd (by omega) a

#print axioms axis_law
end
end Protected
