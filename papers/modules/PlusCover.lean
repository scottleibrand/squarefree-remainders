import PlusRow

/-! If a row has more than 5δ losses but no short product of primes
already hits many positions, its excess can be paid by the same
small-prime tree as in the subtraction proof. -/
namespace PlusRow
open Finset ShiftGap ShiftGap.Rankin ShiftGap.Branch PairBound PairBound.Triple.Scaled
open scoped Classical
noncomputable section
variable {B H z i j k n q : ℕ} {δ : ℝ} {A : Finset ℕ}

theorem crowded_count (s : Triple.Deck k j (2^j)) (size : ∀ n ∈ A, n ≤ (2^j)^(709*k))
    (lower : ∀ n ∈ A, 2^H < n) (bad : ∀ n ∈ A, crowded k j H n) :
    A.card ≤ (2^j)^(423*k+35)*(709*k) := by
  unfold crowded at bad
  choose! f lt ok using bad
  have maps (n) (hn : n ∈ A) : f n ∈ range (709*k) := mem_range.mpr (lt n hn)
  apply (card_le_mul_card_image_of_maps_to maps ((2^j)^(423*k+35)) ?_).trans_eq
  · rw [card_range]
  intro z hz
  let D := A.filter (fun n => f n = z)
  have lo (n) (hn : n ∈ D) : 2^H < n := lower _ (mem_filter.mp hn).1
  have inj : Set.InjOn (center H j z) ↑D := by
    intro n a m b eq
    have := lo n a
    have := lo m b
    unfold center at eq
    omega
  change D.card ≤ _
  rw [← card_image_of_injOn inj]
  apply burst s (mem_range.mp hz).le
  · intro x hx
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
    obtain ⟨m,e⟩ := mem_filter.mp hn
    exact (center_le (lo n hn) (e ▸ (ok n m).1)).trans (size n m)
  intro x hx
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
  obtain ⟨m,e⟩ := mem_filter.mp hn
  rw [← e]
  exact (ok n m).2

def light (B H n : ℕ) (δ : ℝ) :=
  ∀ s : Finset ℕ, (∀ q ∈ s, Allowed q) → (∀ q ∈ s, B < q) →
    P s < 2^H →
    (H:ℝ)*(1-3*δ) ≤ (untouched (reflected H) H n s).card + (s.card:ℝ)

def hit (B H n i : ℕ) :=
  ∃ q, Allowed q ∧ B < q ∧ obstructs (reflected H) n q i
def struck (B H n : ℕ) := (range H).filter (hit B H n)

def row (B : ℕ) (δ : ℝ) (n : ℕ) :=
  let H := Nat.log 2 n
  2^H < n ∧ light B H n δ ∧ 5*δ*H < ((struck B H n).card:ℝ)

lemma cover (B k j H n : ℕ) (s : Finset ℕ) :
    let I := untouched (reflected H) H n s
    let D := I.filter (needed (reflected H) (fun q => B < q) ((2^j)^(137*k)) n)
    I.card + (struck B H n).card ≤ H + D.card + (major k j H n).card := by
  intro I D
  have u : I ∪ struck B H n ⊆ range H := union_subset (filter_subset ..) (filter_subset ..)
  have t : I ∩ struck B H n ⊆ D ∪ major k j H n := by
    intro i hi
    obtain ⟨m,g⟩ := mem_inter.mp hi
    obtain ⟨r,q,pr,le,a⟩ := mem_filter.mp g
    rcases le_or_gt q ((2^j)^(137*k)) with lt|lt
    · exact mem_union_left _ (mem_filter.mpr ⟨m,q,lt,pr,le,a⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨r,q,pr.1,lt,a⟩)
  have v := (card_le_card t).trans (card_union_le ..)
  have c := card_le_card u
  rw [card_range] at c
  rw [← card_union_add_card_inter]
  omega

theorem plentiful (kp : 1 ≤ k) (dp : 0 < δ) (B : ℕ) :
    ∀ᶠ j : ℕ in Filter.atTop, ∀ H, j*(286*k) ≤ H → H ≤ j*(709*k) →
      ∀ n, Nat.log 2 n = H → row B δ n → ¬crowded k j H n →
       thick (reflected H) (fun q => B < q) H ((2^j)^(137*k)) ((2^j)^(286*k)) δ n := by
  let K := (298*k)*(709*k)
  have lim := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (Filter.eventually_gt_atTop ((K:ℝ)/(δ/4)))
  filter_upwards [Filter.eventually_gt_atTop 0,lim,list_cost (by omega : 2 ≤ 24*k) dp]
    with j jp enough small
  intro H lo hi n eq r no s hs sel tiny
  unfold row at r
  rw [eq] at r
  obtain ⟨top,l,many⟩ := r
  have cheap := small s (fun q hq => (hs q hq).1) (tiny.trans_le
    (Nat.pow_le_pow_right (by positivity : 0 < (2:ℕ)^j) (by omega)))
  have t : P s < 2^H := by
    rw [← pow_mul] at tiny
    exact tiny.trans_le (Nat.pow_le_pow_right (by decide) lo)
  have e := l s (fun q hq => (hs q hq).1) sel t
  let I := untouched (reflected H) H n s
  let D := I.filter (needed (reflected H) (fun q => B < q) ((2^j)^(137*k)) n)
  have c : (I.card:ℝ) + (struck B H n).card ≤ (H:ℝ)+D.card+K :=
    by exact_mod_cast (cover B k j H n s).trans (Nat.add_le_add_left (major_bound jp hi top no) _)
  have z : (K:ℝ) < (j:ℝ)*(δ/4) := (div_lt_iff₀ (by positivity)).mp enough
  have le : j ≤ H := (Nat.le_mul_of_pos_right _ (by omega : 0 < 286*k)).trans lo
  have u : (H:ℝ)*δ < D.card := by
    change _ ≤ (I.card:ℝ) + _ at e
    linarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr le) dp.le]
  have p : 0 < D.card := by
    exact_mod_cast (by positivity : 0 ≤ (H:ℝ)*δ).trans_lt u
  have cap : I.card ≤ H := (card_le_card (filter_subset ..)).trans_eq (card_range H)
  exact ⟨(card_pos.mp p).mono (filter_subset ..),
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cap) dp.le).trans u.le⟩

#print axioms crowded_count
#print axioms plentiful
end
end PlusRow
