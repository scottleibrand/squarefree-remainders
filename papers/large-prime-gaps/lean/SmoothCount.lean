import SmoothTraverse

namespace Protected.Moment
open Finset
open scoped Classical
noncomputable section
variable {d a : ℕ → ℕ} {F : Finset ℕ} {n y H : ℕ}

def missed (d a : ℕ → ℕ) (F : Finset ℕ) (y u : ℕ) :=
  ∀ i ∈ F, (d i).primeFactors ⊆ past y → ¬u ≡ a i [MOD d i]

def leftOver (d a : ℕ → ℕ) (F : Finset ℕ) (y H : ℕ) :=
  ((range H).filter (missed d a F y)).card

def shift (a : ℕ → ℕ) (H t i : ℕ) := a i + (H-t)

lemma move {t i u : ℕ} (per : d i ∣ H) (ht : t < H) :
    u ≡ shift a H t i [MOD d i] ↔ u+t ≡ a i [MOD d i] := by
  have z : shift a H t i + t ≡ a i [MOD d i] := by
    rw [shift,Nat.add_assoc,Nat.sub_add_cancel ht.le]
    simpa using (Nat.modEq_zero_iff_dvd.mpr per).add_left (a i)
  exact ⟨fun h => (h.add_right t).trans z, fun h =>
    Nat.ModEq.add_right_cancel (Nat.ModEq.refl t) (h.trans z.symm)⟩

theorem column (per : ∀ i ∈ F, d i ∣ H) (u : ℕ) :
    ∑ t ∈ range H, flag (missed d a F y (u+t)) = leftOver d a F y H := by
  let f := fun t => flag (missed d a F y t)
  have cyc (t) : f (H+t) = f t := by
    have iff (i) (hi : i ∈ F) : H+t ≡ a i [MOD d i] ↔ t ≡ a i [MOD d i] := by
      have z : H+t ≡ t [MOD d i] := by
        simpa using (Nat.modEq_zero_iff_dvd.mpr (per i hi)).add_right t
      exact ⟨z.symm.trans,z.trans⟩
    have eq : missed d a F y (H+t) ↔ missed d a F y t :=
      ⟨fun g i hi hs h => g i hi hs ((iff i hi).mpr h),
       fun g i hi hs h => g i hi hs ((iff i hi).mp h)⟩
    simp only [f,eq]
  have h := sum_range_add f H u
  rw [Nat.add_comm H u,sum_range_add] at h
  simp only [cyc] at h
  have close : ∑ t ∈ range H, f t = leftOver d a F y H := by simp [f,flag,leftOver]
  rw [←close]
  change ∑ t ∈ range H, f (u+t) = _
  linarith

theorem average (size : ∀ i ∈ F, 1 < d i ∧ d i < n) (per : ∀ i ∈ F, d i ∣ H)
    (x : Point) :
    (leftOver d a F y H : ℝ) ≤ ∑ t ∈ range H, flag (gap d (shift a H t) F (past y) x) := by
  obtain ⟨u,hu⟩ := Nat.chineseRemainderOfFinset x (fun p => p^n) (past y)
    (fun p hp => pow_ne_zero _ (in_past.mp hp).2.ne_zero)
    (fun p hp q hq ne => ((Nat.coprime_primes (in_past.mp hp).2 (in_past.mp hq).2).mpr ne).pow n n)
  rw [←column per u]
  refine sum_le_sum fun t ht => flag_mono ?_
  intro g i hi sub w
  apply g i hi sub
  apply (move (per i hi) (mem_range.mp ht)).mp
  apply (match_iff (by have := size i hi; omega : d i ≠ 0)).mpr
  intro p hp
  exact (mod_down (val_lt (size i hi) p).le (hu p (sub hp))).trans (w p (sub hp))

theorem bound (size : ∀ i ∈ F, 1 < d i ∧ d i < n) (per : ∀ i ∈ F, d i ∣ H)
    {order : ℕ → ℕ} {C : ℕ → ℝ} (ge : y ≤ n)
    (caps : ∀ p ∈ past n \ past y, Allow d F p (C p) ∧ 0 < order p)
    (cover : ∀ t : ℕ, ∃ i ∈ F, t ≡ a i [MOD d i]) :
    (leftOver d a F y H : ℝ) ≤ H * expenses n y n order C := by
  obtain ⟨L,b,h⟩ := start n y
  have r := L.mono (average (a := a) (y := y) size per)
  have g : L.E (fun _ => (leftOver d a F y H:ℝ)) = leftOver d a F y H := by
    simpa only [mul_one,h] using L.scale (leftOver d a F y H) (fun _ => 1)
  rw [g,L.sum] at r
  refine r.trans ?_
  have eq : H * expenses n y n order C = ∑ _ ∈ range H, expenses n y n order C := by simp
  rw [eq]
  refine sum_le_sum fun t ht => cover_gap (a := shift a H t) size b ge caps ?_
  intro u
  obtain ⟨i,hi,f⟩ := cover (u+t)
  exact ⟨i,hi,(move (per i hi) (mem_range.mp ht)).mpr f⟩

#print axioms bound
end
end Protected.Moment
