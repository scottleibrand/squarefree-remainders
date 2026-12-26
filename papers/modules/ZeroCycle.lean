import ZeroPolicy

/-! A periodic frequency costs at most a single incomplete period. The choice can depend on all the retained residues. -/
namespace NoHit
open BinaryLayer hiding block
open Finset Representation Spread PowerStatement JointStatement ScreenStatement DyadicStatement
open ZeroStatement (miss)
open Filter
open DyadicLaw (avg)
open scoped Topology Classical
noncomputable section
variable {h k B C i j n t a r m T : ℕ} {s : Finset ℕ} {η δ : ℝ}
variable {f : ℕ → ℕ} {x y p : ℕ}

lemma unit (P : Prop) : 0 ≤ flag P ∧ flag P ≤ 1 := ⟨nn P,flag_le_one P⟩

lemma charge {g : ℕ → ℝ} {u : ℕ → ℕ} (C h : ℕ)
    (ok : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (per : ∀ x, g x = g (x%modulus C))
    (one : ∀ x y, u x ≡ u y [MOD modulus C] → x ≡ y [MOD modulus C]) :
    |block h (fun n => g (u n)) - avg (modulus C) g| ≤
      (modulus C:ℝ)/2^h := by
  have mp := modulus_pos C
  have a := DyadicEdge.in_avg (g:=g) mp (fun j _ => ok j)
  rw [block,div_sub' (by positivity : (2:ℝ)^h ≠ 0),abs_div,
    abs_of_pos (by positivity : 0 < (2:ℝ)^h)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← show ((2^h:ℕ):ℝ) = 2^h by push_cast; rfl]
  refine DyadicEdge.partial_sum mp a.1 a.2 (fun _ _ => ok _) ?_
  intro v fit
  rw [avg,mul_div_cancel₀ _ (show (modulus C:ℝ) ≠ 0 from Nat.cast_ne_zero.mpr mp.ne')]
  refine DyadicEdge.permute (u:=fun j => u (input h (v+j))) mp ?_ (fun _ _ => per _)
  intro i hi j hj eq
  have back (b : ℕ) (hb : b < modulus C) :
      input h (v+b) + 2*b = input h v := by
    rw [input,input,pow_succ,pow_succ];omega
  have z : 2*i ≡ 2*j [MOD modulus C] :=
    Nat.ModEq.add_left_cancel (one _ _ eq) (by rw [back i hi,back j hj])
  exact (Nat.ModEq.cancel_left_of_coprime (modulus_odd C).symm z).eq_of_lt_of_lt hi hj

lemma trip (B C x : ℕ) : flag (alarm B C x) =
    flag (alarm B C (x%modulus C)) := by
  rw [alarm,alarm,← same C]
  congr 1
  apply propext
  exact ⟨fun ⟨p,l,m,d⟩ => ⟨p,l,m,(Nat.dvd_mod_iff (PrimeLaw.divides m)).mpr d⟩,
    fun ⟨p,l,m,d⟩ => ⟨p,l,m,(Nat.dvd_mod_iff (PrimeLaw.divides m)).mp d⟩⟩

lemma alarm_avg (B C : ℕ) : avg (modulus C) (fun x => flag (alarm B C x)) =
    PrimeLawStatement.model C (PrimeLawStatement.alarm B) := by
  let M := PrimeLawStatement.period C
  let w (i : ℕ) := (i : ZMod M)
  have mp : Set.MapsTo w (range M) (univ : Finset (ZMod M)) := fun _ _ => mem_univ _
  have uniq : Set.InjOn w (range M) := fun i hi j hj e =>
    (ZMod.natCast_eq_natCast_iff i j M |>.mp e).eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)
  have ca : (univ : Finset (ZMod M)).card ≤ (range M).card := by simp [ZMod.card]
  rw [avg,← same C,PrimeLaw.as_tally,PrimeLaw.tally]
  congr 1
  refine sum_nbij w (fun _ h => mp h) uniq (surjOn_of_injOn_of_card_le _ mp uniq ca) ?_
  intro i _
  have eq : alarm B C i = PrimeLawStatement.alarm B (PrimeLaw.probe C (w i)) := by
    simp only [alarm,PrimeLawStatement.alarm,w,M,
      PrimeLaw.cast_probe (fun _ m => PrimeLaw.divides m)]
  rw [eq]
  rfl

lemma charge_alarm (le : B ≤ C) (h : ℕ) (f : ℕ → ℕ) :
    block h (fun n => flag (alarm B C (select B C f n))) ≤
      ZeroStatement.loss B + (modulus C:ℝ)/2^h := by
  have e := charge (u:=select B C f) (g:=fun x => flag (alarm B C x))
    C h (fun _ => unit _) (trip B C) (fun _ _ => inject le f)
  rw [alarm_avg,(PrimeLaw.finite_error le).1] at e
  have d := div_le_div_of_nonneg_right (PrimeLaw.floor C) (PrimeLaw.retain_pos B).le
  unfold ZeroStatement.loss
  linarith only [(abs_le.mp e).2,d]

#print axioms charge
#print axioms charge_alarm

end
end NoHit
