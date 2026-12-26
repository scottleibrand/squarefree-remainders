import EdgeStable

/-! Convolution and the final mixture both preserve any closed interval containing the lower-order periodic profile. -/
namespace EdgeLaw
open Finset Real Filter BinaryLayer Representation Spread PowerStatement JointStatement
open scoped Classical
noncomputable section
variable {h L k r n B T x y : ℕ} {δ η z : ℝ} {s t : Finset ℕ}

open EdgeStatement TerminalStatement

def holds (B T r : ℕ) (z e : ℝ) := ∀ a, Odd a → |model B T r a-z| ≤ e

lemma extra (cy : cycle B T) (ok : holds B T r z η) :
    holds B T (r+1) z η := by
  intro a ao
  let f (i : ℕ) := opposite B (2^(1+i))
  have ev (i : ℕ) : Even (f i) := by
    have t := Terminal.added B (2^(1+i))
    rw [pow_add,pow_one,mul_assoc] at t
    rw [Nat.even_iff]
    unfold f
    rw [pow_add,pow_one]; omega
  have tp : 0 < (T:ℝ) := by exact_mod_cast cy.1
  rw [model_step r B T a f (fun i _ => Terminal.zero _ _),div_sub' tp.ne',abs_div,
    abs_of_pos tp,div_le_iff₀ tp]
  have c (w : ℝ) : (T:ℝ)*w = ∑ _ ∈ range T, w := by
    rw [sum_const,card_range,nsmul_eq_mul]
  rw [c z,mul_comm η,c η,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ok _ (ao.add_even (ev i)))

lemma later (cy : cycle B T) (ok : holds B T r z η) (u : r ≤ k) :
    holds B T k z η := by
  induction k,u using Nat.le_induction with
  | base => exact ok
  | succ k _ ih => exact extra cy ih

lemma safe (cy : cycle B T) (ok : holds B T r z η) (odd : Odd n)
    (lo : r ≤ k) (hi : k+(r+1) ≤ H n) : |prediction B T k n - z| ≤ η := by
  rw [formula _ _ _ _ (by omega),estimate]
  split
  · exact later cy ok lo n odd
  exact mean (h:=H n) (k:=k) (r:=H n-k-1) (by omega)
    (Nat.pow_log_le_self 2 odd.pos.ne') (by omega) _ _
    (fun _ xs => later cy ok (by omega) _ (target_odd odd xs))

variable {R J : ℕ}
def limits (R : ℕ) := ∀ δ : ℝ, 0 < δ → ∃ A, Terminal.close A R δ
def laws (J : ℕ) := ∀ δ : ℝ, 0 < δ → ∃ A, few (err A J δ)

lemma from_limit (s : limits R) (ge : R ≤ r) (c : covers r z η) (dp : 0 < δ) :
    ∃ A, ∀ B ≥ A, ∀ T, cycle B T → holds B T r z (η+δ) := by
  obtain ⟨A,t⟩ := s δ dp
  refine ⟨A,fun B b T cy a o => ?_⟩
  exact (abs_sub_le _ _ _).trans ((add_le_add (t B b T cy r ge a o)
    (c a o)).trans_eq (add_comm ..))

lemma monotone (s : limits R) (ge : R ≤ r) (c : covers r z η) (le : r ≤ k) :
    covers k z η := by
  intro a odd
  by_contra! gt
  let δ := (|limitModel k a-z|-η)/3
  have dp : 0 < δ := by unfold δ;linarith only [gt]
  obtain ⟨A,u⟩ := s δ dp
  obtain ⟨M,v⟩ := from_limit s ge c dp
  let B := max A M
  have p := u B (le_max_left ..) _ (common_cycle B) k (ge.trans le) a odd
  have q := later (common_cycle B) (v B (le_max_right ..) _ (common_cycle B)) le a odd
  rw [abs_sub_comm] at p
  have d := (abs_sub_le _ _ _).trans (add_le_add p q)
  unfold δ at d
  linarith only [d,gt]

theorem inclusion (s : limits R) (v : laws J) (ge : R ≤ r) (jp : J ≤ r)
    (c : covers r z η) : interval r (r+1) z η := by
  intro δ dp
  have ep : 0 < δ/2 := by positivity
  obtain ⟨P,a⟩ := from_limit s ge c ep
  obtain ⟨Q,b⟩ := v _ ep
  let B := max P Q
  refine PowerCounts.combine (N:=0) b b ?_
  rintro n _ ⟨o,k,kp,hi,miss⟩
  refine Or.inl ⟨o,B,le_max_right ..,_,common_cycle B,k,by omega,by omega,?_⟩
  rcases miss with low|bad
  · exact Or.inl low
  have t := safe (common_cycle B) (a B (le_max_left ..) _ (common_cycle B)) o kp hi
  right
  by_contra! low
  have e := (abs_sub_le _ _ _).trans (add_le_add low t)
  linarith only [bad,e]

#print axioms extra
#print axioms safe
#print axioms monotone
#print axioms inclusion
end
end EdgeLaw
