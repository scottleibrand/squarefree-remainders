import AirySpectral

/-! A chronological interface to the spectral theorem. Step i supplies
both the law and the potential charged upon that arrival. -/
noncomputable section
open Real MeasureTheory Set Finset

namespace AiryODE.Jump
variable {X : Type*} [MeasurableSpace X] {ρ : Measure ℝ}
  {m : Model ρ X} {α A u v M h : ℝ}

variable (j : ℕ → Jump m α A u v M)

/-- Starting at index i with n steps left. -/
def path (h : ℝ) (f : ℝ → ℝ) (i : ℕ) : ℕ → ℝ → ℝ
  | 0 => f
  | n+1 => kernel (j i).μ m.val ((j i).d*h^3) (path h f (i+1) n)

def bill (i n : ℕ) :=
  ∑ k ∈ range n, energy (j (i+k)).a (j (i+k)).d

def back (i n k : ℕ) := j (i+(n-1-k))

theorem path_meas {f : ℝ → ℝ} (mf : Measurable f) (h : ℝ) (i n : ℕ) :
    Measurable (path j h f i n) := by
  induction n generalizing i with
  | zero => exact mf
  | succ n ih => exact kernel_meas m.meas _ (ih _)

theorem path_nn {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (h : ℝ) (i n : ℕ) (x : ℝ) :
    0 ≤ path j h f i n x := by
  induction n generalizing i x with
  | zero => exact hf _
  | succ n ih =>
    rw [path,kernel]
    by_cases hx : 0 ≤ x
    · rw [cut_right hx]
      apply integral_nonneg
      intro t
      simp only [Pi.zero_apply,arrival]
      refine mul_nonneg (exp_pos _).le ?_
      by_cases hy : 0 ≤ x+m.val t
      · rw [cut_right hy];exact ih _ _
      · rw [cut_left (lt_of_not_ge hy)]
    · rw [cut_left (lt_of_not_ge hx)]

theorem path_add (h : ℝ) (f : ℝ → ℝ) (i n k : ℕ) :
    path j h f i (n+k) = path j h (path j h f (i+n) k) i n := by
  induction n generalizing i with
  | zero => simp [path]
  | succ n ih =>
    rw [Nat.succ_add,path,ih,path,show i+1+n=i+n.succ by omega]

theorem bill_add (i n k : ℕ) :
    bill j i (n+k) = bill j i n + bill j (i+n) k := by
  simp only [bill,sum_range_add,add_assoc]

theorem back_bill (i n : ℕ) (H : ℝ) :
    exponent (back j i n) n H = bill j i n / H^2 := by
  rw [exponent,bill,← Finset.sum_range_reflect
    (fun k => energy (j (i+k)).a (j (i+k)).d) n]
  rfl

theorem back_tv (i n : ℕ) :
    tv (back j i n) n = tv (fun k => j (i+k)) n := by
  unfold tv
  conv_rhs => rw [← sum_range_reflect]
  apply sum_congr rfl
  intro k hk
  have := mem_range.mp hk
  simp only [back,show n-1-(k+1)=n-1-1-k by omega,show n-1-1-k+1=n-1-k by omega]
  exact abs_sub_comm _ _

theorem path_eval (ha : 0 < α) (hu : 0 < u) (h : ℝ) (f : ℝ → ℝ)
    (i n : ℕ) : path j h f i n =
      Entry.evaluate (fun k => (back j i n k).entry ha hu) h f n := by
  suffices ∀ (p : ℕ → Jump m α A u v M), (∀ k < n, p k = j (i+(n-1-k))) →
      path j h f i n = Entry.evaluate (fun k => (p k).entry ha hu) h f n from
    this _ (fun _ _ => rfl)
  induction n generalizing i with
  | zero => intros;rfl
  | succ n ih =>
    intro p hp
    have q : ∀ k < n, p k = j (i+1+(n-1-k)) := by
      intro k hk
      rw [hp k (by omega),show i+(n.succ-1-k)=i+1+(n-1-k) by omega]
    rw [path,Entry.evaluate,ih _ p q,hp n (by omega)]
    simp only [Nat.add_sub_cancel,Nat.sub_self,add_zero]
    rfl

def observe (h : ℝ) (i n : ℕ) (I J : Region) :=
  ∫ x in I.scaled h, path j h ((J.scaled h).indicator (fun _ => 1)) i n x ∂ρ

theorem observe_eq (ha : 0 < α) (hu : 0 < u) (h : ℝ) (i n : ℕ) (I J : Region) :
    observe j h i n I J =
      Entry.pairing (fun k => (back j i n k).entry ha hu) h n I J := by
  rw [observe,Entry.pairing,path_eval j ha hu]

#print axioms path_add
#print axioms back_bill
#print axioms back_tv
#print axioms observe_eq
end AiryODE.Jump

namespace AiryODE
variable {X : Type*} [MeasurableSpace X] {ρ : Measure ℝ}
  [ρ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ρ]
  {m : Model ρ X} {α A u v M τ T V h : ℝ}

theorem forward_spectral (m : Model ρ X) (ha : 0 < α) (haA : α ≤ A)
    (hu : 0 < u) (huv : u ≤ v) (hm : 0 ≤ M) (hv : 0 ≤ V)
    (I J : Region) (ht : 0 < τ) (hT : 0 ≤ T) :
    ∃ C H₀ : ℝ, 0 < C ∧ 0 < H₀ ∧
    ∀ {H : ℝ} (_ : 0 < H) (_ : H₀ ≤ H) (j : ℕ → Jump m α A u v M)
      (i n : ℕ), τ*H^2 ≤ n → n ≤ T*H^3 →
      Jump.tv (fun k => j (i+k)) n ≤ V →
      let B := Jump.observe j H⁻¹ i n I J
      let e := Jump.bill j i n/H^2
      H*exp (-C-e) ≤ B ∧ B ≤ H*exp (C-e) := by
  obtain ⟨C,N,hc,hn,q⟩ := spectral m ha haA hu huv hm hv I J ht hT
  refine ⟨C,N,hc,hn,?_⟩
  intro H hH hN j i n low high var
  obtain ⟨p,b⟩ := (q hH hN (Jump.back j i n) n high
    ((Jump.back_tv j i n).trans_le var)).2.2 low
  rw [← Jump.observe_eq] at p b
  rw [Jump.back_bill] at b
  obtain ⟨l,r⟩ := abs_le.mp b
  dsimp
  rw [← log_le_log_iff (by positivity) p,← log_le_log_iff p (by positivity),
    log_mul hH.ne' (exp_pos _).ne',log_mul hH.ne' (exp_pos _).ne',log_exp,log_exp]
  constructor <;> linarith

#print axioms forward_spectral
end AiryODE
