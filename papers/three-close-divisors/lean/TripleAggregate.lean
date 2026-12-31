import TripleWindowMass
namespace TripleCount
open Real Filter Finset TripleEntropy
noncomputable section

def WindowBound (v β cost : ℝ) : Prop :=
  ∃ (B C δ W c : ℝ) (H : ℕ → ℝ),
    0 < B ∧ 0 ≤ C ∧ 0 < δ ∧ 0 < c ∧ Tendsto H atTop atTop ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∃ U : Tiles, c*√(T N) ≤ U.card ∧
      ∀ n ∈ U, windowMass N n v B C δ W (H N) β cost ε

lemma countWidth {B c ε : ℝ} (pb : 0 < B) (pc : 0 < c) (pe : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ S : ℝ, c*√(T N) ≤ S →
      0 < S ∧ ∀ n : ℕ, (n:ℝ) ≤ B*T N → 2*√(n:ℝ) ≤ S*exp (ε*L N) := by
  filter_upwards [tLimit.eventually (eventually_gt_atTop 0),
    lLimit.eventually (eventually_ge_atTop (2*√B/(c*ε)))] with N pt large
  intro S sc
  refine ⟨lt_of_lt_of_le (by positivity) sc,?_⟩
  intro n hn
  have k : 2*√B ≤ c*exp (ε*L N) := by
    linarith only [(div_le_iff₀ (mul_pos pc pe)).mp large,pc,
      mul_le_mul_of_nonneg_left (add_one_le_exp (ε*L N)) pc.le]
  calc
    _ ≤ 2*√(B*T N) := by gcongr
    _ = 2*√B*√(T N) := by rw [sqrt_mul pb.le,mul_assoc]
    _ ≤ c*exp (ε*L N)*√(T N) := mul_le_mul_of_nonneg_right k (sqrt_nonneg _)
    _ ≤ _ := by rw [mul_right_comm];exact mul_le_mul_of_nonneg_right sc (exp_pos _).le

/-- The square-root number of disjoint counts cancels the terminal local
probability. Only the initial cost 5/6 and the tilt refund remain. -/
theorem windowEarly {v β cost : ℝ} (hv : v ∈ Set.Ioo (1/log 3) 1)
    (h : WindowBound v β cost) : Early (price β cost (polynomial v)) L := by
  obtain ⟨B,C,δ,W,c,H,pb,hc,pd,pc,lim,h⟩ := h
  refine ⟨v,B,C,δ,W,H,hv,pb,hc,pd,lim,?_⟩
  have g := gp0
  have vp : 0 < v := lt_trans (by positivity : 0 < 1/log 3) hv.1
  intro ε he
  have pe : 0 < ε/3 := by positivity
  filter_upwards [h _ pe,countWidth pb pc pe,lim.eventually (eventually_gt_atTop 0)]
    with N hN width ph
  obtain ⟨U,card,ok⟩ := hN
  obtain ⟨ps,wide⟩ := width _ card
  refine ⟨U,fun _ => exp (-price β cost (polynomial v) N - 3*(ε/3)*L N) / U.card,?_,?_⟩
  · intro n hn
    have nT : (n:ℝ) ≤ B*T N := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,z,_⟩ := ok n hn
      exact z
    exact oneCount vp pd ph (ok n hn) ps (wide _ nT)
  · rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ ps.ne',show 3*(ε/3) = ε by ring]

theorem windowLower {v β cost : ℝ} (hv : v ∈ Set.Ioo (1/log 3) 1)
    (h : WindowBound v β cost) : Lower (price β cost (polynomial v)) L :=
  lowerFromEarly (windowEarly hv h) lLimit (Eventually.of_forall fun _ => le_rfl)

theorem windowPower {v β cost : ℝ} (hv : v ∈ Set.Ioo (1/log 3) 1)
    (h : WindowBound v β cost) (u : Upper (price β cost (polynomial v)) L) :
    Band exceptions (fun N => log N - price β cost (polynomial v) N) L :=
  earlyPower (windowEarly hv h) u

end
end TripleCount
#print axioms TripleCount.windowLower
#print axioms TripleCount.windowPower
