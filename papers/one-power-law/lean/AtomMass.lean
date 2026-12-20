import AtomEndpoint

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

lemma mass_freq (z : ℝ) : mass z ↔
    ∃ c : ℝ, 0 < c ∧ ∀ η : ℝ, 0 < η → ∀ N : ℕ, ∃ X ≥ N, 0 < X ∧
      c ≤ Branch.freq X (cluster z η) := by
  have e (η : ℝ) (X : ℕ) : Branch.count X (cluster z η) =
      ((Ioc 0 X).filter (fun n => Odd n ∧ |actual 1 n-z| ≤ η)).card := by
    unfold Branch.count
    congr 1
    ext
    simp [cluster]
  constructor
  · rintro ⟨c,cp,h⟩
    refine ⟨c,cp,?_⟩
    intro η ep N
    obtain ⟨X,l,p,u⟩ := h η ep N
    exact ⟨X,l,p,by rw [Branch.freq,e,le_div_iff₀ (by positivity)];exact u⟩
  rintro ⟨c,cp,h⟩
  refine ⟨c,cp,?_⟩
  intro η ep N
  obtain ⟨X,l,p,u⟩ := h η ep N
  rw [Branch.freq,e,le_div_iff₀ (by positivity)] at u
  exact ⟨X,l,p,u⟩

lemma mass_lower (lim : Tendsto (Branch.rate Obstruction) atTop (𝓝 v)) (vp : 0 < v) :
    mass 0 := by
  apply (mass_freq 0).mpr
  refine ⟨v/2,half_pos vp,?_⟩
  intro η ep N
  obtain ⟨X,⟨ge,xp⟩,h⟩ := (((eventually_ge_atTop N).and
    (eventually_gt_atTop 0)).and (lim.eventually (lt_mem_nhds
      (show v/2 < v by linarith)))).exists
  refine ⟨X,ge,xp,le_trans (show v/2 ≤ Branch.rate Obstruction X from h.le) ?_⟩
  apply Branch.freq_mono
  rintro n _ ⟨o,ob⟩
  exact ⟨o,by simpa [zero_obstruction ob] using ep.le⟩

lemma mass_upper (lim : Tendsto (Branch.rate Obstruction) atTop (𝓝 v))
    (m : mass 0) : 0 < v := by
  obtain ⟨c,cp,h⟩ := (mass_freq 0).mp m
  obtain ⟨η,yp,g⟩ := few_boundary (show 0 < c/3 by positivity)
  obtain ⟨N,w⟩ := eventually_atTop.mp (g.and
    (lim.eventually (gt_mem_nhds (show v < v + c/3 by linarith))))
  obtain ⟨X,ge,_,lo⟩ := h η yp N
  have big : c ≤ smallRate η X := by
    rw [small_eq]
    exact lo.trans (Branch.freq_mono (fun n _ a => ⟨a.1,by
      simpa using (abs_le.mp a.2).2⟩))
  have bd := (w X ge).1 _ yp.le le_rfl
  have hi : Branch.rate Obstruction X < v+c/3 := (w X ge).2
  linarith

theorem all_masses (lim : Tendsto (Branch.rate Obstruction) atTop (𝓝 v))
    (z : ℝ) : mass z ↔ z = 0 ∧ 0 < v := by
  constructor
  · intro m
    have nn : 0 ≤ z := by
      by_contra! neg
      obtain ⟨c,cp,h⟩ := (mass_freq z).mp m
      obtain ⟨X,_,_,x⟩ := h (-z/2) (by linarith) 0
      have e : Branch.freq X (cluster z (-z/2)) = 0 := by
        refine (Branch.freq_congr (G:=fun _ => False) ?_).trans (Branch.freq_false X)
        intro n _
        exact ⟨fun a => by linarith only [neg,(count_range 1 n).1,(abs_le.mp a.2).2],False.elim⟩
      linarith
    have eq := le_antisymm (le_of_not_gt fun h => unconditional.1 z h m) nn
    exact ⟨eq,mass_upper lim (eq ▸ m)⟩
  rintro ⟨rfl,p⟩
  exact mass_lower lim p

end
end LocalLaw
