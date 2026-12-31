import FineEarly
namespace TripleCount.Fine
open Real Filter Finset TripleEntropy
noncomputable section
variable {v w A : ℝ}

/-- Each end of the mesh trims ten log L from the available duration.
The leading price is paid on the shorter interval. -/
def cost (v : ℝ) (N : ℕ) := base v N + 20*(1-leadingCost v)*log (L N)

theorem path (hv : v ∈ Set.Ioo (1/log 3) 1) (eq : equation v = 0) (hw : 0 < w) :
    ∃ D : ℝ, ∀ᶠ N : ℕ in atTop, ∃ U : Tiles,
      log N * exp (-cost v N - D) ≤ ∑ n ∈ U, pathVolume N w n := by
  obtain ⟨C,mass⟩ := early hv eq
  obtain ⟨r,a,b,ρ,C',δ,H,hr,pa,pb,short,long,curv,hc,hd,lim,pre⟩ := toPrefix mass w hw
  obtain ⟨c,pc,D,pD,u⟩ := prefixGain hr pa pb short long curv hc hd
  refine ⟨C - log c,?_⟩
  filter_upwards [lim.eventually u,pre D pD 1 one_pos,logLimit.eventually (eventually_gt_atTop 0)]
    with N gain hu hn
  obtain ⟨U,z,ok,low⟩ := hu
  refine ⟨U,?_⟩
  have bound := sum_le_sum (fun n h' => gain N n w (z n) (ok n h'))
  rw [←mul_sum,←sum_mul] at bound
  apply le_of_mul_le_mul_left _ (exp_pos (-duration N))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right low pc.le).trans bound)
  rw [←exp_log hn,←exp_add,←exp_add,←exp_log pc,←exp_add,exp_le_exp,log_exp]
  unfold duration T cost start
  exact le_of_eq (by ring)

theorem cells (hv : v ∈ Set.Ioo (1/log 3) 1) (eq : equation v = 0) (ha : 1 < A) :
    ∃ D : ℝ, ∀ᶠ N : ℕ in atTop,
      ∃ a b r F, Mesh a b r (L N) ∧ (∀ I ∈ F, good a b A N (L N) I) ∧
        log N * exp (-cost v N - D) ≤ ∑ I ∈ F, volume a b I := by
  obtain ⟨D,h⟩ := path hv eq (add_pos (log_pos ha) one_pos)
  refine ⟨D + log (4*exp 1),?_⟩
  filter_upwards [h,lLimit.eventually (eventually_gt_atTop 0),
    logLimit.eventually (eventually_ge_atTop 0)] with N hn hl pn
  obtain ⟨U,hu⟩ := hn
  obtain ⟨G,g,c⟩ := volumeToCells hl ha U
  refine ⟨_,_,_,G,grid (L N),g,?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < 4*exp 1 by positivity)
  refine le_trans ?_ (hu.trans c)
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ pn
  rw [←exp_log (by positivity : 0 < 4*exp 1),←exp_add,exp_le_exp,log_exp]
  exact le_of_eq (by ring)
end
end TripleCount.Fine
#print axioms TripleCount.Fine.path
#print axioms TripleCount.Fine.cells
