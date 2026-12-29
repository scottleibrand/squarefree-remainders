import Transport

noncomputable section
open MeasureTheory Set Filter Topology
namespace Peaks

def action (f : Pt → ℝ) (z : Pt) :=
  move f (0,0) z + move f (1,1) z + (move f (0,1) z + move f (1,0) z)
def raySum (f : Pt → ℝ) (z : Pt) (p : ℝ) :=
  ray f (0,0) z p + ray f (1,1) z p + (ray f (0,1) z p + ray f (1,0) z p)

lemma corners : ((0,0):Pt) ∈ square ∧ ((1,1):Pt) ∈ square ∧
    ((0,1):Pt) ∈ square ∧ ((1,0):Pt) ∈ square := by
  simp only [mem_square]; norm_num

variable {f g : Pt → ℝ}

lemma Board.add (h : Board f) (i : Board g) : Board (fun z => f z + g z) :=
  ⟨h.ct.add i.ct, fun z hz => by rw [h.off z hz,i.off z hz,add_zero]⟩

lemma Board.actionB (h : Board f) : Board (action f) :=
  ((h.moved corners.1).add (h.moved corners.2.1)).add
    ((h.moved corners.2.2.1).add (h.moved corners.2.2.2))

lemma intAdd {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (i : Integrable f μ) (j : Integrable g μ) : Integrable (fun z => f z + g z) μ := i.add j

lemma Board.action_mass (h : Board f) : (∫ z, action f z) = ∫ z, f z := by
  obtain ⟨a,b,c,d⟩ := corners
  have i := (h.moved a).integrable
  have j := (h.moved b).integrable
  have k := (h.moved c).integrable
  have l := (h.moved d).integrable
  unfold action
  rw [integral_add (intAdd i j) (intAdd k l),integral_add i j,integral_add k l,
    h.move_mass a,h.move_mass b,h.move_mass c,h.move_mass d]
  ring

lemma Board.action_int (h : Board f) (z : Pt) :
    action f z = ∫ p, raySum f z p ∂dp := by
  unfold action move raySum
  rw [integral_add (intAdd (h.rayInt _ z) (h.rayInt _ z)) (intAdd (h.rayInt _ z) (h.rayInt _ z)),
    integral_add (h.rayInt _ z) (h.rayInt _ z),integral_add (h.rayInt _ z) (h.rayInt _ z)]

lemma raySum_eq (F : ℝ → ℝ → ℝ) (x y p : ℝ) :
    raySum (fun z => F z.1 z.2) (x,y) p = branches F x y p := by
  simp only [raySum,ray,pull_coord,branches,mul_zero,mul_one,sub_zero,mul_add]

lemma action_fixed {F : ℝ → ℝ → ℝ} (h : Board (fun z => F z.1 z.2)) (w : fixed F) :
    action (fun z => F z.1 z.2) = fun z => F z.1 z.2 := by
  ext ⟨x,y⟩
  by_cases hz : (x,y) ∈ square
  · rw [mem_square] at hz
    rw [h.action_int]
    simp_rw [raySum_eq]
    exact w x hz.1 y hz.2
  exact (h.actionB.off _ hz).trans (h.off _ hz).symm

lemma action_lin (h : Board f) (i : Board g) (c : ℝ) :
    action (fun z => f z - c*g z) = fun z => action f z - c*action g z := by
  have mv (a z : Pt) : move (fun z => f z - c*g z) a z = move f a z - c*move g a z := by
    unfold move
    rw [← integral_const_mul,← integral_sub (h.rayInt a z) ((i.rayInt a z).const_mul c)]
    apply integral_congr_ae
    filter_upwards with p
    unfold ray
    ring
  ext z
  simp only [action,mv]
  ring

lemma action_abs (h : Board f) (w : action f = f) :
    action (fun z => |f z|) = fun z => |f z| := by
  have le (z : Pt) : |f z| ≤ action (fun x => |f x|) z := by
    conv_lhs => rw [← w]
    rw [h.action_int,h.abs.action_int]
    apply le_trans abs_integral_le_integral_abs
    have I (g : Pt → ℝ) (i : Board g) : Integrable (raySum g z) dp :=
      ((i.rayInt _ z).add (i.rayInt _ z)).add ((i.rayInt _ z).add (i.rayInt _ z))
    apply integral_mono_ae (I f h).abs (I _ h.abs)
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with p hp
    have e (a : Pt) : ray (fun x => |f x|) a z p = |ray f a z p| := by
      rw [ray,ray,abs_mul,abs_of_pos (sub_pos.mpr hp.2)]
    simp only [raySum,e]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
  have eq : (∫ z, action (fun x => |f x|) z - |f z|) = 0 := by
    rw [integral_sub h.abs.actionB.integrable h.abs.integrable,h.abs.action_mass,sub_self]
  have ae := (integral_eq_zero_iff_of_nonneg (fun z => sub_nonneg.mpr (le z))
    (h.abs.actionB.integrable.sub h.abs.integrable)).mp eq
  apply Measure.eq_of_ae_eq (μ:=volume) _ h.abs.actionB.ct h.abs.ct
  filter_upwards [ae] with z hz
  exact sub_eq_zero.mp hz

lemma propagate (h : Board f) (w : action f = f) (z : Pt) (hz : f z = 0)
    {p : ℝ} (hp : p ∈ unit) :
    f (pull (0,0) z p) = 0 ∧ f (pull (1,1) z p) = 0 ∧
    f (pull (0,1) z p) = 0 ∧ f (pull (1,0) z p) = 0 := by
  let g : Pt → ℝ := fun x => |f x|
  have u : action g z = 0 := by rw [show action g = g from action_abs h w]; simp [g,hz]
  have nn (a : Pt) (t : ℝ) (ht : t ∈ unit) : 0 ≤ ray g a z t :=
    mul_nonneg (sub_pos.mpr ht.2).le (abs_nonneg _)
  have pos (a : Pt) : 0 ≤ move g a z :=
    integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioo).mono (nn a))
  have go (a : Pt) (e : move g a z = 0) : f (pull a z p) = 0 := by
    have ae := (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioo).mono (nn a)) (h.abs.rayInt a z)).mp e
    have ct : ContinuousOn (ray g a z) unit := by
      apply continuousOn_of_forall_continuousAt
      intro t ht
      have hg : Continuous g := h.abs.ct
      have ne := (sub_pos.mpr ht.2).ne'
      unfold ray pull
      fun_prop
    have k := Measure.eqOn_of_ae_eq ae ct continuousOn_const
      (by rw [interior_Ioo]; exact subset_closure) hp
    exact abs_eq_zero.mp ((mul_eq_zero.mp k).resolve_left (sub_pos.mpr hp.2).ne')
  unfold action at u
  refine ⟨go _ ?_,go _ ?_,go _ ?_,go _ ?_⟩ <;>
    linarith [pos (0,0),pos (1,1),pos (0,1),pos (1,0)]

end Peaks
