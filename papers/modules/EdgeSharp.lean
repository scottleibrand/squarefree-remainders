import EdgeLift
import EdgeWitness

/-! Sharpness at each end. Pointwise approximation on the model side and power-saving sparsity on the count side suffice. -/
namespace EdgeLaw
open Finset Real Filter BinaryLayer Representation Spread PowerStatement JointStatement
open scoped Classical
noncomputable section
variable {h L k r n B T x y : ℕ} {δ η z : ℝ} {s t : Finset ℕ}

open EdgeStatement
variable {g : ℕ → ℕ} {R J : ℕ}

theorem necessary (s : limits R) (v : laws J) (ge : R ≤ r) (jp : J ≤ r)
    (bounds : ∀ h, 2*r+1 ≤ h → r ≤ g h ∧ g h+(r+1) ≤ h)
    (hit : ∀ b, Odd b → ∀ B T N, many (realizes B T r b N g))
    (c : edge g z η) : covers r z η := by
  intro b bo
  by_contra! gt
  let δ := (|limitModel r b-z|-η)/4
  have dp : 0 < δ := by unfold δ;linarith only [gt]
  obtain ⟨P,a⟩ := s δ dp
  obtain ⟨Q,f⟩ := v δ dp
  let B := max P Q
  let T := (modulus B).totient
  have cy : cycle B T := common_cycle B
  let F n := Odd n ∧ EdgeStatement.fails (g (H n)) n z (η+δ)
  have union : few (fun n => err Q J δ n ∨ F n) :=
    PowerCounts.combine (N:=0) f (c δ dp) (fun _ _ h => h)
  obtain ⟨n,⟨odd,large,same⟩,good⟩ := avoid (hit b bo B T (2*r+1)) union
  obtain ⟨l,u⟩ := bounds (H n) large
  have p : |fraction (g (H n)) n - prediction B T (g (H n)) n| ≤ δ :=
    le_of_not_gt fun h => good (Or.inl
      ⟨odd,B,le_max_right ..,T,cy,g (H n),by omega,by omega,Or.inr h⟩)
  have q : |fraction (g (H n)) n - z| ≤ η+δ :=
    le_of_not_gt fun h => good (Or.inr ⟨odd,Or.inr h⟩)
  have t := a B (le_max_left ..) T cy r ge b bo
  rw [same,abs_le] at p
  rw [abs_le] at t q
  have h : |limitModel r b-z| ≤ η+3*δ := by
    rw [abs_le]
    constructor <;> linarith only [p,q,t]
  unfold δ at h
  linarith only [h,gt]

theorem equivalences : EdgeStatement.equality := by
  obtain ⟨R,rp,s,_⟩ := refined
  obtain ⟨J,_,v⟩ := odds
  refine ⟨max R J,by omega,fun r a z e => ?_⟩
  have gr : R ≤ r := by omega
  have gj : J ≤ r := by omega
  have i := inclusion (η:=e) (z:=z) s v gr gj
  have low (h : ℕ) (l : 2*r+1 ≤ h) : r ≤ (fun _ : ℕ => r) h ∧ r+(r+1) ≤ h :=
    ⟨le_rfl,by omega⟩
  have top (h : ℕ) (l : 2*r+1 ≤ h) : r ≤ h-(r+1) ∧ h-(r+1)+(r+1) ≤ h := by omega
  have lower : covers r z e ↔ edge (fun _ => r) z e :=
    ⟨fun t => from_band (i t) _ low,necessary s v gr gj low
      (fun _ bo B T N => at_start bo B T r N)⟩
  have upper : covers r z e ↔ edge (fun h => h-(r+1)) z e :=
    ⟨fun t => from_band (i t) _ top,necessary s v gr gj top
      (fun _ bo B T N => at_end bo B T r N)⟩
  exact ⟨lower,upper,⟨i,fun t => lower.mpr (from_band t _ low)⟩,
    ⟨fun t => lift_segment (i t),fun t => lower.mpr (reduce t)⟩,
    fun _ le t => monotone s gr t le⟩

#print axioms necessary
#print axioms equivalences
end
end EdgeLaw
