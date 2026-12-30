import Base
noncomputable section
open Finset
namespace Two
variable {I H : Type} [Fintype I] [Fintype H] [DecidableEq H] {q : ℕ}
variable (s : System I H q)
set_option linter.unusedSectionVars false

def flip : System I H q where
  x := s.y
  y := s.x
  sx := s.sy
  sy := s.sx
  own := fun i h => by rw [add_comm];exact s.own i h
  hit := fun i j n => by
    obtain ⟨h,v⟩ := s.hit j i n.symm
    exact ⟨h,by rwa [add_comm]⟩

theorem touch {i j : I} {a b : H} (ne : a ≠ b) (c : central s i a b)
    (n : i ≠ j) :
    (s.x j a < s.x i a ∧ 0 < s.y j a ∧ 0 < s.x j b) ∨
    (s.x j b < s.x i b ∧ 0 < s.y j b ∧ 0 < s.x j a) := by
  obtain ⟨r,t,rt,h1,h2,h3,h4,l1,_⟩ := cross s n
  have hr := pair _ (s.sx i) ne c.1 c.2.2.1 r h1
  have ht := pair _ (s.sy i) ne c.2.1 c.2.2.2 t h4
  rcases hr with rfl|rfl <;> rcases ht with rfl|rfl <;> first | contradiction | left;exact ⟨l1,h2,h3⟩ | right;exact ⟨l1,h2,h3⟩

def zero (a : H) := univ.filter fun i => s.x i a = 0
def edge (a b : H) := univ.filter fun i => 0 < s.x i a ∧ 0 < s.y i a ∧ 0 < s.x i b ∧ s.y i b = 0

theorem zero_le {a b : H} (ne : a ≠ b) {i : I} (c : central s i a b) :
    (zero s a).card ≤ 2 := by
  classical
  have pos (j) (m : j ∈ zero s a) : s.x j a = 0 ∧ 0 < s.y j a ∧ 0 < s.x j b := by
    have z := (mem_filter.mp m).2
    have ij : i ≠ j := by intro e; subst j;exact c.1.ne' z
    rcases touch s ne c ij with h|h
    · exact ⟨z,h.2⟩
    · exact False.elim (h.2.2.ne' z)
  by_cases em : (zero s a).Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp em]
  obtain ⟨j,m,least⟩ := exists_min_image (zero s a) (fun j => s.x j b) em
  obtain ⟨zj,_,bj⟩ := pos j m
  have aux (k) (hk : k ∈ (zero s a).erase j) :
      ∃ h, h ≠ a ∧ h ≠ b ∧ 0 < s.x j h ∧ 0 < s.y k h := by
    obtain ⟨n,mk⟩ := mem_erase.mp hk
    obtain ⟨r,_,_,p,u,_,_,lt,_⟩ := cross s n.symm
    exact ⟨r,fun e => by subst r;omega,fun e => by subst r;exact (not_lt_of_ge (least k mk)) lt,p,u⟩
  have few : ((zero s a).erase j).card ≤ 1 := by
    apply card_le_one.mpr
    intro k mk l ml
    by_contra kl
    obtain ⟨r,ra,rb,rj,rk⟩ := aux k mk
    obtain ⟨t,ta,tb,tj,tl⟩ := aux l ml
    have e := (pair _ (s.sx j) rb rj bj t tj).resolve_right tb
    subst t
    obtain ⟨zk,ak,_⟩ := pos k (mem_erase.mp mk).2
    obtain ⟨zl,al,_⟩ := pos l (mem_erase.mp ml).2
    obtain ⟨u,v,uv,uk,ul,vl,vk,_⟩ := cross s kl
    have ur := (pair _ (s.sy l) ra tl al u ul).resolve_right (fun e => by subst u;omega)
    have vr := (pair _ (s.sy k) ra rk ak v vk).resolve_right (fun e => by subst v;omega)
    exact uv (ur.trans vr.symm)
  rw [card_erase_of_mem m] at few
  omega

theorem edge_le {a b : H} (ne : a ≠ b) : (edge s a b).card ≤ 1 := by
  apply card_le_one.mpr
  intro j hj k hk
  obtain ⟨ja,_,jb,zj⟩ := (mem_filter.mp hj).2
  obtain ⟨ka,_,kb,zk⟩ := (mem_filter.mp hk).2
  by_contra n
  obtain ⟨u,v,uv,p,r,t,w,_⟩ := cross s n
  have ua := (pair _ (s.sx j) ne ja jb u p).resolve_right (fun e => by subst u;omega)
  have va := (pair _ (s.sx k) ne ka kb v t).resolve_right (fun e => by subst v;omega)
  exact uv (ua.trans va.symm)

theorem edge_gap {a b : H} (ne : a ≠ b) {i : I} (c : central s i a b) :
    (edge s a b).card < s.x i a := by
  by_cases ex : (edge s a b).Nonempty
  · obtain ⟨j,m⟩ := ex
    obtain ⟨p,_,_,z⟩ := (mem_filter.mp m).2
    have n : i ≠ j := by intro e;subst j;exact c.2.2.2.ne' z
    have := edge_le s ne
    rcases touch s ne c n with h|h <;> omega
  · rw [not_nonempty_iff_eq_empty.mp ex,card_empty]; exact c.1
end Two
