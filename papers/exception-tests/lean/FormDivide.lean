import FormBinary

/-! A single integral divided-difference identity. Its two versions
respectively use a primitive linear change and the second coordinate. -/
namespace Binary

variable {F L : Fn} {n : ℕ} {v : Vec} {c a b : ℤ}

theorem divide (hf : Hom (n+1) F) (hl : Hom 1 L)
    (u : ∀ z : Vec, c*z.1 = v.1*L z + a*wedge v z)
    (w : ∀ z : Vec, c*z.2 = v.2*L z + b*wedge v z) :
    ∃ G : Fn, Hom n G ∧ ∀ z, c^(n+1)*F z = F v*L z^(n+1) + wedge v z*G z := by
  induction n generalizing F with
  | zero =>
    obtain ⟨P,Q,hp,hq,e⟩ := hf
    refine ⟨_,constant (a*P v+b*Q v),?_⟩
    intro z
    rw [e z,e v,const_eq hp z v,const_eq hq z v]
    linear_combination P v*u z + Q v*w z
  | succ n ih =>
    obtain ⟨P,Q,hp,hq,e⟩ := hf
    obtain ⟨p,ip,ep⟩ := ih hp
    obtain ⟨q,iq,eq⟩ := ih hq
    have h : Hom (n+1) (fun z => z.1*p z + z.2*q z) := ⟨p,q,ip,iq,fun _ => rfl⟩
    refine ⟨_,((hl.power (n+1)).scale (a*P v+b*Q v)).add (h.scale c),?_⟩
    intro z
    rw [e z,e v]
    linear_combination c*z.1*ep z + c*z.2*eq z +
      P v*L z^(n+1)*u z + Q v*L z^(n+1)*w z

theorem primitive_divide (hf : Hom (n+1) F) (hp : IsCoprime v.1 v.2) :
    ∃ L G : Fn, Hom n G ∧ ∀ z, F z = F v*L z^(n+1) + wedge v z*G z := by
  obtain ⟨r,s,h⟩ := hp
  have l := lin r s
  obtain ⟨G,hg,g⟩ := divide (v:=v) (c:=1) (a:=s) (b:=-r) hf l
    (fun z => by unfold wedge; linear_combination -z.1*h)
    (fun z => by unfold wedge; linear_combination -z.2*h)
  exact ⟨_,G,hg,fun z => by simpa only [one_pow,one_mul] using g z⟩

theorem second_divide (hf : Hom (n+1) F) (v : Vec) :
    ∃ G : Fn, Hom n G ∧ ∀ z : Vec,
      v.2^(n+1)*F z = F v*z.2^(n+1) + wedge v z*G z :=
  divide (a:=1) (b:=0) hf snd (fun z => by unfold wedge; ring) (fun z => by ring)

end Binary
