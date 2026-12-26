import TerminalAll

namespace TerminalStatement

theorem result : conclusion :=
  ⟨Terminal.nonzero,fun B => ⟨_,Representation.common_cycle B⟩,Terminal.extension⟩

#print axioms result
end TerminalStatement
