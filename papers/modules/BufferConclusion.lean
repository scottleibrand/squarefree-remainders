import BufferExceptions

namespace BufferStatement

theorem result : conclusion :=
  ⟨Buffer.both_ends,Buffer.lower_limit Buffer.both_ends,
    Buffer.profile_limit Buffer.both_ends,RangeStatement.uniform⟩

#print axioms result
end BufferStatement
