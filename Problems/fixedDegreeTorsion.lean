import Triang

namespace SemialgebraicTriangulation

theorem fixedDegreeTorsion :
    ∃ C : ℕ, TorsionWithin (fun _ => True)
      (fun i k sd => sd ^ ((k + 1) ^ (C * (i + 1)))) := by
  sorry

end SemialgebraicTriangulation
