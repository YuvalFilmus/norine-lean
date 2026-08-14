import Norine.Basic
import Norine.ChainObstruction

/-!
# Assembly of the proof

This file makes the remaining geometric obligation explicit.  Proposition 5.7
constructs, from a diagonal rook labeling, data satisfying `ChainRealization`.
Once that construction is supplied, the algebraic obstruction proves both
Theorem 2.3 and Theorem 1.1.
-/

namespace Norine
open AugmentedChainComplex

/-- The source/target chain data produced in Sections 4--5 from a rook labeling.
The label parameter is retained so that the construction theorem has exactly
the dependency claimed in Proposition 5.7. -/
structure ChainRealization {K : ℕ} (_q : RookLabeling K (Fin K)) where
  C : AugmentedChainComplex.{0}
  D : AugmentedChainComplex.{0}
  T : C.Involution
  U : D.Involution
  source_exact : ExactThrough C (K - 2)
  target_norm_exact : NormExactThrough D U (K - 2)
  chainMap : C.Hom D
  equivariant : chainMap.Equivariant T U

/-- Lemma 3.1 rules out the chain data promised by Proposition 5.7. -/
theorem no_chainRealization {K : ℕ} (q : RookLabeling K (Fin K)) :
    IsEmpty (ChainRealization q) :=
  ⟨fun R => no_equivariant_chainMap R.T R.U (K - 2)
    R.source_exact R.target_norm_exact ⟨R.chainMap, R.equivariant⟩⟩

/-- The precise outstanding construction theorem represented by Sections 4--5. -/
def PolyhedralChainMapConstruction : Prop :=
  ∀ (K : ℕ), 2 ≤ K → ∀ q : RookLabeling K (Fin K), Nonempty (ChainRealization q)

/-- Proposition 5.7 plus Lemma 3.1 imply the diagonal rook theorem. -/
theorem diagonalRookTheorem_of_polyhedralChainMapConstruction
    (hconstruction : PolyhedralChainMapConstruction) : DiagonalRookTheorem := by
  intro K hK
  exact ⟨fun q => (no_chainRealization q).false (hconstruction K hK q).some⟩

/-- The complete checked dependency chain from Proposition 5.7 to Theorem 1.1. -/
theorem norineConjecture_of_polyhedralChainMapConstruction
    (hconstruction : PolyhedralChainMapConstruction) : NorineConjecture :=
  norineConjecture_of_diagonalRookTheorem
    (diagonalRookTheorem_of_polyhedralChainMapConstruction hconstruction)

end Norine
