import Norine.SplitBoundary
import Norine.PolyhedralTheory

/-!
# The constructive polyhedral boundary theory

This file assembles the descended facet boundary with the incidence,
augmentation, antipodal, and norm-exactness theorems.
-/

namespace Norine

theorem polyBoundary_freePolyBoundary_zero (K j : ℕ)
    (z : PolytopeCarrier.FreePolyChain K (j + 2)) :
    polyBoundary K j (freePolyBoundary K (j + 1) z) = 0 := by
  classical
  induction z using Finsupp.induction with
  | zero => simp
  | @single_add Q a z hQ ha ih =>
      rw [map_add, map_add, ih, add_zero]
      have hs : Finsupp.single Q a =
          a • (Finsupp.single Q 1 : PolytopeCarrier.FreePolyChain K (j + 2)) := by
        ext R
        by_cases hR : R = Q <;> simp [hR]
      rw [hs, map_smul, map_smul, freePolyBoundary_single,
        polytopeBoundaryClass_eq_mk_facetFreeSum, polyBoundary_mk,
        freePolyBoundary_facetFreeSum_zero, smul_zero]

theorem polyBoundary_boundary (K j : ℕ) (z : PolyChain K (j + 2)) :
    polyBoundary K j (polyBoundary K (j + 1) z) = 0 := by
  obtain ⟨z, rfl⟩ := (subdivisionSubmodule K (j + 2)).mkQ_surjective z
  have hin : polyBoundary K (j + 1)
      ((subdivisionSubmodule K (j + 2)).mkQ z) =
      freePolyBoundary K (j + 1) z := by
    simpa using polyBoundary_mk K (j + 1) z
  rw [hin]
  exact polyBoundary_freePolyBoundary_zero K j z

theorem polyAugmentation_freePolyBoundary (K : ℕ)
    (z : PolytopeCarrier.FreePolyChain K 1) :
    polyAugmentation K (freePolyBoundary K 0 z) = 0 := by
  classical
  induction z using Finsupp.induction with
  | zero => simp
  | @single_add Q a z hQ ha ih =>
      rw [map_add, map_add, ih, add_zero]
      have hs : Finsupp.single Q a =
          a • (Finsupp.single Q 1 : PolytopeCarrier.FreePolyChain K 1) := by
        ext R
        by_cases hR : R = Q <;> simp [hR]
      rw [hs, map_smul, map_smul, freePolyBoundary_single,
        Q.representative.polyAugmentation_boundaryClass_one, smul_zero]

theorem polyAugmentation_polyBoundary (K : ℕ) (z : PolyChain K 1) :
    polyAugmentation K (polyBoundary K 0 z) = 0 := by
  obtain ⟨z, rfl⟩ := (subdivisionSubmodule K 1).mkQ_surjective z
  have hin : polyBoundary K 0 ((subdivisionSubmodule K 1).mkQ z) =
      freePolyBoundary K 0 z := by
    simpa using polyBoundary_mk K 0 z
  rw [hin]
  exact polyAugmentation_freePolyBoundary K z

theorem polyBoundary_antipode (K j : ℕ) (z : PolyChain K (j + 1)) :
    polyBoundary K j (polyChainAntipode K (j + 1) z) =
      polyChainAntipode K j (polyBoundary K j z) := by
  obtain ⟨z, rfl⟩ := (subdivisionSubmodule K (j + 1)).mkQ_surjective z
  simp only [polyChainAntipode, polyBoundary, Submodule.liftQ_apply]
  exact freePolyBoundary_antipodeLinear K j z

/-- All geometric fields needed by the paper's chain-map construction,
proved for the concrete subdivision quotient. -/
noncomputable def constructivePolyhedralBoundaryTheory (K : ℕ) :
    PolyhedralBoundaryTheory K where
  boundary := polyBoundary K
  boundary_polytope := polyBoundary_polytopeClass
  boundary_boundary := polyBoundary_boundary K
  augmentation_boundary := polyAugmentation_polyBoundary K
  boundary_antipode := polyBoundary_antipode K
  norm_exact := polyChain_norm_exact_constructive K

theorem completePolyhedralBoundaryTheory : CompletePolyhedralBoundaryTheory := by
  intro K hK
  exact ⟨constructivePolyhedralBoundaryTheory K⟩

/-- The unconditional formal version of the paper's main theorem. -/
theorem norineConjecture : NorineConjecture :=
  norineConjecture_of_boundaryTheory completePolyhedralBoundaryTheory

end Norine
