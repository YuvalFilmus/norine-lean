import Norine.BoundaryCubeExact
import Norine.RookChainMap
import Norine.Assembly

/-! # The remaining standard polyhedral-geometry interface

This structure records precisely the conclusions of Proposition 4.5 and
Lemma 4.7.  The rest of this file proves, without further geometric input,
that these conclusions assemble the already constructed radial map into the
chain realization used by the obstruction.
-/

namespace Norine
open AugmentedChainComplex

structure PolyhedralBoundaryTheory (K : ℕ) where
  boundary : ∀ j, PolyChain K (j + 1) →ₗ[F₂] PolyChain K j
  boundary_polytope : ∀ {j} (P : SphericalPolytope K (j + 1)),
    boundary j (polytopeClass P) = polytopeBoundaryClass P
  boundary_boundary : ∀ j (z : PolyChain K (j + 2)),
    boundary j (boundary (j + 1) z) = 0
  augmentation_boundary : ∀ z : PolyChain K 1,
    polyAugmentation K (boundary 0 z) = 0
  boundary_antipode : ∀ j (z : PolyChain K (j + 1)),
    boundary j (polyChainAntipode K (j + 1) z) =
      polyChainAntipode K j (boundary j z)
  norm_exact : ∀ j (z : PolyChain K j),
    z + polyChainAntipode K j z = 0 →
      ∃ w, w + polyChainAntipode K j w = z

noncomputable def PolyhedralBoundaryTheory.complex {K : ℕ}
    (G : PolyhedralBoundaryTheory K) : AugmentedChainComplex where
  V j := PolyChain K j
  boundary := G.boundary
  boundary_boundary := G.boundary_boundary
  augmentation := polyAugmentation K
  augmentation_boundary := G.augmentation_boundary

noncomputable def PolyhedralBoundaryTheory.involution {K : ℕ}
    (G : PolyhedralBoundaryTheory K) : G.complex.Involution where
  map j := polyChainAntipode K j
  involutive := polyChainAntipode_involutive K
  boundary_commute := G.boundary_antipode
  augmentation_invariant := polyAugmentation_antipode K

theorem PolyhedralBoundaryTheory.radialChain_boundary {K j : ℕ}
    (G : PolyhedralBoundaryTheory K) (v : Fin (j + 2) → RootSpace K) :
    G.boundary j (radialChain v) = radialBoundary v := by
  classical
  by_cases hzero : (0 : RootSpace K) ∈ convexHull ℝ (Set.range v)
  · rw [radialChain_of_zero_mem v hzero, map_zero, radialBoundary,
      dif_neg (not_not.mpr hzero)]
  · by_cases hli : LinearIndependent ℝ v
    · rw [radialChain_of_independent v hzero hli,
        G.boundary_polytope, radialBoundary, dif_pos hzero, dif_pos hli]
    · rw [radialChain_of_dependent v hzero hli, map_zero,
        radialBoundary, dif_pos hzero, dif_neg hli]

theorem PolyhedralBoundaryTheory.rhoCellMap_boundary {K j : ℕ}
    (G : PolyhedralBoundaryTheory K) (q : RookLabeling K (Fin K))
    (z : UnorderedSimplicialChain K (j + 1)) :
    G.boundary j (rhoCellMap K (j + 1) q z) =
      rhoRadialBoundaryMap K j q z := by
  classical
  induction z using Finsupp.induction with
  | zero => simp
  | @single_add sigma a z hsigma ha ih =>
      rw [map_add, map_add, map_add, ih]
      congr 1
      simp only [rhoCellMap, rhoCellGenerator, Finsupp.lift_apply,
        Finsupp.sum_single_index, zero_smul, one_smul, map_smul,
        rhoRadialBoundaryMap]
      rw [G.radialChain_boundary]

theorem PolyhedralBoundaryTheory.unorderedTheta_boundary {K j : ℕ}
    (G : PolyhedralBoundaryTheory K) (q : RookLabeling K (Fin K))
    (z : BoundaryCubeChain K (j + 1)) :
    G.boundary j (unorderedThetaMap K (j + 1) q z) =
      unorderedThetaMap K j q (boundaryCubeBoundary K j z) := by
  rw [unorderedThetaMap, LinearMap.comp_apply, G.rhoCellMap_boundary,
    unorderedTheta_radialBoundary]

noncomputable def PolyhedralBoundaryTheory.thetaHom {K : ℕ}
    (G : PolyhedralBoundaryTheory K) (q : RookLabeling K (Fin K)) :
    (boundaryCubeComplex K).Hom G.complex where
  map j := unorderedThetaMap K j q
  boundary_commute := fun i x => G.unorderedTheta_boundary q x
  augmentation_preserving := unorderedThetaMap_augmentation K q

theorem PolyhedralBoundaryTheory.thetaHom_equivariant {K : ℕ}
    (G : PolyhedralBoundaryTheory K) (q : RookLabeling K (Fin K)) :
    (G.thetaHom q).Equivariant (boundaryCubeComplexInvolution K) G.involution := by
  intro j z
  exact (unorderedThetaMap_antipode K j q z).symm

theorem PolyhedralBoundaryTheory.normExactThrough {K : ℕ}
    (G : PolyhedralBoundaryTheory K) :
    NormExactThrough G.complex G.involution (K - 2) where
  vanishes_above := by
    intro i hi z
    exact polyChain_eq_zero_above K i hi z
  norm_exact := by
    intro i hi z hz
    exact G.norm_exact i z hz

noncomputable def PolyhedralBoundaryTheory.chainRealization {K : ℕ}
    (hK : 2 ≤ K) (G : PolyhedralBoundaryTheory K)
    (q : RookLabeling K (Fin K)) : ChainRealization q where
  C := boundaryCubeComplex K
  D := G.complex
  T := boundaryCubeComplexInvolution K
  U := G.involution
  source_exact := boundaryCubeComplex_exactThrough K (K - 2) hK le_rfl
  target_norm_exact := G.normExactThrough
  chainMap := G.thetaHom q
  equivariant := G.thetaHom_equivariant q

def CompletePolyhedralBoundaryTheory : Prop :=
  ∀ K, 2 ≤ K → Nonempty (PolyhedralBoundaryTheory K)

theorem polyhedralChainMapConstruction_of_boundaryTheory
    (hG : CompletePolyhedralBoundaryTheory) : PolyhedralChainMapConstruction := by
  intro K hK q
  exact ⟨(hG K hK).some.chainRealization hK q⟩

theorem norineConjecture_of_boundaryTheory
    (hG : CompletePolyhedralBoundaryTheory) : NorineConjecture :=
  norineConjecture_of_polyhedralChainMapConstruction
    (polyhedralChainMapConstruction_of_boundaryTheory hG)

end Norine
