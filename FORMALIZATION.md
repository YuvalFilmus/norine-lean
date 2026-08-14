# Formalization of Wu--Yang (arXiv:2607.19276)

## Theorem and dependency structure

1. A counterexample to Norine's antipodal-path statement produces a diagonal
   rook labeling (Lemma 2.2).
2. The abstract chain obstruction rules out an equivariant,
   augmentation-preserving chain map with the stated exactness properties
   (Lemma 3.1).
3. Spherical polytopes modulo face-to-face subdivision form the target
   augmented chain complex; its antipodal norm sequence is exact (Section 4).
4. The Freudenthal subdivision, radial chains, degenerate cancellation, and
   rook-gallery rank bound produce the forbidden chain map (Section 5).
5. Hence no diagonal rook labeling exists, and Norine's conjecture follows.

## Lean implementation

- `Basic.lean`, `Roots.lean`, and `Assembly.lean` formalize Theorem 1.1,
  rook labelings, the gallery rank theorem, and the logical assembly.
- `ChainObstruction.lean`, `FreeInvolution.lean`, `StandardResolution.lean`,
  and `ResolutionMap.lean` formalize the algebraic obstruction and norm
  exactness mechanisms over `ZMod 2`.
- The cubical and Freudenthal modules formalize both chain complexes,
  boundaries, augmentation, antipodal actions, an explicit contraction of
  the cube boundary through degree `K-2`, and the equivariant Freudenthal
  chain map.
- `RadialBasics.lean`, `RadialChains.lean`, `RadialFacets.lean`, and
  `RadialDegenerate.lean` formalize all radial-cone cases, including the
  circuit covers and mod-2 cancellation for dependent families.
- `PolyhedralChains.lean` and `PolyhedralBoundary.lean` define finite pointed
  cones, extensional spherical polytopes, subdivision chains, facets,
  augmentation, and antipodal compatibility.
- `PolyhedralRefinement.lean` constructs half-space intersections and finite
  arrangement chambers, proves common refinement, derives coefficient normal
  forms, and proves constructive quotient norm exactness.
- `PolyhedralIncidence.lean` proves endpoint augmentation, transitivity of
  exposed faces, complementary quotient cones, the codimension-two diamond
  property, and free nested-boundary cancellation.
- `PolyhedralDescent.lean` reduces arbitrary subdivision relations to
  elementary two-sided hyperplane splits and proves
  `splitSubmodule = subdivisionSubmodule`.
- `SplitBoundary.lean` proves a constructive finite-cone Farkas lemma,
  classifies the facets of a cut, cancels the shared cut facet, proves boundary
  invariance under splits, and defines the descended `polyBoundary`.
- `CompletePolyhedralTheory.lean` proves `∂² = 0`, augmentation and antipodal
  compatibility, instantiates `PolyhedralBoundaryTheory`, and concludes:

  ```lean
  theorem Norine.norineConjecture : NorineConjecture
  ```

## Implicit paper facts made explicit

- The paper's Lemma 4.1 identifies pointed cones with affine sections.  The
  development does not package that identification as a homeomorphism or a
  face-poset isomorphism; it proves the finite-cone, exposed-face, dimension,
  and relative-interior consequences used later directly.  Thus this is a
  proof-route difference, not an additional hypothesis in the final theorem.
- Cubical-boundary exactness is proved by an explicit coordinatewise
  contraction instead of an appeal to cellular homology.
- Common refinement is implemented by finite central hyperplane arrangements,
  including full-dimensional chamber selection and degenerate cuts.
- Boundary descent uses a separate one-half-space Farkas decomposition and a
  rank lemma showing that a genuine cut hyperplane cannot contain a parent
  facet.
- Internal codimension-two faces cancel by a proved diamond theorem; the
  shared facet of a split cancels because `1 + 1 = 0` over `F₂`.
- Quotient norm exactness uses an antipodally invariant common refinement and
  the fixed-point-free antipodal action on nonempty spherical polytopes.
- Relative-interior and finite-generation facts absent from a unified
  mathlib polytope/fan API are proved locally and constructively.

## Verification

- `lake build` succeeds for all 7917 build jobs.
- The Lean source tree contains no `sorry`, `admit`, or user-declared `axiom`.
- `#print axioms Norine.norineConjecture` reports only `propext`,
  `Classical.choice`, and `Quot.sound`.
- `Norine.lean` imports the complete construction and unconditional theorem.
