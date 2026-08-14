# Norine's antipodal-coloring conjecture in Lean

This repository is a Lean 4 + mathlib formalization of Wu and Yang,
[*A Chain-Level Borsuk–Ulam Obstruction Proof of Norine's Antipodal-Coloring
Conjecture*](https://arxiv.org/abs/2607.19276).

The formalization includes the cubical and Freudenthal chain complexes, the
chain-level Borsuk–Ulam obstruction, spherical polyhedral chains modulo
subdivision, the descended boundary and its exact antipodal norm sequence,
radial-chain cancellation, and the final rook-labeling obstruction.

## The statement being formalized

The definitions below are copied from `Norine/Basic.lean`. They make the
interpretation of the paper's main theorem explicit.

```lean
/-- Vertices of the `n`-dimensional discrete cube. -/
abbrev CubeVertex (n : ℕ) := Fin n → Bool

/-- The coordinatewise antipodal involution. -/
def antipode {n : ℕ} (x : CubeVertex n) : CubeVertex n := fun i => !x i

/-- Two cube vertices are adjacent when they differ in exactly one coordinate. -/
def CubeAdjacent {n : ℕ} (x y : CubeVertex n) : Prop :=
  ∃ i : Fin n, (x i ≠ y i) ∧ ∀ j, j ≠ i → x j = y j

/-- A red--blue coloring of the undirected edges of the cube. -/
structure EdgeColoring (n : ℕ) where
  color : CubeVertex n → CubeVertex n → Bool
  symm : ∀ x y, color x y = color y x

/-- Antipodal edges have opposite colors. -/
def EdgeColoring.IsAntipodal {n : ℕ} (c : EdgeColoring n) : Prop :=
  ∀ ⦃x y⦄, CubeAdjacent x y →
    c.color (antipode x) (antipode y) = !(c.color x y)

/-- Connectivity using only edges of color `k`. -/
def MonochromaticallyConnected {n : ℕ} (c : EdgeColoring n) (k : Bool)
    (x y : CubeVertex n) : Prop :=
  Relation.ReflTransGen
    (fun u v => CubeAdjacent u v ∧ c.color u v = k) x y

/-- Some monochromatic path joins a vertex to its antipode. -/
def HasMonochromaticAntipodalPath {n : ℕ} (c : EdgeColoring n) : Prop :=
  ∃ (x : CubeVertex n) (k : Bool),
    MonochromaticallyConnected c k x (antipode x)

/-- The exact formal statement of Theorem 1.1. -/
def NorineConjecture : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ c : EdgeColoring n,
    c.IsAntipodal → HasMonochromaticAntipodalPath c
```

The final result is unconditional:

```lean
theorem Norine.norineConjecture : NorineConjecture :=
  norineConjecture_of_boundaryTheory completePolyhedralBoundaryTheory
```

Thus the theorem quantifies over every `n ≥ 2` and every antipodal red–blue
edge-coloring of the `n`-cube, with paths represented by the reflexive
transitive closure of same-colored adjacent edges.

## Structure of the proof

1. A hypothetical counterexample produces a diagonal rook labeling.
2. The paper's equivariant chain obstruction rules out the required chain map.
3. Spherical polytopes modulo face-to-face subdivision supply the target chain
   complex, including a concrete descended boundary and norm exactness.
4. Freudenthal simplices, radial chains, and rook-gallery rank bounds construct
   the forbidden chain map.
5. Therefore no counterexample coloring exists.

See [`FORMALIZATION.md`](FORMALIZATION.md) for the module-level dependency map
and the documented proof-route differences from the paper.

## Building

The project uses Lean and mathlib `v4.27.0`.

```text
lake exe cache get
lake build
```

A clean build completes all 7,917 jobs. The source contains no `sorry`,
`admit`, `sorryAx`, or user-declared axiom. Lean reports that the final theorem
depends only on the standard principles `propext`, `Classical.choice`, and
`Quot.sound`.
