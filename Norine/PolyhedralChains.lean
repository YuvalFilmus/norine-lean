import Norine.RadialBasics
import Norine.FreeInvolution
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Intrinsic

/-!
# Spherical polytopes and subdivision chains

Extensional spherical polytopes represented by finite pointed cones, following
Section 4 of Wu--Yang.
-/

namespace Norine

/-- Unit vectors in the root space. -/
abbrev RootSphere (K : ℕ) := {x : RootSpace K // ‖x‖ = 1}

/-- A finitely generated cone in `W_K`. -/
structure FiniteCone (K : ℕ) where
  generatorCount : ℕ
  generator : Fin generatorCount → RootSpace K

namespace FiniteCone

def carrier {K : ℕ} (C : FiniteCone K) : Set (RootSpace K) :=
  positiveSpan C.generator

theorem zero_mem {K : ℕ} (C : FiniteCone K) : (0 : RootSpace K) ∈ C.carrier := by
  refine ⟨0, fun _ => le_rfl, ?_⟩
  simp

def IsPointed {K : ℕ} (C : FiniteCone K) : Prop :=
  ∀ x, x ∈ C.carrier → -x ∈ C.carrier → x = 0

/-- Negation of a finite cone. -/
def neg {K : ℕ} (C : FiniteCone K) : FiniteCone K where
  generatorCount := C.generatorCount
  generator i := -C.generator i

@[simp] theorem neg_neg {K : ℕ} (C : FiniteCone K) : C.neg.neg = C := by
  cases C
  simp [neg]

theorem mem_neg_iff {K : ℕ} (C : FiniteCone K) (x : RootSpace K) :
    x ∈ C.neg.carrier ↔ -x ∈ C.carrier := by
  constructor
  · rintro ⟨c, hc, hcx⟩
    refine ⟨c, hc, ?_⟩
    rw [← neg_eq_iff_eq_neg, ← hcx]
    simp only [neg, FiniteCone.carrier, FiniteCone.generator, smul_neg,
      Finset.sum_neg_distrib]
  · rintro ⟨c, hc, hcx⟩
    refine ⟨c, hc, ?_⟩
    calc
      (∑ i, c i • C.neg.generator i) = -(∑ i, c i • C.generator i) := by
        simp [FiniteCone.neg]
      _ = -(-x) := congrArg Neg.neg hcx
      _ = x := _root_.neg_neg x

theorem pointed_neg {K : ℕ} (C : FiniteCone K) (hC : C.IsPointed) : C.neg.IsPointed := by
  intro x hx hnx
  have hx' : -x ∈ C.carrier := (C.mem_neg_iff x).mp hx
  have hnx' : x ∈ C.carrier := by
    have := (C.mem_neg_iff (-x)).mp hnx
    simpa using this
  simpa using hC (-x) hx' (by simpa using hnx')

end FiniteCone

/-- A spherical `j`-polytope is the unit section of a pointed finite cone of
linear dimension `j+1`. -/
structure SphericalPolytope (K j : ℕ) where
  cone : FiniteCone K
  pointed : cone.IsPointed
  dimension : Module.finrank ℝ
    (Submodule.span ℝ (Set.range cone.generator)) = j + 1
  nontrivial : ∃ i, cone.generator i ≠ 0

namespace SphericalPolytope

def sphereNeg {K : ℕ} (x : RootSphere K) : RootSphere K :=
  ⟨-x.1, by simpa using x.2⟩

@[simp] theorem sphereNeg_involutive {K : ℕ} (x : RootSphere K) :
    sphereNeg (sphereNeg x) = x := by
  apply Subtype.ext
  simp [sphereNeg]

def carrier {K j : ℕ} (P : SphericalPolytope K j) : Set (RootSphere K) :=
  {x | (x : RootSpace K) ∈ P.cone.carrier}

theorem carrier_nonempty {K j : ℕ} (P : SphericalPolytope K j) : P.carrier.Nonempty := by
  obtain ⟨i, hi⟩ := P.nontrivial
  let x := P.cone.generator i
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hi
  let u : RootSphere K := ⟨‖x‖⁻¹ • x, by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnorm]⟩
  refine ⟨u, ?_⟩
  refine ⟨fun k => if k = i then ‖x‖⁻¹ else 0, ?_, ?_⟩
  · intro k
    positivity
  · classical
    simp [u, x, Finset.sum_ite_eq', hnorm]

def neg {K j : ℕ} (P : SphericalPolytope K j) : SphericalPolytope K j where
  cone := P.cone.neg
  pointed := P.cone.pointed_neg P.pointed
  dimension := by
    have hspan : Submodule.span ℝ (Set.range P.cone.neg.generator) =
        Submodule.span ℝ (Set.range P.cone.generator) := by
      apply le_antisymm
      · apply Submodule.span_le.mpr
        rintro x ⟨i, rfl⟩
        change -P.cone.generator i ∈ _
        exact Submodule.neg_mem _ (Submodule.subset_span ⟨i, rfl⟩)
      · apply Submodule.span_le.mpr
        rintro x ⟨i, rfl⟩
        have hneg : -P.cone.generator i ∈
            Submodule.span ℝ (Set.range P.cone.neg.generator) :=
          Submodule.subset_span ⟨i, rfl⟩
        simpa using Submodule.neg_mem _ hneg
    rw [hspan, P.dimension]
  nontrivial := by
    obtain ⟨i, hi⟩ := P.nontrivial
    exact ⟨i, neg_ne_zero.mpr hi⟩

theorem carrier_neg {K j : ℕ} (P : SphericalPolytope K j) (x : RootSphere K) :
    x ∈ P.neg.carrier ↔ -((x : RootSpace K)) ∈ P.cone.carrier :=
  P.cone.mem_neg_iff x

theorem carrier_neg_eq {K j : ℕ} (P : SphericalPolytope K j) :
    P.neg.carrier = sphereNeg '' P.carrier := by
  ext x
  constructor
  · intro hx
    refine ⟨sphereNeg x, ?_, by simp⟩
    change -((x : RootSpace K)) ∈ P.cone.carrier
    exact (P.carrier_neg x).mp hx
  · rintro ⟨y, hy, rfl⟩
    apply (P.carrier_neg (sphereNeg y)).mpr
    have heq : -((sphereNeg y : RootSpace K)) = (y : RootSpace K) := by
      simp [sphereNeg]
    rw [heq]
    exact hy

theorem carrier_ne_neg {K j : ℕ} (P : SphericalPolytope K j) :
    P.carrier ≠ P.neg.carrier := by
  intro h
  obtain ⟨x, hx⟩ := P.carrier_nonempty
  have hxneg : -((x : RootSpace K)) ∈ P.cone.carrier := by
    have : x ∈ P.neg.carrier := h ▸ hx
    exact (P.carrier_neg x).mp this
  have hxzero := P.pointed x hx hxneg
  have : ‖(x : RootSpace K)‖ = 0 := by rw [hxzero, norm_zero]
  exact zero_ne_one (this.symm.trans x.property)

end SphericalPolytope

/-- Two presentations define the same spherical polytope when they have the
same carrier on the unit sphere. -/
def polytopeSetoid (K j : ℕ) : Setoid (SphericalPolytope K j) where
  r P Q := P.carrier = Q.carrier
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- Extensional spherical polytopes, identifying different finite generator
presentations of the same spherical set. -/
abbrev PolytopeCarrier (K j : ℕ) := Quotient (polytopeSetoid K j)

namespace PolytopeCarrier

noncomputable def neg {K j : ℕ} : PolytopeCarrier K j → PolytopeCarrier K j :=
  Quotient.map SphericalPolytope.neg (by
    intro P Q hPQ
    change P.neg.carrier = Q.neg.carrier
    rw [P.carrier_neg_eq, Q.carrier_neg_eq, hPQ])

@[simp] theorem neg_involutive {K j : ℕ} (P : PolytopeCarrier K j) : P.neg.neg = P := by
  induction P using Quotient.inductionOn with
  | _ P =>
      apply Quotient.sound
      change P.neg.neg.carrier = P.carrier
      rw [P.neg.carrier_neg_eq, P.carrier_neg_eq]
      ext x
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
        simpa using hz
      · intro hx
        exact ⟨SphericalPolytope.sphereNeg x, ⟨x, hx, rfl⟩,
          SphericalPolytope.sphereNeg_involutive x⟩

theorem neg_ne {K j : ℕ} (P : PolytopeCarrier K j) : P.neg ≠ P := by
  induction P using Quotient.inductionOn with
  | _ Q =>
      intro h
      exact Q.carrier_ne_neg (Quotient.exact h).symm

/-- Free polyhedral chains before imposing subdivision relations. -/
abbrev FreePolyChain (K j : ℕ) := PolytopeCarrier K j →₀ F₂

noncomputable def antipodeLinear (K j : ℕ) :
    FreePolyChain K j →ₗ[F₂] FreePolyChain K j :=
  Finsupp.lmapDomain F₂ F₂ PolytopeCarrier.neg

theorem antipodeLinear_involutive (K j : ℕ) (x : FreePolyChain K j) :
    antipodeLinear K j (antipodeLinear K j x) = x := by
  ext P
  have happ (y : FreePolyChain K j) (Q : PolytopeCarrier K j) :
      antipodeLinear K j y Q = y Q.neg := by
    rw [antipodeLinear, Finsupp.lmapDomain_apply]
    have h := Finsupp.mapDomain_apply
      (Function.Involutive.injective (@neg_involutive K j)) y Q.neg
    simpa using h
  rw [happ, happ, neg_involutive]

theorem freePoly_norm_exact (K j : ℕ) (x : FreePolyChain K j)
    (hx : x + antipodeLinear K j x = 0) :
    ∃ z, z + antipodeLinear K j z = x := by
  letI : LinearOrder (PolytopeCarrier K j) := WellOrderingRel.isWellOrder.linearOrder
  exact norm_exact_of_fixedPointFree PolytopeCarrier.neg (@neg_involutive K j)
    (@neg_ne K j) x hx

end PolytopeCarrier

/-- `D` is a (possibly zero) exposed face of `C`.  This homogeneous
supporting-functional formulation is the cone version of the face relation
used in Section 4. -/
def FiniteCone.IsExposedFaceOf {K : ℕ} (D C : FiniteCone K) : Prop :=
  ∃ ell : RootSpace K →ₗ[ℝ] ℝ,
    (∀ x ∈ C.carrier, 0 ≤ ell x) ∧
      D.carrier = {x | x ∈ C.carrier ∧ ell x = 0}

/-- A face-to-face subdivision by full-dimensional spherical polytopes.

The relative interiors are taken in the linear spans of the cones.  The last
field records the paper's requirement that every nonempty intersection is a
common face. -/
structure SphericalSubdivision {K j : ℕ} (P : SphericalPolytope K j) where
  pieceCount : ℕ
  piece : Fin pieceCount → SphericalPolytope K j
  nonempty : 0 < pieceCount
  covers : P.carrier = ⋃ i, (piece i).carrier
  interiors_disjoint : ∀ i k, i ≠ k →
    Disjoint (intrinsicInterior ℝ (piece i).cone.carrier)
      (intrinsicInterior ℝ (piece k).cone.carrier)
  common_face : ∀ i k,
    Set.Nonempty ((piece i).cone.carrier ∩ (piece k).cone.carrier) →
      ∃ D : FiniteCone K,
        D.carrier = (piece i).cone.carrier ∩ (piece k).cone.carrier ∧
        D.IsExposedFaceOf (piece i).cone ∧ D.IsExposedFaceOf (piece k).cone

namespace SphericalSubdivision

/-- The free-chain relation `P + sum pieces`; over `F₂` this is equivalent to
the displayed equality in the paper. -/
noncomputable def relationVector {K j : ℕ} {P : SphericalPolytope K j}
    (S : SphericalSubdivision P) : PolytopeCarrier.FreePolyChain K j :=
  Finsupp.single (Quotient.mk (polytopeSetoid K j) P) 1 +
    ∑ i, Finsupp.single (Quotient.mk (polytopeSetoid K j) (S.piece i)) 1

end SphericalSubdivision

/-- The subspace generated by all face-to-face subdivision relations. -/
def subdivisionSubmodule (K j : ℕ) :
    Submodule F₂ (PolytopeCarrier.FreePolyChain K j) :=
  Submodule.span F₂ {z | ∃ (P : SphericalPolytope K j)
    (S : SphericalSubdivision P),
      z = S.relationVector ∨
        z = PolytopeCarrier.antipodeLinear K j S.relationVector}

/-- Subdivision-invariant spherical polyhedral chains of degree `j`. -/
abbrev PolyChain (K j : ℕ) :=
  PolytopeCarrier.FreePolyChain K j ⧸ subdivisionSubmodule K j

/-- Quotient class of a spherical polytope. -/
noncomputable def polytopeClass {K j : ℕ} (P : SphericalPolytope K j) :
    PolyChain K j :=
  Submodule.Quotient.mk (Finsupp.single (Quotient.mk (polytopeSetoid K j) P) 1)

theorem polytopeClass_eq_of_carrier_eq {K j : ℕ} {P Q : SphericalPolytope K j}
    (h : P.carrier = Q.carrier) : polytopeClass P = polytopeClass Q := by
  unfold polytopeClass
  congr 2
  exact Quotient.sound h

theorem subdivision_relation {K j : ℕ} {P : SphericalPolytope K j}
    (S : SphericalSubdivision P) :
    polytopeClass P = ∑ i, polytopeClass (S.piece i) := by
  rw [show (∑ i, polytopeClass (S.piece i)) =
      Submodule.Quotient.mk
        (∑ i, Finsupp.single
          (Quotient.mk (polytopeSetoid K j) (S.piece i)) 1) by
    change (∑ i, (subdivisionSubmodule K j).mkQ
      (Finsupp.single (Quotient.mk (polytopeSetoid K j) (S.piece i)) 1)) = _
    exact (map_sum (subdivisionSubmodule K j).mkQ _ _).symm]
  apply (Submodule.Quotient.eq (subdivisionSubmodule K j)).mpr
  change Finsupp.single (Quotient.mk (polytopeSetoid K j) P) 1 -
      ∑ i, Finsupp.single (Quotient.mk (polytopeSetoid K j) (S.piece i)) 1 ∈
        subdivisionSubmodule K j
  have hgen : S.relationVector ∈ subdivisionSubmodule K j :=
    Submodule.subset_span ⟨P, S, Or.inl rfl⟩
  let pieces : PolytopeCarrier.FreePolyChain K j := ∑ i, Finsupp.single
    (Quotient.mk (polytopeSetoid K j) (S.piece i)) 1
  have hself : -pieces = pieces := by
    apply (eq_neg_of_add_eq_zero_left ?_).symm
    calc
      pieces + pieces = ((1 : F₂) + 1) • pieces := by rw [add_smul, one_smul]
      _ = 0 := by
        have htwo : (1 : F₂) + 1 = 0 := by decide
        rw [htwo, zero_smul]
  change Finsupp.single (Quotient.mk (polytopeSetoid K j) P) 1 - pieces ∈
    subdivisionSubmodule K j
  rw [sub_eq_add_neg, hself]
  simpa [SphericalSubdivision.relationVector, pieces] using hgen

theorem antipodeLinear_mem_subdivisionSubmodule (K j : ℕ)
    {z : PolytopeCarrier.FreePolyChain K j}
    (hz : z ∈ subdivisionSubmodule K j) :
    PolytopeCarrier.antipodeLinear K j z ∈ subdivisionSubmodule K j := by
  refine Submodule.span_induction (p := fun z _ =>
    PolytopeCarrier.antipodeLinear K j z ∈ subdivisionSubmodule K j) ?_ ?_ ?_ ?_ hz
  · intro z hzgen
    obtain ⟨P, S, h | h⟩ := hzgen
    · subst z
      exact Submodule.subset_span ⟨P, S, Or.inr rfl⟩
    · subst z
      rw [PolytopeCarrier.antipodeLinear_involutive]
      exact Submodule.subset_span ⟨P, S, Or.inl rfl⟩
  · simp
  · intro x y hx hy hAx hAy
    simpa using (subdivisionSubmodule K j).add_mem hAx hAy
  · intro a x hx hAx
    simpa using (subdivisionSubmodule K j).smul_mem a hAx

/-- Subdivision relations with an explicit antipodal-orbit coordinate. -/
structure SubdivisionRelationIndex (K j : ℕ) where
  polytope : SphericalPolytope K j
  subdivision : SphericalSubdivision polytope
  antipodal : Bool

namespace SubdivisionRelationIndex

def toggle {K j : ℕ} (r : SubdivisionRelationIndex K j) :
    SubdivisionRelationIndex K j :=
  { r with antipodal := !r.antipodal }

@[simp] theorem toggle_involutive {K j : ℕ} (r : SubdivisionRelationIndex K j) :
    r.toggle.toggle = r := by cases r <;> simp [toggle]

theorem toggle_ne {K j : ℕ} (r : SubdivisionRelationIndex K j) : r.toggle ≠ r := by
  intro h
  have := congrArg antipodal h
  cases r.antipodal <;> simp [toggle] at this

noncomputable def vector {K j : ℕ} (r : SubdivisionRelationIndex K j) :
    PolytopeCarrier.FreePolyChain K j :=
  if r.antipodal then PolytopeCarrier.antipodeLinear K j r.subdivision.relationVector
  else r.subdivision.relationVector

@[simp] theorem vector_toggle {K j : ℕ} (r : SubdivisionRelationIndex K j) :
    r.toggle.vector = PolytopeCarrier.antipodeLinear K j r.vector := by
  cases h : r.antipodal <;>
    simp [toggle, vector, h, PolytopeCarrier.antipodeLinear_involutive]

end SubdivisionRelationIndex

/-- Linear combinations of explicitly paired subdivision relations. -/
noncomputable def subdivisionRelationLinear (K j : ℕ) :
    (SubdivisionRelationIndex K j →₀ F₂) →ₗ[F₂]
      PolytopeCarrier.FreePolyChain K j :=
  Finsupp.linearCombination F₂ SubdivisionRelationIndex.vector

theorem range_subdivisionRelationLinear (K j : ℕ) :
    LinearMap.range (subdivisionRelationLinear K j) = subdivisionSubmodule K j := by
  rw [subdivisionRelationLinear, Finsupp.range_linearCombination]
  congr 1
  ext z
  constructor
  · rintro ⟨r, rfl⟩
    refine ⟨r.polytope, r.subdivision, ?_⟩
    cases h : r.antipodal <;> simp [SubdivisionRelationIndex.vector, h]
  · rintro ⟨P, S, h | h⟩
    · refine ⟨⟨P, S, false⟩, ?_⟩
      simpa [SubdivisionRelationIndex.vector] using h.symm
    · refine ⟨⟨P, S, true⟩, ?_⟩
      simpa [SubdivisionRelationIndex.vector] using h.symm

theorem subdivisionRelationLinear_equivariant (K j : ℕ)
    (z : SubdivisionRelationIndex K j →₀ F₂) :
    subdivisionRelationLinear K j
        (basisInvolution SubdivisionRelationIndex.toggle z) =
      PolytopeCarrier.antipodeLinear K j (subdivisionRelationLinear K j z) := by
  classical
  induction z using Finsupp.induction with
  | zero => simp
  | @single_add r a z hr ha ih =>
      rw [map_add, map_add, ih]
      congr 1
      simp [basisInvolution, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single, subdivisionRelationLinear,
        Finsupp.linearCombination_single, SubdivisionRelationIndex.vector_toggle]

/-- Antipodal action on subdivision-invariant chains. -/
noncomputable def polyChainAntipode (K j : ℕ) : PolyChain K j →ₗ[F₂] PolyChain K j :=
  Submodule.liftQ (subdivisionSubmodule K j)
    ((subdivisionSubmodule K j).mkQ.comp (PolytopeCarrier.antipodeLinear K j))
    (by
      intro z hz
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact antipodeLinear_mem_subdivisionSubmodule K j hz)

@[simp] theorem polyChainAntipode_mk (K j : ℕ)
    (z : PolytopeCarrier.FreePolyChain K j) :
    polyChainAntipode K j (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (PolytopeCarrier.antipodeLinear K j z) := by
  simp [polyChainAntipode, Submodule.liftQ_apply]

@[simp] theorem polyChainAntipode_polytopeClass {K j : ℕ}
    (P : SphericalPolytope K j) :
    polyChainAntipode K j (polytopeClass P) = polytopeClass P.neg := by
  simp [polytopeClass, PolytopeCarrier.antipodeLinear,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, PolytopeCarrier.neg]

theorem polyChainAntipode_involutive (K j : ℕ) (z : PolyChain K j) :
    polyChainAntipode K j (polyChainAntipode K j z) = z := by
  obtain ⟨z, rfl⟩ := (subdivisionSubmodule K j).mkQ_surjective z
  simp [PolytopeCarrier.antipodeLinear_involutive]

theorem SphericalPolytope.not_exists_above_sphere_dimension {K j : ℕ}
    (hdegree : K - 2 < j) : IsEmpty (SphericalPolytope K j) := by
  constructor
  intro P
  have hle := Submodule.finrank_le
    (Submodule.span ℝ (Set.range P.cone.generator))
  rw [P.dimension, rootSpace_finrank] at hle
  omega

theorem PolytopeCarrier.not_exists_above_sphere_dimension {K j : ℕ}
    (hdegree : K - 2 < j) : IsEmpty (PolytopeCarrier K j) := by
  constructor
  intro P
  induction P using Quotient.inductionOn with
  | _ P => exact SphericalPolytope.not_exists_above_sphere_dimension hdegree |>.false P

/-- There are no target chains above the dimension `K-2` of the root sphere. -/
theorem polyChain_eq_zero_above (K j : ℕ) (hdegree : K - 2 < j)
    (z : PolyChain K j) : z = 0 := by
  obtain ⟨z, rfl⟩ := (subdivisionSubmodule K j).mkQ_surjective z
  have hz : z = 0 := by
    ext P
    exact (PolytopeCarrier.not_exists_above_sphere_dimension hdegree |>.false P).elim
  rw [hz]
  rfl

/-! ## Facets and the polyhedral boundary -/

/-- The subcone generated by a selected set of generators. -/
noncomputable def FiniteCone.subcone {K : ℕ} (C : FiniteCone K)
    (s : Finset (Fin C.generatorCount)) : FiniteCone K where
  generatorCount := s.card
  generator i := C.generator ((s.equivFin.symm i).1)

theorem FiniteCone.IsExposedFaceOf.subset {K : ℕ} {D C : FiniteCone K}
    (h : D.IsExposedFaceOf C) : D.carrier ⊆ C.carrier := by
  obtain ⟨ell, hell, hcarrier⟩ := h
  rw [hcarrier]
  exact fun _ hx => hx.1

/-- A generator-subset presentation of a facet.  The exposed-face condition
ensures this is genuinely a face; the rank condition says its codimension is
one. -/
structure FacetPresentation {K j : ℕ} (P : SphericalPolytope K (j + 1)) where
  generators : Finset (Fin P.cone.generatorCount)
  exposed : (P.cone.subcone generators).IsExposedFaceOf P.cone
  dimension : Module.finrank ℝ
    (Submodule.span ℝ (Set.range (P.cone.subcone generators).generator)) = j + 1
  nontrivial : ∃ i, (P.cone.subcone generators).generator i ≠ 0

namespace FacetPresentation

noncomputable instance {K j : ℕ} (P : SphericalPolytope K (j + 1)) :
    Fintype (FacetPresentation P) :=
  Fintype.ofInjective FacetPresentation.generators (by
    intro F G h
    cases F
    cases G
    simp_all)

noncomputable instance {K j : ℕ} (P : SphericalPolytope K (j + 1)) :
    DecidableEq (FacetPresentation P) := Classical.decEq _

/-- The spherical polytope represented by a facet presentation. -/
noncomputable def toPolytope {K j : ℕ} {P : SphericalPolytope K (j + 1)}
    (F : FacetPresentation P) : SphericalPolytope K j where
  cone := P.cone.subcone F.generators
  pointed := by
    intro x hx hnx
    exact P.pointed x (F.exposed.subset hx) (F.exposed.subset hnx)
  dimension := F.dimension
  nontrivial := F.nontrivial

end FacetPresentation

/-- Distinct extensional facets of a spherical polytope.  Taking an image
removes duplicate generator-subset presentations of the same face. -/
noncomputable def facetCarriers {K j : ℕ} (P : SphericalPolytope K (j + 1)) :
    Finset (PolytopeCarrier K j) := by
  classical
  exact Finset.univ.image fun F : FacetPresentation P =>
    Quotient.mk (polytopeSetoid K j) F.toPolytope

/-- Sum of all facets, first landing in the subdivision quotient in the next
lower degree. -/
noncomputable def polytopeBoundaryClass {K j : ℕ}
    (P : SphericalPolytope K (j + 1)) : PolyChain K j :=
  ∑ F ∈ facetCarriers P,
    Submodule.Quotient.mk (Finsupp.single F 1)

/-- A chosen finite-cone presentation of an extensional polytope.  Later
face-poset lemmas prove that computations made from this representative agree
with every other presentation. -/
noncomputable def PolytopeCarrier.representative {K j : ℕ}
    (P : PolytopeCarrier K j) : SphericalPolytope K j := Quotient.out P

theorem PolytopeCarrier.representative_carrier {K j : ℕ}
    (P : PolytopeCarrier K j) :
    P.representative.carrier =
      (Quotient.out P).carrier := rfl

/-- Boundary on free extensional-polytope chains. -/
noncomputable def freePolyBoundary (K j : ℕ) :
    PolytopeCarrier.FreePolyChain K (j + 1) →ₗ[F₂] PolyChain K j :=
  Finsupp.lift (PolyChain K j) F₂ (PolytopeCarrier K (j + 1))
    fun P => polytopeBoundaryClass P.representative

@[simp] theorem freePolyBoundary_single (K j : ℕ)
    (P : PolytopeCarrier K (j + 1)) :
    freePolyBoundary K j (Finsupp.single P 1) =
      polytopeBoundaryClass P.representative := by
  simp [freePolyBoundary]

end Norine
