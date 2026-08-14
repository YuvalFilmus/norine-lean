import Norine.PolyhedralRefinement
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Polyhedral incidence

This file supplies the finite-dimensional incidence facts used in
Proposition 4.5.  We begin with an explicit affine base for a pointed finite
cone.  The positive functional is the sum of the constructive dual
generators, so no choice of a separating hyperplane is hidden.
-/

namespace Norine

namespace FiniteCone

noncomputable def affineBaseGenerator {K : ℕ} (C : FiniteCone K)
    (i : C.NonzeroGenerator) : RootSpace K :=
  (C.dualSum (C.generator i.1))⁻¹ • C.generator i.1

theorem dualSum_generator_pos {K : ℕ} (C : FiniteCone K)
    (hC : C.IsPointed) (i : C.NonzeroGenerator) :
    0 < C.dualSum (C.generator i.1) := by
  letI : Nonempty C.NonzeroGenerator := ⟨i⟩
  exact C.dualSum_pos_of_mem_ne_zero hC (C.generator_mem_carrier i.1) i.2

@[simp] theorem dualSum_affineBaseGenerator {K : ℕ} (C : FiniteCone K)
    (hC : C.IsPointed) (i : C.NonzeroGenerator) :
    C.dualSum (C.affineBaseGenerator i) = 1 := by
  rw [affineBaseGenerator, map_smul, smul_eq_mul,
    inv_mul_cancel₀ (ne_of_gt (C.dualSum_generator_pos hC i))]

theorem affineBaseGenerator_mem_carrier {K : ℕ} (C : FiniteCone K)
    (hC : C.IsPointed) (i : C.NonzeroGenerator) :
    C.affineBaseGenerator i ∈ C.carrier := by
  exact C.smul_mem_carrier
    (inv_nonneg.mpr (C.dualSum_generator_pos hC i).le)
    (C.generator_mem_carrier i.1)

noncomputable def affineBase {K : ℕ} (C : FiniteCone K) :
    Set (RootSpace K) := convexHull ℝ (Set.range C.affineBaseGenerator)

theorem affineBase_compact {K : ℕ} (C : FiniteCone K) :
    IsCompact C.affineBase := by
  exact Set.Finite.isCompact_convexHull (Set.finite_range _)

theorem affineBase_convex {K : ℕ} (C : FiniteCone K) :
    Convex ℝ C.affineBase := convex_convexHull ℝ _

theorem affineBase_nonempty {K : ℕ} (C : FiniteCone K)
    [Nonempty C.NonzeroGenerator] : C.affineBase.Nonempty := by
  let i : C.NonzeroGenerator := Classical.choice inferInstance
  exact ⟨C.affineBaseGenerator i,
    subset_convexHull ℝ _ (Set.mem_range_self i)⟩

theorem affineBase_subset_carrier {K : ℕ} (C : FiniteCone K)
    (hC : C.IsPointed) : C.affineBase ⊆ C.carrier := by
  apply convexHull_min
  · rintro x ⟨i, rfl⟩
    exact C.affineBaseGenerator_mem_carrier hC i
  · exact C.convex_carrier

theorem dualSum_eq_one_on_affineBase {K : ℕ} (C : FiniteCone K)
    (hC : C.IsPointed) {x : RootSpace K} (hx : x ∈ C.affineBase) :
    C.dualSum x = 1 := by
  rw [affineBase, convexHull_range_eq_exists_affineCombination] at hx
  obtain ⟨s, w, hw, hwsum, hsum⟩ := hx
  rw [Finset.affineCombination_eq_linear_combination s _ w hwsum] at hsum
  rw [← hsum, map_sum]
  simp only [map_smul, C.dualSum_affineBaseGenerator hC, smul_eq_mul,
    mul_one]
  exact hwsum

/-- Every nonzero point of a pointed cone has a unique radial normalization
on the compact affine base. -/
theorem normalize_mem_affineBase {K : ℕ} (C : FiniteCone K)
    (hC : C.IsPointed) [Nonempty C.NonzeroGenerator]
    {x : RootSpace K} (hx : x ∈ C.carrier) (hxne : x ≠ 0) :
    (C.dualSum x)⁻¹ • x ∈ C.affineBase := by
  classical
  have hellx : 0 < C.dualSum x := C.dualSum_pos_of_mem_ne_zero hC hx hxne
  obtain ⟨c, hc, hcx⟩ := hx
  let w : C.NonzeroGenerator → ℝ := fun i ↦
    c i.1 * C.dualSum (C.generator i.1) / C.dualSum x
  have hw (i : C.NonzeroGenerator) : 0 ≤ w i :=
    div_nonneg (mul_nonneg (hc i.1)
      (C.dualSum_generator_pos hC i).le) hellx.le
  have hsumNumerator : ∑ i : C.NonzeroGenerator,
      c i.1 * C.dualSum (C.generator i.1) = C.dualSum x := by
    rw [← hcx, map_sum]
    simp only [map_smul, smul_eq_mul]
    symm
    calc
      (∑ i, c i * C.dualSum (C.generator i)) =
          ∑ i ∈ Finset.univ.filter (fun i ↦ C.generator i ≠ 0),
            c i * C.dualSum (C.generator i) := by
        symm
        apply Finset.sum_filter_of_ne
        intro i hi hterm
        by_contra hzero
        exact hterm (by simp [hzero])
      _ = ∑ i : C.NonzeroGenerator,
          c i.1 * C.dualSum (C.generator i.1) := by
        exact Finset.sum_subtype
          (Finset.univ.filter fun i ↦ C.generator i ≠ 0) (by simp) _
  have hwsum : ∑ i, w i = 1 := by
    simp only [w, ← Finset.sum_div, hsumNumerator]
    exact div_self (ne_of_gt hellx)
  rw [affineBase, convexHull_range_eq_exists_affineCombination]
  refine ⟨Finset.univ, w, fun i _ ↦ hw i, by simpa using hwsum, ?_⟩
  rw [Finset.affineCombination_eq_linear_combination
    Finset.univ C.affineBaseGenerator w (by simpa using hwsum)]
  calc
    ∑ i : C.NonzeroGenerator, w i • C.affineBaseGenerator i =
        ∑ i : C.NonzeroGenerator,
          (C.dualSum x)⁻¹ • (c i.1 • C.generator i.1) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [affineBaseGenerator, smul_smul, smul_smul]
      congr 1
      dsimp [w]
      field_simp [ne_of_gt hellx, ne_of_gt (C.dualSum_generator_pos hC i)]
    _ = ∑ i ∈ Finset.univ.filter (fun i ↦ C.generator i ≠ 0),
          (C.dualSum x)⁻¹ • (c i • C.generator i) := by
      symm
      exact Finset.sum_subtype
        (Finset.univ.filter fun i ↦ C.generator i ≠ 0) (by simp) _
    _ = ∑ i, (C.dualSum x)⁻¹ • (c i • C.generator i) := by
      apply Finset.sum_filter_of_ne
      intro i hi hterm
      by_contra hzero
      exact hterm (by simp [hzero])
    _ = (C.dualSum x)⁻¹ • ∑ i, c i • C.generator i :=
      (Finset.smul_sum).symm
    _ = (C.dualSum x)⁻¹ • x := congrArg _ hcx

end FiniteCone

/-! ## Affine coordinates for two-dimensional cones -/

namespace SphericalPolytope

theorem exists_smul_eq_of_submodule_finrank_one {V : Type*}
    [AddCommGroup V] [Module ℝ V] (W : Submodule ℝ V)
    (hfin : Module.finrank ℝ W = 1) {d : W} (hd : d ≠ 0) (z : W) :
    ∃ c : ℝ, c • d = z :=
  exists_smul_eq_of_finrank_eq_one hfin hd z

theorem eq_of_eq_on_affine_line_coordinates {V : Type*}
    [AddCommGroup V] [Module ℝ V]
    (f g : V →ₗ[ℝ] ℝ) (hfin : Module.finrank ℝ (LinearMap.ker f) = 1)
    (d : LinearMap.ker f) (hd : d ≠ 0) (hgd : g d = 1)
    {x y : V} (hfx : f x = f y) (hgxy : g x = g y) : x = y := by
  let z : LinearMap.ker f := ⟨x - y, by
    rw [LinearMap.mem_ker]
    exact (map_sub f x y).trans (sub_eq_zero.mpr hfx)⟩
  obtain ⟨c, hc⟩ := exists_smul_eq_of_submodule_finrank_one
    (LinearMap.ker f) hfin hd z
  have hc0 : c = 0 := by
    have h := congrArg g (congrArg Subtype.val hc)
    simp only [Submodule.coe_smul, map_smul, hgd, smul_eq_mul, mul_one] at h
    have hz : g (z : V) = 0 := by
      change g (x - y) = 0
      rw [map_sub, hgxy, sub_self]
    rwa [hz] at h
  have hz0 : z = 0 := by rw [← hc, hc0, zero_smul]
  exact sub_eq_zero.mp (congrArg Subtype.val hz0)

structure AffineLineCoordinates (V : Type*) [AddCommGroup V] [Module ℝ V] where
  level : V →ₗ[ℝ] ℝ
  coordinate : V →ₗ[ℝ] ℝ
  ker_finrank : Module.finrank ℝ (LinearMap.ker level) = 1
  direction : LinearMap.ker level
  direction_ne : direction ≠ 0
  coordinate_direction : coordinate direction = 1

theorem AffineLineCoordinates.injective_on_level {V : Type*}
    [AddCommGroup V] [Module ℝ V] (A : AffineLineCoordinates V)
    {x y : V} (hlevel : A.level x = A.level y)
    (hcoordinate : A.coordinate x = A.coordinate y) : x = y :=
  eq_of_eq_on_affine_line_coordinates A.level A.coordinate A.ker_finrank
    A.direction A.direction_ne A.coordinate_direction hlevel hcoordinate

/-- The linear span of a spherical polytope's cone. -/
abbrev coneSpan {K j : ℕ} (P : SphericalPolytope K j) :=
  Submodule.span ℝ P.cone.carrier

/-- The strictly positive cone functional, restricted to the cone span. -/
noncomputable def baseFunctional {K j : ℕ} (P : SphericalPolytope K j) :
    P.coneSpan →ₗ[ℝ] ℝ := P.cone.dualSum.domRestrict P.coneSpan

theorem baseFunctional_ne_zero {K j : ℕ} (P : SphericalPolytope K j) :
    P.baseFunctional ≠ 0 := by
  obtain ⟨i, hi⟩ := P.nontrivial
  let v : P.coneSpan := ⟨P.cone.generator i, by
    apply Submodule.subset_span
    exact P.cone.generator_mem_carrier i⟩
  have hpos : 0 < P.baseFunctional v := by
    exact P.cone.dualSum_pos_of_mem_ne_zero P.pointed
      (P.cone.generator_mem_carrier i) hi
  intro hzero
  have : P.baseFunctional v = 0 := by rw [hzero]; rfl
  linarith

theorem coneSpan_finrank {K j : ℕ} (P : SphericalPolytope K j) :
    Module.finrank ℝ P.coneSpan = j + 1 := by
  rw [coneSpan, P.cone.span_carrier, P.dimension]

theorem baseFunctional_ker_finrank_one {K : ℕ}
    (P : SphericalPolytope K 1) :
    Module.finrank ℝ (LinearMap.ker P.baseFunctional) = 1 := by
  let f : Module.Dual ℝ P.coneSpan := P.baseFunctional
  have hf : f ≠ 0 := by simpa [f] using P.baseFunctional_ne_zero
  have h := @Module.Dual.finrank_ker_add_one_of_ne_zero
    ℝ P.coneSpan inferInstance inferInstance inferInstance f hf inferInstance
  change Module.finrank ℝ (LinearMap.ker P.baseFunctional) + 1 =
      Module.finrank ℝ P.coneSpan at h
  rw [P.coneSpan_finrank] at h
  omega

theorem baseFunctional_ker_ne_bot {K : ℕ}
    (P : SphericalPolytope K 1) :
    LinearMap.ker P.baseFunctional ≠ ⊥ := by
  intro hbot
  have hfin : Module.finrank ℝ (LinearMap.ker P.baseFunctional) = 0 := by
    rw [hbot, finrank_bot]
  rw [P.baseFunctional_ker_finrank_one] at hfin
  omega

theorem exists_baseDirectionVal {K : ℕ} (P : SphericalPolytope K 1) :
    ∃ d ∈ LinearMap.ker P.baseFunctional, d ≠ 0 :=
  Submodule.exists_mem_ne_zero_of_ne_bot P.baseFunctional_ker_ne_bot

noncomputable def baseDirectionVal {K : ℕ} (P : SphericalPolytope K 1) :
    P.coneSpan := Classical.choose P.exists_baseDirectionVal

theorem baseDirectionVal_mem {K : ℕ} (P : SphericalPolytope K 1) :
    P.baseDirectionVal ∈ LinearMap.ker P.baseFunctional :=
  (Classical.choose_spec P.exists_baseDirectionVal).1

theorem baseDirectionVal_ne_zero {K : ℕ} (P : SphericalPolytope K 1) :
    P.baseDirectionVal ≠ 0 :=
  (Classical.choose_spec P.exists_baseDirectionVal).2

/-- A chosen nonzero direction along the affine line containing the base of
a two-dimensional cone. -/
noncomputable def baseDirection {K : ℕ} (P : SphericalPolytope K 1) :
    LinearMap.ker P.baseFunctional :=
  ⟨P.baseDirectionVal, P.baseDirectionVal_mem⟩

theorem baseDirection_ne_zero {K : ℕ} (P : SphericalPolytope K 1) :
    P.baseDirection ≠ 0 := by
  intro h
  apply P.baseDirectionVal_ne_zero
  exact congrArg Subtype.val h

/-- Coordinate along the affine line containing the normalized cone base. -/
noncomputable def baseCoordinate {K : ℕ} (P : SphericalPolytope K 1) :
    P.coneSpan →ₗ[ℝ] ℝ := by
  letI : Module.Free ℝ P.coneSpan :=
    Module.Free.of_divisionRing ℝ P.coneSpan
  exact Classical.choose (Module.Projective.exists_dual_eq_one ℝ (show
      (P.baseDirection : P.coneSpan) ≠ 0 by
    exact Subtype.coe_ne_coe.mpr P.baseDirection_ne_zero))

@[simp] theorem baseCoordinate_direction {K : ℕ}
    (P : SphericalPolytope K 1) :
    P.baseCoordinate (P.baseDirection : P.coneSpan) = 1 := by
  unfold baseCoordinate
  letI : Module.Free ℝ P.coneSpan :=
    Module.Free.of_divisionRing ℝ P.coneSpan
  exact Classical.choose_spec (Module.Projective.exists_dual_eq_one ℝ (show
      (P.baseDirection : P.coneSpan) ≠ 0 by
    exact Subtype.coe_ne_coe.mpr P.baseDirection_ne_zero))

noncomputable def affineLineCoordinates {K : ℕ}
    (P : SphericalPolytope K 1) : AffineLineCoordinates P.coneSpan where
  level := P.baseFunctional
  coordinate := P.baseCoordinate
  ker_finrank := P.baseFunctional_ker_finrank_one
  direction := P.baseDirection
  direction_ne := P.baseDirection_ne_zero
  coordinate_direction := P.baseCoordinate_direction

/-- Extension of the affine-line coordinate to the ambient root space. -/
noncomputable def baseCoordinateAmbient {K : ℕ}
    (P : SphericalPolytope K 1) : RootSpace K →ₗ[ℝ] ℝ :=
  Subspace.dualLift P.coneSpan P.baseCoordinate

@[simp] theorem baseCoordinateAmbient_apply_span {K : ℕ}
    (P : SphericalPolytope K 1) (x : P.coneSpan) :
    P.baseCoordinateAmbient (x : RootSpace K) = P.baseCoordinate x := by
  exact Subspace.dualLift_of_subtype x

theorem affineBase_mem_coneSpan {K j : ℕ} (P : SphericalPolytope K j)
    {x : RootSpace K} (hx : x ∈ P.cone.affineBase) :
    x ∈ P.coneSpan := by
  apply Submodule.subset_span
  exact P.cone.affineBase_subset_carrier P.pointed hx

theorem baseFunctional_eq_one_on_affineBase {K j : ℕ}
    (P : SphericalPolytope K j) {x : RootSpace K}
    (hx : x ∈ P.cone.affineBase) :
    P.baseFunctional ⟨x, P.affineBase_mem_coneSpan hx⟩ = 1 := by
  exact P.cone.dualSum_eq_one_on_affineBase P.pointed hx

/-- The normalized base of a spherical one-polytope is genuinely
one-dimensional, hence contains at least two points. -/
theorem affineBase_not_subsingleton {K : ℕ}
    (P : SphericalPolytope K 1) : ¬ P.cone.affineBase.Subsingleton := by
  intro hsingle
  obtain ⟨p, hp⟩ := P.cone.affineBase_nonempty
  have hpne : p ≠ 0 := by
    intro hp0
    have hpone := P.cone.dualSum_eq_one_on_affineBase P.pointed hp
    simpa [hp0] using hpone
  have hgen (i : Fin P.cone.generatorCount) :
      P.cone.generator i ∈ ℝ ∙ p := by
    by_cases hi : P.cone.generator i = 0
    · rw [hi]
      exact Submodule.zero_mem _
    · let q := (P.cone.dualSum (P.cone.generator i))⁻¹ • P.cone.generator i
      have hq : q ∈ P.cone.affineBase :=
        P.cone.normalize_mem_affineBase P.pointed
          (P.cone.generator_mem_carrier i) hi
      have hqp : q = p := hsingle hq hp
      have hellne : P.cone.dualSum (P.cone.generator i) ≠ 0 :=
        ne_of_gt (P.cone.dualSum_pos_of_mem_ne_zero P.pointed
          (P.cone.generator_mem_carrier i) hi)
      rw [Submodule.mem_span_singleton]
      refine ⟨P.cone.dualSum (P.cone.generator i), ?_⟩
      rw [← hqp]
      dsimp only [q]
      rw [smul_smul, mul_inv_cancel₀ hellne, one_smul]
  have hspanle : Submodule.span ℝ (Set.range P.cone.generator) ≤ ℝ ∙ p := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hgen i
  have hfin := Submodule.finrank_mono hspanle
  rw [P.dimension, finrank_span_singleton hpne] at hfin
  omega

/-- The affine coordinate separates points of the normalized base. -/
theorem baseCoordinate_injective_on_affineBase {K : ℕ}
    (P : SphericalPolytope K 1) (x y : P.coneSpan)
    (hx : (x : RootSpace K) ∈ P.cone.affineBase)
    (hy : (y : RootSpace K) ∈ P.cone.affineBase)
    (hxy : P.baseCoordinate x = P.baseCoordinate y) : x = y := by
  apply P.affineLineCoordinates.injective_on_level
  · exact (P.baseFunctional_eq_one_on_affineBase hx).trans
      (P.baseFunctional_eq_one_on_affineBase hy).symm
  · exact hxy

theorem baseCoordinateAmbient_injective_on_affineBase {K : ℕ}
    (P : SphericalPolytope K 1) {x y : RootSpace K}
    (hx : x ∈ P.cone.affineBase) (hy : y ∈ P.cone.affineBase)
    (hxy : P.baseCoordinateAmbient x = P.baseCoordinateAmbient y) :
    x = y := by
  let xs : P.coneSpan := ⟨x, P.affineBase_mem_coneSpan hx⟩
  let ys : P.coneSpan := ⟨y, P.affineBase_mem_coneSpan hy⟩
  have hxs : xs = ys := by
    apply P.baseCoordinate_injective_on_affineBase xs ys hx hy
    calc
      P.baseCoordinate xs = P.baseCoordinateAmbient x :=
        (P.baseCoordinateAmbient_apply_span xs).symm
      _ = P.baseCoordinateAmbient y := hxy
      _ = P.baseCoordinate ys := P.baseCoordinateAmbient_apply_span ys
  exact congrArg Subtype.val hxs

theorem exists_baseCoordinate_min {K : ℕ} (P : SphericalPolytope K 1) :
    ∃ x ∈ P.cone.affineBase,
      ∀ y ∈ P.cone.affineBase,
        P.baseCoordinateAmbient x ≤ P.baseCoordinateAmbient y := by
  exact P.cone.affineBase_compact.exists_isMinOn P.cone.affineBase_nonempty
    P.baseCoordinateAmbient.continuous_of_finiteDimensional.continuousOn

theorem exists_baseCoordinate_max {K : ℕ} (P : SphericalPolytope K 1) :
    ∃ x ∈ P.cone.affineBase,
      ∀ y ∈ P.cone.affineBase,
        P.baseCoordinateAmbient y ≤ P.baseCoordinateAmbient x := by
  exact P.cone.affineBase_compact.exists_isMaxOn P.cone.affineBase_nonempty
    P.baseCoordinateAmbient.continuous_of_finiteDimensional.continuousOn

noncomputable def baseMinPoint {K : ℕ} (P : SphericalPolytope K 1) :
    RootSpace K := Classical.choose P.exists_baseCoordinate_min

theorem baseMinPoint_mem {K : ℕ} (P : SphericalPolytope K 1) :
    P.baseMinPoint ∈ P.cone.affineBase :=
  (Classical.choose_spec P.exists_baseCoordinate_min).1

theorem baseMinPoint_le {K : ℕ} (P : SphericalPolytope K 1)
    {x : RootSpace K} (hx : x ∈ P.cone.affineBase) :
    P.baseCoordinateAmbient P.baseMinPoint ≤ P.baseCoordinateAmbient x :=
  (Classical.choose_spec P.exists_baseCoordinate_min).2 x hx

noncomputable def baseMaxPoint {K : ℕ} (P : SphericalPolytope K 1) :
    RootSpace K := Classical.choose P.exists_baseCoordinate_max

theorem baseMaxPoint_mem {K : ℕ} (P : SphericalPolytope K 1) :
    P.baseMaxPoint ∈ P.cone.affineBase :=
  (Classical.choose_spec P.exists_baseCoordinate_max).1

theorem le_baseMaxPoint {K : ℕ} (P : SphericalPolytope K 1)
    {x : RootSpace K} (hx : x ∈ P.cone.affineBase) :
    P.baseCoordinateAmbient x ≤ P.baseCoordinateAmbient P.baseMaxPoint :=
  (Classical.choose_spec P.exists_baseCoordinate_max).2 x hx

theorem baseMinPoint_ne_baseMaxPoint {K : ℕ} (P : SphericalPolytope K 1) :
    P.baseMinPoint ≠ P.baseMaxPoint := by
  intro heq
  apply P.affineBase_not_subsingleton
  intro x hx y hy
  have hcoordx : P.baseCoordinateAmbient x =
      P.baseCoordinateAmbient P.baseMinPoint := by
    apply le_antisymm
    · simpa [heq] using P.le_baseMaxPoint hx
    · exact P.baseMinPoint_le hx
  have hcoordy : P.baseCoordinateAmbient y =
      P.baseCoordinateAmbient P.baseMinPoint := by
    apply le_antisymm
    · simpa [heq] using P.le_baseMaxPoint hy
    · exact P.baseMinPoint_le hy
  let xs : P.coneSpan := ⟨x, P.affineBase_mem_coneSpan hx⟩
  let ys : P.coneSpan := ⟨y, P.affineBase_mem_coneSpan hy⟩
  have hxs : xs = ys := by
    apply P.baseCoordinate_injective_on_affineBase xs ys hx hy
    rw [← P.baseCoordinateAmbient_apply_span xs,
      ← P.baseCoordinateAmbient_apply_span ys]
    exact hcoordx.trans hcoordy.symm
  exact congrArg Subtype.val hxs

theorem baseCoordinate_min_lt_max {K : ℕ} (P : SphericalPolytope K 1) :
    P.baseCoordinateAmbient P.baseMinPoint <
      P.baseCoordinateAmbient P.baseMaxPoint := by
  apply lt_of_le_of_ne
  · exact P.baseMinPoint_le P.baseMaxPoint_mem
  · intro heq
    exact P.baseMinPoint_ne_baseMaxPoint
      (P.baseCoordinateAmbient_injective_on_affineBase
        P.baseMinPoint_mem P.baseMaxPoint_mem heq)

/-- The compact normalized base of a spherical one-polytope is precisely the
closed segment between its two coordinate extrema. -/
theorem affineBase_eq_segment {K : ℕ} (P : SphericalPolytope K 1) :
    P.cone.affineBase =
      segment ℝ P.baseMinPoint P.baseMaxPoint := by
  apply Set.Subset.antisymm
  · intro x hx
    let a := P.baseCoordinateAmbient P.baseMinPoint
    let b := P.baseCoordinateAmbient P.baseMaxPoint
    let t := (P.baseCoordinateAmbient x - a) / (b - a)
    have hab : 0 < b - a := sub_pos.mpr P.baseCoordinate_min_lt_max
    have ht0 : 0 ≤ t := div_nonneg
      (sub_nonneg.mpr (P.baseMinPoint_le hx)) hab.le
    have ht1 : t ≤ 1 := by
      apply (div_le_one hab).mpr
      exact sub_le_sub_right (P.le_baseMaxPoint hx) a
    let y := (1 - t) • P.baseMinPoint + t • P.baseMaxPoint
    have hy : y ∈ P.cone.affineBase := by
      apply P.cone.affineBase_convex P.baseMinPoint_mem P.baseMaxPoint_mem
      · linarith
      · exact ht0
      · ring
    have hcoordy : P.baseCoordinateAmbient y =
        P.baseCoordinateAmbient x := by
      simp only [y, map_add, map_smul, smul_eq_mul]
      have habne : b - a ≠ 0 := ne_of_gt hab
      calc
        (1 - t) * a + t * b = a + t * (b - a) := by ring
        _ = a + (P.baseCoordinateAmbient x - a) := by
          change a + ((P.baseCoordinateAmbient x - a) / (b - a)) *
              (b - a) = _
          rw [div_mul_cancel₀ _ habne]
        _ = P.baseCoordinateAmbient x := by ring
    have hxy : x = y := P.baseCoordinateAmbient_injective_on_affineBase
      hx hy hcoordy.symm
    rw [hxy]
    exact ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩
  · exact P.cone.affineBase_convex.segment_subset
      P.baseMinPoint_mem P.baseMaxPoint_mem

theorem baseMinPoint_ne_zero {K : ℕ} (P : SphericalPolytope K 1) :
    P.baseMinPoint ≠ 0 := by
  intro h
  have hone := P.cone.dualSum_eq_one_on_affineBase P.pointed
    P.baseMinPoint_mem
  simpa [h] using hone

theorem baseMaxPoint_ne_zero {K : ℕ} (P : SphericalPolytope K 1) :
    P.baseMaxPoint ≠ 0 := by
  intro h
  have hone := P.cone.dualSum_eq_one_on_affineBase P.pointed
    P.baseMaxPoint_mem
  simpa [h] using hone

/-- Recover a nonzero cone point from its normalized affine-base point. -/
theorem dualSum_smul_normalize {K j : ℕ} (P : SphericalPolytope K j)
    {x : RootSpace K} (hx : x ∈ P.cone.carrier) (hxne : x ≠ 0) :
    P.cone.dualSum x • ((P.cone.dualSum x)⁻¹ • x) = x := by
  rw [smul_smul, mul_inv_cancel₀]
  · exact one_smul ℝ x
  · exact ne_of_gt (P.cone.dualSum_pos_of_mem_ne_zero P.pointed hx hxne)

/-- A homogeneous supporting functional of a two-dimensional pointed cone,
provided its zero face is nonzero and proper, vanishes at exactly one endpoint
of the normalized segment. -/
theorem exposed_zero_at_exactly_one_endpoint {K : ℕ}
    (P : SphericalPolytope K 1) (ell : RootSpace K →ₗ[ℝ] ℝ)
    (hell : ∀ x ∈ P.cone.carrier, 0 ≤ ell x)
    (hnonzero : ∃ x ∈ P.cone.carrier, x ≠ 0 ∧ ell x = 0)
    (hproper : ∃ x ∈ P.cone.carrier, ell x ≠ 0) :
    (ell P.baseMinPoint = 0 ∧ 0 < ell P.baseMaxPoint) ∨
      (0 < ell P.baseMinPoint ∧ ell P.baseMaxPoint = 0) := by
  have hmin0 : 0 ≤ ell P.baseMinPoint :=
    hell _ (P.cone.affineBase_subset_carrier P.pointed P.baseMinPoint_mem)
  have hmax0 : 0 ≤ ell P.baseMaxPoint :=
    hell _ (P.cone.affineBase_subset_carrier P.pointed P.baseMaxPoint_mem)
  obtain ⟨x, hx, hxne, hxell⟩ := hnonzero
  have hnorm := P.cone.normalize_mem_affineBase P.pointed hx hxne
  rw [P.affineBase_eq_segment] at hnorm
  obtain ⟨a, b, ha, hb, hab, hxab⟩ := hnorm
  have hzeroCombination : a * ell P.baseMinPoint +
      b * ell P.baseMaxPoint = 0 := by
    have := congrArg ell hxab
    simp only [map_add, map_smul, smul_eq_mul] at this
    have hinvne : (P.cone.dualSum x)⁻¹ ≠ 0 := inv_ne_zero
      (ne_of_gt (P.cone.dualSum_pos_of_mem_ne_zero P.pointed hx hxne))
    have hleft : ell ((P.cone.dualSum x)⁻¹ • x) = 0 := by
      rw [map_smul, hxell, smul_zero]
    simpa [hxell] using this
  have hendpointZero : ell P.baseMinPoint = 0 ∨ ell P.baseMaxPoint = 0 := by
    by_contra h
    push_neg at h
    have hminpos : 0 < ell P.baseMinPoint := lt_of_le_of_ne hmin0 (Ne.symm h.1)
    have hmaxpos : 0 < ell P.baseMaxPoint := lt_of_le_of_ne hmax0 (Ne.symm h.2)
    have habpos : 0 < a ∨ 0 < b := by
      by_contra hn
      push_neg at hn
      have : a = 0 ∧ b = 0 :=
        ⟨le_antisymm hn.1 ha, le_antisymm hn.2 hb⟩
      linarith
    rcases habpos with hapos | hbpos
    · have : 0 < a * ell P.baseMinPoint + b * ell P.baseMaxPoint :=
        add_pos_of_pos_of_nonneg (mul_pos hapos hminpos) (mul_nonneg hb hmax0)
      linarith
    · have : 0 < a * ell P.baseMinPoint + b * ell P.baseMaxPoint :=
        add_pos_of_nonneg_of_pos (mul_nonneg ha hmin0) (mul_pos hbpos hmaxpos)
      linarith
  have hnotBoth : ¬ (ell P.baseMinPoint = 0 ∧ ell P.baseMaxPoint = 0) := by
    rintro ⟨hmin, hmax⟩
    obtain ⟨y, hy, hyell⟩ := hproper
    by_cases hy0 : y = 0
    · exact hyell (by simp [hy0])
    · have hynorm := P.cone.normalize_mem_affineBase P.pointed hy hy0
      rw [P.affineBase_eq_segment] at hynorm
      obtain ⟨a, b, ha, hb, hab, hyab⟩ := hynorm
      have hz : ell ((P.cone.dualSum y)⁻¹ • y) = 0 := by
        rw [← hyab, map_add, map_smul, map_smul, hmin, hmax]
        simp
      have hinvne : (P.cone.dualSum y)⁻¹ ≠ 0 := inv_ne_zero
        (ne_of_gt (P.cone.dualSum_pos_of_mem_ne_zero P.pointed hy hy0))
      rw [map_smul, smul_eq_mul] at hz
      exact hyell (mul_eq_zero.mp hz |>.resolve_left hinvne)
  rcases hendpointZero with hmin | hmax
  · exact Or.inl ⟨hmin,
      lt_of_le_of_ne hmax0 (fun h ↦ hnotBoth ⟨hmin, h.symm⟩)⟩
  · exact Or.inr ⟨lt_of_le_of_ne hmin0
      (fun h ↦ hnotBoth ⟨h.symm, hmax⟩), hmax⟩

/-- The zero set on the affine base of a proper nonzero exposed face is one
of the two endpoints. -/
theorem exposed_affineBase_zero_set {K : ℕ}
    (P : SphericalPolytope K 1) (ell : RootSpace K →ₗ[ℝ] ℝ)
    (hell : ∀ x ∈ P.cone.carrier, 0 ≤ ell x)
    (hnonzero : ∃ x ∈ P.cone.carrier, x ≠ 0 ∧ ell x = 0)
    (hproper : ∃ x ∈ P.cone.carrier, ell x ≠ 0) :
    {x | x ∈ P.cone.affineBase ∧ ell x = 0} = {P.baseMinPoint} ∨
      {x | x ∈ P.cone.affineBase ∧ ell x = 0} = {P.baseMaxPoint} := by
  rcases P.exposed_zero_at_exactly_one_endpoint ell hell hnonzero hproper with
    hleft | hright
  · left
    ext x
    constructor
    · rintro ⟨hx, hxell⟩
      rw [P.affineBase_eq_segment] at hx
      obtain ⟨a, b, ha, hb, hab, hxab⟩ := hx
      have hz : b * ell P.baseMaxPoint = 0 := by
        have := congrArg ell hxab
        simp only [map_add, map_smul, smul_eq_mul, hleft.1, mul_zero,
          zero_add] at this
        linarith
      have hb0 : b = 0 := (mul_eq_zero.mp hz).resolve_right (ne_of_gt hleft.2)
      have ha1 : a = 1 := by linarith
      rw [hb0, ha1, one_smul, zero_smul, add_zero] at hxab
      exact hxab.symm
    · intro hx
      have : x = P.baseMinPoint := by simpa using hx
      subst x
      exact ⟨P.baseMinPoint_mem, hleft.1⟩
  · right
    ext x
    constructor
    · rintro ⟨hx, hxell⟩
      rw [P.affineBase_eq_segment] at hx
      obtain ⟨a, b, ha, hb, hab, hxab⟩ := hx
      have hz : a * ell P.baseMinPoint = 0 := by
        have := congrArg ell hxab
        simp only [map_add, map_smul, smul_eq_mul, hright.2, mul_zero,
          add_zero] at this
        linarith
      have ha0 : a = 0 := (mul_eq_zero.mp hz).resolve_right (ne_of_gt hright.1)
      have hb1 : b = 1 := by linarith
      rw [ha0, hb1, zero_smul, one_smul, zero_add] at hxab
      exact hxab.symm
    · intro hx
      have : x = P.baseMaxPoint := by simpa using hx
      subst x
      exact ⟨P.baseMaxPoint_mem, hright.2⟩

end SphericalPolytope

namespace FiniteCone

/-- Exposed faces of finitely generated cones are transitive.  The proof
constructs a global supporting functional by adding a sufficiently large
multiple of the support functional of the intermediate face. -/
theorem IsExposedFaceOf.trans {K : ℕ} {E D C : FiniteCone K}
    (hED : E.IsExposedFaceOf D) (hDC : D.IsExposedFaceOf C) :
    E.IsExposedFaceOf C := by
  classical
  obtain ⟨m, hm, hE⟩ := hED
  obtain ⟨ell, hell, hD⟩ := hDC
  let penalty : Fin C.generatorCount → ℝ := fun i ↦
    max 0 (-m (C.generator i) / ell (C.generator i))
  let B : ℝ := ∑ i, penalty i
  let A : ℝ := B + 1
  let n : RootSpace K →ₗ[ℝ] ℝ := m + A • ell
  have hpenalty_nonneg (i : Fin C.generatorCount) : 0 ≤ penalty i :=
    le_max_left _ _
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ hpenalty_nonneg i
  have hB_ge (i : Fin C.generatorCount) : penalty i ≤ B := by
    exact Finset.single_le_sum (fun k _ ↦ hpenalty_nonneg k)
      (Finset.mem_univ i)
  have hn_generator (i : Fin C.generatorCount) :
      ell (C.generator i) ≤ n (C.generator i) := by
    have helli : 0 ≤ ell (C.generator i) :=
      hell _ (C.generator_mem_carrier i)
    by_cases hz : ell (C.generator i) = 0
    · have hgiD : C.generator i ∈ D.carrier := by
        rw [hD]
        exact ⟨C.generator_mem_carrier i, hz⟩
      have hmi : 0 ≤ m (C.generator i) := hm _ hgiD
      simp [n, hz, hmi]
    · have hellpos : 0 < ell (C.generator i) := lt_of_le_of_ne helli (Ne.symm hz)
      have hratio : -m (C.generator i) / ell (C.generator i) ≤ B :=
        (le_max_right 0 _).trans (hB_ge i)
      dsimp [n, A]
      have : -m (C.generator i) ≤ B * ell (C.generator i) :=
        (div_le_iff₀ hellpos).mp hratio
      linarith
  have hn_ge_ell (x : RootSpace K) (hx : x ∈ C.carrier) : ell x ≤ n x := by
    obtain ⟨c, hc, rfl⟩ := hx
    rw [map_sum, map_sum]
    simp only [map_smul, smul_eq_mul]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (hn_generator i) (hc i)
  have hn_nonneg (x : RootSpace K) (hx : x ∈ C.carrier) : 0 ≤ n x :=
    (hell x hx).trans (hn_ge_ell x hx)
  refine ⟨n, hn_nonneg, ?_⟩
  ext x
  constructor
  · intro hxE
    have hxD : x ∈ D.carrier := by
      rw [hE] at hxE
      exact hxE.1
    have hxC : x ∈ C.carrier := by
      rw [hD] at hxD
      exact hxD.1
    have hellx : ell x = 0 := by
      have : x ∈ {y | y ∈ C.carrier ∧ ell y = 0} := by
        rwa [← hD]
      exact this.2
    have hmx : m x = 0 := by
      have : x ∈ {y | y ∈ D.carrier ∧ m y = 0} := by
        rwa [← hE]
      exact this.2
    exact ⟨hxC, by simp [n, hellx, hmx]⟩
  · rintro ⟨hxC, hnx⟩
    have hellx0 : ell x = 0 := by
      have h0 : 0 ≤ ell x := hell x hxC
      have hle : ell x ≤ 0 := by simpa [hnx] using hn_ge_ell x hxC
      exact le_antisymm hle h0
    have hxD : x ∈ D.carrier := by
      rw [hD]
      exact ⟨hxC, hellx0⟩
    have hmx0 : m x = 0 := by
      have : n x = m x := by simp [n, hellx0]
      linarith
    rw [hE]
    exact ⟨hxD, hmx0⟩

/-- A chosen algebraic complement to the span of a finite cone. -/
noncomputable def spanComplement {K : ℕ} (D : FiniteCone K) :
    Submodule ℝ (RootSpace K) :=
  Classical.choose (Submodule.span ℝ D.carrier).exists_isCompl

theorem span_isCompl_spanComplement {K : ℕ} (D : FiniteCone K) :
    IsCompl (Submodule.span ℝ D.carrier) D.spanComplement :=
  Classical.choose_spec (Submodule.span ℝ D.carrier).exists_isCompl

/-- Projection to the chosen complement, with kernel `span D`. -/
noncomputable def quotientProjection {K : ℕ} (D : FiniteCone K) :
    RootSpace K →ₗ[ℝ] RootSpace K :=
  Submodule.IsCompl.projection D.span_isCompl_spanComplement.symm

theorem quotientProjection_ker {K : ℕ} (D : FiniteCone K) :
    LinearMap.ker D.quotientProjection = Submodule.span ℝ D.carrier := by
  exact Submodule.IsCompl.projection_ker
    D.span_isCompl_spanComplement.symm

/-- A complementary-subspace model of the quotient of `C` by `span D`. -/
noncomputable def orthogonalQuotient {K : ℕ} (C D : FiniteCone K) :
    FiniteCone K where
  generatorCount := C.generatorCount
  generator i := D.quotientProjection (C.generator i)

theorem orthogonalQuotient_carrier {K : ℕ} (C D : FiniteCone K) :
    (C.orthogonalQuotient D).carrier =
      {y | ∃ x ∈ C.carrier,
        D.quotientProjection x = y} := by
  classical
  ext y
  constructor
  · rintro ⟨c, hc, hcy⟩
    refine ⟨∑ i, c i • C.generator i, ⟨c, hc, rfl⟩, ?_⟩
    rw [map_sum]
    simpa [orthogonalQuotient] using hcy
  · rintro ⟨x, ⟨c, hc, hcx⟩, rfl⟩
    refine ⟨c, hc, ?_⟩
    rw [← hcx, map_sum]
    simp [orthogonalQuotient]

/-- The quotient-cone span is the image of the parent span under the chosen
complementary projection. -/
theorem span_orthogonalQuotient {K : ℕ} (C D : FiniteCone K)
    (_hDC : D.carrier ⊆ C.carrier) :
    Submodule.span ℝ (Set.range (C.orthogonalQuotient D).generator) =
      Submodule.map D.quotientProjection (Submodule.span ℝ C.carrier) := by
  calc
    Submodule.span ℝ (Set.range (C.orthogonalQuotient D).generator) =
        Submodule.map D.quotientProjection
          (Submodule.span ℝ (Set.range C.generator)) := by
      rw [Submodule.map_span]
      rw [← Set.range_comp]
      rfl
    _ = Submodule.map D.quotientProjection
        (Submodule.span ℝ C.carrier) := by rw [C.span_carrier]

theorem orthogonalQuotient_carrier_eq_of_carrier_eq {K : ℕ}
    {C E D : FiniteCone K} (hCE : C.carrier = E.carrier) :
    (C.orthogonalQuotient D).carrier = (E.orthogonalQuotient D).carrier := by
  rw [orthogonalQuotient_carrier, orthogonalQuotient_carrier, hCE]

theorem orthogonalQuotient_pointed {K : ℕ} {C D : FiniteCone K}
    (hC : C.IsPointed) (hDC : D.IsExposedFaceOf C) :
    (C.orthogonalQuotient D).IsPointed := by
  obtain ⟨ell, hell, hD⟩ := hDC
  intro w hw hnw
  rw [orthogonalQuotient_carrier] at hw hnw
  obtain ⟨x, hxC, hpx⟩ := hw
  obtain ⟨y, hyC, hpy⟩ := hnw
  have hpadd : D.quotientProjection (x + y) = 0 := by
    rw [map_add, hpx, hpy, add_neg_cancel]
  have hxyS : x + y ∈ Submodule.span ℝ D.carrier := by
    rw [← D.quotientProjection_ker, LinearMap.mem_ker]
    exact hpadd
  have hell_span : Submodule.span ℝ D.carrier ≤ LinearMap.ker ell := by
    apply Submodule.span_le.mpr
    intro z hzD
    change ell z = 0
    have : z ∈ {u | u ∈ C.carrier ∧ ell u = 0} := by
      rwa [← hD]
    exact this.2
  have helladd : ell (x + y) = 0 := by
    exact LinearMap.mem_ker.mp (hell_span hxyS)
  have hellx : ell x = 0 := by
    have hx0 := hell x hxC
    have hy0 := hell y hyC
    rw [map_add] at helladd
    linarith
  have hxD : x ∈ D.carrier := by
    rw [hD]
    exact ⟨hxC, hellx⟩
  have hpx0 : D.quotientProjection x = 0 := by
    rw [← LinearMap.mem_ker, D.quotientProjection_ker]
    exact Submodule.subset_span hxD
  rw [hpx0] at hpx
  exact hpx.symm

set_option maxHeartbeats 800000 in
theorem finrank_span_orthogonalQuotient {K : ℕ} (C D : FiniteCone K)
    (hDC : D.carrier ⊆ C.carrier) :
    Module.finrank ℝ
        (Submodule.span ℝ (Set.range (C.orthogonalQuotient D).generator)) +
      Module.finrank ℝ (Submodule.span ℝ D.carrier) =
    Module.finrank ℝ (Submodule.span ℝ C.carrier) := by
  let S := Submodule.span ℝ D.carrier
  let V := Submodule.span ℝ C.carrier
  let T := D.spanComplement
  let L : RootSpace K →ₗ[ℝ] RootSpace K := D.quotientProjection
  let R := Submodule.map L V
  have hSV : S ≤ V := Submodule.span_mono hDC
  have hLR : R ≤ V := by
    rintro y ⟨x, hxV, rfl⟩
    have hsproj :
        Submodule.IsCompl.projection D.span_isCompl_spanComplement x ∈ V :=
      hSV (Submodule.IsCompl.projection_apply_mem
        D.span_isCompl_spanComplement x)
    have heq : L x = x -
        Submodule.IsCompl.projection D.span_isCompl_spanComplement x :=
      Submodule.IsCompl.projection_eq_self_sub_projection
        D.span_isCompl_spanComplement x
    rw [heq]
    exact V.sub_mem hxV hsproj
  have hRT : R ≤ T := by
    rintro y ⟨x, hxV, rfl⟩
    exact Submodule.IsCompl.projection_apply_mem
      D.span_isCompl_spanComplement.symm x
  have hdisjoint : Disjoint S R :=
    D.span_isCompl_spanComplement.disjoint.mono_right hRT
  have hsup : S ⊔ R = V := by
    apply le_antisymm
    · exact sup_le hSV hLR
    · intro x hxV
      rw [Submodule.mem_sup]
      let s := Submodule.IsCompl.projection D.span_isCompl_spanComplement x
      refine ⟨s, Submodule.IsCompl.projection_apply_mem
          D.span_isCompl_spanComplement x,
        L x, ⟨x, hxV, rfl⟩, ?_⟩
      · change Submodule.IsCompl.projection D.span_isCompl_spanComplement x +
          Submodule.IsCompl.projection
            D.span_isCompl_spanComplement.symm x = x
        rw [Submodule.IsCompl.projection_eq_self_sub_projection
          D.span_isCompl_spanComplement x]
        abel
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq S R
  rw [hsup, hdisjoint.eq_bot, finrank_bot, add_zero] at hdim
  rw [C.span_orthogonalQuotient D hDC]
  simpa [S, R, V, add_comm] using hdim.symm

/-- The finitely generated positive ray through `p`. -/
def ray {K : ℕ} (p : RootSpace K) : FiniteCone K where
  generatorCount := 1
  generator _ := p

theorem ray_carrier {K : ℕ} (p : RootSpace K) :
    (ray p).carrier = {x | ∃ a : ℝ, 0 ≤ a ∧ a • p = x} := by
  change positiveSpan (fun _ : Fin 1 ↦ p) = _
  ext x
  constructor
  · rintro ⟨c, hc, hcx⟩
    refine ⟨c 0, hc 0, ?_⟩
    simpa [ray] using hcx
  · rintro ⟨a, ha, rfl⟩
    refine ⟨fun _ ↦ a, fun _ ↦ ha, ?_⟩
    simp [ray]

theorem ray_pointed {K : ℕ} {p : RootSpace K} (hp : p ≠ 0) :
    (ray p).IsPointed := by
  intro x hx hnx
  rw [ray_carrier] at hx hnx
  obtain ⟨a, ha, hax⟩ := hx
  obtain ⟨b, hb, hbnegx⟩ := hnx
  have : (a + b) • p = 0 := by
    rw [add_smul, hax, hbnegx, add_neg_cancel]
  have hab : a + b = 0 := by
    exact (smul_eq_zero.mp this).resolve_right hp
  have ha0 : a = 0 := by linarith
  rw [← hax, ha0, zero_smul]

theorem span_ray_carrier {K : ℕ} (p : RootSpace K) :
    Submodule.span ℝ (ray p).carrier = ℝ ∙ p := by
  rw [ray_carrier]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨a, ha, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self p)
  · apply Submodule.span_le.mpr
    rintro _ rfl
    apply Submodule.subset_span
    exact ⟨1, zero_le_one, by simp⟩

end FiniteCone

namespace SphericalPolytope

/-- The spherical zero-polytope given by an endpoint ray. -/
def endpointPolytope {K : ℕ} (p : RootSpace K) (hp : p ≠ 0) :
    SphericalPolytope K 0 where
  cone := FiniteCone.ray p
  pointed := FiniteCone.ray_pointed hp
  dimension := by
    rw [← (FiniteCone.ray p).span_carrier,
      FiniteCone.span_ray_carrier, finrank_span_singleton hp]
  nontrivial := by
    refine ⟨(⟨0, by decide⟩ : Fin 1), ?_⟩
    simpa [FiniteCone.ray] using hp

theorem endpointPolytope_cone_carrier {K : ℕ} (p : RootSpace K) (hp : p ≠ 0) :
    (endpointPolytope p hp).cone.carrier =
      {x | ∃ a : ℝ, 0 ≤ a ∧ a • p = x} :=
  FiniteCone.ray_carrier p

noncomputable def minSupport {K : ℕ} (P : SphericalPolytope K 1) :
    RootSpace K →ₗ[ℝ] ℝ :=
  P.baseCoordinateAmbient -
    P.baseCoordinateAmbient P.baseMinPoint • P.cone.dualSum

noncomputable def maxSupport {K : ℕ} (P : SphericalPolytope K 1) :
    RootSpace K →ₗ[ℝ] ℝ :=
  P.baseCoordinateAmbient P.baseMaxPoint • P.cone.dualSum -
    P.baseCoordinateAmbient

theorem minSupport_apply_affineBase {K : ℕ} (P : SphericalPolytope K 1)
    {x : RootSpace K} (hx : x ∈ P.cone.affineBase) :
    P.minSupport x = P.baseCoordinateAmbient x -
      P.baseCoordinateAmbient P.baseMinPoint := by
  simp [minSupport, P.cone.dualSum_eq_one_on_affineBase P.pointed hx]

theorem maxSupport_apply_affineBase {K : ℕ} (P : SphericalPolytope K 1)
    {x : RootSpace K} (hx : x ∈ P.cone.affineBase) :
    P.maxSupport x = P.baseCoordinateAmbient P.baseMaxPoint -
      P.baseCoordinateAmbient x := by
  simp [maxSupport, P.cone.dualSum_eq_one_on_affineBase P.pointed hx]

theorem minSupport_nonneg {K : ℕ} (P : SphericalPolytope K 1)
    (x : RootSpace K) (hx : x ∈ P.cone.carrier) : 0 ≤ P.minSupport x := by
  by_cases hx0 : x = 0
  · subst x; simp
  · have hdpos := P.cone.dualSum_pos_of_mem_ne_zero P.pointed hx hx0
    have hn := P.cone.normalize_mem_affineBase P.pointed hx hx0
    have hbase : 0 ≤ P.minSupport ((P.cone.dualSum x)⁻¹ • x) := by
      rw [P.minSupport_apply_affineBase hn]
      exact sub_nonneg.mpr (P.baseMinPoint_le hn)
    rw [map_smul, smul_eq_mul] at hbase
    nlinarith [inv_pos.mpr hdpos]

theorem maxSupport_nonneg {K : ℕ} (P : SphericalPolytope K 1)
    (x : RootSpace K) (hx : x ∈ P.cone.carrier) : 0 ≤ P.maxSupport x := by
  by_cases hx0 : x = 0
  · subst x; simp
  · have hdpos := P.cone.dualSum_pos_of_mem_ne_zero P.pointed hx hx0
    have hn := P.cone.normalize_mem_affineBase P.pointed hx hx0
    have hbase : 0 ≤ P.maxSupport ((P.cone.dualSum x)⁻¹ • x) := by
      rw [P.maxSupport_apply_affineBase hn]
      exact sub_nonneg.mpr (P.le_baseMaxPoint hn)
    rw [map_smul, smul_eq_mul] at hbase
    nlinarith [inv_pos.mpr hdpos]

theorem minSupport_affineBase_zero_set {K : ℕ}
    (P : SphericalPolytope K 1) :
    {x | x ∈ P.cone.affineBase ∧ P.minSupport x = 0} =
      {P.baseMinPoint} := by
  ext x
  constructor
  · rintro ⟨hx, hz⟩
    rw [P.minSupport_apply_affineBase hx, sub_eq_zero] at hz
    exact P.baseCoordinateAmbient_injective_on_affineBase hx
      P.baseMinPoint_mem hz
  · intro hx
    have hxp : x = P.baseMinPoint := by simpa using hx
    subst x
    exact ⟨P.baseMinPoint_mem, by
      rw [P.minSupport_apply_affineBase P.baseMinPoint_mem, sub_self]⟩

theorem maxSupport_affineBase_zero_set {K : ℕ}
    (P : SphericalPolytope K 1) :
    {x | x ∈ P.cone.affineBase ∧ P.maxSupport x = 0} =
      {P.baseMaxPoint} := by
  ext x
  constructor
  · rintro ⟨hx, hz⟩
    rw [P.maxSupport_apply_affineBase hx, sub_eq_zero] at hz
    exact P.baseCoordinateAmbient_injective_on_affineBase hx
      P.baseMaxPoint_mem hz.symm
  · intro hx
    have hxp : x = P.baseMaxPoint := by simpa using hx
    subst x
    exact ⟨P.baseMaxPoint_mem, by
      rw [P.maxSupport_apply_affineBase P.baseMaxPoint_mem, sub_self]⟩

/-- A homogeneous exposed face whose normalized section is the singleton
`p` is exactly the positive ray through `p`. -/
theorem exposed_cone_eq_ray_of_base_zero_singleton {K : ℕ}
    (P : SphericalPolytope K 1) (ell : RootSpace K →ₗ[ℝ] ℝ)
    (hell : ∀ x ∈ P.cone.carrier, 0 ≤ ell x) (p : RootSpace K)
    (hp : {x | x ∈ P.cone.affineBase ∧ ell x = 0} = {p}) :
    {x | x ∈ P.cone.carrier ∧ ell x = 0} =
      (FiniteCone.ray p).carrier := by
  ext x
  constructor
  · rintro ⟨hx, hxell⟩
    by_cases hx0 : x = 0
    · subst x
      rw [FiniteCone.ray_carrier]
      exact ⟨0, le_rfl, zero_smul ℝ p⟩
    · have hnorm := P.cone.normalize_mem_affineBase P.pointed hx hx0
      have hnell : ell ((P.cone.dualSum x)⁻¹ • x) = 0 := by
        rw [map_smul, hxell, smul_zero]
      have hmem : (P.cone.dualSum x)⁻¹ • x = p := by
        have : (P.cone.dualSum x)⁻¹ • x ∈
            {y | y ∈ P.cone.affineBase ∧ ell y = 0} := ⟨hnorm, hnell⟩
        rw [hp] at this
        simpa using this
      rw [FiniteCone.ray_carrier]
      refine ⟨P.cone.dualSum x,
        (P.cone.dualSum_pos_of_mem_ne_zero P.pointed hx hx0).le, ?_⟩
      rw [← hmem]
      exact P.dualSum_smul_normalize hx hx0
  · intro hx
    rw [FiniteCone.ray_carrier] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    have hpbase : p ∈ P.cone.affineBase ∧ ell p = 0 := by
      have : p ∈ ({p} : Set (RootSpace K)) := Set.mem_singleton p
      rwa [← hp] at this
    exact ⟨P.cone.smul_mem_carrier ha
      (P.cone.affineBase_subset_carrier P.pointed hpbase.1), by
        rw [map_smul, hpbase.2, smul_zero]⟩

end SphericalPolytope

namespace FacetPresentation

/-- Construct a facet from a supporting functional whose normalized zero
section is a specified nonzero endpoint. -/
noncomputable def ofSingletonBaseZero {K : ℕ} (P : SphericalPolytope K 1)
    (ell : RootSpace K →ₗ[ℝ] ℝ)
    (hell : ∀ x ∈ P.cone.carrier, 0 ≤ ell x) (p : RootSpace K)
    (hpne : p ≠ 0)
    (hzero : {x | x ∈ P.cone.affineBase ∧ ell x = 0} = {p}) :
    FacetPresentation P := by
  let s := P.cone.exposedGeneratorSubset ell
  have hsub : (P.cone.subcone s).carrier = (FiniteCone.ray p).carrier :=
    (P.cone.subcone_exposedGeneratorSubset_carrier ell hell).trans
      (P.exposed_cone_eq_ray_of_base_zero_singleton ell hell p hzero)
  have hdim : Module.finrank ℝ
      (Submodule.span ℝ (Set.range (P.cone.subcone s).generator)) = 1 := by
    rw [← (P.cone.subcone s).span_carrier, hsub,
      FiniteCone.span_ray_carrier, finrank_span_singleton hpne]
  refine
    { generators := s
      exposed := ⟨ell, hell,
        P.cone.subcone_exposedGeneratorSubset_carrier ell hell⟩
      dimension := hdim
      nontrivial := ?_ }
  by_contra h
  simp only [not_exists, not_not] at h
  have hz : (P.cone.subcone s).generator = 0 := funext h
  have hspan : Submodule.span ℝ
      (Set.range (P.cone.subcone s).generator) = ⊥ := by
    rw [hz]
    simp
  rw [hspan, finrank_bot] at hdim
  omega

noncomputable def minFacet {K : ℕ} (P : SphericalPolytope K 1) :
    FacetPresentation P :=
  ofSingletonBaseZero P P.minSupport P.minSupport_nonneg P.baseMinPoint
    P.baseMinPoint_ne_zero P.minSupport_affineBase_zero_set

noncomputable def maxFacet {K : ℕ} (P : SphericalPolytope K 1) :
    FacetPresentation P :=
  ofSingletonBaseZero P P.maxSupport P.maxSupport_nonneg P.baseMaxPoint
    P.baseMaxPoint_ne_zero P.maxSupport_affineBase_zero_set

theorem minFacet_cone_carrier {K : ℕ} (P : SphericalPolytope K 1) :
    (minFacet P).toPolytope.cone.carrier =
      (FiniteCone.ray P.baseMinPoint).carrier := by
  exact (P.cone.subcone_exposedGeneratorSubset_carrier P.minSupport
    P.minSupport_nonneg).trans
      (P.exposed_cone_eq_ray_of_base_zero_singleton P.minSupport
        P.minSupport_nonneg P.baseMinPoint P.minSupport_affineBase_zero_set)

theorem maxFacet_cone_carrier {K : ℕ} (P : SphericalPolytope K 1) :
    (maxFacet P).toPolytope.cone.carrier =
      (FiniteCone.ray P.baseMaxPoint).carrier := by
  exact (P.cone.subcone_exposedGeneratorSubset_carrier P.maxSupport
    P.maxSupport_nonneg).trans
      (P.exposed_cone_eq_ray_of_base_zero_singleton P.maxSupport
        P.maxSupport_nonneg P.baseMaxPoint P.maxSupport_affineBase_zero_set)

/-- Every facet of a spherical one-polytope is one of the two endpoint
rays of its normalized affine base. -/
theorem cone_carrier_eq_endpoint {K : ℕ} (P : SphericalPolytope K 1)
    (F : FacetPresentation P) :
    F.toPolytope.cone.carrier =
        (FiniteCone.ray P.baseMinPoint).carrier ∨
      F.toPolytope.cone.carrier =
        (FiniteCone.ray P.baseMaxPoint).carrier := by
  obtain ⟨ell, hell, hface⟩ := F.exposed
  have hnonzero : ∃ x ∈ P.cone.carrier, x ≠ 0 ∧ ell x = 0 := by
    obtain ⟨i, hi⟩ := F.nontrivial
    refine ⟨F.toPolytope.cone.generator i, F.exposed.subset
      (F.toPolytope.cone.generator_mem_carrier i), hi, ?_⟩
    have hm : F.toPolytope.cone.generator i ∈
        {x | x ∈ P.cone.carrier ∧ ell x = 0} := by
      rw [← hface]
      exact F.toPolytope.cone.generator_mem_carrier i
    exact hm.2
  have hproper : ∃ x ∈ P.cone.carrier, ell x ≠ 0 := by
    by_contra h
    simp only [not_exists] at h
    have hzero (x : RootSpace K) (hx : x ∈ P.cone.carrier) : ell x = 0 := by
      by_contra hxell
      exact h x ⟨hx, hxell⟩
    have hcarrier : F.toPolytope.cone.carrier = P.cone.carrier := by
      change (P.cone.subcone F.generators).carrier = P.cone.carrier
      rw [hface]
      ext x
      exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, hzero x hx⟩⟩
    have hspan := congrArg (Submodule.span ℝ) hcarrier
    rw [F.toPolytope.cone.span_carrier, P.cone.span_carrier] at hspan
    have hfin := congrArg
      (fun W : Submodule ℝ (RootSpace K) ↦ Module.finrank ℝ W) hspan
    change Module.finrank ℝ
        (Submodule.span ℝ (Set.range (P.cone.subcone F.generators).generator)) =
      Module.finrank ℝ
        (Submodule.span ℝ (Set.range P.cone.generator)) at hfin
    rw [F.dimension, P.dimension] at hfin
    omega
  rcases P.exposed_affineBase_zero_set ell hell hnonzero hproper with
    hmin | hmax
  · exact Or.inl (hface.trans
      (P.exposed_cone_eq_ray_of_base_zero_singleton ell hell
        P.baseMinPoint hmin))
  · exact Or.inr (hface.trans
      (P.exposed_cone_eq_ray_of_base_zero_singleton ell hell
        P.baseMaxPoint hmax))

end FacetPresentation

namespace SphericalPolytope

noncomputable def minEndpointCarrier {K : ℕ} (P : SphericalPolytope K 1) :
    PolytopeCarrier K 0 :=
  Quotient.mk (polytopeSetoid K 0)
    (endpointPolytope P.baseMinPoint P.baseMinPoint_ne_zero)

noncomputable def maxEndpointCarrier {K : ℕ} (P : SphericalPolytope K 1) :
    PolytopeCarrier K 0 :=
  Quotient.mk (polytopeSetoid K 0)
    (endpointPolytope P.baseMaxPoint P.baseMaxPoint_ne_zero)

theorem minEndpointCarrier_ne_maxEndpointCarrier {K : ℕ}
    (P : SphericalPolytope K 1) :
    P.minEndpointCarrier ≠ P.maxEndpointCarrier := by
  intro hq
  have hsphere := Quotient.exact hq
  have hcone := SphericalPolytope.cone_carrier_eq_of_carrier_eq hsphere
  change (FiniteCone.ray P.baseMinPoint).carrier =
    (FiniteCone.ray P.baseMaxPoint).carrier at hcone
  have hminmem : P.baseMinPoint ∈
      (FiniteCone.ray P.baseMinPoint).carrier := by
    rw [FiniteCone.ray_carrier]
    exact ⟨1, zero_le_one, one_smul ℝ P.baseMinPoint⟩
  rw [hcone, FiniteCone.ray_carrier] at hminmem
  obtain ⟨a, ha, ham⟩ := hminmem
  have haone : a = 1 := by
    have hdual := congrArg P.cone.dualSum ham
    rw [map_smul, smul_eq_mul,
      P.cone.dualSum_eq_one_on_affineBase P.pointed P.baseMaxPoint_mem,
      P.cone.dualSum_eq_one_on_affineBase P.pointed P.baseMinPoint_mem,
      mul_one] at hdual
    exact hdual
  apply P.baseMinPoint_ne_baseMaxPoint
  simpa [haone] using ham.symm

noncomputable def endpointFacets {K : ℕ} (P : SphericalPolytope K 1) :
    Finset (PolytopeCarrier K 0) := by
  classical
  exact {P.minEndpointCarrier, P.maxEndpointCarrier}

theorem facetCarriers_eq_endpoints {K : ℕ} (P : SphericalPolytope K 1) :
    facetCarriers P = P.endpointFacets := by
  classical
  ext Q
  constructor
  · intro hQ
    rw [facetCarriers] at hQ
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hQ
    rcases F.cone_carrier_eq_endpoint P with hmin | hmax
    · have hsphere : F.toPolytope.carrier =
          (endpointPolytope P.baseMinPoint P.baseMinPoint_ne_zero).carrier := by
        ext x
        exact Set.ext_iff.mp hmin x
      have hq : Quotient.mk (polytopeSetoid K 0) F.toPolytope =
          P.minEndpointCarrier := Quotient.sound hsphere
      simpa [endpointFacets, hq]
    · have hsphere : F.toPolytope.carrier =
          (endpointPolytope P.baseMaxPoint P.baseMaxPoint_ne_zero).carrier := by
        ext x
        exact Set.ext_iff.mp hmax x
      have hq : Quotient.mk (polytopeSetoid K 0) F.toPolytope =
          P.maxEndpointCarrier := Quotient.sound hsphere
      simpa [endpointFacets, hq]
  · intro hQ
    simp only [endpointFacets, Finset.mem_insert, Finset.mem_singleton] at hQ
    rcases hQ with rfl | rfl
    · rw [facetCarriers]
      apply Finset.mem_image.mpr
      refine ⟨FacetPresentation.minFacet P, Finset.mem_univ _, ?_⟩
      apply Quotient.sound
      ext x
      exact Set.ext_iff.mp (FacetPresentation.minFacet_cone_carrier P) x
    · rw [facetCarriers]
      apply Finset.mem_image.mpr
      refine ⟨FacetPresentation.maxFacet P, Finset.mem_univ _, ?_⟩
      apply Quotient.sound
      ext x
      exact Set.ext_iff.mp (FacetPresentation.maxFacet_cone_carrier P) x

/-- Proposition 4.6: the boundary of a spherical one-polytope consists of
exactly two vertices, hence has zero augmentation over `F₂`. -/
theorem polyAugmentation_boundaryClass_one {K : ℕ}
    (P : SphericalPolytope K 1) :
    polyAugmentation K (polytopeBoundaryClass P) = 0 := by
  classical
  rw [polytopeBoundaryClass, P.facetCarriers_eq_endpoints, map_sum]
  simp [endpointFacets, P.minEndpointCarrier_ne_maxEndpointCarrier]
  decide

end SphericalPolytope

/-! ## Two-dimensional normal slices -/

/-- A codimension-two exposed face, retaining a finite cone presentation. -/
structure CodimTwoFacePresentation {K j : ℕ}
    (P : SphericalPolytope K (j + 2)) where
  cone : FiniteCone K
  exposed : cone.IsExposedFaceOf P.cone
  dimension : Module.finrank ℝ
    (Submodule.span ℝ (Set.range cone.generator)) = j + 1
  nontrivial : ∃ i, cone.generator i ≠ 0

namespace CodimTwoFacePresentation

/-- A facet of a facet gives a codimension-two exposed face of the parent.
This is the transitivity step used implicitly in Proposition 4.5. -/
noncomputable def ofNestedFacets {K j : ℕ}
    (P : SphericalPolytope K (j + 2))
    (F : FacetPresentation P) (G : FacetPresentation F.toPolytope) :
    CodimTwoFacePresentation P where
  cone := G.toPolytope.cone
  exposed := G.exposed.trans F.exposed
  dimension := G.dimension
  nontrivial := G.nontrivial

theorem carrier_subset_parent {K j : ℕ}
    {P : SphericalPolytope K (j + 2)} (D : CodimTwoFacePresentation P) :
    D.cone.carrier ⊆ P.cone.carrier := D.exposed.subset

/-- The complementary quotient by a codimension-two face is a spherical
one-polytope. -/
noncomputable def normalSlice {K j : ℕ}
    {P : SphericalPolytope K (j + 2)} (D : CodimTwoFacePresentation P) :
    SphericalPolytope K 1 where
  cone := P.cone.orthogonalQuotient D.cone
  pointed := P.cone.orthogonalQuotient_pointed P.pointed D.exposed
  dimension := by
    have hdim := P.cone.finrank_span_orthogonalQuotient D.cone
      D.carrier_subset_parent
    rw [P.cone.span_carrier, D.cone.span_carrier,
      P.dimension, D.dimension] at hdim
    omega
  nontrivial := by
    by_contra h
    simp only [not_exists, not_not] at h
    have hz : (P.cone.orthogonalQuotient D.cone).generator = 0 := funext h
    have hspan : Submodule.span ℝ
        (Set.range (P.cone.orthogonalQuotient D.cone).generator) = ⊥ := by
      rw [hz]
      simp
    have hdim := P.cone.finrank_span_orthogonalQuotient D.cone
      D.carrier_subset_parent
    rw [hspan, finrank_bot, D.cone.span_carrier, D.dimension,
      P.cone.span_carrier, P.dimension] at hdim
    omega

theorem support_vanishes_faceSpan {K j : ℕ}
    {P : SphericalPolytope K (j + 2)} (D : CodimTwoFacePresentation P)
    (F : FacetPresentation P)
    (hDF : D.cone.carrier ⊆ F.toPolytope.cone.carrier) :
    ∃ ell : RootSpace K →ₗ[ℝ] ℝ,
      (∀ x ∈ P.cone.carrier, 0 ≤ ell x) ∧
      F.toPolytope.cone.carrier =
        {x | x ∈ P.cone.carrier ∧ ell x = 0} ∧
      Submodule.span ℝ D.cone.carrier ≤ LinearMap.ker ell := by
  obtain ⟨ell, hell, hF⟩ := F.exposed
  refine ⟨ell, hell, hF, ?_⟩
  apply Submodule.span_le.mpr
  intro x hxD
  change ell x = 0
  have hxF := hDF hxD
  have : x ∈ {y | y ∈ P.cone.carrier ∧ ell y = 0} := by
    rwa [← hF]
  exact this.2

theorem support_quotientProjection {K j : ℕ}
    {P : SphericalPolytope K (j + 2)} (D : CodimTwoFacePresentation P)
    (ell : RootSpace K →ₗ[ℝ] ℝ)
    (hvanish : Submodule.span ℝ D.cone.carrier ≤ LinearMap.ker ell)
    (x : RootSpace K) :
    ell (D.cone.quotientProjection x) = ell x := by
  let h := D.cone.span_isCompl_spanComplement
  have hs : Submodule.IsCompl.projection h x ∈
      Submodule.span ℝ D.cone.carrier :=
    Submodule.IsCompl.projection_apply_mem h x
  have hells : ell (Submodule.IsCompl.projection h x) = 0 :=
    LinearMap.mem_ker.mp (hvanish hs)
  have hp := Submodule.IsCompl.projection_eq_self_sub_projection h x
  change ell (Submodule.IsCompl.projection h.symm x) = ell x
  rw [hp, map_sub, hells, sub_zero]

theorem projectedFace_exposed {K j : ℕ}
    {P : SphericalPolytope K (j + 2)} (D : CodimTwoFacePresentation P)
    (F : FacetPresentation P)
    (hDF : D.cone.carrier ⊆ F.toPolytope.cone.carrier) :
    (F.toPolytope.cone.orthogonalQuotient D.cone).IsExposedFaceOf
      D.normalSlice.cone := by
  obtain ⟨ell, hell, hF, hvanish⟩ := D.support_vanishes_faceSpan F hDF
  refine ⟨ell, ?_, ?_⟩
  · intro y hy
    change y ∈ (P.cone.orthogonalQuotient D.cone).carrier at hy
    rw [FiniteCone.orthogonalQuotient_carrier] at hy
    obtain ⟨x, hxP, rfl⟩ := hy
    rw [D.support_quotientProjection ell hvanish]
    exact hell x hxP
  · change (F.toPolytope.cone.orthogonalQuotient D.cone).carrier =
      {y | y ∈ (P.cone.orthogonalQuotient D.cone).carrier ∧ ell y = 0}
    rw [FiniteCone.orthogonalQuotient_carrier,
      FiniteCone.orthogonalQuotient_carrier]
    ext y
    constructor
    · rintro ⟨x, hxF, rfl⟩
      have hxP : x ∈ P.cone.carrier := F.exposed.subset hxF
      have hxzero : ell x = 0 := by
        have : x ∈ {z | z ∈ P.cone.carrier ∧ ell z = 0} := by
          rwa [← hF]
        exact this.2
      exact ⟨⟨x, hxP, rfl⟩, by
        rw [D.support_quotientProjection ell hvanish, hxzero]⟩
    · rintro ⟨⟨x, hxP, hxy⟩, hyzero⟩
      refine ⟨x, ?_, hxy⟩
      rw [hF]
      refine ⟨hxP, ?_⟩
      rw [← D.support_quotientProjection ell hvanish x, hxy]
      exact hyzero

theorem projectedFace_dimension {K j : ℕ}
    {P : SphericalPolytope K (j + 2)} (D : CodimTwoFacePresentation P)
    (F : FacetPresentation P)
    (hDF : D.cone.carrier ⊆ F.toPolytope.cone.carrier) :
    Module.finrank ℝ (Submodule.span ℝ
      (Set.range (F.toPolytope.cone.orthogonalQuotient D.cone).generator)) = 1 := by
  have hdim := F.toPolytope.cone.finrank_span_orthogonalQuotient D.cone hDF
  rw [F.toPolytope.cone.span_carrier, D.cone.span_carrier] at hdim
  change Module.finrank ℝ (Submodule.span ℝ
      (Set.range (F.toPolytope.cone.orthogonalQuotient D.cone).generator)) +
      Module.finrank ℝ (Submodule.span ℝ (Set.range D.cone.generator)) =
    Module.finrank ℝ (Submodule.span ℝ
      (Set.range (P.cone.subcone F.generators).generator)) at hdim
  rw [F.dimension, D.dimension] at hdim
  omega

theorem projectedFace_nontrivial {K j : ℕ}
    {P : SphericalPolytope K (j + 2)} (D : CodimTwoFacePresentation P)
    (F : FacetPresentation P)
    (hDF : D.cone.carrier ⊆ F.toPolytope.cone.carrier) :
    ∃ i, (F.toPolytope.cone.orthogonalQuotient D.cone).generator i ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  have hz : (F.toPolytope.cone.orthogonalQuotient D.cone).generator = 0 := funext h
  have hspan : Submodule.span ℝ
      (Set.range (F.toPolytope.cone.orthogonalQuotient D.cone).generator) = ⊥ := by
    rw [hz]
    simp
  have hdim := D.projectedFace_dimension F hDF
  rw [hspan, finrank_bot] at hdim
  omega

/-- A codimension-two face is a facet of every parent facet containing it. -/
noncomputable def asFacetOfContaining {K j : ℕ}
    {P : SphericalPolytope K (j + 2)} (D : CodimTwoFacePresentation P)
    (F : FacetPresentation P)
    (hDF : D.cone.carrier ⊆ F.toPolytope.cone.carrier) :
    FacetPresentation F.toPolytope := by
  let ell := Classical.choose D.exposed
  have hell := (Classical.choose_spec D.exposed).1
  have hD := (Classical.choose_spec D.exposed).2
  let s := F.toPolytope.cone.exposedGeneratorSubset ell
  have hellF (x : RootSpace K) (hx : x ∈ F.toPolytope.cone.carrier) :
      0 ≤ ell x := hell x (F.exposed.subset hx)
  have hsub : (F.toPolytope.cone.subcone s).carrier = D.cone.carrier := by
    rw [F.toPolytope.cone.subcone_exposedGeneratorSubset_carrier ell hellF,
      hD]
    ext x
    constructor
    · rintro ⟨hxF, hxell⟩
      exact ⟨F.exposed.subset hxF, hxell⟩
    · rintro ⟨hxP, hxell⟩
      have hxD : x ∈ D.cone.carrier := by
        rw [hD]
        exact ⟨hxP, hxell⟩
      exact ⟨hDF hxD, hxell⟩
  have hdim : Module.finrank ℝ (Submodule.span ℝ
      (Set.range (F.toPolytope.cone.subcone s).generator)) = j + 1 := by
    rw [← (F.toPolytope.cone.subcone s).span_carrier, hsub,
      D.cone.span_carrier, D.dimension]
  refine
    { generators := s
      exposed := ⟨ell, hellF,
        F.toPolytope.cone.subcone_exposedGeneratorSubset_carrier ell hellF⟩
      dimension := hdim
      nontrivial := ?_ }
  by_contra h
  simp only [not_exists, not_not] at h
  have hz : (F.toPolytope.cone.subcone s).generator = 0 := funext h
  have hspan : Submodule.span ℝ
      (Set.range (F.toPolytope.cone.subcone s).generator) = ⊥ := by
    rw [hz]
    simp
  rw [hspan, finrank_bot] at hdim
  omega

theorem asFacetOfContaining_carrier {K j : ℕ}
    {P : SphericalPolytope K (j + 2)} (D : CodimTwoFacePresentation P)
    (F : FacetPresentation P)
    (hDF : D.cone.carrier ⊆ F.toPolytope.cone.carrier) :
    (D.asFacetOfContaining F hDF).toPolytope.cone.carrier =
      D.cone.carrier := by
  let ell := Classical.choose D.exposed
  have hell := (Classical.choose_spec D.exposed).1
  have hD := (Classical.choose_spec D.exposed).2
  let s := F.toPolytope.cone.exposedGeneratorSubset ell
  have hellF (x : RootSpace K) (hx : x ∈ F.toPolytope.cone.carrier) :
      0 ≤ ell x := hell x (F.exposed.subset hx)
  change (F.toPolytope.cone.subcone s).carrier = D.cone.carrier
  rw [F.toPolytope.cone.subcone_exposedGeneratorSubset_carrier ell hellF,
    hD]
  ext x
  constructor
  · rintro ⟨hxF, hxell⟩
    exact ⟨F.exposed.subset hxF, hxell⟩
  · rintro ⟨hxP, hxell⟩
    have hxD : x ∈ D.cone.carrier := by
      rw [hD]
      exact ⟨hxP, hxell⟩
    exact ⟨hDF hxD, hxell⟩

theorem mem_containingFace_iff_projection {K j : ℕ}
    {P : SphericalPolytope K (j + 2)} (D : CodimTwoFacePresentation P)
    (F : FacetPresentation P)
    (hDF : D.cone.carrier ⊆ F.toPolytope.cone.carrier)
    (x : RootSpace K) :
    x ∈ F.toPolytope.cone.carrier ↔
      x ∈ P.cone.carrier ∧
        D.cone.quotientProjection x ∈
          (F.toPolytope.cone.orthogonalQuotient D.cone).carrier := by
  obtain ⟨ell, hell, hF, hvanish⟩ := D.support_vanishes_faceSpan F hDF
  constructor
  · intro hxF
    refine ⟨F.exposed.subset hxF, ?_⟩
    rw [FiniteCone.orthogonalQuotient_carrier]
    exact ⟨x, hxF, rfl⟩
  · rintro ⟨hxP, hproj⟩
    rw [FiniteCone.orthogonalQuotient_carrier] at hproj
    obtain ⟨y, hyF, hxy⟩ := hproj
    rw [hF]
    refine ⟨hxP, ?_⟩
    have hyzero : ell y = 0 := by
      have : y ∈ {z | z ∈ P.cone.carrier ∧ ell z = 0} := by
        rwa [← hF]
      exact this.2
    calc
      ell x = ell (D.cone.quotientProjection x) :=
        (D.support_quotientProjection ell hvanish x).symm
      _ = ell (D.cone.quotientProjection y) := by rw [hxy]
      _ = ell y := D.support_quotientProjection ell hvanish y
      _ = 0 := hyzero

/-- A containing parent facet descends to a facet of the two-dimensional
normal slice. -/
noncomputable def projectedFacet {K j : ℕ}
    {P : SphericalPolytope K (j + 2)} (D : CodimTwoFacePresentation P)
    (F : FacetPresentation P)
    (hDF : D.cone.carrier ⊆ F.toPolytope.cone.carrier) :
    FacetPresentation D.normalSlice := by
  let ell := Classical.choose (D.projectedFace_exposed F hDF)
  have hell := (Classical.choose_spec (D.projectedFace_exposed F hDF)).1
  have hface := (Classical.choose_spec (D.projectedFace_exposed F hDF)).2
  let s := D.normalSlice.cone.exposedGeneratorSubset ell
  have hsub : (D.normalSlice.cone.subcone s).carrier =
      (F.toPolytope.cone.orthogonalQuotient D.cone).carrier := by
    rw [D.normalSlice.cone.subcone_exposedGeneratorSubset_carrier ell hell,
      ← hface]
  have hdim : Module.finrank ℝ (Submodule.span ℝ
      (Set.range (D.normalSlice.cone.subcone s).generator)) = 1 := by
    rw [← (D.normalSlice.cone.subcone s).span_carrier, hsub,
      (F.toPolytope.cone.orthogonalQuotient D.cone).span_carrier]
    exact D.projectedFace_dimension F hDF
  refine
    { generators := s
      exposed := ⟨ell, hell,
        D.normalSlice.cone.subcone_exposedGeneratorSubset_carrier ell hell⟩
      dimension := hdim
      nontrivial := ?_ }
  by_contra h
  simp only [not_exists, not_not] at h
  have hz : (D.normalSlice.cone.subcone s).generator = 0 := funext h
  have hspan : Submodule.span ℝ
      (Set.range (D.normalSlice.cone.subcone s).generator) = ⊥ := by
    rw [hz]
    simp
  rw [hspan, finrank_bot] at hdim
  omega

theorem projectedFacet_carrier {K j : ℕ}
    {P : SphericalPolytope K (j + 2)} (D : CodimTwoFacePresentation P)
    (F : FacetPresentation P)
    (hDF : D.cone.carrier ⊆ F.toPolytope.cone.carrier) :
    (D.projectedFacet F hDF).toPolytope.cone.carrier =
      (F.toPolytope.cone.orthogonalQuotient D.cone).carrier := by
  let ell := Classical.choose (D.projectedFace_exposed F hDF)
  have hell := (Classical.choose_spec (D.projectedFace_exposed F hDF)).1
  have hface := (Classical.choose_spec (D.projectedFace_exposed F hDF)).2
  change (D.normalSlice.cone.subcone
      (D.normalSlice.cone.exposedGeneratorSubset ell)).carrier = _
  exact (D.normalSlice.cone.subcone_exposedGeneratorSubset_carrier ell hell).trans
    hface.symm

/-- A facet of the normal slice lifts to a parent facet containing the
codimension-two face. -/
noncomputable def liftedFacet {K j : ℕ}
    {P : SphericalPolytope K (j + 2)} (D : CodimTwoFacePresentation P)
    (H : FacetPresentation D.normalSlice) : FacetPresentation P := by
  let m := Classical.choose H.exposed
  have hm := (Classical.choose_spec H.exposed).1
  have hH := (Classical.choose_spec H.exposed).2
  let ell : RootSpace K →ₗ[ℝ] ℝ := m.comp D.cone.quotientProjection
  have hell (x : RootSpace K) (hx : x ∈ P.cone.carrier) : 0 ≤ ell x := by
    apply hm
    change D.cone.quotientProjection x ∈
      (P.cone.orthogonalQuotient D.cone).carrier
    rw [FiniteCone.orthogonalQuotient_carrier]
    exact ⟨x, hx, rfl⟩
  let s := P.cone.exposedGeneratorSubset ell
  let L := P.cone.subcone s
  have hL : L.carrier = {x | x ∈ P.cone.carrier ∧ ell x = 0} :=
    P.cone.subcone_exposedGeneratorSubset_carrier ell hell
  have hDL : D.cone.carrier ⊆ L.carrier := by
    intro x hxD
    rw [hL]
    refine ⟨D.exposed.subset hxD, ?_⟩
    have hproj : D.cone.quotientProjection x = 0 := by
      apply LinearMap.mem_ker.mp
      rw [D.cone.quotientProjection_ker]
      exact Submodule.subset_span hxD
    simp [ell, hproj]
  have hquot : (L.orthogonalQuotient D.cone).carrier =
      H.toPolytope.cone.carrier := by
    rw [FiniteCone.orthogonalQuotient_carrier]
    ext y
    constructor
    · rintro ⟨x, hxL, rfl⟩
      have hxzero : ell x = 0 := by
        rw [hL] at hxL
        exact hxL.2
      have hyQ : D.cone.quotientProjection x ∈ D.normalSlice.cone.carrier := by
        change D.cone.quotientProjection x ∈
          (P.cone.orthogonalQuotient D.cone).carrier
        rw [FiniteCone.orthogonalQuotient_carrier]
        have hxP : x ∈ P.cone.carrier := by
          rw [hL] at hxL
          exact hxL.1
        exact ⟨x, hxP, rfl⟩
      change D.cone.quotientProjection x ∈
        (D.normalSlice.cone.subcone H.generators).carrier
      rw [hH]
      exact ⟨hyQ, hxzero⟩
    · intro hyH
      change y ∈ (D.normalSlice.cone.subcone H.generators).carrier at hyH
      rw [hH] at hyH
      have hyQ := hyH.1
      change y ∈ (P.cone.orthogonalQuotient D.cone).carrier at hyQ
      rw [FiniteCone.orthogonalQuotient_carrier] at hyQ
      obtain ⟨x, hxP, hxy⟩ := hyQ
      refine ⟨x, ?_, hxy⟩
      rw [hL]
      refine ⟨hxP, ?_⟩
      change m (D.cone.quotientProjection x) = 0
      rw [hxy]
      exact hyH.2
  have hquotdim : Module.finrank ℝ (Submodule.span ℝ
      (Set.range (L.orthogonalQuotient D.cone).generator)) = 1 := by
    rw [← (L.orthogonalQuotient D.cone).span_carrier, hquot,
      H.toPolytope.cone.span_carrier]
    change Module.finrank ℝ (Submodule.span ℝ
      (Set.range (D.normalSlice.cone.subcone H.generators).generator)) = 1
    exact H.dimension
  have hdimEq := L.finrank_span_orthogonalQuotient D.cone hDL
  have hdim : Module.finrank ℝ (Submodule.span ℝ (Set.range L.generator)) =
      j + 2 := by
    rw [hquotdim, D.cone.span_carrier, D.dimension,
      L.span_carrier] at hdimEq
    omega
  refine
    { generators := s
      exposed := ⟨ell, hell, hL⟩
      dimension := hdim
      nontrivial := ?_ }
  by_contra h
  simp only [not_exists, not_not] at h
  have hz : L.generator = 0 := funext h
  have hspan : Submodule.span ℝ (Set.range L.generator) = ⊥ := by
    rw [hz]
    simp
  rw [hspan, finrank_bot] at hdim
  omega

theorem liftedFacet_contains {K j : ℕ}
    {P : SphericalPolytope K (j + 2)} (D : CodimTwoFacePresentation P)
    (H : FacetPresentation D.normalSlice) :
    D.cone.carrier ⊆ (D.liftedFacet H).toPolytope.cone.carrier := by
  intro x hxD
  let m := Classical.choose H.exposed
  let ell : RootSpace K →ₗ[ℝ] ℝ := m.comp D.cone.quotientProjection
  change x ∈ (P.cone.subcone (P.cone.exposedGeneratorSubset ell)).carrier
  rw [P.cone.subcone_exposedGeneratorSubset_carrier]
  · refine ⟨D.exposed.subset hxD, ?_⟩
    have hproj : D.cone.quotientProjection x = 0 := by
      apply LinearMap.mem_ker.mp
      rw [D.cone.quotientProjection_ker]
      exact Submodule.subset_span hxD
    simp [ell, hproj]
  · intro y hyP
    apply (Classical.choose_spec H.exposed).1
    change D.cone.quotientProjection y ∈
      (P.cone.orthogonalQuotient D.cone).carrier
    rw [FiniteCone.orthogonalQuotient_carrier]
    exact ⟨y, hyP, rfl⟩

theorem liftedFacet_carrier {K j : ℕ}
    {P : SphericalPolytope K (j + 2)} (D : CodimTwoFacePresentation P)
    (H : FacetPresentation D.normalSlice) :
    (D.liftedFacet H).toPolytope.cone.carrier =
      {x | x ∈ P.cone.carrier ∧
        (Classical.choose H.exposed)
          (D.cone.quotientProjection x) = 0} := by
  let m := Classical.choose H.exposed
  have hm := (Classical.choose_spec H.exposed).1
  let ell : RootSpace K →ₗ[ℝ] ℝ := m.comp D.cone.quotientProjection
  change (P.cone.subcone (P.cone.exposedGeneratorSubset ell)).carrier = _
  exact P.cone.subcone_exposedGeneratorSubset_carrier ell (by
    intro x hxP
    apply hm
    change D.cone.quotientProjection x ∈
      (P.cone.orthogonalQuotient D.cone).carrier
    rw [FiniteCone.orthogonalQuotient_carrier]
    exact ⟨x, hxP, rfl⟩)

theorem liftedFacet_quotient_carrier {K j : ℕ}
    {P : SphericalPolytope K (j + 2)} (D : CodimTwoFacePresentation P)
    (H : FacetPresentation D.normalSlice) :
    ((D.liftedFacet H).toPolytope.cone.orthogonalQuotient D.cone).carrier =
      H.toPolytope.cone.carrier := by
  let m := Classical.choose H.exposed
  have hH := (Classical.choose_spec H.exposed).2
  rw [FiniteCone.orthogonalQuotient_carrier]
  ext y
  constructor
  · rintro ⟨x, hxL, rfl⟩
    rw [D.liftedFacet_carrier H] at hxL
    change D.cone.quotientProjection x ∈
      (D.normalSlice.cone.subcone H.generators).carrier
    rw [hH]
    refine ⟨?_, hxL.2⟩
    change D.cone.quotientProjection x ∈
      (P.cone.orthogonalQuotient D.cone).carrier
    rw [FiniteCone.orthogonalQuotient_carrier]
    exact ⟨x, hxL.1, rfl⟩
  · intro hyH
    change y ∈ (D.normalSlice.cone.subcone H.generators).carrier at hyH
    rw [hH] at hyH
    have hyQ := hyH.1
    change y ∈ (P.cone.orthogonalQuotient D.cone).carrier at hyQ
    rw [FiniteCone.orthogonalQuotient_carrier] at hyQ
    obtain ⟨x, hxP, hxy⟩ := hyQ
    refine ⟨x, ?_, hxy⟩
    rw [D.liftedFacet_carrier H]
    refine ⟨hxP, ?_⟩
    rw [hxy]
    exact hyH.2

theorem lifted_projected_carrier {K j : ℕ}
    {P : SphericalPolytope K (j + 2)} (D : CodimTwoFacePresentation P)
    (F : FacetPresentation P)
    (hDF : D.cone.carrier ⊆ F.toPolytope.cone.carrier) :
    (D.liftedFacet (D.projectedFacet F hDF)).toPolytope.cone.carrier =
      F.toPolytope.cone.carrier := by
  let L := D.liftedFacet (D.projectedFacet F hDF)
  have hDL : D.cone.carrier ⊆ L.toPolytope.cone.carrier :=
    D.liftedFacet_contains (D.projectedFacet F hDF)
  have hquot : (L.toPolytope.cone.orthogonalQuotient D.cone).carrier =
      (F.toPolytope.cone.orthogonalQuotient D.cone).carrier := by
    calc
      (L.toPolytope.cone.orthogonalQuotient D.cone).carrier =
          (D.projectedFacet F hDF).toPolytope.cone.carrier :=
        D.liftedFacet_quotient_carrier (D.projectedFacet F hDF)
      _ = (F.toPolytope.cone.orthogonalQuotient D.cone).carrier :=
        D.projectedFacet_carrier F hDF
  ext x
  rw [D.mem_containingFace_iff_projection L hDL,
    D.mem_containingFace_iff_projection F hDF, hquot]

theorem containingFace_carrier_eq_of_projected_eq {K j : ℕ}
    {P : SphericalPolytope K (j + 2)} (D : CodimTwoFacePresentation P)
    (F G : FacetPresentation P)
    (hDF : D.cone.carrier ⊆ F.toPolytope.cone.carrier)
    (hDG : D.cone.carrier ⊆ G.toPolytope.cone.carrier)
    (hproj : (F.toPolytope.cone.orthogonalQuotient D.cone).carrier =
      (G.toPolytope.cone.orthogonalQuotient D.cone).carrier) :
    F.toPolytope.cone.carrier = G.toPolytope.cone.carrier := by
  ext x
  rw [D.mem_containingFace_iff_projection F hDF,
    D.mem_containingFace_iff_projection G hDG, hproj]

theorem projected_lifted_carrier {K j : ℕ}
    {P : SphericalPolytope K (j + 2)} (D : CodimTwoFacePresentation P)
    (H : FacetPresentation D.normalSlice) :
    (D.projectedFacet (D.liftedFacet H) (D.liftedFacet_contains H)).toPolytope.carrier =
      H.toPolytope.carrier := by
  have hcone :
    (D.projectedFacet (D.liftedFacet H)
        (D.liftedFacet_contains H)).toPolytope.cone.carrier =
      H.toPolytope.cone.carrier := by
    calc
      _ = ((D.liftedFacet H).toPolytope.cone.orthogonalQuotient D.cone).carrier :=
        D.projectedFacet_carrier (D.liftedFacet H) (D.liftedFacet_contains H)
      _ = H.toPolytope.cone.carrier := D.liftedFacet_quotient_carrier H
  ext x
  exact Set.ext_iff.mp hcone x

end CodimTwoFacePresentation

/-! Extensional facet carriers with a chosen certified presentation. -/

abbrev FacetCarrierOf {K j : ℕ} (P : SphericalPolytope K (j + 1)) :=
  {Q : PolytopeCarrier K j // Q ∈ facetCarriers P}

namespace FacetCarrierOf

noncomputable instance {K j : ℕ} (P : SphericalPolytope K (j + 1)) :
    Fintype (FacetCarrierOf P) := by
  classical
  exact Fintype.ofFinset (facetCarriers P) (fun _ ↦ Iff.rfl)

theorem card_eq_facetCarriers {K j : ℕ}
    (P : SphericalPolytope K (j + 1)) :
    Fintype.card (FacetCarrierOf P) = (facetCarriers P).card := by
  classical
  exact Fintype.card_ofFinset (facetCarriers P) (fun _ ↦ Iff.rfl)

theorem exists_presentation {K j : ℕ} {P : SphericalPolytope K (j + 1)}
    (Q : FacetCarrierOf P) :
    ∃ F : FacetPresentation P,
      Quotient.mk (polytopeSetoid K j) F.toPolytope = Q.1 := by
  classical
  have hQ := Q.2
  change Q.1 ∈ Finset.univ.image (fun F : FacetPresentation P ↦
    Quotient.mk (polytopeSetoid K j) F.toPolytope) at hQ
  obtain ⟨F, hF, hmk⟩ := Finset.mem_image.mp hQ
  exact ⟨F, hmk⟩

noncomputable def presentation {K j : ℕ}
    {P : SphericalPolytope K (j + 1)} (Q : FacetCarrierOf P) :
    FacetPresentation P := Classical.choose Q.exists_presentation

theorem presentation_mk {K j : ℕ}
    {P : SphericalPolytope K (j + 1)} (Q : FacetCarrierOf P) :
    Quotient.mk (polytopeSetoid K j) Q.presentation.toPolytope = Q.1 :=
  Classical.choose_spec Q.exists_presentation

theorem presentation_carrier {K j : ℕ}
    {P : SphericalPolytope K (j + 1)} (Q : FacetCarrierOf P) :
    Q.presentation.toPolytope.carrier = Q.1.representative.carrier := by
  have h := PolytopeCarrier.representative_carrier_mk Q.presentation.toPolytope
  rw [Q.presentation_mk] at h
  exact h.symm

theorem presentation_cone_carrier {K j : ℕ}
    {P : SphericalPolytope K (j + 1)} (Q : FacetCarrierOf P) :
    Q.presentation.toPolytope.cone.carrier =
      Q.1.representative.cone.carrier :=
  SphericalPolytope.cone_carrier_eq_of_carrier_eq Q.presentation_carrier

end FacetCarrierOf

abbrev ContainingFacetCarrier {K j : ℕ}
    {P : SphericalPolytope K (j + 2)} (D : CodimTwoFacePresentation P) :=
  {Q : FacetCarrierOf P //
    D.cone.carrier ⊆ Q.presentation.toPolytope.cone.carrier}

/-- Parent facets whose boundary contains a fixed lower-dimensional carrier. -/
abbrev IncidentFacetCarrier {K j : ℕ} (P : SphericalPolytope K (j + 2))
    (R : PolytopeCarrier K j) :=
  {Q : FacetCarrierOf P // R ∈ facetCarriers Q.1.representative}

namespace IncidentFacetCarrier

noncomputable instance {K j : ℕ} (P : SphericalPolytope K (j + 2))
    (R : PolytopeCarrier K j) : Fintype (IncidentFacetCarrier P R) := by
  classical
  exact Fintype.ofFinite _

end IncidentFacetCarrier

namespace CodimTwoFacePresentation

noncomputable def ofIncident {K j : ℕ} {P : SphericalPolytope K (j + 2)}
    {R : PolytopeCarrier K j} (Q : IncidentFacetCarrier P R) :
    CodimTwoFacePresentation P := by
  let F := Q.1.presentation
  have hRF : R ∈ facetCarriers F.toPolytope := by
    rw [facetCarriers_eq_of_carrier_eq Q.1.presentation_carrier]
    exact Q.2
  let Rf : FacetCarrierOf F.toPolytope := ⟨R, hRF⟩
  exact ofNestedFacets P F Rf.presentation

theorem ofIncident_carrier {K j : ℕ} {P : SphericalPolytope K (j + 2)}
    {R : PolytopeCarrier K j} (Q : IncidentFacetCarrier P R) :
    (ofIncident Q).cone.carrier = R.representative.cone.carrier := by
  let F := Q.1.presentation
  have hRF : R ∈ facetCarriers F.toPolytope := by
    rw [facetCarriers_eq_of_carrier_eq Q.1.presentation_carrier]
    exact Q.2
  let Rf : FacetCarrierOf F.toPolytope := ⟨R, hRF⟩
  change Rf.presentation.toPolytope.cone.carrier =
    R.representative.cone.carrier
  exact Rf.presentation_cone_carrier

noncomputable def incidentToContaining {K j : ℕ}
    {P : SphericalPolytope K (j + 2)} {R : PolytopeCarrier K j}
    (Q₀ : IncidentFacetCarrier P R) (Q : IncidentFacetCarrier P R) :
    ContainingFacetCarrier (ofIncident Q₀) := by
  refine ⟨Q.1, ?_⟩
  let Rq : FacetCarrierOf Q.1.1.representative := ⟨R, Q.2⟩
  calc
    (ofIncident Q₀).cone.carrier = R.representative.cone.carrier :=
      ofIncident_carrier Q₀
    _ = Rq.presentation.toPolytope.cone.carrier :=
      Rq.presentation_cone_carrier.symm
    _ ⊆ Q.1.1.representative.cone.carrier := Rq.presentation.exposed.subset
    _ = Q.1.presentation.toPolytope.cone.carrier :=
      Q.1.presentation_cone_carrier.symm

noncomputable def containingToIncident {K j : ℕ}
    {P : SphericalPolytope K (j + 2)} {R : PolytopeCarrier K j}
    (Q₀ : IncidentFacetCarrier P R)
    (Q : ContainingFacetCarrier (ofIncident Q₀)) :
    IncidentFacetCarrier P R := by
  classical
  refine ⟨Q.1, ?_⟩
  let A := (ofIncident Q₀).asFacetOfContaining Q.1.presentation Q.2
  have hmk : Quotient.mk (polytopeSetoid K j) A.toPolytope = R := by
    have hcone : A.toPolytope.cone.carrier = R.representative.cone.carrier :=
      ((ofIncident Q₀).asFacetOfContaining_carrier Q.1.presentation Q.2).trans
        (ofIncident_carrier Q₀)
    calc
      Quotient.mk (polytopeSetoid K j) A.toPolytope =
          Quotient.mk (polytopeSetoid K j) R.representative := by
        apply Quotient.sound
        ext x
        exact Set.ext_iff.mp hcone x
      _ = R := Quotient.out_eq R
  have hmem : R ∈ facetCarriers Q.1.presentation.toPolytope := by
    change R ∈ Finset.univ.image (fun G : FacetPresentation Q.1.presentation.toPolytope ↦
      Quotient.mk (polytopeSetoid K j) G.toPolytope)
    exact Finset.mem_image.mpr ⟨A, Finset.mem_univ _, hmk⟩
  rw [facetCarriers_eq_of_carrier_eq Q.1.presentation_carrier] at hmem
  exact hmem

noncomputable def incidentEquivContaining {K j : ℕ}
    {P : SphericalPolytope K (j + 2)} {R : PolytopeCarrier K j}
    (Q₀ : IncidentFacetCarrier P R) :
    IncidentFacetCarrier P R ≃ ContainingFacetCarrier (ofIncident Q₀) where
  toFun := incidentToContaining Q₀
  invFun := containingToIncident Q₀
  left_inv := by intro Q; apply Subtype.ext; rfl
  right_inv := by intro Q; apply Subtype.ext; rfl

noncomputable def toSliceFacetCarrier {K j : ℕ}
    {P : SphericalPolytope K (j + 2)} (D : CodimTwoFacePresentation P)
    (Q : ContainingFacetCarrier D) : FacetCarrierOf D.normalSlice := by
  classical
  let H := D.projectedFacet Q.1.presentation Q.2
  let R : PolytopeCarrier K 0 := Quotient.mk (polytopeSetoid K 0) H.toPolytope
  refine ⟨R, ?_⟩
  change R ∈ Finset.univ.image (fun G : FacetPresentation D.normalSlice ↦
    Quotient.mk (polytopeSetoid K 0) G.toPolytope)
  exact Finset.mem_image.mpr ⟨H, Finset.mem_univ _, rfl⟩

noncomputable def fromSliceFacetCarrier {K j : ℕ}
    {P : SphericalPolytope K (j + 2)} (D : CodimTwoFacePresentation P)
    (R : FacetCarrierOf D.normalSlice) : ContainingFacetCarrier D := by
  classical
  let F := D.liftedFacet R.presentation
  let Q : PolytopeCarrier K (j + 1) :=
    Quotient.mk (polytopeSetoid K (j + 1)) F.toPolytope
  have hQ : Q ∈ facetCarriers P := by
    change Q ∈ Finset.univ.image (fun G : FacetPresentation P ↦
      Quotient.mk (polytopeSetoid K (j + 1)) G.toPolytope)
    exact Finset.mem_image.mpr ⟨F, Finset.mem_univ _, rfl⟩
  let Qf : FacetCarrierOf P := ⟨Q, hQ⟩
  refine ⟨Qf, ?_⟩
  have hpres : Qf.presentation.toPolytope.cone.carrier =
      F.toPolytope.cone.carrier := by
    calc
      Qf.presentation.toPolytope.cone.carrier =
          Qf.1.representative.cone.carrier := Qf.presentation_cone_carrier
      _ = F.toPolytope.cone.carrier := by
        have h := PolytopeCarrier.representative_carrier_mk F.toPolytope
        exact SphericalPolytope.cone_carrier_eq_of_carrier_eq h
  rw [hpres]
  exact D.liftedFacet_contains R.presentation

theorem fromSlice_toSlice {K j : ℕ}
    {P : SphericalPolytope K (j + 2)} (D : CodimTwoFacePresentation P)
    (Q : ContainingFacetCarrier D) :
    D.fromSliceFacetCarrier (D.toSliceFacetCarrier Q) = Q := by
  apply Subtype.ext
  apply Subtype.ext
  let F := Q.1.presentation
  let H := D.projectedFacet F Q.2
  let R := D.toSliceFacetCarrier Q
  let G := R.presentation
  let L := D.liftedFacet G
  have hGHsphere : G.toPolytope.carrier = H.toPolytope.carrier := by
    calc
      G.toPolytope.carrier = R.1.representative.carrier :=
        R.presentation_carrier
      _ = H.toPolytope.carrier := by
        change (PolytopeCarrier.representative
          (Quotient.mk (polytopeSetoid K 0) H.toPolytope)).carrier = _
        exact PolytopeCarrier.representative_carrier_mk H.toPolytope
  have hGH : G.toPolytope.cone.carrier = H.toPolytope.cone.carrier :=
    SphericalPolytope.cone_carrier_eq_of_carrier_eq hGHsphere
  have hproj : (L.toPolytope.cone.orthogonalQuotient D.cone).carrier =
      (F.toPolytope.cone.orthogonalQuotient D.cone).carrier := by
    calc
      _ = G.toPolytope.cone.carrier := D.liftedFacet_quotient_carrier G
      _ = H.toPolytope.cone.carrier := hGH
      _ = _ := D.projectedFacet_carrier F Q.2
  have hLF : L.toPolytope.cone.carrier = F.toPolytope.cone.carrier :=
    D.containingFace_carrier_eq_of_projected_eq L F
      (D.liftedFacet_contains G) Q.2 hproj
  have hquot : Quotient.mk (polytopeSetoid K (j + 1)) L.toPolytope = Q.1 := by
    calc
      Quotient.mk (polytopeSetoid K (j + 1)) L.toPolytope =
          Quotient.mk (polytopeSetoid K (j + 1)) F.toPolytope := by
        apply Quotient.sound
        ext x
        exact Set.ext_iff.mp hLF x
      _ = Q.1 := Q.1.presentation_mk
  exact hquot

theorem toSlice_fromSlice {K j : ℕ}
    {P : SphericalPolytope K (j + 2)} (D : CodimTwoFacePresentation P)
    (R : FacetCarrierOf D.normalSlice) :
    D.toSliceFacetCarrier (D.fromSliceFacetCarrier R) = R := by
  apply Subtype.ext
  let H := R.presentation
  let F := D.liftedFacet H
  let Q := D.fromSliceFacetCarrier R
  let G := Q.1.presentation
  let J := D.projectedFacet G Q.2
  have hGF : G.toPolytope.cone.carrier = F.toPolytope.cone.carrier := by
    calc
      G.toPolytope.cone.carrier = Q.1.1.representative.cone.carrier :=
        Q.1.presentation_cone_carrier
      _ = F.toPolytope.cone.carrier := by
        change (PolytopeCarrier.representative
          (Quotient.mk (polytopeSetoid K (j + 1)) F.toPolytope)).cone.carrier = _
        exact SphericalPolytope.cone_carrier_eq_of_carrier_eq
          (PolytopeCarrier.representative_carrier_mk F.toPolytope)
  have hquotGF : (G.toPolytope.cone.orthogonalQuotient D.cone).carrier =
      (F.toPolytope.cone.orthogonalQuotient D.cone).carrier :=
    FiniteCone.orthogonalQuotient_carrier_eq_of_carrier_eq hGF
  have hJHcone : J.toPolytope.cone.carrier = H.toPolytope.cone.carrier := by
    calc
      J.toPolytope.cone.carrier =
          (G.toPolytope.cone.orthogonalQuotient D.cone).carrier :=
        D.projectedFacet_carrier G Q.2
      _ = (F.toPolytope.cone.orthogonalQuotient D.cone).carrier := hquotGF
      _ = H.toPolytope.cone.carrier := D.liftedFacet_quotient_carrier H
  calc
    (D.toSliceFacetCarrier Q).1 =
        Quotient.mk (polytopeSetoid K 0) J.toPolytope := rfl
    _ = Quotient.mk (polytopeSetoid K 0) H.toPolytope := by
      apply Quotient.sound
      ext x
      exact Set.ext_iff.mp hJHcone x
    _ = R.1 := R.presentation_mk

noncomputable def containingFacetEquivSlice {K j : ℕ}
    {P : SphericalPolytope K (j + 2)} (D : CodimTwoFacePresentation P) :
    ContainingFacetCarrier D ≃ FacetCarrierOf D.normalSlice where
  toFun := D.toSliceFacetCarrier
  invFun := D.fromSliceFacetCarrier
  left_inv := D.fromSlice_toSlice
  right_inv := D.toSlice_fromSlice

noncomputable instance containingFacetCarrierFintype {K j : ℕ}
    {P : SphericalPolytope K (j + 2)} (D : CodimTwoFacePresentation P) :
    Fintype (ContainingFacetCarrier D) :=
  Fintype.ofEquiv (FacetCarrierOf D.normalSlice)
    D.containingFacetEquivSlice.symm

/-- Diamond property: exactly two extensional parent facets contain a fixed
codimension-two face. -/
theorem card_containingFacetCarrier {K j : ℕ}
    {P : SphericalPolytope K (j + 2)} (D : CodimTwoFacePresentation P) :
    Fintype.card (ContainingFacetCarrier D) = 2 := by
  classical
  rw [Fintype.card_congr D.containingFacetEquivSlice]
  rw [FacetCarrierOf.card_eq_facetCarriers]
  rw [D.normalSlice.facetCarriers_eq_endpoints]
  simp [SphericalPolytope.endpointFacets,
    D.normalSlice.minEndpointCarrier_ne_maxEndpointCarrier]

theorem card_incidentFacetCarrier_of_nonempty {K j : ℕ}
    {P : SphericalPolytope K (j + 2)} {R : PolytopeCarrier K j}
    (Q₀ : IncidentFacetCarrier P R) :
    Fintype.card (IncidentFacetCarrier P R) = 2 := by
  classical
  rw [Fintype.card_congr (incidentEquivContaining Q₀)]
  exact card_containingFacetCarrier (ofIncident Q₀)

theorem card_incidentFacetCarrier {K j : ℕ}
    (P : SphericalPolytope K (j + 2)) (R : PolytopeCarrier K j) :
    Fintype.card (IncidentFacetCarrier P R) = 0 ∨
      Fintype.card (IncidentFacetCarrier P R) = 2 := by
  classical
  by_cases h : Nonempty (IncidentFacetCarrier P R)
  · exact Or.inr (card_incidentFacetCarrier_of_nonempty (Classical.choice h))
  · left
    apply Fintype.card_eq_zero_iff.mpr
    exact ⟨fun x ↦ h ⟨x⟩⟩

end CodimTwoFacePresentation

/-! ## The diamond cancellation in the free nested boundary -/

noncomputable def facetFreeSum {K j : ℕ}
    (P : SphericalPolytope K (j + 1)) :
    PolytopeCarrier.FreePolyChain K j :=
  ∑ Q ∈ facetCarriers P, Finsupp.single Q 1

theorem polytopeBoundaryClass_eq_mk_facetFreeSum {K j : ℕ}
    (P : SphericalPolytope K (j + 1)) :
    polytopeBoundaryClass P = Submodule.Quotient.mk (facetFreeSum P) := by
  rw [polytopeBoundaryClass, facetFreeSum]
  change (∑ F ∈ facetCarriers P,
      (subdivisionSubmodule K j).mkQ (Finsupp.single F 1)) =
    (subdivisionSubmodule K j).mkQ
      (∑ Q ∈ facetCarriers P, Finsupp.single Q 1)
  symm
  rw [map_sum]

noncomputable def nestedFacetFreeSum {K j : ℕ}
    (P : SphericalPolytope K (j + 2)) :
    PolytopeCarrier.FreePolyChain K j :=
  ∑ Q ∈ facetCarriers P, facetFreeSum Q.representative

theorem nestedFacetFreeSum_apply {K j : ℕ}
    (P : SphericalPolytope K (j + 2)) (R : PolytopeCarrier K j) :
    nestedFacetFreeSum P R =
      ∑ Q : IncidentFacetCarrier P R, (1 : F₂) := by
  classical
  rw [nestedFacetFreeSum]
  change Finsupp.lapply (R := F₂) R
    (∑ Q ∈ facetCarriers P, facetFreeSum Q.representative) = _
  rw [map_sum]
  let s := (facetCarriers P).filter fun Q ↦ R ∈ facetCarriers Q.representative
  calc
    (∑ Q ∈ facetCarriers P,
        (Finsupp.lapply (R := F₂) R) (facetFreeSum Q.representative)) =
        (∑ Q ∈ facetCarriers P,
          ∑ x ∈ facetCarriers Q.representative,
            if x = R then (1 : F₂) else 0) := by
      apply Finset.sum_congr rfl
      intro Q hQ
      rw [facetFreeSum]
      change Finsupp.lapply (R := F₂) R
        (∑ x ∈ facetCarriers Q.representative, Finsupp.single x 1) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro x hx
      simp [Finsupp.lapply_apply, Finsupp.single_apply]
    _ = (∑ Q ∈ s, (1 : F₂)) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro Q hQ
      by_cases hQR : R ∈ facetCarriers Q.representative
      · have hinner : (∑ x ∈ facetCarriers Q.representative,
            if x = R then (1 : F₂) else 0) = 1 := by
          rw [Finset.sum_eq_single R]
          · simp
          · intro b hb hne
            simp [hne]
          · exact fun hnot ↦ (hnot hQR).elim
        simp [hQR, hinner]
      · have hinner : (∑ x ∈ facetCarriers Q.representative,
            if x = R then (1 : F₂) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro x hx
          simp only [ite_eq_right_iff]
          intro hxR
          subst x
          exact (hQR hx).elim
        simp [hQR, hinner]
    _ = ∑ Q : IncidentFacetCarrier P R, (1 : F₂) := by
      let e : IncidentFacetCarrier P R ≃ {Q // Q ∈ s} :=
        { toFun := fun Q ↦ ⟨Q.1.1, by simp [s, Q.1.2, Q.2]⟩
          invFun := fun Q ↦
            ⟨⟨Q.1, (Finset.mem_filter.mp Q.2).1⟩,
              (Finset.mem_filter.mp Q.2).2⟩
          left_inv := by intro Q; apply Subtype.ext; apply Subtype.ext; rfl
          right_inv := by intro Q; apply Subtype.ext; rfl }
      rw [← Finset.sum_attach]
      exact (Fintype.sum_equiv e (fun _ ↦ (1 : F₂)) (fun _ ↦ (1 : F₂))
        (fun _ ↦ rfl)).symm

theorem nestedFacetFreeSum_zero {K j : ℕ}
    (P : SphericalPolytope K (j + 2)) : nestedFacetFreeSum P = 0 := by
  classical
  ext R
  rw [nestedFacetFreeSum_apply]
  change (∑ _Q : IncidentFacetCarrier P R, (1 : F₂)) = (0 : F₂)
  rcases CodimTwoFacePresentation.card_incidentFacetCarrier P R with h0 | h2
  · rw [Finset.sum_const, Finset.card_univ, h0]
    simp
  · rw [Finset.sum_const, Finset.card_univ, h2]
    decide

theorem freePolyBoundary_facetFreeSum {K j : ℕ}
    (P : SphericalPolytope K (j + 2)) :
    freePolyBoundary K j (facetFreeSum P) =
      Submodule.Quotient.mk (nestedFacetFreeSum P) := by
  classical
  rw [facetFreeSum, map_sum]
  change (∑ Q ∈ facetCarriers P,
      freePolyBoundary K j (Finsupp.single Q 1)) = _
  simp_rw [freePolyBoundary_single]
  have hterm (Q : PolytopeCarrier K (j + 1)) :
      polytopeBoundaryClass Q.representative =
        (subdivisionSubmodule K j).mkQ (facetFreeSum Q.representative) :=
    polytopeBoundaryClass_eq_mk_facetFreeSum Q.representative
  simp_rw [hterm]
  change (∑ Q ∈ facetCarriers P,
      (subdivisionSubmodule K j).mkQ (facetFreeSum Q.representative)) =
    (subdivisionSubmodule K j).mkQ
      (∑ Q ∈ facetCarriers P, facetFreeSum Q.representative)
  symm
  rw [map_sum]

theorem freePolyBoundary_facetFreeSum_zero {K j : ℕ}
    (P : SphericalPolytope K (j + 2)) :
    freePolyBoundary K j (facetFreeSum P) = 0 := by
  rw [freePolyBoundary_facetFreeSum, nestedFacetFreeSum_zero]
  rfl

end Norine
