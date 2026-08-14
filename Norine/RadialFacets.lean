import Norine.RadialChains
import Norine.PolyhedralBoundary

/-! # Facets of an independent radial cone -/

namespace Norine

/-- The coordinate functional dual to one member of an independent family,
extended from its span to the ambient root space. -/
noncomputable def independentCoordinateFunctional {K m : ℕ}
    (v : Fin m → RootSpace K) (hli : LinearIndependent ℝ v) (r : Fin m) :
    RootSpace K →ₗ[ℝ] ℝ :=
  Classical.choose (LinearMap.exists_extend ((Finsupp.lapply r).comp hli.repr))

theorem independentCoordinateFunctional_comp_subtype {K m : ℕ}
    (v : Fin m → RootSpace K) (hli : LinearIndependent ℝ v) (r : Fin m) :
    (independentCoordinateFunctional v hli r).comp
        (Submodule.span ℝ (Set.range v)).subtype =
      (Finsupp.lapply r).comp hli.repr :=
  Classical.choose_spec (LinearMap.exists_extend ((Finsupp.lapply r).comp hli.repr))

theorem independentCoordinateFunctional_apply {K m : ℕ}
    (v : Fin m → RootSpace K) (hli : LinearIndependent ℝ v) (r i : Fin m) :
    independentCoordinateFunctional v hli r (v i) = if i = r then 1 else 0 := by
  let x : Submodule.span ℝ (Set.range v) :=
    ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩
  have hext := LinearMap.congr_fun
    (independentCoordinateFunctional_comp_subtype v hli r) x
  rw [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.comp_apply,
    hli.repr_eq_single i x rfl] at hext
  simpa [x, Finsupp.single_apply, eq_comm] using hext

theorem independentCoordinateFunctional_nonnegative_on_positiveSpan {K m : ℕ}
    (v : Fin m → RootSpace K) (hli : LinearIndependent ℝ v) (r : Fin m)
    {x : RootSpace K} (hx : x ∈ positiveSpan v) :
    0 ≤ independentCoordinateFunctional v hli r x := by
  obtain ⟨c, hc, rfl⟩ := hx
  rw [map_sum]
  simp_rw [map_smul, independentCoordinateFunctional_apply]
  simp [hc r]

theorem generator_mem_positiveSpan {K m : ℕ}
    (v : Fin m → RootSpace K) (r : Fin m) : v r ∈ positiveSpan v := by
  refine ⟨fun i => if i = r then 1 else 0, fun i => by positivity, ?_⟩
  simp

/-- Relative-interior points of an independent positive cone have strictly
positive coordinates.  This is the convex-geometric fact tacitly used when
the paper asserts that the circuit cells have disjoint relative interiors. -/
theorem independentCoordinateFunctional_pos_on_intrinsicInterior {K m : ℕ}
    (v : Fin m → RootSpace K) (hli : LinearIndependent ℝ v) (r : Fin m)
    {x : RootSpace K} (hx : x ∈ intrinsicInterior ℝ (positiveSpan v)) :
    0 < independentCoordinateFunctional v hli r x := by
  let A := affineSpan ℝ (positiveSpan v)
  let ell := independentCoordinateFunctional v hli r
  obtain ⟨y, hy, rfl⟩ := (mem_intrinsicInterior.mp hx)
  have hzero : (0 : RootSpace K) ∈ A :=
    subset_affineSpan ℝ (positiveSpan v) ⟨0, fun _ => le_rfl, by simp⟩
  letI : Nonempty A := ⟨⟨0, hzero⟩⟩
  let f : A →ᵃ[ℝ] ℝ := ell.toAffineMap.comp A.subtype
  have hfcont : Continuous (f : A → ℝ) :=
    AffineMap.continuous_of_finiteDimensional
      (𝕜 := ℝ) (E := A.direction) (F := ℝ) (PE := A) (PF := ℝ) f
  have hfsurj : Function.Surjective f := by
    intro t
    have hvr : v r ∈ A :=
      subset_affineSpan ℝ (positiveSpan v) (generator_mem_positiveSpan v r)
    let q : A := ⟨AffineMap.lineMap (0 : RootSpace K) (v r) t,
      AffineMap.lineMap_mem t hzero hvr⟩
    refine ⟨q, ?_⟩
    simp [f, q, ell, AffineMap.lineMap_apply,
      independentCoordinateFunctional_apply]
  have hfopen : IsOpenMap (f : A → ℝ) :=
    AffineMap.isOpenMap (𝕜 := ℝ) (E := A.direction) (F := ℝ)
      (P := A) (Q := ℝ) f hfcont hfsurj
  have hmono : ((↑) ⁻¹' positiveSpan v : Set A) ⊆ f ⁻¹' Set.Ici 0 := by
    intro z hz
    change 0 ≤ ell z
    exact independentCoordinateFunctional_nonnegative_on_positiveSpan v hli r hz
  have hy' : y ∈ interior (f ⁻¹' Set.Ici 0) := interior_mono hmono hy
  rw [← hfopen.preimage_interior_eq_interior_preimage hfcont,
    interior_Ici] at hy'
  exact hy'

theorem coefficient_eq_zero_of_coordinate_eq_zero {K m : ℕ}
    (v : Fin m → RootSpace K) (hli : LinearIndependent ℝ v) (r : Fin m)
    (c : Fin m → ℝ)
    (hcoord : independentCoordinateFunctional v hli r (∑ i, c i • v i) = 0) :
    c r = 0 := by
  rw [map_sum] at hcoord
  simp_rw [map_smul, independentCoordinateFunctional_apply] at hcoord
  simpa using hcoord

/-- Omitting one vector from an independent positive cone gives an exposed
facet, cut out by its dual coordinate functional. -/
theorem familyCone_delete_isExposedFaceOf {K j : ℕ}
    (v : Fin (j + 2) → RootSpace K) (hli : LinearIndependent ℝ v)
    (r : Fin (j + 2)) :
    (familyCone (deleteFamily v r)).IsExposedFaceOf (familyCone v) := by
  let ell := independentCoordinateFunctional v hli r
  refine ⟨ell, ?_, ?_⟩
  · intro x hx
    exact independentCoordinateFunctional_nonnegative_on_positiveSpan v hli r hx
  · ext x
    constructor
    · rintro ⟨c, hc, hsum⟩
      change (∑ i, c i • deleteFamily v r i) = x at hsum
      let d : Fin (j + 2) → ℝ := Fin.insertNth r 0 c
      have hd_nonneg : ∀ i, 0 ≤ d i := by
        intro i
        by_cases hir : i = r
        · subst i
          simp [d]
        · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hir
          subst i
          simpa [d] using hc k
      have hd_sum : ∑ i, d i • v i = x := by
        rw [Fin.sum_univ_succAbove (fun i => d i • v i) r]
        simp only [d, Fin.insertNth_apply_same, zero_smul, Fin.insertNth_apply_succAbove,
          zero_add]
        exact hsum
      refine ⟨⟨d, hd_nonneg, hd_sum⟩, ?_⟩
      change independentCoordinateFunctional v hli r x = 0
      rw [← hd_sum, map_sum]
      simp_rw [map_smul, independentCoordinateFunctional_apply]
      simp [d]
    · rintro ⟨⟨c, hc, hsum⟩, hell⟩
      let c' : Fin (j + 2) → ℝ := fun i => c i
      have hc' : ∀ i, 0 ≤ c' i := fun i => hc i
      have hsum' : (∑ i, c' i • v i) = x := by
        simpa [c', familyCone] using hsum
      change independentCoordinateFunctional v hli r x = 0 at hell
      have hcr : c' r = 0 := by
        apply coefficient_eq_zero_of_coordinate_eq_zero v hli r c'
        calc
          independentCoordinateFunctional v hli r (∑ i, c' i • v i) =
              independentCoordinateFunctional v hli r x := congrArg _ hsum'
          _ = 0 := hell
      refine ⟨fun k => c' (r.succAbove k), fun k => hc' _, ?_⟩
      change (∑ i, c' (r.succAbove i) • v (r.succAbove i)) = x
      rw [← hsum']
      symm
      rw [Fin.sum_univ_succAbove (fun i => c' i • v i) r, hcr,
        zero_smul, zero_add]

/-- Intrinsic facet relation between spherical polytopes in adjacent degrees. -/
def SphericalPolytope.IsFacetOf {K j : ℕ}
    (Q : SphericalPolytope K j) (P : SphericalPolytope K (j + 1)) : Prop :=
  Q.cone.IsExposedFaceOf P.cone

theorem radialPolytope_delete_isFacetOf {K j : ℕ}
    (v : Fin (j + 2) → RootSpace K)
    (hzero : (0 : RootSpace K) ∉ convexHull ℝ (Set.range v))
    (hli : LinearIndependent ℝ v) (r : Fin (j + 2)) :
    (radialPolytope (deleteFamily v r)
      (zero_not_mem_convexHull_deleteFamily v hzero r)
      (linearIndependent_deleteFamily hli r)).IsFacetOf
        (radialPolytope v hzero hli) :=
  familyCone_delete_isExposedFaceOf v hli r

/-! The generator-subset presentation used by the polyhedral boundary. -/

noncomputable def deleteGeneratorEquiv {j : ℕ} (r : Fin (j + 2)) :
    Fin (j + 1) ≃ {i // i ∈ (Finset.univ.erase r : Finset (Fin (j + 2)))} where
  toFun i := ⟨r.succAbove i, Finset.mem_erase.mpr
    ⟨Fin.succAbove_ne r i, Finset.mem_univ _⟩⟩
  invFun x := Classical.choose
    (Fin.exists_succAbove_eq (Finset.mem_erase.mp x.2).1)
  left_inv i := (Fin.succAboveEmb r).injective (Classical.choose_spec
    (Fin.exists_succAbove_eq (Fin.succAbove_ne r i)))
  right_inv x := by
    apply Subtype.ext
    exact Classical.choose_spec
      (Fin.exists_succAbove_eq (Finset.mem_erase.mp x.2).1)

theorem radial_subcone_delete_carrier {K j : ℕ}
    (v : Fin (j + 2) → RootSpace K) (r : Fin (j + 2)) :
    ((familyCone v).subcone (Finset.univ.erase r)).carrier =
      (familyCone (deleteFamily v r)).carrier := by
  change positiveSpan
      (fun i => v ((((Finset.univ.erase r).equivFin.symm i)).1)) =
    positiveSpan (deleteFamily v r)
  let e : Fin (j + 1) ≃ Fin (Finset.univ.erase r).card :=
    (deleteGeneratorEquiv r).trans (Finset.univ.erase r).equivFin
  have hfamily :
      (fun i => v ((((Finset.univ.erase r).equivFin.symm i)).1)) ∘ e =
        deleteFamily v r := by
    funext i
    simp [e, deleteGeneratorEquiv, deleteFamily]
  rw [← hfamily, positiveSpan_comp_equiv]

noncomputable def radialDeleteFacetPresentation {K j : ℕ}
    (v : Fin (j + 2) → RootSpace K)
    (hzero : (0 : RootSpace K) ∉ convexHull ℝ (Set.range v))
    (hli : LinearIndependent ℝ v) (r : Fin (j + 2)) :
    FacetPresentation (radialPolytope v hzero hli) where
  generators := Finset.univ.erase r
  exposed := by
    change ((familyCone v).subcone (Finset.univ.erase r)).IsExposedFaceOf
      (familyCone v)
    unfold FiniteCone.IsExposedFaceOf
    rw [radial_subcone_delete_carrier]
    exact familyCone_delete_isExposedFaceOf v hli r
  dimension := by
    have hsub : LinearIndependent ℝ
        ((familyCone v).subcone (Finset.univ.erase r)).generator := by
      apply hli.comp
      intro a b hab
      exact (Finset.univ.erase r).equivFin.symm.injective (Subtype.ext hab)
    change Module.finrank ℝ
      (Submodule.span ℝ (Set.range
        ((familyCone v).subcone (Finset.univ.erase r)).generator)) = j + 1
    rw [finrank_span_eq_card hsub]
    simp [FiniteCone.subcone, familyCone]
  nontrivial := by
    let e : Fin (j + 1) ≃ Fin (Finset.univ.erase r).card :=
      (deleteGeneratorEquiv r).trans (Finset.univ.erase r).equivFin
    refine ⟨e 0, ?_⟩
    change v ((((Finset.univ.erase r).equivFin.symm (e 0))).1) ≠ 0
    simpa [e, deleteGeneratorEquiv, deleteFamily] using
      (linearIndependent_deleteFamily hli r).ne_zero 0

theorem radialDeleteFacetPresentation_carrier {K j : ℕ}
    (v : Fin (j + 2) → RootSpace K)
    (hzero : (0 : RootSpace K) ∉ convexHull ℝ (Set.range v))
    (hli : LinearIndependent ℝ v) (r : Fin (j + 2)) :
    (radialDeleteFacetPresentation v hzero hli r).toPolytope.carrier =
      (radialPolytope (deleteFamily v r)
        (zero_not_mem_convexHull_deleteFamily v hzero r)
        (linearIndependent_deleteFamily hli r)).carrier := by
  change {x : RootSphere K |
      (x : RootSpace K) ∈ ((familyCone v).subcone (Finset.univ.erase r)).carrier} = _
  rw [radial_subcone_delete_carrier]
  rfl

theorem radialFacetPresentation_generators {K j : ℕ}
    (v : Fin (j + 2) → RootSpace K)
    (hzero : (0 : RootSpace K) ∉ convexHull ℝ (Set.range v))
    (hli : LinearIndependent ℝ v)
    (F : FacetPresentation (radialPolytope v hzero hli)) :
    ∃ r : Fin (j + 2), F.generators = Finset.univ.erase r := by
  classical
  have hsub : LinearIndependent ℝ
      ((familyCone v).subcone F.generators).generator := by
    apply hli.comp
    intro a b hab
    exact F.generators.equivFin.symm.injective (Subtype.ext hab)
  have hcard : F.generators.card = j + 1 := by
    have h := finrank_span_eq_card hsub
    have hdim := F.dimension
    change Module.finrank ℝ (Submodule.span ℝ
      (Set.range ((familyCone v).subcone F.generators).generator)) = j + 1 at hdim
    rw [hdim] at h
    simpa [FiniteCone.subcone] using h.symm
  have hex : ∃ r : Fin (j + 2), r ∉ F.generators := by
    by_contra h
    simp only [not_exists, not_not] at h
    have hall : F.generators = Finset.univ := Finset.eq_univ_of_forall h
    rw [hall] at hcard
    simp at hcard
    change j + 2 = j + 1 at hcard
    omega
  obtain ⟨r, hr⟩ := hex
  refine ⟨r, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro i hi
    exact Finset.mem_erase.mpr ⟨by rintro rfl; exact hr hi, Finset.mem_univ i⟩
  · have herase : (Finset.univ.erase r).card = j + 1 := by simp
    rw [herase, hcard]

theorem radialFacetPresentation_carrier_eq_delete {K j : ℕ}
    (v : Fin (j + 2) → RootSpace K)
    (hzero : (0 : RootSpace K) ∉ convexHull ℝ (Set.range v))
    (hli : LinearIndependent ℝ v)
    (F : FacetPresentation (radialPolytope v hzero hli)) :
    ∃ r : Fin (j + 2), F.toPolytope.carrier =
      (radialPolytope (deleteFamily v r)
        (zero_not_mem_convexHull_deleteFamily v hzero r)
        (linearIndependent_deleteFamily hli r)).carrier := by
  obtain ⟨r, hr⟩ := radialFacetPresentation_generators v hzero hli F
  refine ⟨r, ?_⟩
  change {x : RootSphere K |
      (x : RootSpace K) ∈ ((familyCone v).subcone F.generators).carrier} = _
  rw [hr, radial_subcone_delete_carrier]
  rfl

noncomputable local instance {K j : ℕ} : DecidableEq (PolytopeCarrier K j) :=
  Classical.decEq _

theorem facetCarriers_radialPolytope {K j : ℕ}
    (v : Fin (j + 2) → RootSpace K)
    (hzero : (0 : RootSpace K) ∉ convexHull ℝ (Set.range v))
    (hli : LinearIndependent ℝ v) :
    facetCarriers (radialPolytope v hzero hli) =
      Finset.univ.image (fun r : Fin (j + 2) =>
        Quotient.mk (polytopeSetoid K j)
          (radialPolytope (deleteFamily v r)
            (zero_not_mem_convexHull_deleteFamily v hzero r)
            (linearIndependent_deleteFamily hli r))) := by
  classical
  ext Q
  simp only [facetCarriers, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨F, rfl⟩
    obtain ⟨r, hr⟩ := radialFacetPresentation_carrier_eq_delete v hzero hli F
    exact ⟨r, Quotient.sound hr.symm⟩
  · rintro ⟨r, rfl⟩
    refine ⟨radialDeleteFacetPresentation v hzero hli r, ?_⟩
    exact Quotient.sound (radialDeleteFacetPresentation_carrier v hzero hli r)

theorem independentCoordinateFunctional_deleteFamily_zero {K j : ℕ}
    (v : Fin (j + 2) → RootSpace K) (hli : LinearIndependent ℝ v)
    (r : Fin (j + 2)) {x : RootSpace K}
    (hx : x ∈ positiveSpan (deleteFamily v r)) :
    independentCoordinateFunctional v hli r x = 0 := by
  obtain ⟨c, hc, rfl⟩ := hx
  rw [map_sum]
  simp [deleteFamily, independentCoordinateFunctional_apply, Fin.succAbove_ne]

theorem normalized_generator_mem_delete {K j : ℕ}
    (v : Fin (j + 2) → RootSpace K) (hli : LinearIndependent ℝ v)
    {r s : Fin (j + 2)} (hrs : r ≠ s) :
    ‖v r‖⁻¹ • v r ∈ positiveSpan (deleteFamily v s) := by
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hrs
  refine ⟨fun i => if i = k then ‖v r‖⁻¹ else 0, ?_, ?_⟩
  · intro i
    positivity
  · classical
    simp [deleteFamily, hk]

theorem radial_delete_carrier_ne {K j : ℕ}
    (v : Fin (j + 2) → RootSpace K)
    (hzero : (0 : RootSpace K) ∉ convexHull ℝ (Set.range v))
    (hli : LinearIndependent ℝ v) {r s : Fin (j + 2)} (hrs : r ≠ s) :
    (radialPolytope (deleteFamily v r)
      (zero_not_mem_convexHull_deleteFamily v hzero r)
      (linearIndependent_deleteFamily hli r)).carrier ≠
    (radialPolytope (deleteFamily v s)
      (zero_not_mem_convexHull_deleteFamily v hzero s)
      (linearIndependent_deleteFamily hli s)).carrier := by
  let u : RootSphere K := ⟨‖v r‖⁻¹ • v r, by
    have hnorm : ‖v r‖ ≠ 0 := norm_ne_zero_iff.mpr (hli.ne_zero r)
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hnorm]⟩
  intro heq
  have hu_s : u ∈ (radialPolytope (deleteFamily v s)
      (zero_not_mem_convexHull_deleteFamily v hzero s)
      (linearIndependent_deleteFamily hli s)).carrier :=
    normalized_generator_mem_delete v hli hrs
  have hu_r : u ∈ (radialPolytope (deleteFamily v r)
      (zero_not_mem_convexHull_deleteFamily v hzero r)
      (linearIndependent_deleteFamily hli r)).carrier := heq ▸ hu_s
  have hcoord := independentCoordinateFunctional_deleteFamily_zero v hli r hu_r
  have hnorm : ‖v r‖ ≠ 0 := norm_ne_zero_iff.mpr (hli.ne_zero r)
  change independentCoordinateFunctional v hli r (‖v r‖⁻¹ • v r) = 0 at hcoord
  rw [map_smul, independentCoordinateFunctional_apply] at hcoord
  have hinv : ‖v r‖⁻¹ = 0 := by simpa using hcoord
  exact (inv_ne_zero hnorm) hinv

theorem radial_delete_carrier_injective {K j : ℕ}
    (v : Fin (j + 2) → RootSpace K)
    (hzero : (0 : RootSpace K) ∉ convexHull ℝ (Set.range v))
    (hli : LinearIndependent ℝ v) : Function.Injective (fun r : Fin (j + 2) =>
      Quotient.mk (polytopeSetoid K j)
        (radialPolytope (deleteFamily v r)
          (zero_not_mem_convexHull_deleteFamily v hzero r)
          (linearIndependent_deleteFamily hli r))) := by
  intro r s hrs
  by_contra hne
  exact radial_delete_carrier_ne v hzero hli hne
    (Quotient.exact hrs)

theorem polytopeBoundaryClass_radialPolytope {K j : ℕ}
    (v : Fin (j + 2) → RootSpace K)
    (hzero : (0 : RootSpace K) ∉ convexHull ℝ (Set.range v))
    (hli : LinearIndependent ℝ v) :
    polytopeBoundaryClass (radialPolytope v hzero hli) =
      ∑ r : Fin (j + 2),
        polytopeClass (radialPolytope (deleteFamily v r)
          (zero_not_mem_convexHull_deleteFamily v hzero r)
          (linearIndependent_deleteFamily hli r)) := by
  classical
  rw [polytopeBoundaryClass, facetCarriers_radialPolytope v hzero hli]
  rw [Finset.sum_image]
  · rfl
  · intro r hr s hs hrs
    exact radial_delete_carrier_injective v hzero hli hrs

theorem freePolyBoundary_radialPolytope {K j : ℕ}
    (v : Fin (j + 2) → RootSpace K)
    (hzero : (0 : RootSpace K) ∉ convexHull ℝ (Set.range v))
    (hli : LinearIndependent ℝ v) :
    freePolyBoundary K j
        (Finsupp.single
          (Quotient.mk (polytopeSetoid K (j + 1))
            (radialPolytope v hzero hli)) 1) =
      ∑ r : Fin (j + 2), radialChain (deleteFamily v r) := by
  rw [freePolyBoundary_single_mk, polytopeBoundaryClass_radialPolytope]
  apply Fintype.sum_congr
  intro r
  exact (radialChain_deleteFamily_of_independent v hzero hli r).symm

end Norine
