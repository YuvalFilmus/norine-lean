import Norine.PolyhedralChains

/-! # Extensionality and descent of the polyhedral boundary -/

namespace Norine

theorem FiniteCone.generator_mem_carrier {K : ℕ} (C : FiniteCone K)
    (i : Fin C.generatorCount) : C.generator i ∈ C.carrier := by
  classical
  refine ⟨fun k => if k = i then 1 else 0, fun k => by positivity, ?_⟩
  simp

theorem FiniteCone.smul_mem_carrier {K : ℕ} (C : FiniteCone K)
    {a : ℝ} (ha : 0 ≤ a) {x : RootSpace K} (hx : x ∈ C.carrier) :
    a • x ∈ C.carrier := by
  obtain ⟨c, hc, rfl⟩ := hx
  refine ⟨fun i => a * c i, fun i => mul_nonneg ha (hc i), ?_⟩
  simp [Finset.smul_sum, mul_smul]

theorem FiniteCone.convex_carrier {K : ℕ} (C : FiniteCone K) :
    Convex ℝ C.carrier := by
  intro x hx y hy a b ha hb hab
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨d, hd, rfl⟩ := hy
  refine ⟨fun i => a * c i + b * d i,
    fun i => add_nonneg (mul_nonneg ha (hc i)) (mul_nonneg hb (hd i)), ?_⟩
  simp [Finset.smul_sum, add_smul, mul_smul, Finset.sum_add_distrib]

theorem FiniteCone.span_carrier {K : ℕ} (C : FiniteCone K) :
    Submodule.span ℝ C.carrier =
      Submodule.span ℝ (Set.range C.generator) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨c, hc, rfl⟩
    exact Submodule.sum_mem _ fun i hi =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  · apply Submodule.span_le.mpr
    rintro x ⟨i, rfl⟩
    exact Submodule.subset_span (C.generator_mem_carrier i)

theorem FiniteCone.subcone_carrier_subset {K : ℕ} (C : FiniteCone K)
    (s : Finset (Fin C.generatorCount)) :
    (C.subcone s).carrier ⊆ C.carrier := by
  classical
  rintro x ⟨c, hc, hcx⟩
  let f : {i // i ∈ s} → RootSpace K := fun i =>
    c (s.equivFin i) • C.generator i.1
  let d : Fin C.generatorCount → ℝ := fun i =>
    if hi : i ∈ s then c (s.equivFin ⟨i, hi⟩) else 0
  refine ⟨d, ?_, ?_⟩
  · intro i
    dsimp [d]
    split
    · exact hc _
    · exact le_rfl
  rw [← hcx]
  calc
    (∑ i, d i • C.generator i) =
        ∑ i, if i ∈ s then d i • C.generator i else 0 := by
      apply Fintype.sum_congr
      intro i
      by_cases hi : i ∈ s <;> simp [hi, d]
    _ = ∑ i ∈ s, d i • C.generator i := Finset.sum_ite_mem_eq s _
    _ = ∑ a : {i // i ∈ s}, d a.1 • C.generator a.1 := by
      exact Finset.sum_subtype s (fun _ => Iff.rfl) _
    _ = ∑ a : {i // i ∈ s}, f a := by
      apply Fintype.sum_congr
      intro a
      simp [d, f, a.2]
    _ = ∑ k : Fin s.card,
        c k • C.generator (s.equivFin.symm k).1 := by
      apply Fintype.sum_equiv s.equivFin
      intro a
      simp [f]
    _ = ∑ k, c k • (C.subcone s).generator k := rfl

noncomputable def FiniteCone.exposedGeneratorSubset {K : ℕ} (C : FiniteCone K)
    (ell : RootSpace K →ₗ[ℝ] ℝ) : Finset (Fin C.generatorCount) :=
  Finset.univ.filter fun i => ell (C.generator i) = 0

theorem FiniteCone.subcone_exposedGeneratorSubset_carrier {K : ℕ}
    (C : FiniteCone K) (ell : RootSpace K →ₗ[ℝ] ℝ)
    (hell : ∀ x ∈ C.carrier, 0 ≤ ell x) :
    (C.subcone (C.exposedGeneratorSubset ell)).carrier =
      {x | x ∈ C.carrier ∧ ell x = 0} := by
  classical
  let s := C.exposedGeneratorSubset ell
  ext x
  constructor
  · intro hx
    refine ⟨C.subcone_carrier_subset s hx, ?_⟩
    obtain ⟨c, hc, rfl⟩ := hx
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i hi
    rw [map_smul]
    have hmem : ell (C.generator (s.equivFin.symm i).1) = 0 := by
      have hm := (s.equivFin.symm i).2
      simp only [s, FiniteCone.exposedGeneratorSubset, Finset.mem_filter,
        Finset.mem_univ, true_and] at hm
      simpa only [s] using hm
    change c i • ell (C.generator (s.equivFin.symm i).1) = 0
    rw [hmem, smul_zero]
  · rintro ⟨⟨c, hc, hcx⟩, hellx⟩
    have hgen_nonneg (i : Fin C.generatorCount) : 0 ≤ ell (C.generator i) :=
      hell _ (C.generator_mem_carrier i)
    have hsum : ∑ i, c i * ell (C.generator i) = 0 := by
      have hm := congrArg ell hcx
      rw [map_sum] at hm
      simpa [map_smul] using hm.trans hellx
    have hterm (i : Fin C.generatorCount) : c i * ell (C.generator i) = 0 :=
      congrFun ((Fintype.sum_eq_zero_iff_of_nonneg
        (fun i => mul_nonneg (hc i) (hgen_nonneg i))).mp hsum) i
    let d : Fin s.card → ℝ := fun k => c (s.equivFin.symm k).1
    refine ⟨d, fun k => hc _, ?_⟩
    calc
      (∑ k, d k • (C.subcone s).generator k) =
          ∑ a : {i // i ∈ s}, c a.1 • C.generator a.1 := by
        apply Fintype.sum_equiv s.equivFin.symm
        intro k
        simp [d, FiniteCone.subcone]
      _ = ∑ i ∈ s, c i • C.generator i := by
        exact Finset.sum_attach s (fun i => c i • C.generator i)
      _ = ∑ i, c i • C.generator i := by
        apply Finset.sum_filter_of_ne
        intro i hi hterm_ne
        by_contra hne
        have hcne : c i ≠ 0 := by
          intro hci
          exact hterm_ne (by rw [hci, zero_smul])
        exact hcne (mul_eq_zero.mp (hterm i) |>.resolve_right hne)
      _ = x := hcx

theorem FiniteCone.carrier_eq_of_sphere_section_eq {K : ℕ}
    (C D : FiniteCone K)
    (h : {x : RootSphere K | (x : RootSpace K) ∈ C.carrier} =
      {x : RootSphere K | (x : RootSpace K) ∈ D.carrier}) :
    C.carrier = D.carrier := by
  have forward (E G : FiniteCone K)
      (hsec : {x : RootSphere K | (x : RootSpace K) ∈ E.carrier} =
        {x : RootSphere K | (x : RootSpace K) ∈ G.carrier})
      {x : RootSpace K} (hxE : x ∈ E.carrier) : x ∈ G.carrier := by
    by_cases hx : x = 0
    · subst x
      exact G.zero_mem
    · have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      let u : RootSphere K := ⟨‖x‖⁻¹ • x, by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ hnorm]⟩
      have huE : u.1 ∈ E.carrier := by
        obtain ⟨c, hc, hcx⟩ := hxE
        refine ⟨fun i => ‖x‖⁻¹ * c i, fun i => mul_nonneg (by positivity) (hc i), ?_⟩
        calc
          (∑ i, (‖x‖⁻¹ * c i) • E.generator i) =
              ‖x‖⁻¹ • ∑ i, c i • E.generator i := by
                simp [Finset.smul_sum, mul_smul]
          _ = u.1 := by rw [hcx]
      have huG : u.1 ∈ G.carrier := by
        have : u ∈ {y : RootSphere K | (y : RootSpace K) ∈ E.carrier} := huE
        rw [hsec] at this
        exact this
      obtain ⟨c, hc, hcu⟩ := huG
      refine ⟨fun i => ‖x‖ * c i, fun i => mul_nonneg (norm_nonneg _) (hc i), ?_⟩
      calc
        (∑ i, (‖x‖ * c i) • G.generator i) =
            ‖x‖ • ∑ i, c i • G.generator i := by
              simp [Finset.smul_sum, mul_smul]
        _ = ‖x‖ • (‖x‖⁻¹ • x) := by rw [hcu]
        _ = x := by rw [← mul_smul, mul_inv_cancel₀ hnorm, one_smul]
  ext x
  exact ⟨forward C D h, forward D C h.symm⟩

theorem SphericalPolytope.cone_carrier_eq_of_carrier_eq {K j : ℕ}
    {P Q : SphericalPolytope K j} (h : P.carrier = Q.carrier) :
    P.cone.carrier = Q.cone.carrier :=
  FiniteCone.carrier_eq_of_sphere_section_eq P.cone Q.cone h

theorem SphericalPolytope.carrier_subsingleton_zero {K : ℕ}
    (P : SphericalPolytope K 0) : P.carrier.Subsingleton := by
  intro x hx y hy
  let S := Submodule.span ℝ (Set.range P.cone.generator)
  have hxS : (x : RootSpace K) ∈ S := by
    change (x : RootSpace K) ∈ Submodule.span ℝ (Set.range P.cone.generator)
    rw [← P.cone.span_carrier]
    exact Submodule.subset_span hx
  have hyS : (y : RootSpace K) ∈ S := by
    change (y : RootSpace K) ∈ Submodule.span ℝ (Set.range P.cone.generator)
    rw [← P.cone.span_carrier]
    exact Submodule.subset_span hy
  let xs : S := ⟨x, hxS⟩
  let ys : S := ⟨y, hyS⟩
  have hxne : xs ≠ 0 := by
    intro h
    have : ‖(x : RootSpace K)‖ = 0 := by rw [show (x : RootSpace K) = 0 by exact Subtype.ext_iff.mp h]; simp
    exact zero_ne_one (this.symm.trans x.property)
  have hdim : Module.finrank ℝ S = 1 := by simpa [S] using P.dimension
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hdim hxne ys
  have hcy : c • (x : RootSpace K) = y := congrArg Subtype.val hc
  have hcabs : |c| = 1 := by
    have hn := congrArg norm hcy
    rw [norm_smul, Real.norm_eq_abs, x.property, y.property, mul_one] at hn
    exact hn
  have hc_nonneg : 0 ≤ c := by
    by_contra hcneg
    have hcneg' : c < 0 := lt_of_not_ge hcneg
    have hminus : -((x : RootSpace K)) ∈ P.cone.carrier := by
      have hnegpos : 0 < -c := by linarith
      have hscale : 0 ≤ (-c)⁻¹ := (inv_pos.mpr hnegpos).le
      have := P.cone.smul_mem_carrier hscale hy
      rw [← hcy] at this
      have hcne : c ≠ 0 := ne_of_lt hcneg'
      have hscalar : (-c)⁻¹ * c = -1 := by
        rw [inv_neg, neg_mul, inv_mul_cancel₀ hcne]
      convert this using 1
      rw [smul_smul, hscalar, neg_one_smul]
    have hxzero := P.pointed x hx hminus
    have : ‖(x : RootSpace K)‖ = 0 := by rw [hxzero, norm_zero]
    exact zero_ne_one (this.symm.trans x.property)
  have hc_one : c = 1 := by
    rw [abs_of_nonneg hc_nonneg] at hcabs
    exact hcabs
  apply Subtype.ext
  rw [← hcy, hc_one, one_smul]

theorem SphericalPolytope.carrier_eq_singleton_zero {K : ℕ}
    (P : SphericalPolytope K 0) {x : RootSphere K} (hx : x ∈ P.carrier) :
    P.carrier = {x} := by
  ext y
  constructor
  · intro hy
    exact P.carrier_subsingleton_zero hy hx
  · intro hy
    simpa using hy ▸ hx

theorem SphericalSubdivision.piece_carrier_eq_zero {K : ℕ}
    {P : SphericalPolytope K 0} (S : SphericalSubdivision P)
    (i : Fin S.pieceCount) : (S.piece i).carrier = P.carrier := by
  have hsubset : (S.piece i).carrier ⊆ P.carrier := by
    intro x hx
    rw [S.covers]
    exact Set.mem_iUnion.mpr ⟨i, hx⟩
  obtain ⟨x, hx⟩ := (S.piece i).carrier_nonempty
  rw [(S.piece i).carrier_eq_singleton_zero hx,
    P.carrier_eq_singleton_zero (hsubset hx)]

theorem SphericalSubdivision.pieceCount_eq_one_zero {K : ℕ}
    {P : SphericalPolytope K 0} (S : SphericalSubdivision P) :
    S.pieceCount = 1 := by
  have hsubsingle : Subsingleton (Fin S.pieceCount) := by
    constructor
    intro i k
    by_contra hik
    have hd := S.interiors_disjoint i k hik
    have hcarrier : (S.piece i).cone.carrier = (S.piece k).cone.carrier :=
      SphericalPolytope.cone_carrier_eq_of_carrier_eq
        ((S.piece_carrier_eq_zero i).trans (S.piece_carrier_eq_zero k).symm)
    rw [hcarrier] at hd
    have hn : (intrinsicInterior ℝ (S.piece k).cone.carrier).Nonempty :=
      (intrinsicInterior_nonempty (S.piece k).cone.convex_carrier).mpr
        ⟨0, (S.piece k).cone.zero_mem⟩
    obtain ⟨x, hx⟩ := hn
    exact (Set.disjoint_left.mp hd hx) hx
  have hle : S.pieceCount ≤ 1 := by
    have := Fintype.card_le_one_iff_subsingleton.mpr hsubsingle
    simpa using this
  have hpos := S.nonempty
  omega

/-! ## The quotient augmentation -/

noncomputable def freePolyAugmentation (K : ℕ) :
    PolytopeCarrier.FreePolyChain K 0 →ₗ[F₂] F₂ :=
  Finsupp.lift F₂ F₂ (PolytopeCarrier K 0) (fun _ => 1)

@[simp] theorem freePolyAugmentation_single (K : ℕ)
    (P : PolytopeCarrier K 0) (a : F₂) :
    freePolyAugmentation K (Finsupp.single P a) = a := by
  simp [freePolyAugmentation]

theorem freePolyAugmentation_antipode (K : ℕ)
    (z : PolytopeCarrier.FreePolyChain K 0) :
    freePolyAugmentation K (PolytopeCarrier.antipodeLinear K 0 z) =
      freePolyAugmentation K z := by
  classical
  induction z using Finsupp.induction with
  | zero => simp
  | @single_add P a z hP ha ih =>
      rw [map_add, map_add, map_add, ih]
      simp [PolytopeCarrier.antipodeLinear, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single]

theorem freePolyAugmentation_relationVector_zero {K : ℕ}
    {P : SphericalPolytope K 0} (S : SphericalSubdivision P) :
    freePolyAugmentation K S.relationVector = 0 := by
  classical
  rw [SphericalSubdivision.relationVector, map_add, map_sum]
  simp_rw [freePolyAugmentation_single]
  rw [S.pieceCount_eq_one_zero]
  decide

theorem subdivisionSubmodule_le_ker_freePolyAugmentation (K : ℕ) :
    subdivisionSubmodule K 0 ≤ LinearMap.ker (freePolyAugmentation K) := by
  rw [subdivisionSubmodule, Submodule.span_le]
  rintro z ⟨P, S, h | h⟩
  · subst z
    change freePolyAugmentation K S.relationVector = 0
    exact freePolyAugmentation_relationVector_zero S
  · subst z
    change freePolyAugmentation K
      (PolytopeCarrier.antipodeLinear K 0 S.relationVector) = 0
    rw [freePolyAugmentation_antipode]
    exact freePolyAugmentation_relationVector_zero S

noncomputable def polyAugmentation (K : ℕ) : PolyChain K 0 →ₗ[F₂] F₂ :=
  Submodule.liftQ (subdivisionSubmodule K 0) (freePolyAugmentation K)
    (subdivisionSubmodule_le_ker_freePolyAugmentation K)

@[simp] theorem polyAugmentation_mk (K : ℕ)
    (z : PolytopeCarrier.FreePolyChain K 0) :
    polyAugmentation K (Submodule.Quotient.mk z) = freePolyAugmentation K z := by
  simp [polyAugmentation, Submodule.liftQ_apply]

@[simp] theorem polyAugmentation_polytopeClass {K : ℕ}
    (P : SphericalPolytope K 0) : polyAugmentation K (polytopeClass P) = 1 := by
  simp [polytopeClass]

theorem polyAugmentation_antipode (K : ℕ) (z : PolyChain K 0) :
    polyAugmentation K (polyChainAntipode K 0 z) = polyAugmentation K z := by
  obtain ⟨z, rfl⟩ := (subdivisionSubmodule K 0).mkQ_surjective z
  simp [freePolyAugmentation_antipode]

theorem FacetPresentation.transfer {K j : ℕ}
    {P Q : SphericalPolytope K (j + 1)} (hPQ : P.carrier = Q.carrier)
    (F : FacetPresentation P) :
    ∃ G : FacetPresentation Q, F.toPolytope.carrier = G.toPolytope.carrier := by
  classical
  obtain ⟨ell, hell, hFcarrier⟩ := F.exposed
  have hcone : P.cone.carrier = Q.cone.carrier :=
    SphericalPolytope.cone_carrier_eq_of_carrier_eq hPQ
  let s := Q.cone.exposedGeneratorSubset ell
  have hQnonneg : ∀ x ∈ Q.cone.carrier, 0 ≤ ell x := by
    intro x hx
    exact hell x (hcone.symm ▸ hx)
  have hQcarrier : (Q.cone.subcone s).carrier =
      {x | x ∈ Q.cone.carrier ∧ ell x = 0} := by
    exact Q.cone.subcone_exposedGeneratorSubset_carrier ell hQnonneg
  have hfaceCone : (P.cone.subcone F.generators).carrier =
      (Q.cone.subcone s).carrier := by
    rw [hFcarrier, hQcarrier, hcone]
  have hdimension : Module.finrank ℝ
      (Submodule.span ℝ (Set.range (Q.cone.subcone s).generator)) = j + 1 := by
    rw [← (Q.cone.subcone s).span_carrier, ← hfaceCone,
      (P.cone.subcone F.generators).span_carrier, F.dimension]
  have hnontrivial : ∃ i, (Q.cone.subcone s).generator i ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    have hzero : (Q.cone.subcone s).generator = 0 := by
      funext i
      exact h i
    have hspan : Submodule.span ℝ
        (Set.range (Q.cone.subcone s).generator) = ⊥ := by
      apply le_antisymm
      · apply Submodule.span_le.mpr
        rintro x ⟨i, rfl⟩
        rw [hzero]
        simp
      · exact bot_le
    rw [hspan] at hdimension
    rw [finrank_bot] at hdimension
    omega
  let G : FacetPresentation Q :=
    { generators := s
      exposed := by
        unfold FiniteCone.IsExposedFaceOf
        exact ⟨ell, hQnonneg, hQcarrier⟩
      dimension := hdimension
      nontrivial := hnontrivial }
  refine ⟨G, ?_⟩
  change {x : RootSphere K |
      (x : RootSpace K) ∈ (P.cone.subcone F.generators).carrier} =
    {x : RootSphere K | (x : RootSpace K) ∈ (Q.cone.subcone s).carrier}
  rw [hfaceCone]

theorem facetCarriers_eq_of_carrier_eq {K j : ℕ}
    {P Q : SphericalPolytope K (j + 1)} (hPQ : P.carrier = Q.carrier) :
    facetCarriers P = facetCarriers Q := by
  classical
  ext R
  simp only [facetCarriers, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨F, rfl⟩
    obtain ⟨G, hG⟩ := F.transfer hPQ
    exact ⟨G, Quotient.sound hG.symm⟩
  · rintro ⟨G, rfl⟩
    obtain ⟨F, hF⟩ := G.transfer hPQ.symm
    exact ⟨F, Quotient.sound hF.symm⟩

theorem polytopeBoundaryClass_eq_of_carrier_eq {K j : ℕ}
    {P Q : SphericalPolytope K (j + 1)} (hPQ : P.carrier = Q.carrier) :
    polytopeBoundaryClass P = polytopeBoundaryClass Q := by
  rw [polytopeBoundaryClass, polytopeBoundaryClass,
    facetCarriers_eq_of_carrier_eq hPQ]

theorem PolytopeCarrier.representative_carrier_mk {K j : ℕ}
    (P : SphericalPolytope K j) :
    (PolytopeCarrier.representative
      (Quotient.mk (polytopeSetoid K j) P)).carrier = P.carrier := by
  change (Quotient.out (Quotient.mk (polytopeSetoid K j) P)).carrier = P.carrier
  have h := @Quotient.mk_out (SphericalPolytope K j) (polytopeSetoid K j) P
  change polytopeSetoid K j
    (Quotient.out (Quotient.mk (polytopeSetoid K j) P)) P at h
  exact h

theorem freePolyBoundary_single_mk {K j : ℕ}
    (P : SphericalPolytope K (j + 1)) :
    freePolyBoundary K j
        (Finsupp.single (Quotient.mk (polytopeSetoid K (j + 1)) P) 1) =
      polytopeBoundaryClass P := by
  rw [freePolyBoundary_single]
  exact polytopeBoundaryClass_eq_of_carrier_eq
    (PolytopeCarrier.representative_carrier_mk P)

/-! ## Antipodal compatibility of facets -/

@[simp] theorem SphericalPolytope.neg_neg {K j : ℕ}
    (P : SphericalPolytope K j) : P.neg.neg = P := by
  cases P
  simp [SphericalPolytope.neg]

noncomputable def FacetPresentation.neg {K j : ℕ}
    {P : SphericalPolytope K (j + 1)} (F : FacetPresentation P) :
    FacetPresentation P.neg where
  generators := F.generators
  exposed := by
    obtain ⟨ell, hell, heq⟩ := F.exposed
    refine ⟨-ell, ?_, ?_⟩
    · intro x hx
      have hx' : -x ∈ P.cone.carrier := (P.cone.mem_neg_iff x).mp hx
      have h := hell (-x) hx'
      simpa using h
    · ext x
      have hsubneg : x ∈ (P.neg.cone.subcone F.generators).carrier ↔
          -x ∈ (P.cone.subcone F.generators).carrier :=
        (P.cone.subcone F.generators).mem_neg_iff x
      rw [hsubneg, heq]
      change (-x ∈ P.cone.carrier ∧ ell (-x) = 0) ↔
        (x ∈ P.neg.cone.carrier ∧ (-ell) x = 0)
      constructor <;> rintro ⟨hx, he⟩
      · exact ⟨(P.cone.mem_neg_iff x).mpr hx, by simpa using he⟩
      · exact ⟨(P.cone.mem_neg_iff x).mp hx, by simpa using he⟩
  dimension := by
    have hspan : Submodule.span ℝ
        (Set.range (P.neg.cone.subcone F.generators).generator) =
        Submodule.span ℝ
          (Set.range (P.cone.subcone F.generators).generator) := by
      apply le_antisymm <;> apply Submodule.span_le.mpr
      · rintro x ⟨i, rfl⟩
        exact Submodule.neg_mem _ (Submodule.subset_span ⟨i, by rfl⟩)
      · rintro x ⟨i, rfl⟩
        have h := Submodule.neg_mem
          (Submodule.span ℝ
            (Set.range (P.neg.cone.subcone F.generators).generator))
          (Submodule.subset_span (Set.mem_range_self i))
        change -(P.neg.cone.subcone F.generators).generator i ∈ _ at h
        convert h using 1 <;>
          simp [FiniteCone.subcone, FiniteCone.neg, SphericalPolytope.neg]
    rw [hspan]
    exact F.dimension
  nontrivial := by
    obtain ⟨i, hi⟩ := F.nontrivial
    exact ⟨i, neg_ne_zero.mpr hi⟩

theorem FacetPresentation.toPolytope_neg_carrier {K j : ℕ}
    {P : SphericalPolytope K (j + 1)} (F : FacetPresentation P) :
    F.neg.toPolytope.carrier = F.toPolytope.neg.carrier := rfl

theorem FacetPresentation.eq_of_generators_eq {K j : ℕ}
    {P : SphericalPolytope K (j + 1)} {F G : FacetPresentation P}
    (h : F.generators = G.generators) : F = G := by
  cases F
  cases G
  simp_all

theorem facetCarriers_neg {K j : ℕ} (P : SphericalPolytope K (j + 1)) :
    facetCarriers P.neg =
      @Finset.image _ _ (Classical.decEq (PolytopeCarrier K j))
        PolytopeCarrier.neg (facetCarriers P) := by
  classical
  ext Q
  simp only [facetCarriers, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨G, rfl⟩
    have hparent : P.neg.neg.carrier = P.carrier := by
      rw [SphericalPolytope.neg_neg]
    obtain ⟨F, hF⟩ := G.neg.transfer hparent
    refine ⟨Quotient.mk (polytopeSetoid K j) F.toPolytope, ⟨F, rfl⟩, ?_⟩
    apply Quotient.sound
    change F.toPolytope.neg.carrier = G.toPolytope.carrier
    have him := congrArg (Set.image SphericalPolytope.sphereNeg) hF
    rw [← G.neg.toPolytope.carrier_neg_eq,
      ← F.toPolytope.carrier_neg_eq] at him
    calc
      F.toPolytope.neg.carrier = G.neg.toPolytope.neg.carrier := him.symm
      _ = G.toPolytope.carrier := by
        have him2 := congrArg (Set.image SphericalPolytope.sphereNeg)
          G.toPolytope_neg_carrier
        rw [← G.neg.toPolytope.carrier_neg_eq,
          ← G.toPolytope.neg.carrier_neg_eq] at him2
        simpa using him2
  · rintro ⟨Q, ⟨F, rfl⟩, rfl⟩
    refine ⟨F.neg, ?_⟩
    apply Quotient.sound
    exact F.toPolytope_neg_carrier

theorem polytopeBoundaryClass_neg {K j : ℕ}
    (P : SphericalPolytope K (j + 1)) :
    polytopeBoundaryClass P.neg =
      polyChainAntipode K j (polytopeBoundaryClass P) := by
  classical
  letI : DecidableEq (PolytopeCarrier K j) := Classical.decEq _
  rw [polytopeBoundaryClass, facetCarriers_neg, Finset.sum_image]
  · rw [polytopeBoundaryClass, map_sum]
    apply Finset.sum_congr rfl
    intro F hF
    rw [polyChainAntipode_mk]
    congr 1
    simp [PolytopeCarrier.antipodeLinear,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  · intro F hF G hG h
    exact Function.Involutive.injective PolytopeCarrier.neg_involutive h

end Norine
