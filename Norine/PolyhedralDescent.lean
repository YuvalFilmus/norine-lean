import Norine.PolyhedralIncidence

/-!
# Descent of the polyhedral boundary

We reduce arbitrary face-to-face subdivision relations to elementary
two-sided hyperplane splits.  This is the finite half-space version of the
incidence argument in Proposition 4.5.
-/

namespace Norine

/-- An elementary, genuinely two-sided cut of a spherical polytope. -/
structure SplitRelationIndex (K j : ℕ) where
  polytope : SphericalPolytope K j
  functional : RootSpace K →ₗ[ℝ] ℝ
  positive : ∃ x ∈ polytope.cone.carrier, 0 < functional x
  negative : ∃ x ∈ polytope.cone.carrier, functional x < 0
  antipodal : Bool

namespace SplitRelationIndex

noncomputable def subdivision {K j : ℕ} (r : SplitRelationIndex K j) :
    SphericalSubdivision r.polytope :=
  r.polytope.splitSubdivision r.functional r.positive r.negative

noncomputable def baseVector {K j : ℕ} (r : SplitRelationIndex K j) :
    PolytopeCarrier.FreePolyChain K j := r.subdivision.relationVector

noncomputable def vector {K j : ℕ} (r : SplitRelationIndex K j) :
    PolytopeCarrier.FreePolyChain K j :=
  if r.antipodal then PolytopeCarrier.antipodeLinear K j r.baseVector
  else r.baseVector

end SplitRelationIndex

/-- Relations generated only by elementary hyperplane cuts. -/
def splitSubmodule (K j : ℕ) :
    Submodule F₂ (PolytopeCarrier.FreePolyChain K j) :=
  Submodule.span F₂ (Set.range SplitRelationIndex.vector)

theorem splitSubmodule_le_subdivisionSubmodule (K j : ℕ) :
    splitSubmodule K j ≤ subdivisionSubmodule K j := by
  rw [splitSubmodule, Submodule.span_le]
  rintro z ⟨r, rfl⟩
  cases h : r.antipodal
  · simp only [SplitRelationIndex.vector, h, Bool.false_eq_true,
      ↓reduceIte, SplitRelationIndex.baseVector]
    exact Submodule.subset_span
      ⟨r.polytope, r.subdivision, Or.inl rfl⟩
  · simp only [SplitRelationIndex.vector, h, ↓reduceIte,
      SplitRelationIndex.baseVector]
    exact Submodule.subset_span
      ⟨r.polytope, r.subdivision, Or.inr rfl⟩

/-- The free-chain output of cutting once; a one-sided or vanishing
functional leaves the polytope unchanged. -/
noncomputable def cutPolytopeFree {K j : ℕ} (P : SphericalPolytope K j)
    (ell : RootSpace K →ₗ[ℝ] ℝ) :
    PolytopeCarrier.FreePolyChain K j := by
  classical
  by_cases hpos : ∃ x ∈ P.cone.carrier, 0 < ell x
  · by_cases hneg : ∃ x ∈ P.cone.carrier, ell x < 0
    · exact ∑ i, Finsupp.single
        (Quotient.mk (polytopeSetoid K j)
          ((P.splitSubdivision ell hpos hneg).piece i)) 1
    · exact Finsupp.single (Quotient.mk (polytopeSetoid K j) P) 1
  · exact Finsupp.single (Quotient.mk (polytopeSetoid K j) P) 1

theorem single_add_cutPolytopeFree_mem_splitSubmodule {K j : ℕ}
    (P : SphericalPolytope K j) (ell : RootSpace K →ₗ[ℝ] ℝ) :
    Finsupp.single (Quotient.mk (polytopeSetoid K j) P) 1 +
      cutPolytopeFree P ell ∈ splitSubmodule K j := by
  classical
  by_cases hpos : ∃ x ∈ P.cone.carrier, 0 < ell x
  · by_cases hneg : ∃ x ∈ P.cone.carrier, ell x < 0
    · let r : SplitRelationIndex K j := ⟨P, ell, hpos, hneg, false⟩
      have hr : r.vector ∈ splitSubmodule K j :=
        Submodule.subset_span ⟨r, rfl⟩
      simpa [cutPolytopeFree, hpos, hneg, r,
        SplitRelationIndex.vector, SplitRelationIndex.baseVector,
        SplitRelationIndex.subdivision, SphericalSubdivision.relationVector]
        using hr
    · have hself : Finsupp.single
          (Quotient.mk (polytopeSetoid K j) P) (1 : F₂) +
          Finsupp.single (Quotient.mk (polytopeSetoid K j) P) (1 : F₂) =
            (0 : PolytopeCarrier.FreePolyChain K j) := by
        ext Q
        by_cases hQ : Q = Quotient.mk (polytopeSetoid K j) P
        · subst Q
          simp only [Finsupp.single_eq_same, Finsupp.add_apply,
            Finsupp.zero_apply]
          change (2 : F₂) = 0
          exact CharP.cast_eq_zero F₂ 2
        · simp [Finsupp.single_apply, hQ]
      rw [cutPolytopeFree, dif_pos hpos, dif_neg hneg, hself]
      exact Submodule.zero_mem (splitSubmodule K j)
  · have hself : Finsupp.single
        (Quotient.mk (polytopeSetoid K j) P) (1 : F₂) +
        Finsupp.single (Quotient.mk (polytopeSetoid K j) P) (1 : F₂) =
          (0 : PolytopeCarrier.FreePolyChain K j) := by
      ext Q
      by_cases hQ : Q = Quotient.mk (polytopeSetoid K j) P
      · subst Q
        simp only [Finsupp.single_eq_same, Finsupp.add_apply,
          Finsupp.zero_apply]
        change (2 : F₂) = 0
        exact CharP.cast_eq_zero F₂ 2
      · simp [Finsupp.single_apply, hQ]
    rw [cutPolytopeFree, dif_neg hpos, hself]
    exact Submodule.zero_mem (splitSubmodule K j)

/-- Extend one hyperplane cut linearly to free polytope chains. -/
noncomputable def cutFree (K j : ℕ) (ell : RootSpace K →ₗ[ℝ] ℝ) :
    PolytopeCarrier.FreePolyChain K j →ₗ[F₂]
      PolytopeCarrier.FreePolyChain K j :=
  Finsupp.lift _ F₂ _ fun Q ↦ cutPolytopeFree Q.representative ell

@[simp] theorem cutFree_single (K j : ℕ)
    (ell : RootSpace K →ₗ[ℝ] ℝ) (Q : PolytopeCarrier K j) (a : F₂) :
    cutFree K j ell (Finsupp.single Q a) =
      a • cutPolytopeFree Q.representative ell := by
  simp [cutFree]

/-- Cutting every generator of a free chain changes it by a sum of
elementary split relations. -/
theorem add_cutFree_mem_splitSubmodule (K j : ℕ)
    (ell : RootSpace K →ₗ[ℝ] ℝ)
    (z : PolytopeCarrier.FreePolyChain K j) :
    z + cutFree K j ell z ∈ splitSubmodule K j := by
  classical
  induction z using Finsupp.induction with
  | zero => simp
  | @single_add Q a z hQ ha ih =>
      rw [map_add, add_add_add_comm]
      apply (splitSubmodule K j).add_mem
      · have hbase := single_add_cutPolytopeFree_mem_splitSubmodule
          Q.representative ell
        have hmk : Quotient.mk (polytopeSetoid K j) Q.representative = Q :=
          Quotient.out_eq Q
        have hscaled := (splitSubmodule K j).smul_mem a hbase
        simpa [cutFree_single, smul_add, hmk] using hscaled
      · exact ih

/-- Successively cut a free chain by a finite list of hyperplanes. -/
noncomputable def cutListFree (K j : ℕ) :
    List (RootSpace K →ₗ[ℝ] ℝ) →
      PolytopeCarrier.FreePolyChain K j →
        PolytopeCarrier.FreePolyChain K j
  | [], z => z
  | ell :: rest, z => cutListFree K j rest (cutFree K j ell z)

theorem add_cutListFree_mem_splitSubmodule (K j : ℕ)
    (ells : List (RootSpace K →ₗ[ℝ] ℝ))
    (z : PolytopeCarrier.FreePolyChain K j) :
    z + cutListFree K j ells z ∈ splitSubmodule K j := by
  induction ells generalizing z with
  | nil =>
      simp only [cutListFree]
      have htwo : (1 : F₂) + 1 = 0 := by decide
      have hz : z + z = 0 := by
        calc
          z + z = ((1 : F₂) + 1) • z := by rw [add_smul, one_smul]
          _ = 0 := by rw [htwo, zero_smul]
      rw [hz]
      exact Submodule.zero_mem _
  | cons ell rest ih =>
      have hcut := add_cutFree_mem_splitSubmodule K j ell z
      have hrest := ih (cutFree K j ell z)
      have hadd := (splitSubmodule K j).add_mem hcut hrest
      have hcancel : cutFree K j ell z + cutFree K j ell z = 0 := by
        calc
          _ = ((1 : F₂) + 1) • cutFree K j ell z := by
            rw [add_smul, one_smul]
          _ = 0 := by
            have htwo : (1 : F₂) + 1 = 0 := by decide
            rw [htwo, zero_smul]
      let c := cutFree K j ell z
      let r := cutListFree K j rest c
      have heq : (z + c) + (c + r) = z + r := by
        rw [add_assoc, ← add_assoc c c r, hcancel, zero_add]
      change (z + c) + (c + r) ∈ splitSubmodule K j at hadd
      rw [heq] at hadd
      exact hadd

/-! ### A simultaneous arrangement kills every subdivision relation -/

/-- The finite family used for one subdivision relation: the actual parent
and pieces, together with the chosen extensional representative of every
free-chain carrier occurring in the relation.  The second summand is needed
because a quotient representative need not use the same inequality
presentation as the original polytope. -/
abbrev RelationRefinementIndex {K j : ℕ} {P : SphericalPolytope K j}
    (S : SphericalSubdivision P) :=
  Fin (S.pieceCount + 1) ⊕
    {Q // Q ∈ S.relationVector.support}

noncomputable def relationRefinementFamily {K j : ℕ}
    {P : SphericalPolytope K j} (S : SphericalSubdivision P) :
    RelationRefinementIndex S → SphericalPolytope K j
  | Sum.inl k => subdivisionFamily S k
  | Sum.inr Q => Q.1.representative

noncomputable def relationArrangementFunctional {K j : ℕ}
    {P : SphericalPolytope K j} (S : SphericalSubdivision P) :=
  indexedFamilyArrangementFunctional (relationRefinementFamily S)

theorem relationArrangement_contains_actual {K j : ℕ}
    {P : SphericalPolytope K j} (S : SphericalSubdivision P)
    (k : Fin (S.pieceCount + 1)) :
    ArrangementContainsDuals (subdivisionFamily S k)
      (relationArrangementFunctional S) := by
  simpa [relationArrangementFunctional, relationRefinementFamily] using
    indexedFamilyArrangement_contains_duals (relationRefinementFamily S)
      (Sum.inl k)

theorem relationArrangement_contains_support {K j : ℕ}
    {P : SphericalPolytope K j} (S : SphericalSubdivision P)
    (Q : PolytopeCarrier K j) (hQ : Q ∈ S.relationVector.support) :
    ArrangementContainsDuals Q.representative
      (relationArrangementFunctional S) := by
  let q : {R // R ∈ S.relationVector.support} := ⟨Q, hQ⟩
  simpa [relationArrangementFunctional, relationRefinementFamily, q] using
    indexedFamilyArrangement_contains_duals (relationRefinementFamily S)
      (Sum.inr q)

/-- Refining the parent and all pieces by their one common arrangement makes
the subdivision relation literally zero as a free chain. -/
theorem arrangementRefinementFree_relationVector {K j : ℕ}
    {P : SphericalPolytope K j} (S : SphericalSubdivision P) :
    arrangementRefinementFree (relationArrangementFunctional S)
      S.relationVector = 0 := by
  classical
  ext q
  by_contra hq
  have hqne : arrangementRefinementFree (relationArrangementFunctional S)
      S.relationVector q ≠ 0 := by simpa using hq
  obtain ⟨Q, hQ, hqQ⟩ :=
    arrangementRefinementFree_ne_zero_source
      (relationArrangementFunctional S) S.relationVector q hqne
  obtain ⟨sign, hsign⟩ :=
    (mem_fullChamberCarrierSet_iff Q.representative
      (relationArrangementFunctional S) q).mp hqQ
  have happ := arrangementRefinementFree_apply_fullChamber Q.representative
    (relationArrangementFunctional S)
    (relationArrangement_contains_support S Q hQ) sign S.relationVector
    (relationArrangement_contains_support S)
  have hcoeff : chamberCoefficient
      (fullChamberPolytope Q.representative
        (relationArrangementFunctional S) sign) S.relationVector = 0 := by
    exact chamberCoefficient_relationVector Q.representative P S
      (relationArrangementFunctional S)
      (fun i => relationArrangement_contains_actual S i.succ) sign
  have hzero : arrangementRefinementFree (relationArrangementFunctional S)
      S.relationVector
        (Quotient.mk (polytopeSetoid K j)
          (fullChamberPolytope Q.representative
            (relationArrangementFunctional S) sign)) = 0 := by
    rw [happ, hcoeff]
  rw [hsign] at hzero
  exact hqne hzero

/-! ### Recursive description of arrangement chambers -/

theorem chamberIn_cons_carrier {K n : ℕ} (C : FiniteCone K)
    (ell₀ : RootSpace K →ₗ[ℝ] ℝ)
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ)
    (sign : Fin (n + 1) → Bool) :
    (chamberIn C (Fin.cons ell₀ ell) sign).carrier =
      {x | x ∈ (chamberIn C ell (fun i => sign i.succ)).carrier ∧
        0 ≤ signedFunctional (Fin.cons ell₀ ell) sign 0 x} := by
  rw [chamberIn_carrier, chamberIn_carrier,
    arrangementCone_carrier, arrangementCone_carrier]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hxC, hall⟩
    refine ⟨⟨hxC, ?_⟩, hall 0⟩
    intro i
    simpa [signedFunctional] using hall i.succ
  · rintro ⟨⟨hxC, htail⟩, hzero⟩
    refine ⟨hxC, ?_⟩
    intro i
    refine Fin.cases hzero (fun k => ?_) i
    simpa [signedFunctional] using htail k

theorem SphericalPolytope.positivePart_span_eq {K j : ℕ}
    (P : SphericalPolytope K j) (ell : RootSpace K →ₗ[ℝ] ℝ)
    (hpos : ∃ x ∈ P.cone.carrier, 0 < ell x) :
    Submodule.span ℝ (P.positivePart ell hpos).cone.carrier =
      Submodule.span ℝ P.cone.carrier := by
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_mono
    intro x hx
    rw [P.positivePart_cone_carrier ell hpos] at hx
    exact hx.1
  · rw [(P.positivePart ell hpos).cone.span_carrier,
      P.cone.span_carrier, (P.positivePart ell hpos).dimension, P.dimension]

theorem SphericalPolytope.negativePart_span_eq {K j : ℕ}
    (P : SphericalPolytope K j) (ell : RootSpace K →ₗ[ℝ] ℝ)
    (hneg : ∃ x ∈ P.cone.carrier, ell x < 0) :
    Submodule.span ℝ (P.negativePart ell hneg).cone.carrier =
      Submodule.span ℝ P.cone.carrier := by
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_mono
    intro x hx
    rw [P.negativePart_cone_carrier ell hneg] at hx
    exact hx.1
  · rw [(P.negativePart ell hneg).cone.span_carrier,
      P.cone.span_carrier, (P.negativePart ell hneg).dimension, P.dimension]

/-- Restrict a full sign choice after adjoining a first hyperplane. -/
noncomputable def FullChamberSign.tail {K j n : ℕ}
    (P : SphericalPolytope K j)
    (ell₀ : RootSpace K →ₗ[ℝ] ℝ)
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ)
    (sign : FullChamberSign P (Fin.cons ell₀ ell)) :
    FullChamberSign P ell := by
  refine ⟨fun i => sign.1 i.succ, ?_⟩
  apply le_antisymm
  · apply Submodule.span_mono
    intro x hx
    rw [chamberIn_carrier] at hx
    exact hx.1
  · calc
      Submodule.span ℝ P.cone.carrier =
          Submodule.span ℝ
            (chamberIn P.cone (Fin.cons ell₀ ell) sign.1).carrier :=
        sign.2.symm
      _ ≤ Submodule.span ℝ
          (chamberIn P.cone ell (fun i => sign.1 i.succ)).carrier := by
        apply Submodule.span_mono
        intro x hx
        rw [chamberIn_cons_carrier] at hx
        exact hx.1

/-- Extend a tail chamber to its positive half. -/
noncomputable def FullChamberSign.consTrue {K j n : ℕ}
    (P : SphericalPolytope K j)
    (ell₀ : RootSpace K →ₗ[ℝ] ℝ)
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ)
    (sign : FullChamberSign P ell)
    (hpos : ∃ x ∈ (fullChamberPolytope P ell sign).cone.carrier,
      0 < ell₀ x) : FullChamberSign P (Fin.cons ell₀ ell) := by
  refine ⟨Fin.cons true sign.1, ?_⟩
  let R := fullChamberPolytope P ell sign
  have hcarrier : (chamberIn P.cone (Fin.cons ell₀ ell)
      (Fin.cons true sign.1)).carrier =
      (R.positivePart ell₀ hpos).cone.carrier := by
    rw [chamberIn_cons_carrier, R.positivePart_cone_carrier ell₀ hpos]
    ext x
    simp [R, signedFunctional]
  rw [hcarrier, R.positivePart_span_eq ell₀ hpos]
  simpa [R] using sign.2

/-- Extend a tail chamber to its negative half. -/
noncomputable def FullChamberSign.consFalse {K j n : ℕ}
    (P : SphericalPolytope K j)
    (ell₀ : RootSpace K →ₗ[ℝ] ℝ)
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ)
    (sign : FullChamberSign P ell)
    (hneg : ∃ x ∈ (fullChamberPolytope P ell sign).cone.carrier,
      ell₀ x < 0) : FullChamberSign P (Fin.cons ell₀ ell) := by
  refine ⟨Fin.cons false sign.1, ?_⟩
  let R := fullChamberPolytope P ell sign
  have hcarrier : (chamberIn P.cone (Fin.cons ell₀ ell)
      (Fin.cons false sign.1)).carrier =
      (R.negativePart ell₀ hneg).cone.carrier := by
    rw [chamberIn_cons_carrier, R.negativePart_cone_carrier ell₀ hneg]
    ext x
    simp [R, signedFunctional]
  rw [hcarrier, R.negativePart_span_eq ell₀ hneg]
  simpa [R] using sign.2

theorem FullChamberSign.consTrue_cone_carrier {K j n : ℕ}
    (P : SphericalPolytope K j)
    (ell₀ : RootSpace K →ₗ[ℝ] ℝ)
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ)
    (sign : FullChamberSign P ell)
    (hpos : ∃ x ∈ (fullChamberPolytope P ell sign).cone.carrier,
      0 < ell₀ x) :
    (fullChamberPolytope P (Fin.cons ell₀ ell)
      (sign.consTrue P ell₀ ell hpos)).cone.carrier =
      ((fullChamberPolytope P ell sign).positivePart ell₀ hpos).cone.carrier := by
  change (chamberIn P.cone (Fin.cons ell₀ ell)
      (Fin.cons true sign.1)).carrier = _
  rw [chamberIn_cons_carrier,
    (fullChamberPolytope P ell sign).positivePart_cone_carrier ell₀ hpos]
  ext x
  simp [FullChamberSign.consTrue, signedFunctional]

theorem FullChamberSign.consFalse_cone_carrier {K j n : ℕ}
    (P : SphericalPolytope K j)
    (ell₀ : RootSpace K →ₗ[ℝ] ℝ)
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ)
    (sign : FullChamberSign P ell)
    (hneg : ∃ x ∈ (fullChamberPolytope P ell sign).cone.carrier,
      ell₀ x < 0) :
    (fullChamberPolytope P (Fin.cons ell₀ ell)
      (sign.consFalse P ell₀ ell hneg)).cone.carrier =
      ((fullChamberPolytope P ell sign).negativePart ell₀ hneg).cone.carrier := by
  change (chamberIn P.cone (Fin.cons ell₀ ell)
      (Fin.cons false sign.1)).carrier = _
  rw [chamberIn_cons_carrier,
    (fullChamberPolytope P ell sign).negativePart_cone_carrier ell₀ hneg]
  ext x
  simp [FullChamberSign.consFalse, signedFunctional]

theorem arrangementSubdivision_piece_mk_injective {K j n : ℕ}
    (P : SphericalPolytope K j)
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ) :
    Function.Injective (fun i => Quotient.mk (polytopeSetoid K j)
      ((arrangementSubdivision P ell).piece i)) := by
  classical
  intro u v huv
  let I := FullChamberCarrierIndex P ell
  let e := Fintype.equivFin I
  change Quotient.mk (polytopeSetoid K j)
      (Quotient.out (e.symm u).1) =
    Quotient.mk (polytopeSetoid K j)
      (Quotient.out (e.symm v).1) at huv
  rw [Quotient.out_eq, Quotient.out_eq] at huv
  exact e.symm.injective (Subtype.ext huv)

theorem arrangementRefinementFree_single_apply {K j n : ℕ}
    (Q : PolytopeCarrier K j)
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ)
    (q : PolytopeCarrier K j) :
    arrangementRefinementFree ell
        (Finsupp.single Q 1) q =
      @ite F₂ (q ∈ fullChamberCarrierSet Q.representative ell)
        (Classical.propDecidable _) 1 0 := by
  classical
  letI : DecidableEq (PolytopeCarrier K j) := Classical.decEq _
  rw [arrangementRefinementFree_single, one_smul,
    finsupp_fintype_sum_apply]
  have himage := arrangementSubdivision_pieceCarriers Q.representative ell
  by_cases hq : q ∈ fullChamberCarrierSet Q.representative ell
  · rw [if_pos (h := Classical.propDecidable _) hq]
    rw [← himage] at hq
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hq
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro b _ hbi
      simp only [Finsupp.single_apply]
      rw [if_neg]
      intro hb
      exact hbi (arrangementSubdivision_piece_mk_injective Q.representative ell
        (hb.trans hi.symm))
    · simp
  · rw [if_neg (h := Classical.propDecidable _) hq]
    apply Finset.sum_eq_zero
    intro i _
    simp only [Finsupp.single_apply]
    rw [if_neg]
    intro hi
    apply hq
    rw [← himage]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩

theorem cutPolytopeFree_eq_of_carrier_eq {K j : ℕ}
    (P R : SphericalPolytope K j) (ell : RootSpace K →ₗ[ℝ] ℝ)
    (hPR : P.carrier = R.carrier) :
    cutPolytopeFree P ell = cutPolytopeFree R ell := by
  classical
  have hcone : P.cone.carrier = R.cone.carrier :=
    SphericalPolytope.cone_carrier_eq_of_carrier_eq hPR
  have hpos : (∃ x ∈ P.cone.carrier, 0 < ell x) ↔
      ∃ x ∈ R.cone.carrier, 0 < ell x := by rw [hcone]
  have hneg : (∃ x ∈ P.cone.carrier, ell x < 0) ↔
      ∃ x ∈ R.cone.carrier, ell x < 0 := by rw [hcone]
  unfold cutPolytopeFree
  split <;> rename_i hp
  · split <;> rename_i hn
    · rw [dif_pos (hpos.mp hp), dif_pos (hneg.mp hn)]
      apply Finset.sum_congr rfl
      intro i _
      fin_cases i
      · change Finsupp.single (Quotient.mk (polytopeSetoid K j)
            (P.positivePart ell hp)) 1 =
          Finsupp.single (Quotient.mk (polytopeSetoid K j)
            (R.positivePart ell (hpos.mp hp))) 1
        have hq : Quotient.mk (polytopeSetoid K j)
            (P.positivePart ell hp) =
          Quotient.mk (polytopeSetoid K j)
            (R.positivePart ell (hpos.mp hp)) := by
          apply Quotient.sound
          change (P.positivePart ell hp).carrier =
            (R.positivePart ell (hpos.mp hp)).carrier
          rw [SphericalPolytope.positivePart_carrier,
            SphericalPolytope.positivePart_carrier, hPR]
        rw [hq]
      · change Finsupp.single (Quotient.mk (polytopeSetoid K j)
            (P.negativePart ell hn)) 1 =
          Finsupp.single (Quotient.mk (polytopeSetoid K j)
            (R.negativePart ell (hneg.mp hn))) 1
        have hq : Quotient.mk (polytopeSetoid K j)
            (P.negativePart ell hn) =
          Quotient.mk (polytopeSetoid K j)
            (R.negativePart ell (hneg.mp hn)) := by
          apply Quotient.sound
          change (P.negativePart ell hn).carrier =
            (R.negativePart ell (hneg.mp hn)).carrier
          rw [SphericalPolytope.negativePart_carrier,
            SphericalPolytope.negativePart_carrier, hPR]
        rw [hq]
    · rw [dif_pos (hpos.mp hp), dif_neg (not_congr hneg |>.mp hn)]
      rw [Quotient.sound hPR]
  · rw [dif_neg (not_congr hpos |>.mp hp)]
    rw [Quotient.sound hPR]

theorem SphericalPolytope.positivePart_carrier_eq_self_of_no_negative
    {K j : ℕ} (P : SphericalPolytope K j)
    (ell : RootSpace K →ₗ[ℝ] ℝ)
    (hpos : ∃ x ∈ P.cone.carrier, 0 < ell x)
    (hneg : ¬ ∃ x ∈ P.cone.carrier, ell x < 0) :
    (P.positivePart ell hpos).carrier = P.carrier := by
  rw [P.positivePart_carrier ell hpos]
  ext x
  simp only [Set.mem_setOf_eq]
  constructor
  · exact And.left
  · intro hx
    refine ⟨hx, le_of_not_gt ?_⟩
    intro h
    exact hneg ⟨x, hx, h⟩

theorem SphericalPolytope.negativePart_carrier_eq_self_of_no_positive
    {K j : ℕ} (P : SphericalPolytope K j)
    (ell : RootSpace K →ₗ[ℝ] ℝ)
    (hneg : ∃ x ∈ P.cone.carrier, ell x < 0)
    (hpos : ¬ ∃ x ∈ P.cone.carrier, 0 < ell x) :
    (P.negativePart ell hneg).carrier = P.carrier := by
  rw [P.negativePart_carrier ell hneg]
  ext x
  simp only [Set.mem_setOf_eq]
  constructor
  · exact And.left
  · intro hx
    refine ⟨hx, le_of_not_gt ?_⟩
    intro h
    exact hpos ⟨x, hx, h⟩

theorem FullChamberSign.cone_carrier_eq_positivePart {K j n : ℕ}
    (P : SphericalPolytope K j)
    (ell₀ : RootSpace K →ₗ[ℝ] ℝ)
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ)
    (sign : FullChamberSign P (Fin.cons ell₀ ell))
    (hzero : sign.1 0 = true)
    (hpos : ∃ x ∈
      (fullChamberPolytope P ell (sign.tail P ell₀ ell)).cone.carrier,
      0 < ell₀ x) :
    (fullChamberPolytope P (Fin.cons ell₀ ell) sign).cone.carrier =
      ((fullChamberPolytope P ell (sign.tail P ell₀ ell)).positivePart
        ell₀ hpos).cone.carrier := by
  change (chamberIn P.cone (Fin.cons ell₀ ell) sign.1).carrier = _
  rw [chamberIn_cons_carrier,
    (fullChamberPolytope P ell (sign.tail P ell₀ ell)).positivePart_cone_carrier]
  ext x
  simp [FullChamberSign.tail, signedFunctional, hzero]

theorem FullChamberSign.cone_carrier_eq_negativePart {K j n : ℕ}
    (P : SphericalPolytope K j)
    (ell₀ : RootSpace K →ₗ[ℝ] ℝ)
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ)
    (sign : FullChamberSign P (Fin.cons ell₀ ell))
    (hzero : sign.1 0 = false)
    (hneg : ∃ x ∈
      (fullChamberPolytope P ell (sign.tail P ell₀ ell)).cone.carrier,
      ell₀ x < 0) :
    (fullChamberPolytope P (Fin.cons ell₀ ell) sign).cone.carrier =
      ((fullChamberPolytope P ell (sign.tail P ell₀ ell)).negativePart
        ell₀ hneg).cone.carrier := by
  change (chamberIn P.cone (Fin.cons ell₀ ell) sign.1).carrier = _
  rw [chamberIn_cons_carrier,
    (fullChamberPolytope P ell (sign.tail P ell₀ ell)).negativePart_cone_carrier]
  ext x
  simp [FullChamberSign.tail, signedFunctional, hzero]

theorem FullChamberSign.no_negative_of_true_of_no_positive {K j n : ℕ}
    (P : SphericalPolytope K j)
    (ell₀ : RootSpace K →ₗ[ℝ] ℝ)
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ)
    (sign : FullChamberSign P (Fin.cons ell₀ ell))
    (hzero : sign.1 0 = true)
    (hpos : ¬ ∃ x ∈
      (fullChamberPolytope P ell (sign.tail P ell₀ ell)).cone.carrier,
      0 < ell₀ x) :
    ¬ ∃ x ∈ (fullChamberPolytope P ell
      (sign.tail P ell₀ ell)).cone.carrier, ell₀ x < 0 := by
  let H := fullChamberPolytope P (Fin.cons ell₀ ell) sign
  let R := fullChamberPolytope P ell (sign.tail P ell₀ ell)
  have hHsubR : H.cone.carrier ⊆ R.cone.carrier := by
    intro x hx
    change x ∈ (chamberIn P.cone (Fin.cons ell₀ ell) sign.1).carrier at hx
    rw [chamberIn_cons_carrier] at hx
    exact hx.1
  have hvanishH : ∀ x ∈ H.cone.carrier, ell₀ x = 0 := by
    intro x hx
    have hle : ell₀ x ≤ 0 := le_of_not_gt (fun hp => hpos ⟨x, hHsubR hx, hp⟩)
    have hge : 0 ≤ ell₀ x := by
      change x ∈ (chamberIn P.cone (Fin.cons ell₀ ell) sign.1).carrier at hx
      rw [chamberIn_cons_carrier] at hx
      simpa [signedFunctional, hzero] using hx.2
    exact le_antisymm hle hge
  have hspanR_H : Submodule.span ℝ R.cone.carrier =
      Submodule.span ℝ H.cone.carrier := by
    calc
      _ = Submodule.span ℝ P.cone.carrier := by
        exact (sign.tail P ell₀ ell).2
      _ = _ := sign.2.symm
  intro hneg
  obtain ⟨x, hxR, hxneg⟩ := hneg
  have hxspan : x ∈ Submodule.span ℝ H.cone.carrier := by
    rw [← hspanR_H]
    exact Submodule.subset_span hxR
  have hker : Submodule.span ℝ H.cone.carrier ≤ LinearMap.ker ell₀ := by
    apply Submodule.span_le.mpr
    intro y hy
    exact hvanishH y hy
  have : ell₀ x = 0 := LinearMap.mem_ker.mp (hker hxspan)
  linarith

theorem FullChamberSign.no_positive_of_false_of_no_negative {K j n : ℕ}
    (P : SphericalPolytope K j)
    (ell₀ : RootSpace K →ₗ[ℝ] ℝ)
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ)
    (sign : FullChamberSign P (Fin.cons ell₀ ell))
    (hzero : sign.1 0 = false)
    (hneg : ¬ ∃ x ∈
      (fullChamberPolytope P ell (sign.tail P ell₀ ell)).cone.carrier,
      ell₀ x < 0) :
    ¬ ∃ x ∈ (fullChamberPolytope P ell
      (sign.tail P ell₀ ell)).cone.carrier, 0 < ell₀ x := by
  let H := fullChamberPolytope P (Fin.cons ell₀ ell) sign
  let R := fullChamberPolytope P ell (sign.tail P ell₀ ell)
  have hHsubR : H.cone.carrier ⊆ R.cone.carrier := by
    intro x hx
    change x ∈ (chamberIn P.cone (Fin.cons ell₀ ell) sign.1).carrier at hx
    rw [chamberIn_cons_carrier] at hx
    exact hx.1
  have hvanishH : ∀ x ∈ H.cone.carrier, ell₀ x = 0 := by
    intro x hx
    have hge : 0 ≤ ell₀ x := le_of_not_gt (fun hn => hneg ⟨x, hHsubR hx, hn⟩)
    have hle : ell₀ x ≤ 0 := by
      change x ∈ (chamberIn P.cone (Fin.cons ell₀ ell) sign.1).carrier at hx
      rw [chamberIn_cons_carrier] at hx
      have := hx.2
      simp [signedFunctional, hzero] at this
      linarith
    exact le_antisymm hle hge
  have hspanR_H : Submodule.span ℝ R.cone.carrier =
      Submodule.span ℝ H.cone.carrier := by
    calc
      _ = Submodule.span ℝ P.cone.carrier := by
        exact (sign.tail P ell₀ ell).2
      _ = _ := sign.2.symm
  intro hpos
  obtain ⟨x, hxR, hxpos⟩ := hpos
  have hxspan : x ∈ Submodule.span ℝ H.cone.carrier := by
    rw [← hspanR_H]
    exact Submodule.subset_span hxR
  have hker : Submodule.span ℝ H.cone.carrier ≤ LinearMap.ker ell₀ := by
    apply Submodule.span_le.mpr
    intro y hy
    exact hvanishH y hy
  have : ell₀ x = 0 := LinearMap.mem_ker.mp (hker hxspan)
  linarith

theorem FullChamberSign.cone_carrier_eq_tail_of_true_of_no_positive
    {K j n : ℕ} (P : SphericalPolytope K j)
    (ell₀ : RootSpace K →ₗ[ℝ] ℝ)
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ)
    (sign : FullChamberSign P (Fin.cons ell₀ ell))
    (hzero : sign.1 0 = true)
    (hpos : ¬ ∃ x ∈
      (fullChamberPolytope P ell (sign.tail P ell₀ ell)).cone.carrier,
      0 < ell₀ x) :
    (fullChamberPolytope P (Fin.cons ell₀ ell) sign).cone.carrier =
      (fullChamberPolytope P ell (sign.tail P ell₀ ell)).cone.carrier := by
  have hneg := sign.no_negative_of_true_of_no_positive P ell₀ ell hzero hpos
  change (chamberIn P.cone (Fin.cons ell₀ ell) sign.1).carrier = _
  rw [chamberIn_cons_carrier]
  ext x
  simp only [Set.mem_setOf_eq]
  constructor
  · exact And.left
  · intro hx
    refine ⟨hx, ?_⟩
    have hle : ell₀ x ≤ 0 := le_of_not_gt (fun hp => hpos ⟨x, hx, hp⟩)
    have hge : 0 ≤ ell₀ x := le_of_not_gt (fun hn => hneg ⟨x, hx, hn⟩)
    have hz : ell₀ x = 0 := le_antisymm hle hge
    simpa [signedFunctional, hzero, hz]

theorem FullChamberSign.cone_carrier_eq_tail_of_false_of_no_negative
    {K j n : ℕ} (P : SphericalPolytope K j)
    (ell₀ : RootSpace K →ₗ[ℝ] ℝ)
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ)
    (sign : FullChamberSign P (Fin.cons ell₀ ell))
    (hzero : sign.1 0 = false)
    (hneg : ¬ ∃ x ∈
      (fullChamberPolytope P ell (sign.tail P ell₀ ell)).cone.carrier,
      ell₀ x < 0) :
    (fullChamberPolytope P (Fin.cons ell₀ ell) sign).cone.carrier =
      (fullChamberPolytope P ell (sign.tail P ell₀ ell)).cone.carrier := by
  have hpos := sign.no_positive_of_false_of_no_negative P ell₀ ell hzero hneg
  change (chamberIn P.cone (Fin.cons ell₀ ell) sign.1).carrier = _
  rw [chamberIn_cons_carrier]
  ext x
  simp only [Set.mem_setOf_eq]
  constructor
  · exact And.left
  · intro hx
    refine ⟨hx, ?_⟩
    have hle : ell₀ x ≤ 0 := le_of_not_gt (fun hp => hpos ⟨x, hx, hp⟩)
    have hge : 0 ≤ ell₀ x := le_of_not_gt (fun hn => hneg ⟨x, hx, hn⟩)
    have hz : ell₀ x = 0 := le_antisymm hle hge
    simp [signedFunctional, hzero, hz]

theorem SphericalPolytope.positivePart_mk_ne_negativePart_mk {K j : ℕ}
    (P : SphericalPolytope K j) (ell : RootSpace K →ₗ[ℝ] ℝ)
    (hpos : ∃ x ∈ P.cone.carrier, 0 < ell x)
    (hneg : ∃ x ∈ P.cone.carrier, ell x < 0) :
    Quotient.mk (polytopeSetoid K j) (P.positivePart ell hpos) ≠
      Quotient.mk (polytopeSetoid K j) (P.negativePart ell hneg) := by
  intro h
  have hsphere := Quotient.exact h
  have hcone := SphericalPolytope.cone_carrier_eq_of_carrier_eq hsphere
  let x := Classical.choose hpos
  have hxP : x ∈ P.cone.carrier := (Classical.choose_spec hpos).1
  have hxpos : 0 < ell x := (Classical.choose_spec hpos).2
  have hxplus : x ∈ (P.positivePart ell hpos).cone.carrier := by
    rw [P.positivePart_cone_carrier ell hpos]
    exact ⟨hxP, hxpos.le⟩
  have hxminus : x ∈ (P.negativePart ell hneg).cone.carrier := by
    rw [← hcone]
    exact hxplus
  rw [P.negativePart_cone_carrier ell hneg] at hxminus
  exact (not_lt_of_ge hxminus.2) hxpos

theorem cutPolytopeFree_apply_positive_ne_zero {K j : ℕ}
    (P : SphericalPolytope K j) (ell : RootSpace K →ₗ[ℝ] ℝ)
    (hpos : ∃ x ∈ P.cone.carrier, 0 < ell x) :
    cutPolytopeFree P ell
      (Quotient.mk (polytopeSetoid K j) (P.positivePart ell hpos)) ≠ 0 := by
  classical
  by_cases hneg : ∃ x ∈ P.cone.carrier, ell x < 0
  · rw [cutPolytopeFree, dif_pos hpos, dif_pos hneg,
      finsupp_fintype_sum_apply]
    simp only [SphericalPolytope.splitSubdivision, Matrix.cons_val_zero,
      Finsupp.single_eq_same, Matrix.cons_val_one]
    rw [Fin.sum_univ_two]
    simp [P.positivePart_mk_ne_negativePart_mk ell hpos hneg]
  · rw [cutPolytopeFree, dif_pos hpos, dif_neg hneg]
    have hcarrier := P.positivePart_carrier_eq_self_of_no_negative ell hpos hneg
    rw [show Quotient.mk (polytopeSetoid K j) (P.positivePart ell hpos) =
        Quotient.mk (polytopeSetoid K j) P from Quotient.sound hcarrier]
    simp

theorem cutPolytopeFree_apply_negative_ne_zero {K j : ℕ}
    (P : SphericalPolytope K j) (ell : RootSpace K →ₗ[ℝ] ℝ)
    (hneg : ∃ x ∈ P.cone.carrier, ell x < 0) :
    cutPolytopeFree P ell
      (Quotient.mk (polytopeSetoid K j) (P.negativePart ell hneg)) ≠ 0 := by
  classical
  by_cases hpos : ∃ x ∈ P.cone.carrier, 0 < ell x
  · rw [cutPolytopeFree, dif_pos hpos, dif_pos hneg,
      finsupp_fintype_sum_apply]
    simp only [SphericalPolytope.splitSubdivision, Matrix.cons_val_zero,
      Matrix.cons_val_one, Finsupp.single_eq_same]
    rw [Fin.sum_univ_two]
    have hne := P.positivePart_mk_ne_negativePart_mk ell hpos hneg
    simp [hne]
  · rw [cutPolytopeFree, dif_neg hpos]
    have hcarrier := P.negativePart_carrier_eq_self_of_no_positive ell hneg hpos
    rw [show Quotient.mk (polytopeSetoid K j) (P.negativePart ell hneg) =
        Quotient.mk (polytopeSetoid K j) P from Quotient.sound hcarrier]
    simp

theorem cutPolytopeFree_apply_self_ne_zero_of_not_both {K j : ℕ}
    (P : SphericalPolytope K j) (ell : RootSpace K →ₗ[ℝ] ℝ)
    (h : (¬ ∃ x ∈ P.cone.carrier, 0 < ell x) ∨
      (¬ ∃ x ∈ P.cone.carrier, ell x < 0)) :
    cutPolytopeFree P ell (Quotient.mk (polytopeSetoid K j) P) ≠ 0 := by
  classical
  rcases h with hpos | hneg
  · rw [cutPolytopeFree, dif_neg hpos]
    simp
  · by_cases hpos : ∃ x ∈ P.cone.carrier, 0 < ell x
    · rw [cutPolytopeFree, dif_pos hpos, dif_neg hneg]
      simp
    · rw [cutPolytopeFree, dif_neg hpos]
      simp

/-- Every chamber after adjoining one hyperplane is produced by cutting its
unique chamber for the tail arrangement. -/
theorem fullChamberCarrierSet_cons_forward {K j n : ℕ}
    (P : SphericalPolytope K j)
    (ell₀ : RootSpace K →ₗ[ℝ] ℝ)
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ)
    (q : PolytopeCarrier K j)
    (hq : q ∈ fullChamberCarrierSet P (Fin.cons ell₀ ell)) :
    ∃ r ∈ fullChamberCarrierSet P ell,
      cutPolytopeFree r.representative ell₀ q ≠ 0 := by
  classical
  obtain ⟨sign, hsign⟩ :=
    (mem_fullChamberCarrierSet_iff P (Fin.cons ell₀ ell) q).mp hq
  let tail := sign.tail P ell₀ ell
  let R := fullChamberPolytope P ell tail
  let r : PolytopeCarrier K j := Quotient.mk (polytopeSetoid K j) R
  have hr : r ∈ fullChamberCarrierSet P ell :=
    (mem_fullChamberCarrierSet_iff P ell r).mpr ⟨tail, rfl⟩
  refine ⟨r, hr, ?_⟩
  have hrep : r.representative.carrier = R.carrier := by
    exact PolytopeCarrier.representative_carrier_mk R
  rw [cutPolytopeFree_eq_of_carrier_eq r.representative R ell₀ hrep]
  cases hzero : sign.1 0
  · by_cases hneg : ∃ x ∈ R.cone.carrier, ell₀ x < 0
    · have hc := sign.cone_carrier_eq_negativePart P ell₀ ell hzero hneg
      have hsphere : (fullChamberPolytope P (Fin.cons ell₀ ell) sign).carrier =
          (R.negativePart ell₀ hneg).carrier := by
        ext x
        exact Set.ext_iff.mp hc x
      have heq : Quotient.mk (polytopeSetoid K j)
          (R.negativePart ell₀ hneg) = q :=
        (Quotient.sound hsphere.symm).trans hsign
      rw [← heq]
      exact cutPolytopeFree_apply_negative_ne_zero R ell₀ hneg
    · have hc := sign.cone_carrier_eq_tail_of_false_of_no_negative
        P ell₀ ell hzero hneg
      have hsphere : (fullChamberPolytope P (Fin.cons ell₀ ell) sign).carrier =
          R.carrier := by
        ext x
        exact Set.ext_iff.mp hc x
      have heq : r = q := (Quotient.sound hsphere.symm).trans hsign
      rw [← heq]
      exact cutPolytopeFree_apply_self_ne_zero_of_not_both R ell₀
        (Or.inr hneg)
  · by_cases hpos : ∃ x ∈ R.cone.carrier, 0 < ell₀ x
    · have hc := sign.cone_carrier_eq_positivePart P ell₀ ell hzero hpos
      have hsphere : (fullChamberPolytope P (Fin.cons ell₀ ell) sign).carrier =
          (R.positivePart ell₀ hpos).carrier := by
        ext x
        exact Set.ext_iff.mp hc x
      have heq : Quotient.mk (polytopeSetoid K j)
          (R.positivePart ell₀ hpos) = q :=
        (Quotient.sound hsphere.symm).trans hsign
      rw [← heq]
      exact cutPolytopeFree_apply_positive_ne_zero R ell₀ hpos
    · have hc := sign.cone_carrier_eq_tail_of_true_of_no_positive
        P ell₀ ell hzero hpos
      have hsphere : (fullChamberPolytope P (Fin.cons ell₀ ell) sign).carrier =
          R.carrier := by
        ext x
        exact Set.ext_iff.mp hc x
      have heq : r = q := (Quotient.sound hsphere.symm).trans hsign
      rw [← heq]
      exact cutPolytopeFree_apply_self_ne_zero_of_not_both R ell₀
        (Or.inl hpos)

/-- If a hyperplane functional vanishes on a tail chamber, either sign
extends it without changing its carrier; we choose the positive sign. -/
noncomputable def FullChamberSign.consTrueOfNoSigns {K j n : ℕ}
    (P : SphericalPolytope K j)
    (ell₀ : RootSpace K →ₗ[ℝ] ℝ)
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ)
    (sign : FullChamberSign P ell)
    (hpos : ¬ ∃ x ∈ (fullChamberPolytope P ell sign).cone.carrier,
      0 < ell₀ x)
    (hneg : ¬ ∃ x ∈ (fullChamberPolytope P ell sign).cone.carrier,
      ell₀ x < 0) : FullChamberSign P (Fin.cons ell₀ ell) := by
  refine ⟨Fin.cons true sign.1, ?_⟩
  have hc : (chamberIn P.cone (Fin.cons ell₀ ell)
      (Fin.cons true sign.1)).carrier =
      (fullChamberPolytope P ell sign).cone.carrier := by
    rw [chamberIn_cons_carrier]
    ext x
    simp only [Set.mem_setOf_eq]
    constructor
    · exact And.left
    · intro hx
      refine ⟨hx, ?_⟩
      have hle : ell₀ x ≤ 0 := le_of_not_gt (fun hp => hpos ⟨x, hx, hp⟩)
      have hge : 0 ≤ ell₀ x := le_of_not_gt (fun hn => hneg ⟨x, hx, hn⟩)
      have hz : ell₀ x = 0 := le_antisymm hle hge
      simp [signedFunctional, hz]
  rw [hc]
  exact sign.2

theorem FullChamberSign.consTrueOfNoSigns_cone_carrier {K j n : ℕ}
    (P : SphericalPolytope K j)
    (ell₀ : RootSpace K →ₗ[ℝ] ℝ)
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ)
    (sign : FullChamberSign P ell)
    (hpos : ¬ ∃ x ∈ (fullChamberPolytope P ell sign).cone.carrier,
      0 < ell₀ x)
    (hneg : ¬ ∃ x ∈ (fullChamberPolytope P ell sign).cone.carrier,
      ell₀ x < 0) :
    (fullChamberPolytope P (Fin.cons ell₀ ell)
      (sign.consTrueOfNoSigns P ell₀ ell hpos hneg)).cone.carrier =
      (fullChamberPolytope P ell sign).cone.carrier := by
  change (chamberIn P.cone (Fin.cons ell₀ ell)
      (Fin.cons true sign.1)).carrier = _
  rw [chamberIn_cons_carrier]
  ext x
  simp only [Set.mem_setOf_eq]
  constructor
  · exact And.left
  · intro hx
    refine ⟨hx, ?_⟩
    have hle : ell₀ x ≤ 0 := le_of_not_gt (fun hp => hpos ⟨x, hx, hp⟩)
    have hge : 0 ≤ ell₀ x := le_of_not_gt (fun hn => hneg ⟨x, hx, hn⟩)
    have hz : ell₀ x = 0 := le_antisymm hle hge
    simp [signedFunctional, hz]

/-- Conversely, every nonzero output of cutting a tail chamber is a full
chamber for the enlarged arrangement. -/
theorem fullChamberCarrierSet_cons_backward {K j n : ℕ}
    (P : SphericalPolytope K j)
    (ell₀ : RootSpace K →ₗ[ℝ] ℝ)
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ)
    (r q : PolytopeCarrier K j)
    (hr : r ∈ fullChamberCarrierSet P ell)
    (hq : cutPolytopeFree r.representative ell₀ q ≠ 0) :
    q ∈ fullChamberCarrierSet P (Fin.cons ell₀ ell) := by
  classical
  obtain ⟨sign, hsign⟩ :=
    (mem_fullChamberCarrierSet_iff P ell r).mp hr
  let R := fullChamberPolytope P ell sign
  have hrep : r.representative.carrier = R.carrier := by
    exact Quotient.exact ((Quotient.out_eq r).trans hsign.symm)
  have hqR : cutPolytopeFree R ell₀ q ≠ 0 := by
    rw [← cutPolytopeFree_eq_of_carrier_eq r.representative R ell₀ hrep]
    exact hq
  by_cases hpos : ∃ x ∈ R.cone.carrier, 0 < ell₀ x
  · by_cases hneg : ∃ x ∈ R.cone.carrier, ell₀ x < 0
    · have hcases : q = Quotient.mk (polytopeSetoid K j)
          (R.positivePart ell₀ hpos) ∨
        q = Quotient.mk (polytopeSetoid K j)
          (R.negativePart ell₀ hneg) := by
        by_contra h
        push_neg at h
        apply hqR
        rw [cutPolytopeFree, dif_pos hpos, dif_pos hneg]
        simp only [SphericalPolytope.splitSubdivision]
        rw [finsupp_fintype_sum_apply, Fin.sum_univ_two]
        simp [h.1, h.2]
      rcases hcases with hqpos | hqneg
      · let s := sign.consTrue P ell₀ ell hpos
        apply (mem_fullChamberCarrierSet_iff P (Fin.cons ell₀ ell) q).mpr
        refine ⟨s, ?_⟩
        rw [hqpos]
        apply Quotient.sound
        have hc := sign.consTrue_cone_carrier P ell₀ ell hpos
        ext x
        exact Set.ext_iff.mp hc x
      · let s := sign.consFalse P ell₀ ell hneg
        apply (mem_fullChamberCarrierSet_iff P (Fin.cons ell₀ ell) q).mpr
        refine ⟨s, ?_⟩
        rw [hqneg]
        apply Quotient.sound
        have hc := sign.consFalse_cone_carrier P ell₀ ell hneg
        ext x
        exact Set.ext_iff.mp hc x
    · have hqself : q = Quotient.mk (polytopeSetoid K j) R := by
        by_contra h
        apply hqR
        rw [cutPolytopeFree, dif_pos hpos, dif_neg hneg]
        simp [h]
      let s := sign.consTrue P ell₀ ell hpos
      apply (mem_fullChamberCarrierSet_iff P (Fin.cons ell₀ ell) q).mpr
      refine ⟨s, ?_⟩
      rw [hqself]
      apply Quotient.sound
      have hc := sign.consTrue_cone_carrier P ell₀ ell hpos
      have hp := R.positivePart_carrier_eq_self_of_no_negative ell₀ hpos hneg
      have hsphere : (fullChamberPolytope P (Fin.cons ell₀ ell) s).carrier =
          (R.positivePart ell₀ hpos).carrier := by
        ext x
        exact Set.ext_iff.mp hc x
      exact hsphere.trans hp
  · by_cases hneg : ∃ x ∈ R.cone.carrier, ell₀ x < 0
    · have hqself : q = Quotient.mk (polytopeSetoid K j) R := by
        by_contra h
        apply hqR
        rw [cutPolytopeFree, dif_neg hpos]
        simp [h]
      let s := sign.consFalse P ell₀ ell hneg
      apply (mem_fullChamberCarrierSet_iff P (Fin.cons ell₀ ell) q).mpr
      refine ⟨s, ?_⟩
      rw [hqself]
      apply Quotient.sound
      have hc := sign.consFalse_cone_carrier P ell₀ ell hneg
      have hp := R.negativePart_carrier_eq_self_of_no_positive ell₀ hneg hpos
      have hsphere : (fullChamberPolytope P (Fin.cons ell₀ ell) s).carrier =
          (R.negativePart ell₀ hneg).carrier := by
        ext x
        exact Set.ext_iff.mp hc x
      exact hsphere.trans hp
    · have hqself : q = Quotient.mk (polytopeSetoid K j) R := by
        by_contra h
        apply hqR
        rw [cutPolytopeFree, dif_neg hpos]
        simp [h]
      let s := sign.consTrueOfNoSigns P ell₀ ell hpos hneg
      apply (mem_fullChamberCarrierSet_iff P (Fin.cons ell₀ ell) q).mpr
      refine ⟨s, ?_⟩
      rw [hqself]
      apply Quotient.sound
      have hc := sign.consTrueOfNoSigns_cone_carrier P ell₀ ell hpos hneg
      ext x
      exact Set.ext_iff.mp hc x

theorem cutPolytopeFree_nonzero_carrier_subset {K j : ℕ}
    (P : SphericalPolytope K j) (ell : RootSpace K →ₗ[ℝ] ℝ)
    (q : PolytopeCarrier K j) (hq : cutPolytopeFree P ell q ≠ 0) :
    q.representative.cone.carrier ⊆ P.cone.carrier := by
  classical
  have transfer {R : SphericalPolytope K j}
      (hqr : q = Quotient.mk (polytopeSetoid K j) R) :
      q.representative.cone.carrier = R.cone.carrier := by
    have hsphere : q.representative.carrier = R.carrier :=
      Quotient.exact ((Quotient.out_eq q).trans hqr)
    exact SphericalPolytope.cone_carrier_eq_of_carrier_eq hsphere
  by_cases hpos : ∃ x ∈ P.cone.carrier, 0 < ell x
  · by_cases hneg : ∃ x ∈ P.cone.carrier, ell x < 0
    · have hcases : q = Quotient.mk (polytopeSetoid K j)
          (P.positivePart ell hpos) ∨
        q = Quotient.mk (polytopeSetoid K j)
          (P.negativePart ell hneg) := by
        by_contra h
        push_neg at h
        apply hq
        rw [cutPolytopeFree, dif_pos hpos, dif_pos hneg]
        simp only [SphericalPolytope.splitSubdivision]
        rw [finsupp_fintype_sum_apply, Fin.sum_univ_two]
        simp [h.1, h.2]
      rcases hcases with hqpos | hqneg
      · rw [transfer hqpos, P.positivePart_cone_carrier ell hpos]
        intro x hx
        exact hx.1
      · rw [transfer hqneg, P.negativePart_cone_carrier ell hneg]
        intro x hx
        exact hx.1
    · have hqself : q = Quotient.mk (polytopeSetoid K j) P := by
        by_contra h
        apply hq
        rw [cutPolytopeFree, dif_pos hpos, dif_neg hneg]
        simp [h]
      rw [transfer hqself]
  · have hqself : q = Quotient.mk (polytopeSetoid K j) P := by
      by_contra h
      apply hq
      rw [cutPolytopeFree, dif_neg hpos]
      simp [h]
    rw [transfer hqself]

theorem fullChamberCarrier_unique_of_full_subset {K j n : ℕ}
    (P : SphericalPolytope K j)
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ)
    (H : SphericalPolytope K j)
    (r s : PolytopeCarrier K j)
    (hr : r ∈ fullChamberCarrierSet P ell)
    (hs : s ∈ fullChamberCarrierSet P ell)
    (hHr : H.cone.carrier ⊆ r.representative.cone.carrier)
    (hHs : H.cone.carrier ⊆ s.representative.cone.carrier) : r = s := by
  classical
  obtain ⟨signR, hsignR⟩ :=
    (mem_fullChamberCarrierSet_iff P ell r).mp hr
  obtain ⟨signS, hsignS⟩ :=
    (mem_fullChamberCarrierSet_iff P ell s).mp hs
  let R := fullChamberPolytope P ell signR
  let S := fullChamberPolytope P ell signS
  have hrepR : r.representative.cone.carrier = R.cone.carrier := by
    apply SphericalPolytope.cone_carrier_eq_of_carrier_eq
    exact Quotient.exact ((Quotient.out_eq r).trans hsignR.symm)
  have hrepS : s.representative.cone.carrier = S.cone.carrier := by
    apply SphericalPolytope.cone_carrier_eq_of_carrier_eq
    exact Quotient.exact ((Quotient.out_eq s).trans hsignS.symm)
  have hHR : H.cone.carrier ⊆ R.cone.carrier := by simpa [hrepR] using hHr
  have hHS : H.cone.carrier ⊆ S.cone.carrier := by simpa [hrepS] using hHs
  have hspanHR : Submodule.span ℝ H.cone.carrier =
      Submodule.span ℝ R.cone.carrier := by
    apply Submodule.eq_of_le_of_finrank_le (Submodule.span_mono hHR)
    rw [H.cone.span_carrier, R.cone.span_carrier, H.dimension, R.dimension]
  have hspanHS : Submodule.span ℝ H.cone.carrier =
      Submodule.span ℝ S.cone.carrier := by
    apply Submodule.eq_of_le_of_finrank_le (Submodule.span_mono hHS)
    rw [H.cone.span_carrier, S.cone.span_carrier, H.dimension, S.dimension]
  letI : Nonempty H.cone.NonzeroGenerator := by
    obtain ⟨i, hi⟩ := H.nontrivial
    exact ⟨⟨i, hi⟩⟩
  obtain ⟨x, hx⟩ :=
    (intrinsicInterior_nonempty H.cone.convex_carrier).mpr ⟨0, H.cone.zero_mem⟩
  have hxR : x ∈ intrinsicInterior ℝ R.cone.carrier :=
    intrinsicInterior_mono_of_span_eq H.cone.zero_mem R.cone.zero_mem hHR
      hspanHR hx
  have hxS : x ∈ intrinsicInterior ℝ S.cone.carrier :=
    intrinsicInterior_mono_of_span_eq H.cone.zero_mem S.cone.zero_mem hHS
      hspanHS hx
  by_contra hrs
  have hcarrier : R.carrier ≠ S.carrier := by
    intro h
    have : r = s := by
      rw [← hsignR, ← hsignS]
      exact Quotient.sound h
    exact hrs this
  have hd := fullChamber_interiors_disjoint_of_carrier_ne
    P ell signR signS hcarrier
  exact (Set.disjoint_left.mp hd hxR) hxS

theorem cutPolytopeFree_apply_eq_one_of_ne_zero {K j : ℕ}
    (P : SphericalPolytope K j) (ell : RootSpace K →ₗ[ℝ] ℝ)
    (q : PolytopeCarrier K j) (hq : cutPolytopeFree P ell q ≠ 0) :
    cutPolytopeFree P ell q = 1 := by
  classical
  by_cases hpos : ∃ x ∈ P.cone.carrier, 0 < ell x
  · by_cases hneg : ∃ x ∈ P.cone.carrier, ell x < 0
    · let qp := Quotient.mk (polytopeSetoid K j) (P.positivePart ell hpos)
      let qn := Quotient.mk (polytopeSetoid K j) (P.negativePart ell hneg)
      have hpne : qp ≠ qn := P.positivePart_mk_ne_negativePart_mk ell hpos hneg
      by_cases hqp : q = qp
      · rw [cutPolytopeFree, dif_pos hpos, dif_pos hneg,
          finsupp_fintype_sum_apply]
        simp only [SphericalPolytope.splitSubdivision]
        rw [Fin.sum_univ_two]
        simp [qp, qn, hqp, hpne]
      · have hqn : q = qn := by
          by_contra hqn
          apply hq
          rw [cutPolytopeFree, dif_pos hpos, dif_pos hneg]
          simp only [SphericalPolytope.splitSubdivision]
          rw [finsupp_fintype_sum_apply, Fin.sum_univ_two]
          simp [qp, qn, hqp, hqn]
        rw [cutPolytopeFree, dif_pos hpos, dif_pos hneg,
          finsupp_fintype_sum_apply]
        simp only [SphericalPolytope.splitSubdivision]
        rw [Fin.sum_univ_two]
        simp [qp, qn, hqn, hpne]
    · have hqself : q = Quotient.mk (polytopeSetoid K j) P := by
        by_contra h
        apply hq
        rw [cutPolytopeFree, dif_pos hpos, dif_neg hneg]
        simp [h]
      rw [cutPolytopeFree, dif_pos hpos, dif_neg hneg]
      simp [hqself]
  · have hqself : q = Quotient.mk (polytopeSetoid K j) P := by
      by_contra h
      apply hq
      rw [cutPolytopeFree, dif_neg hpos]
      simp [h]
    rw [cutPolytopeFree, dif_neg hpos]
    simp [hqself]

theorem cutPredecessor_unique {K j n : ℕ}
    (P : SphericalPolytope K j)
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ)
    (ell₀ : RootSpace K →ₗ[ℝ] ℝ)
    (q r s : PolytopeCarrier K j)
    (hr : r ∈ fullChamberCarrierSet P ell)
    (hs : s ∈ fullChamberCarrierSet P ell)
    (hqr : cutPolytopeFree r.representative ell₀ q ≠ 0)
    (hqs : cutPolytopeFree s.representative ell₀ q ≠ 0) : r = s := by
  exact fullChamberCarrier_unique_of_full_subset P ell q.representative r s
    hr hs
    (cutPolytopeFree_nonzero_carrier_subset r.representative ell₀ q hqr)
    (cutPolytopeFree_nonzero_carrier_subset s.representative ell₀ q hqs)

/-- Adjoining one hyperplane to an arrangement is exactly the operation of
cutting every chamber of the tail arrangement. -/
theorem arrangementRefinementFree_cons_single {K j n : ℕ}
    (Q : PolytopeCarrier K j)
    (ell₀ : RootSpace K →ₗ[ℝ] ℝ)
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ) :
    arrangementRefinementFree (Fin.cons ell₀ ell) (Finsupp.single Q 1) =
      cutFree K j ell₀
        (arrangementRefinementFree ell (Finsupp.single Q 1)) := by
  classical
  letI : DecidableEq (PolytopeCarrier K j) := Classical.decEq _
  ext q
  rw [arrangementRefinementFree_single_apply]
  rw [arrangementRefinementFree_single, one_smul, map_sum,
    finsupp_fintype_sum_apply]
  simp_rw [cutFree_single, one_smul]
  let S := arrangementSubdivision Q.representative ell
  let ri : Fin S.pieceCount → PolytopeCarrier K j := fun i =>
    Quotient.mk (polytopeSetoid K j) (S.piece i)
  have himage := arrangementSubdivision_pieceCarriers Q.representative ell
  have hri (i : Fin S.pieceCount) :
      ri i ∈ fullChamberCarrierSet Q.representative ell := by
    rw [← himage]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  by_cases hnew : q ∈ fullChamberCarrierSet Q.representative
      (Fin.cons ell₀ ell)
  · rw [if_pos (h := Classical.propDecidable _) hnew]
    obtain ⟨r, hr, hcut⟩ := fullChamberCarrierSet_cons_forward
      Q.representative ell₀ ell q hnew
    have hrImage : r ∈ Finset.image ri Finset.univ := by
      change r ∈ Finset.image (fun i => Quotient.mk (polytopeSetoid K j)
        ((arrangementSubdivision Q.representative ell).piece i)) Finset.univ
      rw [himage]
      exact hr
    obtain ⟨i, _, hir⟩ := Finset.mem_image.mp hrImage
    rw [Finset.sum_eq_single i]
    · have hiCut : cutPolytopeFree (ri i).representative ell₀ q ≠ 0 := by
        rw [hir]
        exact hcut
      exact (cutPolytopeFree_apply_eq_one_of_ne_zero
        (ri i).representative ell₀ q hiCut).symm
    · intro b _ hbi
      by_contra hbzero
      have hbne : cutPolytopeFree (ri b).representative ell₀ q ≠ 0 := hbzero
      have hiCut : cutPolytopeFree (ri i).representative ell₀ q ≠ 0 := by
        rw [hir]
        exact hcut
      have hrib := cutPredecessor_unique Q.representative ell ell₀ q
        (ri i) (ri b) (hri i) (hri b) hiCut hbne
      exact hbi (arrangementSubdivision_piece_mk_injective
        Q.representative ell hrib.symm)
    · simp
  · rw [if_neg (h := Classical.propDecidable _) hnew]
    symm
    apply Finset.sum_eq_zero
    intro i _
    by_contra hi
    exact hnew (fullChamberCarrierSet_cons_backward Q.representative
      ell₀ ell (ri i) q (hri i) hi)

theorem arrangementRefinementFree_cons {K j n : ℕ}
    (ell₀ : RootSpace K →ₗ[ℝ] ℝ)
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ)
    (z : PolytopeCarrier.FreePolyChain K j) :
    arrangementRefinementFree (Fin.cons ell₀ ell) z =
      cutFree K j ell₀ (arrangementRefinementFree ell z) := by
  classical
  induction z using Finsupp.induction with
  | zero => simp
  | @single_add Q a z hQ ha ih =>
      have hsingle := arrangementRefinementFree_cons_single
        (K := K) (j := j) Q ell₀ ell
      have hsingleA : arrangementRefinementFree (Fin.cons ell₀ ell)
          (Finsupp.single Q a) = cutFree K j ell₀
            (arrangementRefinementFree ell (Finsupp.single Q a)) := by
        have hsingleEq : Finsupp.single Q a =
            a • (Finsupp.single Q 1 : PolytopeCarrier.FreePolyChain K j) := by
          ext R
          by_cases hR : R = Q <;> simp [hR]
        rw [hsingleEq, map_smul, map_smul, map_smul, hsingle]
      calc
        arrangementRefinementFree (Fin.cons ell₀ ell)
            (Finsupp.single Q a + z) =
          arrangementRefinementFree (Fin.cons ell₀ ell)
              (Finsupp.single Q a) +
            arrangementRefinementFree (Fin.cons ell₀ ell) z := map_add _ _ _
        _ = cutFree K j ell₀
              (arrangementRefinementFree ell (Finsupp.single Q a)) +
            cutFree K j ell₀ (arrangementRefinementFree ell z) :=
          congrArg₂ (· + ·) hsingleA ih
        _ = cutFree K j ell₀
            (arrangementRefinementFree ell (Finsupp.single Q a + z)) := by
          rw [map_add, map_add]

noncomputable def emptyArrangementSign {K j : ℕ}
    (P : SphericalPolytope K j) :
    FullChamberSign P (fun i : Fin 0 => Fin.elim0 i) := by
  refine ⟨fun i => Fin.elim0 i, ?_⟩
  have hc : (chamberIn P.cone (fun i : Fin 0 => Fin.elim0 i)
      (fun i => Fin.elim0 i)).carrier = P.cone.carrier := by
    rw [chamberIn_carrier]
    ext x
    simp [arrangementCone_carrier]
  rw [hc]

theorem emptyArrangementSign_cone_carrier {K j : ℕ}
    (P : SphericalPolytope K j) :
    (fullChamberPolytope P (fun i : Fin 0 => Fin.elim0 i)
      (emptyArrangementSign P)).cone.carrier = P.cone.carrier := by
  change (chamberIn P.cone (fun i : Fin 0 => Fin.elim0 i)
    (fun i => Fin.elim0 i)).carrier = P.cone.carrier
  rw [chamberIn_carrier]
  ext x
  simp [arrangementCone_carrier]

theorem mem_fullChamberCarrierSet_empty_iff {K j : ℕ}
    (P : SphericalPolytope K j) (q : PolytopeCarrier K j) :
    q ∈ fullChamberCarrierSet P (fun i : Fin 0 => Fin.elim0 i) ↔
      q = Quotient.mk (polytopeSetoid K j) P := by
  constructor
  · intro hq
    obtain ⟨sign, hsign⟩ :=
      (mem_fullChamberCarrierSet_iff P
        (fun i : Fin 0 => Fin.elim0 i) q).mp hq
    have hc : (fullChamberPolytope P (fun i : Fin 0 => Fin.elim0 i)
        sign).carrier = P.carrier := by
      ext x
      change (x : RootSpace K) ∈ (chamberIn P.cone
          (fun i : Fin 0 => Fin.elim0 i) sign.1).carrier ↔
        (x : RootSpace K) ∈ P.cone.carrier
      rw [chamberIn_carrier]
      simp [arrangementCone_carrier]
    exact hsign.symm.trans (Quotient.sound hc)
  · rintro rfl
    apply (mem_fullChamberCarrierSet_iff P
      (fun i : Fin 0 => Fin.elim0 i) _).mpr
    refine ⟨emptyArrangementSign P, Quotient.sound ?_⟩
    have hc := emptyArrangementSign_cone_carrier P
    ext x
    exact Set.ext_iff.mp hc x

theorem arrangementRefinementFree_empty {K j : ℕ}
    (z : PolytopeCarrier.FreePolyChain K j) :
    arrangementRefinementFree (fun i : Fin 0 => Fin.elim0 i) z = z := by
  classical
  induction z using Finsupp.induction with
  | zero => simp
  | @single_add Q a z hQ ha ih =>
      rw [map_add, ih]
      have hone : arrangementRefinementFree
          (fun i : Fin 0 => Fin.elim0 i) (Finsupp.single Q 1) =
          Finsupp.single Q 1 := by
        ext q
        rw [arrangementRefinementFree_single_apply,
          mem_fullChamberCarrierSet_empty_iff]
        have hout : Quotient.mk (polytopeSetoid K j) Q.representative = Q :=
          Quotient.out_eq Q
        by_cases hq : q = Q
        · subst q
          simp [hout]
        · simp [hq, hout]
      have hscaled := congrArg (fun w => a • w) hone
      simpa [arrangementRefinementFree_single] using hscaled

/-- Refinement by any finite arrangement changes a chain by elementary split
relations only. -/
theorem add_arrangementRefinementFree_mem_splitSubmodule {K j n : ℕ}
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ)
    (z : PolytopeCarrier.FreePolyChain K j) :
    z + arrangementRefinementFree ell z ∈ splitSubmodule K j := by
  induction n with
  | zero =>
      have hell : ell = (fun i : Fin 0 => Fin.elim0 i) := by
        funext i
        exact Fin.elim0 i
      have hempty := arrangementRefinementFree_empty (K := K) (j := j) z
      rw [hell, hempty]
      have htwo : (1 : F₂) + 1 = 0 := by decide
      have hz : z + z = 0 := by
        calc
          z + z = ((1 : F₂) + 1) • z := by rw [add_smul, one_smul]
          _ = 0 := by rw [htwo, zero_smul]
      rw [hz]
      exact Submodule.zero_mem _
  | succ n ih =>
      let ell₀ := ell 0
      let tail : Fin n → RootSpace K →ₗ[ℝ] ℝ := Fin.tail ell
      have hcons : Fin.cons ell₀ tail = ell := Fin.cons_self_tail ell
      have htail := ih tail
      have hcut := add_cutFree_mem_splitSubmodule K j ell₀
        (arrangementRefinementFree tail z)
      have hadd := (splitSubmodule K j).add_mem htail hcut
      have hcancel : arrangementRefinementFree tail z +
          arrangementRefinementFree tail z = 0 := by
        calc
          _ = ((1 : F₂) + 1) • arrangementRefinementFree tail z := by
            rw [add_smul, one_smul]
          _ = 0 := by
            have htwo : (1 : F₂) + 1 = 0 := by decide
            rw [htwo, zero_smul]
      have heq :
          (z + arrangementRefinementFree tail z) +
              (arrangementRefinementFree tail z +
                cutFree K j ell₀ (arrangementRefinementFree tail z)) =
            z + cutFree K j ell₀ (arrangementRefinementFree tail z) := by
        rw [add_assoc, ← add_assoc (arrangementRefinementFree tail z),
          hcancel, zero_add]
      rw [heq] at hadd
      rw [← arrangementRefinementFree_cons ell₀ tail z, hcons] at hadd
      exact hadd

theorem subdivisionRelationVector_mem_splitSubmodule {K j : ℕ}
    {P : SphericalPolytope K j} (S : SphericalSubdivision P) :
    S.relationVector ∈ splitSubmodule K j := by
  have h := add_arrangementRefinementFree_mem_splitSubmodule
    (relationArrangementFunctional S) S.relationVector
  rw [arrangementRefinementFree_relationVector S, add_zero] at h
  exact h

theorem antipodeLinear_mem_splitSubmodule (K j : ℕ)
    {z : PolytopeCarrier.FreePolyChain K j}
    (hz : z ∈ splitSubmodule K j) :
    PolytopeCarrier.antipodeLinear K j z ∈ splitSubmodule K j := by
  refine Submodule.span_induction (p := fun z _ =>
    PolytopeCarrier.antipodeLinear K j z ∈ splitSubmodule K j) ?_ ?_ ?_ ?_ hz
  · intro z hzgen
    obtain ⟨r, rfl⟩ := hzgen
    cases h : r.antipodal
    · simp only [SplitRelationIndex.vector, h, Bool.false_eq_true, ↓reduceIte]
      exact Submodule.subset_span ⟨{r with antipodal := true}, by
        change (PolytopeCarrier.antipodeLinear K j)
          ({r with antipodal := true}.baseVector) =
            (PolytopeCarrier.antipodeLinear K j) r.baseVector
        rfl⟩
    · simp only [SplitRelationIndex.vector, h, ↓reduceIte,
        PolytopeCarrier.antipodeLinear_involutive]
      exact Submodule.subset_span ⟨{r with antipodal := false}, by
        change {r with antipodal := false}.baseVector = r.baseVector
        rfl⟩
  · simp
  · intro x y hx hy hAx hAy
    simpa using (splitSubmodule K j).add_mem hAx hAy
  · intro a x hx hAx
    simpa using (splitSubmodule K j).smul_mem a hAx

theorem subdivisionSubmodule_le_splitSubmodule (K j : ℕ) :
    subdivisionSubmodule K j ≤ splitSubmodule K j := by
  rw [subdivisionSubmodule, Submodule.span_le]
  rintro z ⟨P, S, h | h⟩
  · subst z
    exact subdivisionRelationVector_mem_splitSubmodule S
  · subst z
    exact antipodeLinear_mem_splitSubmodule K j
      (subdivisionRelationVector_mem_splitSubmodule S)

theorem splitSubmodule_eq_subdivisionSubmodule (K j : ℕ) :
    splitSubmodule K j = subdivisionSubmodule K j :=
  le_antisymm (splitSubmodule_le_subdivisionSubmodule K j)
    (subdivisionSubmodule_le_splitSubmodule K j)

end Norine
