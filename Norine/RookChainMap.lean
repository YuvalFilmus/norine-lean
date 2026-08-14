import Norine.FreudenthalBoundary
import Norine.RadialDegenerate

/-! # The rook polyhedral chain map -/

namespace Norine

/-- Root labels at the ordered vertices of a cube simplex. -/
noncomputable def simplexRootFamily {K j : ℕ} (q : RookLabeling K (Fin K))
    (σ : CubeSimplex K j) : Fin (j + 1) → RootSpace K :=
  fun i => root (q.label (σ.vertex i))

/-- The generator-level map `rho_j` of Section 5.4. -/
noncomputable def rhoGenerator {K j : ℕ} (q : RookLabeling K (Fin K))
    (σ : CubeSimplex K j) : PolyChain K j :=
  radialChain (simplexRootFamily q σ)

/-- Linear extension of `rho_j` to ordered simplicial chains. -/
noncomputable def rhoMap (K j : ℕ) (q : RookLabeling K (Fin K)) :
    CubeSimplicialChain K j →ₗ[F₂] PolyChain K j :=
  Finsupp.lift (PolyChain K j) F₂ (CubeSimplex K j) (rhoGenerator q)

@[simp] theorem rhoMap_single {K j : ℕ} (q : RookLabeling K (Fin K))
    (σ : CubeSimplex K j) :
    rhoMap K j q (Finsupp.single σ 1) = rhoGenerator q σ := by
  simp [rhoMap]

/-- Root labels negate under the antipode. -/
theorem simplexRootFamily_antipode {K j : ℕ} (q : RookLabeling K (Fin K))
    (σ : CubeSimplex K j) :
    simplexRootFamily q σ.antipode = fun i => -simplexRootFamily q σ i := by
  funext i
  simp only [simplexRootFamily, CubeSimplex.antipode]
  rw [q.antipodal, root_transpose]

theorem rhoGenerator_antipode {K j : ℕ} (q : RookLabeling K (Fin K))
    (σ : CubeSimplex K j) :
    rhoGenerator q σ.antipode = polyChainAntipode K j (rhoGenerator q σ) := by
  rw [rhoGenerator, rhoGenerator, simplexRootFamily_antipode, radialChain_neg]

/-- `rho_j` intertwines the two antipodal actions. -/
theorem rhoMap_antipode {K j : ℕ} (q : RookLabeling K (Fin K))
    (z : CubeSimplicialChain K j) :
    rhoMap K j q (cubeSimplicialAntipode K j z) =
      polyChainAntipode K j (rhoMap K j q z) := by
  classical
  induction z using Finsupp.induction with
  | zero => simp
  | @single_add σ a z hσ ha ih =>
      have hsingle : rhoMap K j q
          (cubeSimplicialAntipode K j (Finsupp.single σ a)) =
          polyChainAntipode K j (rhoMap K j q (Finsupp.single σ a)) := by
        rw [cubeSimplicialAntipode_single]
        simp [rhoMap, rhoGenerator_antipode]
      calc
        rhoMap K j q (cubeSimplicialAntipode K j (Finsupp.single σ a + z)) =
            rhoMap K j q (cubeSimplicialAntipode K j (Finsupp.single σ a)) +
              rhoMap K j q (cubeSimplicialAntipode K j z) := by rw [map_add, map_add]
        _ = polyChainAntipode K j (rhoMap K j q (Finsupp.single σ a)) +
              polyChainAntipode K j (rhoMap K j q z) := by rw [hsingle, ih]
        _ = polyChainAntipode K j (rhoMap K j q (Finsupp.single σ a + z)) := by
          rw [map_add, map_add]

/-- In the origin-containing branch of Lemma 5.6, every deleted radial facet
vanishes: it either still contains the origin, or is linearly dependent. -/
theorem freudenthal_deleted_radial_zero {K j : ℕ}
    (q : RookLabeling K (Fin K)) (σ : FreudenthalSimplex K (j + 1))
    (hj : 1 ≤ j)
    (hzero : (0 : RootSpace K) ∈ convexHull ℝ
      (Set.range (simplexRootFamily q σ.toCubeSimplex)))
    (r : Fin (j + 2)) :
    radialChain (fun i : Fin (j + 1) =>
      simplexRootFamily q σ.toCubeSimplex (Fin.succAbove r i)) = 0 := by
  let labels : Fin (j + 2) → RookLabel (Fin K) :=
    fun i => q.label (σ.toCubeSimplex.vertex i)
  have hrank := rookGallery_rank labels (by omega) (σ.labels_rookGallery q) hzero
  have hrank' : Module.finrank ℝ
      (Submodule.span ℝ (Set.range (simplexRootFamily q σ.toCubeSimplex))) < j + 1 := by
    simpa [labels, simplexRootFamily] using (show
      Module.finrank ℝ (Submodule.span ℝ
        (Set.range fun i => root (labels i))) < j + 1 by omega)
  by_cases hfacet : (0 : RootSpace K) ∈ convexHull ℝ
      (Set.range fun i : Fin (j + 1) =>
        simplexRootFamily q σ.toCubeSimplex (Fin.succAbove r i))
  · exact radialChain_of_zero_mem _ hfacet
  · exact radialChain_of_dependent _ hfacet
      (deletedFamily_dependent_of_rank_lt _ hrank' r)

/-- The exceptional one-dimensional case in Lemma 5.6 cannot enter the
origin-containing branch: two nonzero roots in a rook gallery cannot have
rank zero. -/
theorem freudenthal_one_zero_not_mem {K : ℕ}
    (q : RookLabeling K (Fin K)) (sigma : FreudenthalSimplex K 1) :
    (0 : RootSpace K) ∉ convexHull ℝ
      (Set.range (simplexRootFamily q sigma.toCubeSimplex)) := by
  intro hzero
  let labels : Fin 2 → RookLabel (Fin K) :=
    fun i => q.label (sigma.toCubeSimplex.vertex i)
  have hrank := rookGallery_rank labels (by omega) (sigma.labels_rookGallery q) hzero
  have hrank0 : Module.finrank ℝ
      (Submodule.span ℝ (Set.range fun i => root (labels i))) = 0 := by
    omega
  let v := root (labels 0)
  have hv : v ≠ 0 := root_ne_zero (labels 0)
  have hsub : ℝ ∙ v ≤ Submodule.span ℝ
      (Set.range fun i => root (labels i)) := by
    rw [Submodule.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact Submodule.subset_span ⟨0, rfl⟩
  have hmono := Submodule.finrank_mono hsub
  rw [finrank_span_singleton hv, hrank0] at hmono
  omega

/-- Complete radial boundary calculation for a Freudenthal simplex.  In the
origin-avoiding branch this is the simplicial-cone facet formula plus circuit
cancellation; in the origin-containing branch the rook-gallery rank bound
makes every deletion vanish. -/
theorem freudenthal_radialBoundary_eq_sum {K j : ℕ}
    (q : RookLabeling K (Fin K)) (σ : FreudenthalSimplex K (j + 1)) :
    radialBoundary (simplexRootFamily q σ.toCubeSimplex) =
      ∑ r : Fin (j + 2), radialChain (deleteFamily
        (simplexRootFamily q σ.toCubeSimplex) r) := by
  classical
  by_cases hzero : (0 : RootSpace K) ∉ convexHull ℝ
      (Set.range (simplexRootFamily q σ.toCubeSimplex))
  · exact radialBoundary_eq_sum_of_zero_not_mem _ hzero
  · rw [radialBoundary, dif_neg hzero]
    have hzero' : (0 : RootSpace K) ∈ convexHull ℝ
        (Set.range (simplexRootFamily q σ.toCubeSimplex)) := not_not.mp hzero
    by_cases hj : 1 ≤ j
    · symm
      apply Finset.sum_eq_zero
      intro r hr
      exact freudenthal_deleted_radial_zero q σ hj hzero' r
    · have hj0 : j = 0 := by omega
      subst j
      exact (freudenthal_one_zero_not_mem q σ hzero').elim

/-- The composite `Theta_j = rho_j ∘ F_j`. -/
noncomputable def thetaMap (K j : ℕ) (q : RookLabeling K (Fin K)) :
    BoundaryCubeChain K j →ₗ[F₂] PolyChain K j :=
  (rhoMap K j q).comp (freudenthalMap K j)

/-! The extensional, unordered version used for the actual chain map. -/

noncomputable def CubeSimplexCell.vertexEquiv {K j : ℕ} (σ : CubeSimplexCell K j) :
    Fin (j + 1) ≃ {x // x ∈ σ.vertices} :=
  finCongr σ.card_vertices.symm |>.trans σ.vertices.equivFin.symm

noncomputable def CubeSimplexCell.deleteOriginalIndex {K j : ℕ}
    (σ : CubeSimplexCell K (j + 1)) (x : {x // x ∈ σ.vertices})
    (a : Fin (j + 1)) : Fin (j + 2) :=
  σ.vertexEquiv.symm ⟨((σ.delete x).vertexEquiv a).1,
    (Finset.mem_erase.mp ((σ.delete x).vertexEquiv a).2).2⟩

theorem CubeSimplexCell.deleteOriginalIndex_ne {K j : ℕ}
    (σ : CubeSimplexCell K (j + 1)) (x : {x // x ∈ σ.vertices})
    (a : Fin (j + 1)) :
    σ.deleteOriginalIndex x a ≠ σ.vertexEquiv.symm x := by
  intro h
  have hv := congrArg (fun i => (σ.vertexEquiv i).1) h
  have hv' : ((σ.delete x).vertexEquiv a).1 = x.1 := by
    simpa [CubeSimplexCell.deleteOriginalIndex] using hv
  exact (Finset.mem_erase.mp ((σ.delete x).vertexEquiv a).2).1 hv'

noncomputable def CubeSimplexCell.deleteIndexMap {K j : ℕ}
    (σ : CubeSimplexCell K (j + 1)) (x : {x // x ∈ σ.vertices}) :
    Fin (j + 1) → Fin (j + 1) := fun a =>
  Classical.choose (Fin.exists_succAbove_eq (σ.deleteOriginalIndex_ne x a))

theorem CubeSimplexCell.succAbove_deleteIndexMap {K j : ℕ}
    (σ : CubeSimplexCell K (j + 1)) (x : {x // x ∈ σ.vertices})
    (a : Fin (j + 1)) :
    (σ.vertexEquiv.symm x).succAbove (σ.deleteIndexMap x a) =
      σ.deleteOriginalIndex x a :=
  Classical.choose_spec (Fin.exists_succAbove_eq (σ.deleteOriginalIndex_ne x a))

noncomputable def CubeSimplexCell.deleteIndexEquiv {K j : ℕ}
    (σ : CubeSimplexCell K (j + 1)) (x : {x // x ∈ σ.vertices}) :
    Fin (j + 1) ≃ Fin (j + 1) :=
  Equiv.ofBijective (σ.deleteIndexMap x) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, rfl⟩
    intro a b hab
    apply (σ.delete x).vertexEquiv.injective
    apply Subtype.ext
    have hindices := congrArg ((σ.vertexEquiv.symm x).succAbove) hab
    rw [σ.succAbove_deleteIndexMap, σ.succAbove_deleteIndexMap] at hindices
    have hvertices := congrArg σ.vertexEquiv hindices
    simpa [CubeSimplexCell.deleteOriginalIndex] using congrArg Subtype.val hvertices)

@[simp] theorem CubeSimplexCell.deleteIndexEquiv_apply {K j : ℕ}
    (σ : CubeSimplexCell K (j + 1)) (x : {x // x ∈ σ.vertices})
    (a : Fin (j + 1)) : σ.deleteIndexEquiv x a = σ.deleteIndexMap x a := rfl

noncomputable def cellRootFamily {K j : ℕ} (q : RookLabeling K (Fin K))
    (σ : CubeSimplexCell K j) : Fin (j + 1) → RootSpace K :=
  fun i => root (q.label (σ.vertexEquiv i).1)

theorem cellRootFamily_delete {K j : ℕ} (q : RookLabeling K (Fin K))
    (σ : CubeSimplexCell K (j + 1)) (x : {x // x ∈ σ.vertices}) :
    cellRootFamily q (σ.delete x) =
      deleteFamily (cellRootFamily q σ) (σ.vertexEquiv.symm x) ∘
        σ.deleteIndexEquiv x := by
  funext a
  change root (q.label ((σ.delete x).vertexEquiv a).1) =
    root (q.label (σ.vertexEquiv
      ((σ.vertexEquiv.symm x).succAbove (σ.deleteIndexEquiv x a))).1)
  rw [σ.deleteIndexEquiv_apply]
  rw [σ.succAbove_deleteIndexMap]
  simp [CubeSimplexCell.deleteIndexEquiv,
    CubeSimplexCell.deleteOriginalIndex]

noncomputable def rhoCellGenerator {K j : ℕ} (q : RookLabeling K (Fin K))
    (σ : CubeSimplexCell K j) : PolyChain K j :=
  radialChain (cellRootFamily q σ)

noncomputable def rhoCellMap (K j : ℕ) (q : RookLabeling K (Fin K)) :
    UnorderedSimplicialChain K j →ₗ[F₂] PolyChain K j :=
  Finsupp.lift (PolyChain K j) F₂ (CubeSimplexCell K j) (rhoCellGenerator q)

theorem rhoCellGenerator_delete {K j : ℕ} (q : RookLabeling K (Fin K))
    (σ : CubeSimplexCell K (j + 1)) (x : {x // x ∈ σ.vertices}) :
    rhoCellGenerator q (σ.delete x) =
      radialChain (deleteFamily (cellRootFamily q σ) (σ.vertexEquiv.symm x)) := by
  rw [rhoCellGenerator, cellRootFamily_delete,
    radialChain_comp_equiv]

theorem rhoCellMap_boundaryChain {K j : ℕ} (q : RookLabeling K (Fin K))
    (σ : CubeSimplexCell K (j + 1)) :
    rhoCellMap K j q σ.boundaryChain =
      ∑ r : Fin (j + 2), radialChain (deleteFamily (cellRootFamily q σ) r) := by
  classical
  rw [CubeSimplexCell.boundaryChain, map_sum]
  apply Fintype.sum_equiv σ.vertexEquiv.symm
  intro x
  simp [rhoCellMap, rhoCellGenerator_delete]

noncomputable def CubeSimplex.cellIndexEquiv {K j : ℕ} (σ : CubeSimplex K j) :
    Fin (j + 1) ≃ Fin (j + 1) :=
  σ.toCell.vertexEquiv.trans σ.toCellVertexEquiv.symm

theorem cellRootFamily_toCell {K j : ℕ} (q : RookLabeling K (Fin K))
    (σ : CubeSimplex K j) :
    cellRootFamily q σ.toCell = simplexRootFamily q σ ∘ σ.cellIndexEquiv := by
  funext i
  change root (q.label (σ.toCell.vertexEquiv i).1) =
    root (q.label (σ.vertex (σ.cellIndexEquiv i)))
  congr 2
  have h := σ.toCellVertexEquiv.apply_symm_apply (σ.toCell.vertexEquiv i)
  exact congrArg Subtype.val h.symm

theorem range_cellRootFamily_toCell {K j : ℕ}
    (q : RookLabeling K (Fin K)) (σ : CubeSimplex K j) :
    Set.range (cellRootFamily q σ.toCell) = Set.range (simplexRootFamily q σ) := by
  rw [cellRootFamily_toCell]
  exact range_comp_equiv σ.cellIndexEquiv (simplexRootFamily q σ)

theorem freudenthalCell_radialBoundary_eq_sum {K j : ℕ}
    (q : RookLabeling K (Fin K)) (σ : FreudenthalSimplex K (j + 1)) :
    radialBoundary (cellRootFamily q σ.toCubeSimplex.toCell) =
      ∑ r : Fin (j + 2), radialChain
        (deleteFamily (cellRootFamily q σ.toCubeSimplex.toCell) r) := by
  classical
  let v := cellRootFamily q σ.toCubeSimplex.toCell
  have hrange : Set.range v =
      Set.range (simplexRootFamily q σ.toCubeSimplex) :=
    range_cellRootFamily_toCell q σ.toCubeSimplex
  by_cases hzero : (0 : RootSpace K) ∉ convexHull ℝ (Set.range v)
  · exact radialBoundary_eq_sum_of_zero_not_mem v hzero
  · rw [radialBoundary, dif_neg hzero]
    have hzeroCell : (0 : RootSpace K) ∈ convexHull ℝ (Set.range v) :=
      not_not.mp hzero
    have hzeroOrdered : (0 : RootSpace K) ∈ convexHull ℝ
        (Set.range (simplexRootFamily q σ.toCubeSimplex)) := by
      rwa [← hrange]
    by_cases hj : 1 ≤ j
    · let labels : Fin (j + 2) → RookLabel (Fin K) :=
        fun i => q.label (σ.toCubeSimplex.vertex i)
      have hrankGallery := rookGallery_rank labels (by omega)
        (σ.labels_rookGallery q) hzeroOrdered
      have hrank : Module.finrank ℝ
          (Submodule.span ℝ (Set.range v)) < j + 1 := by
        rw [hrange]
        simpa [labels, simplexRootFamily] using (show
          Module.finrank ℝ (Submodule.span ℝ
            (Set.range fun i => root (labels i))) < j + 1 by omega)
      symm
      apply Finset.sum_eq_zero
      intro r hr
      by_cases hfacet : (0 : RootSpace K) ∈ convexHull ℝ
          (Set.range (deleteFamily v r))
      · exact radialChain_of_zero_mem _ hfacet
      · exact radialChain_of_dependent _ hfacet
          (deletedFamily_dependent_of_rank_lt v hrank r)
    · have hj0 : j = 0 := by omega
      subst j
      exact (freudenthal_one_zero_not_mem q σ hzeroOrdered).elim

noncomputable def rhoRadialBoundaryMap (K j : ℕ)
    (q : RookLabeling K (Fin K)) :
    UnorderedSimplicialChain K (j + 1) →ₗ[F₂] PolyChain K j :=
  Finsupp.lift (PolyChain K j) F₂ (CubeSimplexCell K (j + 1))
    fun σ => radialBoundary (cellRootFamily q σ)

theorem rhoRadialBoundaryMap_freudenthal_single {K j : ℕ}
    (q : RookLabeling K (Fin K)) (σ : FreudenthalSimplex K (j + 1)) :
    rhoRadialBoundaryMap K j q (Finsupp.single σ.toCubeSimplex.toCell 1) =
      rhoCellMap K j q (unorderedSimplicialBoundary K j
        (Finsupp.single σ.toCubeSimplex.toCell 1)) := by
  rw [unorderedSimplicialBoundary_single, one_smul,
    rhoCellMap_boundaryChain]
  simp only [rhoRadialBoundaryMap, Finsupp.lift_apply,
    Finsupp.sum_single_index, zero_smul, one_smul]
  exact freudenthalCell_radialBoundary_eq_sum q σ

/-- Lemma 5.6 on every cubical Freudenthal chain, before identifying
`rhoRadialBoundaryMap` with the globally descended polyhedral boundary. -/
theorem rhoRadialBoundaryMap_freudenthalChain {K j : ℕ}
    (q : RookLabeling K (Fin K)) (F : BoundaryCubeCell K (j + 1)) :
    rhoRadialBoundaryMap K j q F.unorderedFreudenthalChain =
      rhoCellMap K j q
        (unorderedSimplicialBoundary K j F.unorderedFreudenthalChain) := by
  classical
  rw [BoundaryCubeCell.unorderedFreudenthalChain, map_sum, map_sum, map_sum]
  apply Fintype.sum_congr
  intro order
  exact rhoRadialBoundaryMap_freudenthal_single q
    ⟨F.face, F.degree, order⟩

theorem rhoRadialBoundaryMap_freudenthalMap {K j : ℕ}
    (q : RookLabeling K (Fin K)) (z : BoundaryCubeChain K (j + 1)) :
    rhoRadialBoundaryMap K j q (unorderedFreudenthalMap K (j + 1) z) =
      rhoCellMap K j q (unorderedSimplicialBoundary K j
        (unorderedFreudenthalMap K (j + 1) z)) := by
  classical
  induction z using Finsupp.induction with
  | zero => simp
  | @single_add F a z hF ha ih =>
      rw [map_add, map_add, map_add, map_add, ih,
        unorderedFreudenthalMap_single, map_smul, map_smul, map_smul,
        rhoRadialBoundaryMap_freudenthalChain q F,
        F.unorderedFreudenthalChain_boundary]

noncomputable def CubeSimplexCell.antipodeIndexEquiv {K j : ℕ}
    (sigma : CubeSimplexCell K j) : Equiv.Perm (Fin (j + 1)) :=
  sigma.vertexEquiv |>.trans sigma.antipodeVertexEquiv |>.trans
    sigma.antipode.vertexEquiv.symm

theorem cellRootFamily_antipode_comp {K j : ℕ}
    (q : RookLabeling K (Fin K)) (sigma : CubeSimplexCell K j) :
    cellRootFamily q sigma.antipode ∘ sigma.antipodeIndexEquiv =
      fun i => -cellRootFamily q sigma i := by
  funext i
  rw [Function.comp_apply]
  change root (q.label
      (sigma.antipode.vertexEquiv (sigma.antipodeIndexEquiv i)).1) =
    -root (q.label (sigma.vertexEquiv i).1)
  have hvertex :
      (sigma.antipode.vertexEquiv (sigma.antipodeIndexEquiv i)).1 =
        Norine.antipode (sigma.vertexEquiv i).1 := by
    simp [CubeSimplexCell.antipodeIndexEquiv,
      CubeSimplexCell.antipodeVertexEquiv]
  rw [hvertex, q.antipodal, root_transpose]

theorem rhoCellGenerator_antipode {K j : ℕ}
    (q : RookLabeling K (Fin K)) (sigma : CubeSimplexCell K j) :
    rhoCellGenerator q sigma.antipode =
      polyChainAntipode K j (rhoCellGenerator q sigma) := by
  rw [rhoCellGenerator, rhoCellGenerator]
  rw [← radialChain_comp_equiv (cellRootFamily q sigma.antipode)
    sigma.antipodeIndexEquiv]
  rw [cellRootFamily_antipode_comp, ← radialChain_neg]

theorem rhoCellMap_antipode {K j : ℕ} (q : RookLabeling K (Fin K))
    (z : UnorderedSimplicialChain K j) :
    rhoCellMap K j q (unorderedSimplicialAntipode K j z) =
      polyChainAntipode K j (rhoCellMap K j q z) := by
  classical
  induction z using Finsupp.induction with
  | zero => simp
  | @single_add sigma a z hsigma ha ih =>
      have hsingle : rhoCellMap K j q
          (unorderedSimplicialAntipode K j (Finsupp.single sigma a)) =
          polyChainAntipode K j (rhoCellMap K j q (Finsupp.single sigma a)) := by
        rw [unorderedSimplicialAntipode_single]
        simp [rhoCellMap, rhoCellGenerator_antipode]
      calc
        rhoCellMap K j q
            (unorderedSimplicialAntipode K j (Finsupp.single sigma a + z)) =
          rhoCellMap K j q
              (unorderedSimplicialAntipode K j (Finsupp.single sigma a)) +
            rhoCellMap K j q (unorderedSimplicialAntipode K j z) := by
              rw [map_add, map_add]
        _ = polyChainAntipode K j (rhoCellMap K j q (Finsupp.single sigma a)) +
            polyChainAntipode K j (rhoCellMap K j q z) := by rw [hsingle, ih]
        _ = polyChainAntipode K j
            (rhoCellMap K j q (Finsupp.single sigma a + z)) := by rw [map_add, map_add]

/-- The corrected composite on unordered mod-2 simplices. -/
noncomputable def unorderedThetaMap (K j : ℕ) (q : RookLabeling K (Fin K)) :
    BoundaryCubeChain K j →ₗ[F₂] PolyChain K j :=
  (rhoCellMap K j q).comp (unorderedFreudenthalMap K j)

theorem unorderedTheta_radialBoundary (K j : ℕ)
    (q : RookLabeling K (Fin K)) (z : BoundaryCubeChain K (j + 1)) :
    rhoRadialBoundaryMap K j q (unorderedFreudenthalMap K (j + 1) z) =
      unorderedThetaMap K j q (boundaryCubeBoundary K j z) := by
  rw [rhoRadialBoundaryMap_freudenthalMap,
    unorderedFreudenthalMap_boundary, unorderedThetaMap,
    LinearMap.comp_apply]

theorem unorderedThetaMap_antipode (K j : ℕ) (q : RookLabeling K (Fin K))
    (z : BoundaryCubeChain K j) :
    unorderedThetaMap K j q (boundaryCubeAntipode K j z) =
      polyChainAntipode K j (unorderedThetaMap K j q z) := by
  rw [unorderedThetaMap, LinearMap.comp_apply, unorderedFreudenthalMap_antipode,
    rhoCellMap_antipode, LinearMap.comp_apply]

theorem rhoCellGenerator_augmentation {K : ℕ}
    (q : RookLabeling K (Fin K)) (sigma : CubeSimplexCell K 0) :
    polyAugmentation K (rhoCellGenerator q sigma) = 1 := by
  letI : Unique (Fin (0 + 1)) :=
    { default := 0
      uniq := fun i => Fin.eq_zero i }
  have hv : cellRootFamily q sigma default ≠ 0 := by
    exact root_ne_zero (q.label (sigma.vertexEquiv default).1)
  have hzero : (0 : RootSpace K) ∉
      convexHull ℝ (Set.range (cellRootFamily q sigma)) := by
    rw [Set.range_unique, convexHull_singleton]
    simpa [eq_comm] using hv
  have hli : LinearIndependent ℝ (cellRootFamily q sigma) :=
    linearIndependent_unique_iff.mpr hv
  rw [rhoCellGenerator, radialChain_of_independent _ hzero hli,
    polyAugmentation_polytopeClass]

theorem rhoCellMap_augmentation (K : ℕ) (q : RookLabeling K (Fin K))
    (z : UnorderedSimplicialChain K 0) :
    polyAugmentation K (rhoCellMap K 0 q z) =
      unorderedSimplicialAugmentation K z := by
  classical
  induction z using Finsupp.induction with
  | zero => simp
  | @single_add sigma a z hsigma ha ih =>
      rw [map_add, map_add, map_add, ih]
      simp [rhoCellMap, rhoCellGenerator_augmentation]

theorem unorderedThetaMap_augmentation (K : ℕ)
    (q : RookLabeling K (Fin K)) (z : BoundaryCubeChain K 0) :
    polyAugmentation K (unorderedThetaMap K 0 q z) =
      boundaryCubeAugmentation K z := by
  rw [unorderedThetaMap, LinearMap.comp_apply, rhoCellMap_augmentation,
    unorderedFreudenthalMap_augmentation]

end Norine
