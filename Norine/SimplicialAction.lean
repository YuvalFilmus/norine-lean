import Norine.SimplicialChains

/-! # Antipodal action on unordered simplicial chains -/

namespace Norine

noncomputable def CubeSimplexCell.antipodeVertexEquiv {K j : ℕ}
    (sigma : CubeSimplexCell K j) :
    {x // x ∈ sigma.vertices} ≃ {x // x ∈ sigma.antipode.vertices} where
  toFun x := ⟨Norine.antipode x.1, by
    change Norine.antipode x.1 ∈ sigma.vertices.image Norine.antipode
    exact Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩⟩
  invFun x := ⟨Norine.antipode x.1, by
    rcases x with ⟨x, hx⟩
    simp only [CubeSimplexCell.antipode, Finset.mem_image] at hx ⊢
    obtain ⟨y, hy, hxy⟩ := hx
    subst x
    simpa using hy⟩
  left_inv x := by
    apply Subtype.ext
    exact Norine.antipode_involutive x.1
  right_inv x := by
    apply Subtype.ext
    exact Norine.antipode_involutive x.1

theorem CubeSimplexCell.antipode_delete {K j : ℕ}
    (sigma : CubeSimplexCell K (j + 1))
    (x : {x // x ∈ sigma.vertices}) :
    (sigma.delete x).antipode =
      sigma.antipode.delete (sigma.antipodeVertexEquiv x) := by
  apply CubeSimplexCell.ext
  change (sigma.vertices.erase x.1).image Norine.antipode =
    (sigma.vertices.image Norine.antipode).erase (Norine.antipode x.1)
  exact Finset.image_erase (Function.Involutive.injective Norine.antipode_involutive)
    sigma.vertices x.1

theorem unorderedSimplicialBoundary_antipode (K j : ℕ)
    (z : UnorderedSimplicialChain K (j + 1)) :
    unorderedSimplicialBoundary K j (unorderedSimplicialAntipode K (j + 1) z) =
      unorderedSimplicialAntipode K j (unorderedSimplicialBoundary K j z) := by
  classical
  induction z using Finsupp.induction with
  | zero => simp
  | @single_add sigma a z hsigma ha ih =>
      simp only [map_add, ih]
      congr 1
      rw [unorderedSimplicialAntipode_single, unorderedSimplicialBoundary_single,
        unorderedSimplicialBoundary_single, map_smul]
      congr 1
      rw [CubeSimplexCell.boundaryChain, CubeSimplexCell.boundaryChain, map_sum]
      simp_rw [unorderedSimplicialAntipode_single]
      let e := sigma.antipodeVertexEquiv
      rw [← e.sum_comp]
      apply Fintype.sum_congr
      intro x
      rw [CubeSimplexCell.antipode_delete]

noncomputable def unorderedSimplicialAugmentation (K : ℕ) :
    UnorderedSimplicialChain K 0 →ₗ[F₂] F₂ :=
  (Finsupp.lsum F₂) (fun _ : CubeSimplexCell K 0 => LinearMap.id)

@[simp] theorem unorderedSimplicialAugmentation_single (K : ℕ)
    (v : CubeSimplexCell K 0) (a : F₂) :
    unorderedSimplicialAugmentation K (Finsupp.single v a) = a := by
  simp [unorderedSimplicialAugmentation]

theorem unorderedSimplicialAugmentation_boundary (K : ℕ)
    (z : UnorderedSimplicialChain K 1) :
    unorderedSimplicialAugmentation K (unorderedSimplicialBoundary K 0 z) = 0 := by
  classical
  induction z using Finsupp.induction with
  | zero => simp
  | @single_add sigma a z hsigma ha ih =>
      rw [map_add, map_add, ih, add_zero, unorderedSimplicialBoundary_single, map_smul]
      apply (smul_eq_zero).2
      right
      rw [CubeSimplexCell.boundaryChain, map_sum]
      simp_rw [unorderedSimplicialAugmentation_single]
      have hcard : Fintype.card {x // x ∈ sigma.vertices} = 2 := by
        rw [Fintype.card_coe, sigma.card_vertices]
      simp only [Finset.sum_const, Finset.card_univ]
      rw [hcard]
      decide

theorem unorderedSimplicialAugmentation_antipode (K : ℕ)
    (z : UnorderedSimplicialChain K 0) :
    unorderedSimplicialAugmentation K (unorderedSimplicialAntipode K 0 z) =
      unorderedSimplicialAugmentation K z := by
  classical
  induction z using Finsupp.induction with
  | zero => simp
  | @single_add sigma a z hsigma ha ih =>
      simp [map_add, ih]

noncomputable def unorderedSimplicialComplex (K : ℕ) : AugmentedChainComplex where
  V j := UnorderedSimplicialChain K j
  boundary j := unorderedSimplicialBoundary K j
  boundary_boundary j := unorderedSimplicialBoundary_boundary K j
  augmentation := unorderedSimplicialAugmentation K
  augmentation_boundary := unorderedSimplicialAugmentation_boundary K

noncomputable def unorderedSimplicialComplexInvolution (K : ℕ) :
    (unorderedSimplicialComplex K).Involution where
  map j := unorderedSimplicialAntipode K j
  involutive j := unorderedSimplicialAntipode_involutive K j
  boundary_commute j := unorderedSimplicialBoundary_antipode K j
  augmentation_invariant := unorderedSimplicialAugmentation_antipode K

end Norine
