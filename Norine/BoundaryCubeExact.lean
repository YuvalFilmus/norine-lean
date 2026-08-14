import Norine.FullCubeBoundary
import Norine.CubicalComplex

/-!
# Exactness of the cubical boundary

We transfer the explicit tensor contraction of the full cube to its boundary.
Every cube face of degree strictly below `K` has a fixed coordinate and hence
already lies in the boundary.
-/

namespace Norine

theorem CubeFace.isBoundary_of_dim_lt {K : ℕ} (F : CubeFace K)
    (h : F.dim < K) : F.IsBoundary := by
  by_contra hn
  simp only [CubeFace.IsBoundary, not_exists, not_ne_iff] at hn
  have hfree : F.freeCoords = Finset.univ := by
    ext i
    simp [CubeFace.mem_freeCoords, hn i]
  rw [CubeFace.dim, hfree, Finset.card_univ, Fintype.card_fin] at h
  omega

def boundaryCellFullEquiv (K j : ℕ) (hj : j < K) :
    BoundaryCubeCell K j ≃ CubeCell K j where
  toFun F := ⟨F.face, F.degree⟩
  invFun F := ⟨F.face, F.face.isBoundary_of_dim_lt (by rw [F.degree]; exact hj),
    F.degree⟩
  left_inv F := by cases F; rfl
  right_inv F := by cases F; rfl

noncomputable def boundaryFullLinearEquiv (K j : ℕ) (hj : j < K) :
    BoundaryCubeChain K j ≃ₗ[F₂] FullCubeChain K j :=
  Finsupp.domLCongr (boundaryCellFullEquiv K j hj)

@[simp] theorem boundaryFullLinearEquiv_single (K j : ℕ) (hj : j < K)
    (F : BoundaryCubeCell K j) (a : F₂) :
    boundaryFullLinearEquiv K j hj (Finsupp.single F a) =
      Finsupp.single (boundaryCellFullEquiv K j hj F) a := by
  simp [boundaryFullLinearEquiv]

theorem boundaryCellFullEquiv_fixed {K j : ℕ} (hj : j < K)
    (hs : j + 1 < K) (F : BoundaryCubeCell K (j + 1))
    (i : Fin K) (hi : i ∈ F.face.freeCoords) (b : Bool) :
    boundaryCellFullEquiv K j hj (F.fixed i hi b) =
      (boundaryCellFullEquiv K (j + 1) hs F).fixed i hi b := by
  apply CubeCell.ext
  rfl

theorem boundaryFullLinearEquiv_boundary {K j : ℕ} (hj : j < K)
    (hs : j + 1 < K) (z : BoundaryCubeChain K (j + 1)) :
    boundaryFullLinearEquiv K j hj (boundaryCubeBoundary K j z) =
      fullCubeBoundary K j (boundaryFullLinearEquiv K (j + 1) hs z) := by
  classical
  induction z using Finsupp.induction with
  | zero => simp
  | @single_add F a z hF ha ih =>
      simp only [map_add, ih]
      congr 1
      rw [boundaryCubeBoundary_single_smul, map_smul,
        boundaryFullLinearEquiv_single, fullCubeBoundary_single]
      congr 1
      rw [BoundaryCubeCell.boundaryChain, CubeCell.boundaryChain, map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [map_add, boundaryFullLinearEquiv_single,
        boundaryFullLinearEquiv_single,
        boundaryCellFullEquiv_fixed hj hs F i.1 i.2 false,
        boundaryCellFullEquiv_fixed hj hs F i.1 i.2 true]

theorem boundaryFullLinearEquiv_augmentation {K : ℕ} (hK : 0 < K)
    (z : BoundaryCubeChain K 0) :
    fullCubeAugmentation K (boundaryFullLinearEquiv K 0 hK z) =
      boundaryCubeAugmentation K z := by
  classical
  induction z using Finsupp.induction with
  | zero => simp
  | @single_add F a z hF ha ih =>
      simp [map_add, ih]

def boundaryCubeBaseCell (K : ℕ) (hK : 0 < K) : BoundaryCubeCell K 0 where
  face := CubeFace.base K
  boundary := ⟨⟨0, hK⟩, by simp [CubeFace.base]⟩
  degree := CubeFace.base_dim K

theorem boundaryCubeComplex_exactThrough (K d : ℕ) (hK : 2 ≤ K)
    (hd : d ≤ K - 2) : AugmentedChainComplex.ExactThrough
      (boundaryCubeComplex K) d where
  augmentation_one := by
    refine ⟨Finsupp.single (boundaryCubeBaseCell K (by omega)) 1, ?_⟩
    change boundaryCubeAugmentation K
      (Finsupp.single (boundaryCubeBaseCell K (by omega)) 1) = 1
    simp
  exact_zero := by
    intro z hz
    let E0 := boundaryFullLinearEquiv K 0 (by omega)
    have haug : fullCubeAugmentation K (E0 z) = 0 := by
      change boundaryCubeAugmentation K z = 0 at hz
      rw [boundaryFullLinearEquiv_augmentation (K := K) (by omega), hz]
    obtain ⟨y, hy⟩ := fullCube_exact_zero K (E0 z) haug
    let E1 := boundaryFullLinearEquiv K 1 (by omega)
    refine ⟨E1.symm y, ?_⟩
    apply E0.injective
    change E0 (boundaryCubeBoundary K 0 (E1.symm y)) = E0 z
    rw [boundaryFullLinearEquiv_boundary (by omega) (by omega),
      E1.apply_symm_apply, hy]
  exact_positive := by
    intro i hi z hz
    have hiK : i + 1 < K := by omega
    have hiK' : i < K := by omega
    have hiK'' : i + 2 < K := by omega
    let Ei := boundaryFullLinearEquiv K i hiK'
    let Ei1 := boundaryFullLinearEquiv K (i + 1) hiK
    let Ei2 := boundaryFullLinearEquiv K (i + 2) hiK''
    have hcycle : fullCubeBoundary K i (Ei1 z) = 0 := by
      change boundaryCubeBoundary K i z = 0 at hz
      rw [← boundaryFullLinearEquiv_boundary hiK' hiK, hz, map_zero]
    obtain ⟨y, hy⟩ := fullCube_exact_positive K i (Ei1 z) hcycle
    refine ⟨Ei2.symm y, ?_⟩
    apply Ei1.injective
    change Ei1 (boundaryCubeBoundary K (i + 1) (Ei2.symm y)) = Ei1 z
    rw [boundaryFullLinearEquiv_boundary hiK hiK'', Ei2.apply_symm_apply, hy]

end Norine
