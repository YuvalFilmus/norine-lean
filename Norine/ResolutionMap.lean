import Norine.StandardResolution

/-! # Equivariant maps out of the periodic resolution -/

namespace Norine
open AugmentedChainComplex

/-- A norm tower in `D` in every degree.  Above the target dimension this can
be continued by zero once the last norm is zero. -/
structure InfiniteNormTower (D : AugmentedChainComplex) (U : D.Involution) where
  value : (i : ℕ) → D.V i
  boundary : ∀ i, D.boundary i (value (i + 1)) = U.norm i (value i)
  augmentation_one : D.augmentation (value 0) = 1

noncomputable def resolutionMapAt {D : AugmentedChainComplex}
    (U : D.Involution) (tower : InfiniteNormTower D U) (i : ℕ) :
    ResolutionChain →ₗ[F₂] D.V i :=
  Finsupp.lift (D.V i) F₂ Bool fun b => if b then U.map i (tower.value i)
    else tower.value i

@[simp] theorem resolutionMapAt_single_false {D : AugmentedChainComplex}
    (U : D.Involution) (tower : InfiniteNormTower D U) (i : ℕ) (a : F₂) :
    resolutionMapAt U tower i (Finsupp.single false a) = a • tower.value i := by
  simp [resolutionMapAt]

@[simp] theorem resolutionMapAt_single_true {D : AugmentedChainComplex}
    (U : D.Involution) (tower : InfiniteNormTower D U) (i : ℕ) (a : F₂) :
    resolutionMapAt U tower i (Finsupp.single true a) =
      a • U.map i (tower.value i) := by
  simp [resolutionMapAt]

theorem resolutionChain_eq_sum_singles (x : ResolutionChain) :
    x = Finsupp.single false (x false) + Finsupp.single true (x true) := by
  ext b
  cases b <;> simp

@[simp] theorem resolutionAction_single_false (a : F₂) :
    resolutionAction (Finsupp.single false a) = Finsupp.single true a := by
  ext b
  cases b <;> simp [resolutionAction_apply]

@[simp] theorem resolutionAction_single_true (a : F₂) :
    resolutionAction (Finsupp.single true a) = Finsupp.single false a := by
  ext b
  cases b <;> simp [resolutionAction_apply]

@[simp] theorem resolutionNorm_single_false (a : F₂) :
    resolutionNorm (Finsupp.single false a) =
      Finsupp.single false a + Finsupp.single true a := by
  rw [resolutionNorm, LinearMap.add_apply, LinearMap.id_apply,
    resolutionAction_single_false]

@[simp] theorem resolutionNorm_single_true (a : F₂) :
    resolutionNorm (Finsupp.single true a) =
      Finsupp.single true a + Finsupp.single false a := by
  rw [resolutionNorm, LinearMap.add_apply, LinearMap.id_apply,
    resolutionAction_single_true]

theorem resolutionMapAt_equivariant {D : AugmentedChainComplex}
    (U : D.Involution) (tower : InfiniteNormTower D U) (i : ℕ)
    (x : ResolutionChain) :
    U.map i (resolutionMapAt U tower i x) =
      resolutionMapAt U tower i (resolutionAction x) := by
  rw [resolutionChain_eq_sum_singles x, map_add, map_add,
    map_add, resolutionAction_single_false, resolutionAction_single_true, map_add,
    resolutionMapAt_single_false, resolutionMapAt_single_true,
    resolutionMapAt_single_false, resolutionMapAt_single_true, map_smul,
    map_smul, U.involutive]

theorem resolutionMapAt_boundary {D : AugmentedChainComplex}
    (U : D.Involution) (tower : InfiniteNormTower D U) (i : ℕ)
    (x : ResolutionChain) :
    D.boundary i (resolutionMapAt U tower (i + 1) x) =
      resolutionMapAt U tower i (resolutionNorm x) := by
  rw [resolutionChain_eq_sum_singles x, map_add, map_add]
  rw [map_add, resolutionNorm_single_false, resolutionNorm_single_true]
  rw [map_add, map_add, map_add]
  rw [
    resolutionMapAt_single_false, resolutionMapAt_single_true,
    resolutionMapAt_single_false, resolutionMapAt_single_true,
    resolutionMapAt_single_false, resolutionMapAt_single_true, map_smul,
    map_smul, U.boundary_commute, tower.boundary]
  simp only [Involution.norm_apply, map_add, U.involutive, smul_add]

theorem resolutionMapAt_augmentation {D : AugmentedChainComplex}
    (U : D.Involution) (tower : InfiniteNormTower D U) (x : ResolutionChain) :
    D.augmentation (resolutionMapAt U tower 0 x) = resolutionAugmentation x := by
  rw [resolutionChain_eq_sum_singles x, map_add, map_add, map_add,
    resolutionMapAt_single_false, resolutionMapAt_single_true, map_smul,
    map_smul, tower.augmentation_one, U.augmentation_invariant,
    tower.augmentation_one]
  simp [resolutionAugmentation_apply]

noncomputable def resolutionHom {D : AugmentedChainComplex}
    (U : D.Involution) (tower : InfiniteNormTower D U) : standardResolution.Hom D where
  map i := resolutionMapAt U tower i
  boundary_commute i := resolutionMapAt_boundary U tower i
  augmentation_preserving := resolutionMapAt_augmentation U tower

theorem resolutionHom_equivariant {D : AugmentedChainComplex}
    (U : D.Involution) (tower : InfiniteNormTower D U) :
    (resolutionHom U tower).Equivariant standardResolutionInvolution U := by
  intro i x
  exact resolutionMapAt_equivariant U tower i x

/-- The obstruction in the equivalent norm-tower form. -/
theorem no_infiniteNormTower {D : AugmentedChainComplex} (U : D.Involution)
    (d : ℕ) (hD : NormExactThrough D U d) :
    IsEmpty (InfiniteNormTower D U) := by
  constructor
  intro tower
  exact no_equivariant_chainMap standardResolutionInvolution U d
    (standardResolution_exactThrough d) hD
    ⟨resolutionHom U tower, resolutionHom_equivariant U tower⟩

end Norine
