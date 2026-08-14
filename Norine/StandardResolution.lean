import Norine.FreeInvolution

/-!
# The two-periodic free resolution over `F₂[C₂]`

This small exact source is algebraically equivalent to choosing a norm tower
in the cubical boundary.  It is useful for separating the obstruction's
homological algebra from the later geometric construction.
-/

namespace Norine
open AugmentedChainComplex

abbrev ResolutionChain := Bool →₀ F₂

def boolSwap (b : Bool) : Bool := !b

@[simp] theorem boolSwap_involutive (b : Bool) : boolSwap (boolSwap b) = b := by
  cases b <;> rfl

theorem boolSwap_ne (b : Bool) : boolSwap b ≠ b := by
  cases b <;> decide

noncomputable def resolutionAction : ResolutionChain →ₗ[F₂] ResolutionChain :=
  basisInvolution boolSwap

noncomputable def resolutionNorm : ResolutionChain →ₗ[F₂] ResolutionChain :=
  LinearMap.id + resolutionAction

noncomputable def resolutionAugmentation : ResolutionChain →ₗ[F₂] F₂ :=
  (Finsupp.lsum F₂) (fun _ : Bool => LinearMap.id)

theorem resolutionNorm_norm (x : ResolutionChain) :
    resolutionNorm (resolutionNorm x) = 0 := by
  simp only [resolutionNorm, LinearMap.add_apply, LinearMap.id_apply, map_add,
    resolutionAction]
  rw [basisInvolution_involutive boolSwap boolSwap_involutive]
  ext b
  simp only [Finsupp.add_apply, Finsupp.zero_apply]
  abel_nf
  generalize hx : x b = c
  generalize hy : basisInvolution boolSwap x b = d
  fin_cases c <;> fin_cases d <;> rfl

theorem resolutionAugmentation_apply (x : ResolutionChain) :
    resolutionAugmentation x = x false + x true := by
  classical
  simp [resolutionAugmentation, Finsupp.sum_fintype, add_comm]

theorem resolutionAction_apply (x : ResolutionChain) (b : Bool) :
    resolutionAction x b = x (!b) := by
  exact basisInvolution_apply boolSwap boolSwap_involutive x b

theorem resolutionAugmentation_action (x : ResolutionChain) :
    resolutionAugmentation (resolutionAction x) = resolutionAugmentation x := by
  rw [resolutionAugmentation_apply, resolutionAugmentation_apply]
  simp only [resolutionAction_apply]
  exact add_comm _ _

theorem resolutionAugmentation_norm (x : ResolutionChain) :
    resolutionAugmentation (resolutionNorm x) = 0 := by
  rw [resolutionNorm, LinearMap.add_apply, LinearMap.id_apply, map_add,
    resolutionAugmentation_action]
  have hself (c : F₂) : c + c = 0 := by fin_cases c <;> rfl
  exact hself _

noncomputable def standardResolution : AugmentedChainComplex where
  V _ := ResolutionChain
  boundary _ := resolutionNorm
  boundary_boundary _ := resolutionNorm_norm
  augmentation := resolutionAugmentation
  augmentation_boundary := resolutionAugmentation_norm

noncomputable def standardResolutionInvolution : standardResolution.Involution where
  map _ := resolutionAction
  involutive _ := basisInvolution_involutive boolSwap boolSwap_involutive
  boundary_commute _ x := by
    simp only [standardResolution, resolutionNorm, resolutionAction,
      LinearMap.add_apply, LinearMap.id_apply, map_add]
  augmentation_invariant := resolutionAugmentation_action

theorem resolutionNorm_exact (x : ResolutionChain) (hx : resolutionNorm x = 0) :
    ∃ z, resolutionNorm z = x := by
  have hx' : x + basisInvolution boolSwap x = 0 := by
    simpa [resolutionNorm, resolutionAction] using hx
  obtain ⟨z, hz⟩ := norm_exact_of_fixedPointFree boolSwap boolSwap_involutive
    boolSwap_ne x hx'
  exact ⟨z, by simpa [resolutionNorm, resolutionAction] using hz⟩

theorem resolutionAugmentation_exact (x : ResolutionChain)
    (hx : resolutionAugmentation x = 0) : ∃ z, resolutionNorm z = x := by
  classical
  let a := x false
  have hcoeff : x true = a := by
    rw [resolutionAugmentation_apply] at hx
    have hneg (c : F₂) : -c = c := by fin_cases c <;> rfl
    exact ((eq_neg_of_add_eq_zero_left hx).trans (hneg _)).symm
  refine ⟨Finsupp.single false a, ?_⟩
  ext b
  cases b
  · simp [resolutionNorm, resolutionAction_apply, a]
  · simp [resolutionNorm, resolutionAction_apply, a, hcoeff]

theorem standardResolution_exactThrough (d : ℕ) :
    ExactThrough standardResolution d where
  augmentation_one := ⟨Finsupp.single false 1, by
    simp [standardResolution, resolutionAugmentation]⟩
  exact_zero x hx := resolutionAugmentation_exact x hx
  exact_positive i hi x hx := resolutionNorm_exact x hx

end Norine
