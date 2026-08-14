import Norine.ChainObstruction
import Mathlib.LinearAlgebra.Finsupp.Defs

/-!
# Fixed-point-free permutation bases over `𝔽₂`

The orbit calculation underlying Lemma 4.7: on a free `𝔽₂`-module whose basis
is permuted without fixed points by an involution, `ker(1+A)=im(1+A)`.
-/

namespace Norine

section
variable {ι : Type*} [LinearOrder ι]
variable (A : ι → ι) (hA : Function.Involutive A)

private theorem A_injective (hA : Function.Involutive A) : Function.Injective A := by
  intro a b hab
  rw [← hA a, ← hA b, hab]

/-- Linear extension of a permutation of a basis. -/
noncomputable def basisInvolution : (ι →₀ F₂) →ₗ[F₂] (ι →₀ F₂) :=
  Finsupp.lmapDomain F₂ F₂ A

theorem basisInvolution_apply (hA : Function.Involutive A) (x : ι →₀ F₂) (a : ι) :
    basisInvolution A x a = x (A a) := by
  rw [basisInvolution, Finsupp.lmapDomain_apply]
  have h := Finsupp.mapDomain_apply (A_injective A hA) x (A a)
  rw [hA a] at h
  exact h

theorem basisInvolution_involutive (hA : Function.Involutive A) (x : ι →₀ F₂) :
    basisInvolution A (basisInvolution A x) = x := by
  ext a
  simp [basisInvolution_apply A hA, hA a]

/-- Pick the coefficient on the smaller element of each two-element orbit. -/
def orbitHalf (x : ι →₀ F₂) : ι →₀ F₂ :=
  x.filter fun a => a < A a

@[simp] theorem orbitHalf_apply (x : ι →₀ F₂) (a : ι) :
    orbitHalf A x a = if a < A a then x a else 0 := by
  exact Finsupp.filter_apply _ _ _

/-- Kernel equals image for the norm on a fixed-point-free involutive basis. -/
theorem norm_exact_of_fixedPointFree (hA : Function.Involutive A) (hfree : ∀ a, A a ≠ a)
    (x : ι →₀ F₂) (hx : x + basisInvolution A x = 0) :
    ∃ z : ι →₀ F₂, z + basisInvolution A z = x := by
  refine ⟨orbitHalf A x, ?_⟩
  ext a
  have hcoeff : x (A a) = x a := by
    have h := congrArg (fun w : ι →₀ F₂ => w (A a)) hx
    simp only [Finsupp.add_apply, basisInvolution_apply A hA, hA a,
      Finsupp.zero_apply] at h
    have hneg (b : F₂) : -b = b := by fin_cases b <;> rfl
    exact (eq_neg_of_add_eq_zero_left h).trans (hneg _)
  simp only [Finsupp.add_apply, basisInvolution_apply A hA, orbitHalf_apply]
  by_cases hlt : a < A a
  · have hnlt : ¬ A a < a := not_lt_of_ge (le_of_lt hlt)
    simp [basisInvolution_apply A hA, orbitHalf_apply, hlt, hA a, hnlt]
  · have hgt : A a < a := lt_of_le_of_ne (le_of_not_gt hlt) (hfree a)
    simp [basisInvolution_apply A hA, orbitHalf_apply, hlt, hA a, hgt, hcoeff]

end
end Norine
