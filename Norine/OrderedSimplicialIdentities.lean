import Norine.CubicalChains

/-! # Ordered simplex identities used before passing to vertex sets -/

namespace Norine

@[ext] theorem CubeSimplex.ext {K j : ℕ} {s t : CubeSimplex K j}
    (h : s.vertex = t.vertex) : s = t := by
  cases s
  cases t
  simp_all

/-- Vertexwise antipode of an ordered cube simplex. -/
def CubeSimplex.antipode {K j : ℕ} (s : CubeSimplex K j) : CubeSimplex K j where
  vertex i := Norine.antipode (s.vertex i)
  injective := Function.Injective.comp
    (Function.Involutive.injective antipode_involutive) s.injective

@[simp] theorem CubeSimplex.antipode_involutive {K j : ℕ} (s : CubeSimplex K j) :
    s.antipode.antipode = s := by
  apply CubeSimplex.ext
  funext i
  simpa [CubeSimplex.antipode] using Norine.antipode_involutive (s.vertex i)

noncomputable def cubeSimplicialAntipode (K j : ℕ) :
    CubeSimplicialChain K j →ₗ[F₂] CubeSimplicialChain K j :=
  Finsupp.lmapDomain F₂ F₂ CubeSimplex.antipode

theorem cubeSimplicialAntipode_apply (K j : ℕ)
    (z : CubeSimplicialChain K j) (s : CubeSimplex K j) :
    cubeSimplicialAntipode K j z s = z s.antipode := by
  rw [cubeSimplicialAntipode, Finsupp.lmapDomain_apply]
  have h := Finsupp.mapDomain_apply
    (Function.Involutive.injective (@CubeSimplex.antipode_involutive K j)) z s.antipode
  simpa using h

theorem cubeSimplicialAntipode_involutive (K j : ℕ)
    (z : CubeSimplicialChain K j) :
    cubeSimplicialAntipode K j (cubeSimplicialAntipode K j z) = z := by
  ext s
  simp [cubeSimplicialAntipode_apply]

@[simp] theorem cubeSimplicialAntipode_single (K j : ℕ)
    (s : CubeSimplex K j) (a : F₂) :
    cubeSimplicialAntipode K j (Finsupp.single s a) =
      Finsupp.single s.antipode a := by
  simp [cubeSimplicialAntipode, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

end Norine
