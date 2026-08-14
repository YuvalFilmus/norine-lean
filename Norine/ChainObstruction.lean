import Mathlib

/-! # The algebraic chain-level Borsuk--Ulam obstruction (Lemma 3.1) -/

namespace Norine

abbrev F₂ := ZMod 2

private theorem add_self_f₂ {M : Type*} [AddCommGroup M] [Module F₂ M] (x : M) :
    x + x = 0 := by
  calc
    x + x = ((1 : F₂) + 1) • x := by rw [add_smul, one_smul]
    _ = 0 := by
      have h : (1 : F₂) + 1 = 0 := by decide
      rw [h, zero_smul]

/-- A nonnegatively graded augmented chain complex over `𝔽₂`. -/
structure AugmentedChainComplex where
  V : ℕ → Type*
  [addCommGroup : ∀ i, AddCommGroup (V i)]
  [module : ∀ i, Module F₂ (V i)]
  boundary : ∀ i, V (i + 1) →ₗ[F₂] V i
  boundary_boundary : ∀ i (x : V (i + 2)), boundary i (boundary (i + 1) x) = 0
  augmentation : V 0 →ₗ[F₂] F₂
  augmentation_boundary : ∀ x, augmentation (boundary 0 x) = 0

attribute [instance] AugmentedChainComplex.addCommGroup AugmentedChainComplex.module

namespace AugmentedChainComplex

structure Involution (C : AugmentedChainComplex) where
  map : ∀ i, C.V i →ₗ[F₂] C.V i
  involutive : ∀ i (x : C.V i), map i (map i x) = x
  boundary_commute : ∀ i (x : C.V (i + 1)),
    C.boundary i (map (i + 1) x) = map i (C.boundary i x)
  augmentation_invariant : ∀ x, C.augmentation (map 0 x) = C.augmentation x

structure Hom (C D : AugmentedChainComplex) where
  map : ∀ i, C.V i →ₗ[F₂] D.V i
  boundary_commute : ∀ i (x : C.V (i + 1)),
    D.boundary i (map (i + 1) x) = map i (C.boundary i x)
  augmentation_preserving : ∀ x, D.augmentation (map 0 x) = C.augmentation x

def Hom.Equivariant {C D : AugmentedChainComplex} (T : C.Involution)
    (U : D.Involution) (φ : C.Hom D) : Prop :=
  ∀ i (x : C.V i), U.map i (φ.map i x) = φ.map i (T.map i x)

def Involution.norm {C : AugmentedChainComplex} (T : C.Involution) (i : ℕ) :
    C.V i →ₗ[F₂] C.V i := LinearMap.id + T.map i

@[simp] theorem Involution.norm_apply {C : AugmentedChainComplex} (T : C.Involution)
    (i : ℕ) (x : C.V i) : T.norm i x = x + T.map i x := rfl

theorem Involution.norm_norm {C : AugmentedChainComplex} (T : C.Involution)
    (i : ℕ) (x : C.V i) : T.norm i (T.norm i x) = 0 := by
  simp only [Involution.norm_apply, map_add, T.involutive]
  rw [show x + T.map i x + (T.map i x + x) = (x + x) + (T.map i x + T.map i x) by abel]
  rw [add_self_f₂, add_self_f₂, add_zero]

theorem Involution.boundary_norm {C : AugmentedChainComplex} (T : C.Involution)
    (i : ℕ) (x : C.V (i + 1)) :
    C.boundary i (T.norm (i + 1) x) = T.norm i (C.boundary i x) := by
  simp [Involution.norm, T.boundary_commute]

theorem Involution.augmentation_norm {C : AugmentedChainComplex} (T : C.Involution)
    (x : C.V 0) : C.augmentation (T.norm 0 x) = 0 := by
  simp only [Involution.norm_apply, map_add, T.augmentation_invariant]
  exact add_self_f₂ _

theorem Hom.map_norm {C D : AugmentedChainComplex} (T : C.Involution)
    (U : D.Involution) (φ : C.Hom D) (hφ : φ.Equivariant T U)
    (i : ℕ) (x : C.V i) : φ.map i (T.norm i x) = U.norm i (φ.map i x) := by
  simp only [Involution.norm_apply, map_add]
  rw [hφ]

structure ExactThrough (C : AugmentedChainComplex) (d : ℕ) : Prop where
  augmentation_one : ∃ x : C.V 0, C.augmentation x = 1
  exact_zero : ∀ x : C.V 0, C.augmentation x = 0 →
    ∃ y : C.V 1, C.boundary 0 y = x
  exact_positive : ∀ i, i < d → ∀ x : C.V (i + 1),
    C.boundary i x = 0 → ∃ y : C.V (i + 2), C.boundary (i + 1) y = x

structure NormExactThrough (D : AugmentedChainComplex) (U : D.Involution)
    (d : ℕ) : Prop where
  vanishes_above : ∀ i, d < i → ∀ x : D.V i, x = 0
  norm_exact : ∀ i, i ≤ d → ∀ x : D.V i, U.norm i x = 0 →
    ∃ z : D.V i, U.norm i z = x

/-- An indexed tower ending at `top : C.V n`.  Indexing by the top element
makes the recursive chain equation part of the type. -/
inductive NormTower (C : AugmentedChainComplex) (T : C.Involution) :
    (n : ℕ) → C.V n → Type _
  | base (x : C.V 0) : NormTower C T 0 x
  | succ {n : ℕ} {previous : C.V n} (lower : NormTower C T n previous)
      (x : C.V (n + 1)) (boundary : C.boundary n x = T.norm n previous) :
      NormTower C T (n + 1) x

namespace NormTower

def bottom {C : AugmentedChainComplex} {T : C.Involution} :
    {n : ℕ} → {x : C.V n} → NormTower C T n x → C.V 0
  | 0, _, .base x => x
  | _ + 1, _, .succ lower _ _ => lower.bottom

@[simp] theorem bottom_base {C : AugmentedChainComplex} {T : C.Involution} (x : C.V 0) :
    (base x : NormTower C T 0 x).bottom = x := rfl

@[simp] theorem bottom_succ {C : AugmentedChainComplex} {T : C.Involution}
    {n : ℕ} {previous : C.V n} (lower : NormTower C T n previous)
    (x : C.V (n + 1)) (h) : (succ lower x h).bottom = lower.bottom := rfl

/-- Add a boundary to the top entry of a tower. -/
def addBoundaryTop {C : AugmentedChainComplex} {T : C.Involution} :
    {n : ℕ} → {x : C.V n} → (t : NormTower C T n x) → (z : C.V (n + 1)) →
      NormTower C T n (x + C.boundary n z)
  | 0, _, .base x, z => .base (x + C.boundary 0 z)
  | n + 1, _, .succ lower x hx, z => .succ lower (x + C.boundary (n + 1) z) (by
      rw [map_add, hx, C.boundary_boundary, add_zero])

theorem augmentation_addBoundaryTop {C : AugmentedChainComplex} {T : C.Involution}
    {n : ℕ} {x : C.V n} (t : NormTower C T n x) (z : C.V (n + 1)) :
    C.augmentation (t.addBoundaryTop z).bottom = C.augmentation t.bottom := by
  cases t with
  | base x => simp [addBoundaryTop, C.augmentation_boundary]
  | succ lower x hx => rfl

def map {C D : AugmentedChainComplex} {T : C.Involution} {U : D.Involution}
    (φ : C.Hom D) (hφ : φ.Equivariant T U) :
    {n : ℕ} → {x : C.V n} → NormTower C T n x →
      NormTower D U n (φ.map n x)
  | 0, _, .base x => .base (φ.map 0 x)
  | n + 1, _, .succ lower x hx => .succ (lower.map φ hφ) (φ.map (n + 1) x) (by
      rw [φ.boundary_commute, hx, Hom.map_norm T U φ hφ])

@[simp] theorem bottom_map {C D : AugmentedChainComplex} {T : C.Involution}
    {U : D.Involution} (φ : C.Hom D) (hφ : φ.Equivariant T U)
    {n : ℕ} {x : C.V n} (t : NormTower C T n x) :
    (t.map φ hφ).bottom = φ.map 0 t.bottom := by
  induction t with
  | base => rfl
  | succ lower _ _ ih => exact ih

end NormTower

private theorem build_source_tower {C : AugmentedChainComplex} (T : C.Involution)
    (d : ℕ) (hC : ExactThrough C d) :
    ∃ x : C.V (d + 1), ∃ t : NormTower C T (d + 1) x,
      C.augmentation t.bottom = 1 := by
  obtain ⟨x₀, hx₀⟩ := hC.augmentation_one
  have build : ∀ n, n ≤ d + 1 →
      ∃ x : C.V n, ∃ t : NormTower C T n x, C.augmentation t.bottom = 1 := by
    intro n hn
    induction n with
    | zero => exact ⟨x₀, .base x₀, hx₀⟩
    | succ n ih =>
      obtain ⟨x, lower, hlower⟩ := ih (by omega)
      have hlift : ∃ y : C.V (n + 1), C.boundary n y = T.norm n x := by
        cases n with
        | zero => exact hC.exact_zero _ (T.augmentation_norm x)
        | succ k =>
          apply hC.exact_positive k (by omega)
          cases lower with
          | succ previous x hx =>
            rw [T.boundary_norm, hx, T.norm_norm]
      obtain ⟨y, hy⟩ := hlift
      exact ⟨y, .succ lower y hy, hlower⟩
  exact build (d + 1) le_rfl

private theorem target_bottom_augmentation_zero {D : AugmentedChainComplex}
    (U : D.Involution) (d : ℕ) (hD : NormExactThrough D U d) :
    ∀ {n : ℕ} (hn : n ≤ d) {x : D.V n} (t : NormTower D U n x),
      U.norm n x = 0 → D.augmentation t.bottom = 0 := by
  intro n hn x t htop
  induction n with
  | zero =>
      cases t with
      | base x =>
        obtain ⟨z, hz⟩ := hD.norm_exact 0 hn x htop
        change D.augmentation x = 0
        rw [← hz]
        exact U.augmentation_norm z
  | succ n ih =>
      cases t with
      | @succ _ previous lower x hx =>
        obtain ⟨z, hz⟩ := hD.norm_exact (n + 1) hn x htop
        let lower' := lower.addBoundaryTop z
        have hnorm : U.norm n (previous + D.boundary n z) = 0 := by
          rw [map_add, ← U.boundary_norm n z, hz, hx]
          exact add_self_f₂ _
        have hzero := ih (by omega) lower' hnorm
        change D.augmentation lower.bottom = 0
        rw [← lower.augmentation_addBoundaryTop z]
        exact hzero

/-- Lemma 3.1 of the paper. -/
theorem no_equivariant_chainMap {C D : AugmentedChainComplex}
    (T : C.Involution) (U : D.Involution) (d : ℕ)
    (hC : ExactThrough C d) (hD : NormExactThrough D U d) :
    ¬ ∃ φ : C.Hom D, φ.Equivariant T U := by
  rintro ⟨φ, hφ⟩
  obtain ⟨x, t, ht⟩ := build_source_tower T d hC
  let s := t.map φ hφ
  have hs_aug : D.augmentation s.bottom = 1 := by
    change D.augmentation (t.map φ hφ).bottom = 1
    rw [NormTower.bottom_map, φ.augmentation_preserving, ht]
  have htop : φ.map (d + 1) x = 0 := hD.vanishes_above (d + 1) (by omega) _
  cases hs : s with
  | @succ _ y lower top hboundary =>
      have hlower_norm : U.norm d y = 0 := by simpa [htop] using hboundary.symm
      have haug0 := target_bottom_augmentation_zero U d hD le_rfl lower hlower_norm
      rw [hs] at hs_aug
      exact one_ne_zero (hs_aug.symm.trans haug0)

end AugmentedChainComplex
end Norine
