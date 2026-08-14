import Norine.Roots
import Mathlib.LinearAlgebra.AffineSpace.Independent

/-! # Algebraic preliminaries for radial chains (Lemma 5.2) -/

namespace Norine

/-- Positive span of a finite vector family. -/
def positiveSpan {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    (v : ι → V) : Set V :=
  {x | ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i, c i • v i = x}

theorem zero_mem_convexHull_of_nonnegative_relation
    {ι V : Type*} [Fintype ι] [Nonempty ι] [AddCommGroup V] [Module ℝ V]
    (v : ι → V) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hcpos : 0 < ∑ i, c i) (hrel : ∑ i, c i • v i = 0) :
    (0 : V) ∈ convexHull ℝ (Set.range v) := by
  rw [convexHull_range_eq_exists_affineCombination]
  let total := ∑ i, c i
  let w : ι → ℝ := fun i => c i / total
  refine ⟨Finset.univ, w, ?_, ?_, ?_⟩
  · intro i hi
    exact div_nonneg (hc i) hcpos.le
  · simp only [w]
    rw [← Finset.sum_div]
    change total / total = 1
    exact div_self (ne_of_gt hcpos)
  · rw [Finset.affineCombination_eq_linear_combination]
    · simp only [w]
      calc
        (∑ x, (c x / total) • v x) = total⁻¹ • ∑ x, c x • v x := by
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          rw [div_eq_mul_inv, mul_smul, smul_smul, smul_smul, mul_comm]
        _ = 0 := by rw [hrel, smul_zero]
    · rw [← Finset.sum_div]
      change total / total = 1
      exact div_self (ne_of_gt hcpos)

/-- The positive cone is pointed when the origin is outside the convex hull,
as used at the start of Section 5.3. -/
theorem positiveSpan_pointed
    {ι V : Type*} [Fintype ι] [Nonempty ι] [AddCommGroup V] [Module ℝ V]
    (v : ι → V) (hzero : (0 : V) ∉ convexHull ℝ (Set.range v)) :
    ∀ x, x ∈ positiveSpan v → -x ∈ positiveSpan v → x = 0 := by
  intro x hx hnx
  obtain ⟨c, hc, hcx⟩ := hx
  obtain ⟨d, hd, hdx⟩ := hnx
  let e : ι → ℝ := fun i => c i + d i
  have he : ∀ i, 0 ≤ e i := fun i => add_nonneg (hc i) (hd i)
  have herel : ∑ i, e i • v i = 0 := by
    simp only [e, add_smul, Finset.sum_add_distrib, hcx, hdx]
    exact add_neg_cancel x
  by_contra hx0
  apply hzero
  apply zero_mem_convexHull_of_nonnegative_relation v e he
  · have hsum_nonneg : 0 ≤ ∑ i, e i := Finset.sum_nonneg fun _ _ => he _
    apply lt_of_le_of_ne hsum_nonneg
    intro hsum
    have hallfun : e = 0 := (Fintype.sum_eq_zero_iff_of_nonneg he).mp hsum.symm
    have hall : ∀ i, e i = 0 := fun i => congrFun hallfun i
    have hc0 : ∀ i, c i = 0 := by
      intro i
      have := hall i
      dsimp [e] at this
      linarith [hc i, hd i]
    have : x = 0 := by rw [← hcx]; simp [hc0]
    exact hx0 this
  · exact herel

/-- A coefficient family is a linear relation among `v`. -/
def IsLinearRelation {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    (v : ι → V) (c : ι → ℝ) : Prop := ∑ i, c i • v i = 0

/-- A coefficient family is an affine relation among `w`. -/
def IsAffineRelation {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    (w : ι → V) (d : ι → ℝ) : Prop :=
  (∑ i, d i) = 0 ∧ ∑ i, d i • w i = 0

/-- Rescaling vectors onto an affine hyperplane identifies linear relations
with affine relations, the final assertion of Lemma 5.2. -/
theorem linearRelation_iff_affineRelation_rescale
    {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    (v : ι → V) (ell : V →ₗ[ℝ] ℝ)
    (hell : ∀ i, ell (v i) ≠ 0) (c : ι → ℝ) :
    IsLinearRelation v c ↔
      IsAffineRelation (fun i => (ell (v i))⁻¹ • v i) (fun i => c i * ell (v i)) := by
  constructor
  · intro hc
    constructor
    · have h := congrArg ell hc
      simp only [IsLinearRelation, map_sum, map_smul, map_zero] at h
      simpa [smul_eq_mul, mul_comm] using h
    · simp only [IsLinearRelation] at hc
      simp only [Finset.smul_sum, IsAffineRelation]
      simpa [mul_smul, hell, mul_inv_cancel₀, one_smul] using hc
  · rintro ⟨hsum, hvec⟩
    simp only [IsLinearRelation]
    simpa [mul_smul, hell, mul_inv_cancel₀, one_smul] using hvec

/-- The rescaling of relation coefficients is a bijection. -/
noncomputable def relationCoefficientEquiv {ι V : Type*} [Fintype ι] [AddCommGroup V]
    [Module ℝ V] (v : ι → V) (ell : V →ₗ[ℝ] ℝ) (hell : ∀ i, ell (v i) ≠ 0) :
    (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) where
  toFun c i := c i * ell (v i)
  invFun d i := d i / ell (v i)
  left_inv c := by funext i; exact (mul_div_cancel_right₀ _ (hell i))
  right_inv d := by funext i; exact (div_mul_cancel₀ _ (hell i))
  map_add' x y := by ext i; simp [add_mul]
  map_smul' a x := by ext i; simp [mul_assoc]

end Norine
