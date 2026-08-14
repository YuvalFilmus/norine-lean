import Norine.RadialChains
import Norine.PolyhedralBoundary
import Mathlib.Analysis.Convex.Cone.Dual

/-!
# Constructive polyhedral refinements

This file develops the finite-generation engine used in Section 4.  The key
step is completely explicit: intersecting a finitely generated cone with a
homogeneous closed half-space only requires the old nonnegative rays and one
new ray for every positive/negative pair.
-/

namespace Norine

section Halfspace

variable {ι V : Type*} [Fintype ι] [DecidableEq ι]
  [AddCommGroup V] [Module ℝ V]

theorem zero_mem_positiveSpan (v : ι → V) : (0 : V) ∈ positiveSpan v := by
  exact ⟨0, fun _ => le_rfl, by simp⟩

theorem generator_mem_positiveSpan' (v : ι → V) (i : ι) :
    v i ∈ positiveSpan v := by
  classical
  refine ⟨fun j => if j = i then 1 else 0, fun j => by positivity, ?_⟩
  simp

theorem add_mem_positiveSpan (v : ι → V) {x y : V}
    (hx : x ∈ positiveSpan v) (hy : y ∈ positiveSpan v) :
    x + y ∈ positiveSpan v := by
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨d, hd, rfl⟩ := hy
  refine ⟨fun i => c i + d i, fun i => add_nonneg (hc i) (hd i), ?_⟩
  simp [add_smul, Finset.sum_add_distrib]

theorem smul_mem_positiveSpan (v : ι → V) {a : ℝ} (ha : 0 ≤ a)
    {x : V} (hx : x ∈ positiveSpan v) : a • x ∈ positiveSpan v := by
  obtain ⟨c, hc, rfl⟩ := hx
  refine ⟨fun i => a * c i, fun i => mul_nonneg ha (hc i), ?_⟩
  simp [Finset.smul_sum, mul_smul]

theorem sum_mem_positiveSpan {κ : Type*} (v : ι → V) (s : Finset κ)
    (f : κ → V) (hf : ∀ k ∈ s, f k ∈ positiveSpan v) :
    ∑ k ∈ s, f k ∈ positiveSpan v := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_positiveSpan v
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact add_mem_positiveSpan v (hf a (Finset.mem_insert_self _ _))
        (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

/-- Indices of generators on the nonnegative side of a linear hyperplane. -/
abbrev HalfspaceNonnegative (v : ι → V) (ell : V →ₗ[ℝ] ℝ) :=
  {i : ι // 0 ≤ ell (v i)}

/-- Indices of generators on the positive side of a linear hyperplane. -/
abbrev HalfspacePositive (v : ι → V) (ell : V →ₗ[ℝ] ℝ) :=
  {i : ι // 0 < ell (v i)}

/-- Indices of generators on the negative side of a linear hyperplane. -/
abbrev HalfspaceNegative (v : ι → V) (ell : V →ₗ[ℝ] ℝ) :=
  {i : ι // ell (v i) < 0}

/-- Explicit rays for the intersection of `positiveSpan v` with `ell ≥ 0`.

Besides every old ray on the nonnegative side, the list contains the ray
`(-ell(v k)) v i + ell(v i) v k` on the hyperplane for every positive ray
`i` and negative ray `k`.
-/
def halfspaceGenerator (v : ι → V) (ell : V →ₗ[ℝ] ℝ) :
    HalfspaceNonnegative v ell ⊕
      (HalfspacePositive v ell × HalfspaceNegative v ell) → V
  | Sum.inl i => v i.1
  | Sum.inr ik => (-ell (v ik.2.1)) • v ik.1.1 + ell (v ik.1.1) • v ik.2.1

@[simp] theorem ell_halfspaceGenerator_inl (v : ι → V) (ell : V →ₗ[ℝ] ℝ)
    (i : HalfspaceNonnegative v ell) :
    ell (halfspaceGenerator v ell (Sum.inl i)) = ell (v i.1) := rfl

@[simp] theorem ell_halfspaceGenerator_inr (v : ι → V) (ell : V →ₗ[ℝ] ℝ)
    (ik : HalfspacePositive v ell × HalfspaceNegative v ell) :
    ell (halfspaceGenerator v ell (Sum.inr ik)) = 0 := by
  simp [halfspaceGenerator]
  ring

theorem positiveSpan_halfspaceGenerator_subset
    (v : ι → V) (ell : V →ₗ[ℝ] ℝ) :
    positiveSpan (halfspaceGenerator v ell) ⊆
      positiveSpan v ∩ {x | 0 ≤ ell x} := by
  classical
  rintro x ⟨c, hc, rfl⟩
  constructor
  · apply sum_mem_positiveSpan v Finset.univ _
    intro a ha
    apply smul_mem_positiveSpan v (hc a)
    cases a with
    | inl i => exact generator_mem_positiveSpan' v i.1
    | inr ik =>
        apply add_mem_positiveSpan v
        · exact smul_mem_positiveSpan v (neg_nonneg.mpr ik.2.2.le)
            (generator_mem_positiveSpan' v ik.1.1)
        · exact smul_mem_positiveSpan v ik.1.2.le
            (generator_mem_positiveSpan' v ik.2.1)
  · change 0 ≤ ell (∑ i, c i • halfspaceGenerator v ell i)
    rw [map_sum]
    apply Finset.sum_nonneg
    intro a ha
    rw [map_smul]
    exact mul_nonneg (hc a) (by cases a with
      | inl i => exact i.2
      | inr ik => simp)

/-- Total positive contribution of a conic expression to `ell`. -/
noncomputable def positiveWeight (v : ι → V) (ell : V →ₗ[ℝ] ℝ) (c : ι → ℝ) : ℝ :=
  ∑ i, if 0 < ell (v i) then c i * ell (v i) else 0

/-- Absolute value of the total negative contribution of a conic expression to `ell`. -/
noncomputable def negativeWeight (v : ι → V) (ell : V →ₗ[ℝ] ℝ) (c : ι → ℝ) : ℝ :=
  ∑ i, if ell (v i) < 0 then c i * (-ell (v i)) else 0

theorem sum_eq_positiveWeight_sub_negativeWeight
    (v : ι → V) (ell : V →ₗ[ℝ] ℝ) (c : ι → ℝ) :
    ∑ i, c i * ell (v i) =
      positiveWeight v ell c - negativeWeight v ell c := by
  classical
  simp only [positiveWeight, negativeWeight, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hp : 0 < ell (v i)
  · simp [hp, not_lt.mpr hp.le]
  · have hle : ell (v i) ≤ 0 := le_of_not_gt hp
    by_cases hn : ell (v i) < 0
    · simp [hp, hn]
    · have hz : ell (v i) = 0 := le_antisymm hle (not_lt.mp hn)
      simp [hp, hn, hz]

theorem positiveWeight_nonneg (v : ι → V) (ell : V →ₗ[ℝ] ℝ) (c : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) : 0 ≤ positiveWeight v ell c := by
  classical
  apply Finset.sum_nonneg
  intro i hi
  split
  · exact mul_nonneg (hc i) (le_of_lt ‹_›)
  · exact le_rfl

theorem negativeWeight_nonneg (v : ι → V) (ell : V →ₗ[ℝ] ℝ) (c : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) : 0 ≤ negativeWeight v ell c := by
  classical
  apply Finset.sum_nonneg
  intro i hi
  split
  · exact mul_nonneg (hc i) (neg_nonneg.mpr (le_of_lt ‹_›))
  · exact le_rfl

theorem positiveWeight_eq_sum_positive
    (v : ι → V) (ell : V →ₗ[ℝ] ℝ) (c : ι → ℝ) :
    positiveWeight v ell c =
      ∑ i : HalfspacePositive v ell, c i.1 * ell (v i.1) := by
  classical
  rw [positiveWeight, ← Finset.sum_filter]
  exact Finset.sum_subtype (Finset.univ.filter fun i => 0 < ell (v i))
    (by simp) (fun i => c i * ell (v i))

theorem negativeWeight_eq_sum_negative
    (v : ι → V) (ell : V →ₗ[ℝ] ℝ) (c : ι → ℝ) :
    negativeWeight v ell c =
      ∑ i : HalfspaceNegative v ell, c i.1 * (-ell (v i.1)) := by
  classical
  rw [negativeWeight, ← Finset.sum_filter]
  exact Finset.sum_subtype (Finset.univ.filter fun i => ell (v i) < 0)
    (by simp) (fun i => c i * (-ell (v i)))

theorem sum_crossing_positive_coefficient
    (v : ι → V) (ell : V →ₗ[ℝ] ℝ) (c : ι → ℝ)
    (i : HalfspacePositive v ell) (hP : positiveWeight v ell c ≠ 0) :
    (∑ k : HalfspaceNegative v ell,
        c i.1 * c k.1 / positiveWeight v ell c * (-ell (v k.1))) =
      negativeWeight v ell c / positiveWeight v ell c * c i.1 := by
  calc
    (∑ k : HalfspaceNegative v ell,
        c i.1 * c k.1 / positiveWeight v ell c * (-ell (v k.1))) =
        (c i.1 / positiveWeight v ell c) *
          ∑ k : HalfspaceNegative v ell, c k.1 * (-ell (v k.1)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k hk
            ring
    _ = (c i.1 / positiveWeight v ell c) * negativeWeight v ell c := by
      rw [negativeWeight_eq_sum_negative]
    _ = negativeWeight v ell c / positiveWeight v ell c * c i.1 := by ring

theorem sum_crossing_negative_coefficient
    (v : ι → V) (ell : V →ₗ[ℝ] ℝ) (c : ι → ℝ)
    (k : HalfspaceNegative v ell) (hP : positiveWeight v ell c ≠ 0) :
    (∑ i : HalfspacePositive v ell,
        c i.1 * c k.1 / positiveWeight v ell c * ell (v i.1)) = c k.1 := by
  calc
    (∑ i : HalfspacePositive v ell,
        c i.1 * c k.1 / positiveWeight v ell c * ell (v i.1)) =
        (c k.1 / positiveWeight v ell c) *
          ∑ i : HalfspacePositive v ell, c i.1 * ell (v i.1) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            ring
    _ = (c k.1 / positiveWeight v ell c) * positiveWeight v ell c := by
      rw [positiveWeight_eq_sum_positive]
    _ = c k.1 := by field_simp

theorem crossing_sum_eq
    (v : ι → V) (ell : V →ₗ[ℝ] ℝ) (c : ι → ℝ)
    (hP : positiveWeight v ell c ≠ 0) :
    (∑ ik : HalfspacePositive v ell × HalfspaceNegative v ell,
        (c ik.1.1 * c ik.2.1 / positiveWeight v ell c) •
          halfspaceGenerator v ell (Sum.inr ik)) =
      (∑ i : HalfspacePositive v ell,
          (negativeWeight v ell c / positiveWeight v ell c * c i.1) • v i.1) +
        ∑ k : HalfspaceNegative v ell, c k.1 • v k.1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [halfspaceGenerator, smul_add, smul_smul]
  calc
    (∑ i : HalfspacePositive v ell,
        ∑ k : HalfspaceNegative v ell,
          ((c i.1 * c k.1 / positiveWeight v ell c * -ell (v k.1)) • v i.1 +
            (c i.1 * c k.1 / positiveWeight v ell c * ell (v i.1)) • v k.1)) =
      (∑ i : HalfspacePositive v ell,
          ∑ k : HalfspaceNegative v ell,
            (c i.1 * c k.1 / positiveWeight v ell c * -ell (v k.1)) • v i.1) +
        ∑ i : HalfspacePositive v ell,
          ∑ k : HalfspaceNegative v ell,
            (c i.1 * c k.1 / positiveWeight v ell c * ell (v i.1)) • v k.1 := by
        simp_rw [Finset.sum_add_distrib]
    _ = (∑ i : HalfspacePositive v ell,
          (∑ k : HalfspaceNegative v ell,
            c i.1 * c k.1 / positiveWeight v ell c * -ell (v k.1)) • v i.1) +
        ∑ k : HalfspaceNegative v ell,
          (∑ i : HalfspacePositive v ell,
            c i.1 * c k.1 / positiveWeight v ell c * ell (v i.1)) • v k.1 := by
      congr 1
      · apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_smul]
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.sum_smul]
    _ = _ := by
      congr 1
      · apply Finset.sum_congr rfl
        intro i hi
        rw [sum_crossing_positive_coefficient v ell c i hP]
      · apply Finset.sum_congr rfl
        intro k hk
        rw [sum_crossing_negative_coefficient v ell c k hP]

theorem sum_halfspaceNonnegative_eq_ite (v : ι → V) (ell : V →ₗ[ℝ] ℝ)
    (f : ι → V) :
    (∑ i : HalfspaceNonnegative v ell, f i.1) =
      ∑ i, if 0 ≤ ell (v i) then f i else 0 := by
  classical
  rw [← Finset.sum_filter]
  symm
  exact Finset.sum_subtype (Finset.univ.filter fun i => 0 ≤ ell (v i))
    (by simp) f

theorem sum_halfspacePositive_eq_ite (v : ι → V) (ell : V →ₗ[ℝ] ℝ)
    (f : ι → V) :
    (∑ i : HalfspacePositive v ell, f i.1) =
      ∑ i, if 0 < ell (v i) then f i else 0 := by
  classical
  rw [← Finset.sum_filter]
  symm
  exact Finset.sum_subtype (Finset.univ.filter fun i => 0 < ell (v i))
    (by simp) f

theorem sum_halfspaceNegative_eq_ite (v : ι → V) (ell : V →ₗ[ℝ] ℝ)
    (f : ι → V) :
    (∑ i : HalfspaceNegative v ell, f i.1) =
      ∑ i, if ell (v i) < 0 then f i else 0 := by
  classical
  rw [← Finset.sum_filter]
  symm
  exact Finset.sum_subtype (Finset.univ.filter fun i => ell (v i) < 0)
    (by simp) f

theorem halfspace_generated_sum_eq_of_positiveWeight_ne_zero
    (v : ι → V) (ell : V →ₗ[ℝ] ℝ) (c : ι → ℝ)
    (hP : positiveWeight v ell c ≠ 0) :
    let d : HalfspaceNonnegative v ell ⊕
        (HalfspacePositive v ell × HalfspaceNegative v ell) → ℝ :=
      fun a => match a with
        | Sum.inl i => if 0 < ell (v i.1) then
            c i.1 * (1 - negativeWeight v ell c / positiveWeight v ell c)
          else c i.1
        | Sum.inr ik => c ik.1.1 * c ik.2.1 / positiveWeight v ell c
    ∑ a, d a • halfspaceGenerator v ell a = ∑ i, c i • v i := by
  classical
  dsimp only
  rw [Fintype.sum_sum_type, crossing_sum_eq v ell c hP]
  simp only [halfspaceGenerator]
  rw [sum_halfspaceNonnegative_eq_ite v ell
    (fun i => (if 0 < ell (v i) then
      c i * (1 - negativeWeight v ell c / positiveWeight v ell c) else c i) • v i)]
  rw [sum_halfspacePositive_eq_ite v ell
    (fun i => (negativeWeight v ell c / positiveWeight v ell c * c i) • v i)]
  rw [sum_halfspaceNegative_eq_ite v ell (fun i => c i • v i)]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hp : 0 < ell (v i)
  · have hn : ¬ell (v i) < 0 := not_lt.mpr hp.le
    simp [hp, hp.le, hn]
    module
  · have hle : ell (v i) ≤ 0 := le_of_not_gt hp
    by_cases hn : ell (v i) < 0
    · have hnn : ¬0 ≤ ell (v i) := not_le.mpr hn
      simp [hp, hn, hnn]
    · have hz : ell (v i) = 0 := le_antisymm hle (not_lt.mp hn)
      simp [hp, hn, hz]

theorem positiveSpan_halfspaceGenerator_of_positiveWeight_eq_zero
    (v : ι → V) (ell : V →ₗ[ℝ] ℝ) (c : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i)
    (hhalf : 0 ≤ ell (∑ i, c i • v i))
    (hP : positiveWeight v ell c = 0) :
    (∑ i, c i • v i) ∈ positiveSpan (halfspaceGenerator v ell) := by
  classical
  have hsum : 0 ≤ ∑ i, c i * ell (v i) := by
    simpa [map_sum, map_smul] using hhalf
  rw [sum_eq_positiveWeight_sub_negativeWeight, hP, zero_sub] at hsum
  have hN : negativeWeight v ell c = 0 := by
    have := negativeWeight_nonneg v ell c hc
    linarith
  have hc_zero_of_neg (i : ι) (hi : ell (v i) < 0) : c i = 0 := by
    have hterms : ∀ i,
        (if ell (v i) < 0 then c i * (-ell (v i)) else 0) = 0 := by
      apply congrFun
      apply (Fintype.sum_eq_zero_iff_of_nonneg (fun i => by
        split
        · exact mul_nonneg (hc i) (neg_nonneg.mpr (le_of_lt ‹_›))
        · exact le_rfl)).mp
      simpa [negativeWeight] using hN
    have hprod : c i * (-ell (v i)) = 0 := by simpa [hi] using hterms i
    exact (mul_eq_zero.mp hprod).resolve_right (neg_ne_zero.mpr (ne_of_lt hi))
  rw [show ∑ i, c i • v i = ∑ i ∈ Finset.univ, c i • v i by simp]
  apply sum_mem_positiveSpan (halfspaceGenerator v ell) Finset.univ _
  intro i hi
  by_cases hin : 0 ≤ ell (v i)
  · exact smul_mem_positiveSpan (halfspaceGenerator v ell) (hc i)
      (generator_mem_positiveSpan' (halfspaceGenerator v ell)
        (Sum.inl ⟨i, hin⟩))
  · have hneg : ell (v i) < 0 := lt_of_not_ge hin
    rw [hc_zero_of_neg i hneg, zero_smul]
    exact zero_mem_positiveSpan _

theorem positiveSpan_halfspaceGenerator_of_positiveWeight_ne_zero
    (v : ι → V) (ell : V →ₗ[ℝ] ℝ) (c : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i)
    (hhalf : 0 ≤ ell (∑ i, c i • v i))
    (hP : positiveWeight v ell c ≠ 0) :
    (∑ i, c i • v i) ∈ positiveSpan (halfspaceGenerator v ell) := by
  classical
  let P := positiveWeight v ell c
  let N := negativeWeight v ell c
  have hPnonneg : 0 ≤ P := positiveWeight_nonneg v ell c hc
  have hPpos : 0 < P := lt_of_le_of_ne hPnonneg (Ne.symm hP)
  have hNnonneg : 0 ≤ N := negativeWeight_nonneg v ell c hc
  have hsum : 0 ≤ ∑ i, c i * ell (v i) := by
    simpa [map_sum, map_smul] using hhalf
  have hNP : N ≤ P := by
    rw [sum_eq_positiveWeight_sub_negativeWeight] at hsum
    exact sub_nonneg.mp hsum
  let d : HalfspaceNonnegative v ell ⊕
      (HalfspacePositive v ell × HalfspaceNegative v ell) → ℝ :=
    fun a => match a with
      | Sum.inl i => if 0 < ell (v i.1) then c i.1 * (1 - N / P) else c i.1
      | Sum.inr ik => c ik.1.1 * c ik.2.1 / P
  refine ⟨d, ?_, ?_⟩
  · intro a
    cases a with
    | inl i =>
        dsimp [d]
        split
        · apply mul_nonneg (hc i.1)
          rw [sub_nonneg, div_le_one hPpos]
          exact hNP
        · exact hc i.1
    | inr ik =>
        dsimp [d]
        exact div_nonneg (mul_nonneg (hc ik.1.1) (hc ik.2.1)) hPnonneg
  · simpa [d, P, N] using
      halfspace_generated_sum_eq_of_positiveWeight_ne_zero v ell c hP

/-- The explicit ray list exactly generates the half-space intersection. -/
theorem positiveSpan_halfspaceGenerator
    (v : ι → V) (ell : V →ₗ[ℝ] ℝ) :
    positiveSpan (halfspaceGenerator v ell) =
      positiveSpan v ∩ {x | 0 ≤ ell x} := by
  apply Set.Subset.antisymm (positiveSpan_halfspaceGenerator_subset v ell)
  rintro x ⟨⟨c, hc, hcx⟩, hhalf⟩
  rw [← hcx]
  by_cases hP : positiveWeight v ell c = 0
  · exact positiveSpan_halfspaceGenerator_of_positiveWeight_eq_zero
      v ell c hc (by simpa [hcx] using hhalf) hP
  · exact positiveSpan_halfspaceGenerator_of_positiveWeight_ne_zero
      v ell c hc (by simpa [hcx] using hhalf) hP

end Halfspace

/-! A generic finite positive generating family, used below in the algebraic
dual of the root space. -/

structure FinitePositiveFamily (V : Type*) where
  count : ℕ
  generator : Fin count → V

namespace FinitePositiveFamily

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def carrier (F : FinitePositiveFamily V) : Set V := positiveSpan F.generator

noncomputable def intersectHalfspace (F : FinitePositiveFamily V)
    (ell : V →ₗ[ℝ] ℝ) : FinitePositiveFamily V := by
  let I := HalfspaceNonnegative F.generator ell ⊕
    (HalfspacePositive F.generator ell × HalfspaceNegative F.generator ell)
  exact {
    count := Fintype.card I
    generator := fun i => halfspaceGenerator F.generator ell ((Fintype.equivFin I).symm i)
  }

theorem intersectHalfspace_carrier (F : FinitePositiveFamily V)
    (ell : V →ₗ[ℝ] ℝ) :
    (F.intersectHalfspace ell).carrier = F.carrier ∩ {x | 0 ≤ ell x} := by
  classical
  let I := HalfspaceNonnegative F.generator ell ⊕
    (HalfspacePositive F.generator ell × HalfspaceNegative F.generator ell)
  change positiveSpan
      (halfspaceGenerator F.generator ell ∘ (Fintype.equivFin I).symm) = _
  rw [positiveSpan_comp_equiv, positiveSpan_halfspaceGenerator]
  rfl

noncomputable def intersectHalfspaces (F : FinitePositiveFamily V) :
    List (V →ₗ[ℝ] ℝ) → FinitePositiveFamily V
  | [] => F
  | ell :: L => (F.intersectHalfspace ell).intersectHalfspaces L

theorem intersectHalfspaces_carrier (F : FinitePositiveFamily V)
    (L : List (V →ₗ[ℝ] ℝ)) :
    (F.intersectHalfspaces L).carrier =
      {x | x ∈ F.carrier ∧ ∀ ell ∈ L, 0 ≤ ell x} := by
  induction L generalizing F with
  | nil => ext x; simp [intersectHalfspaces]
  | cons ell L ih =>
      rw [intersectHalfspaces, ih, intersectHalfspace_carrier]
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
      constructor
      · rintro ⟨⟨hxF, hxell⟩, hxL⟩
        exact ⟨hxF, fun f hf => by
          rcases List.mem_cons.mp hf with rfl | hf
          · exact hxell
          · exact hxL f hf⟩
      · rintro ⟨hxF, hxall⟩
        exact ⟨⟨hxF, hxall ell List.mem_cons_self⟩,
          fun f hf => hxall f (List.mem_cons_of_mem ell hf)⟩

abbrev BasisIndex (V : Type*) [AddCommGroup V] [Module ℝ V] :=
  Module.Basis.ofVectorSpaceIndex ℝ V

noncomputable def ambientRawGenerator (V : Type*) [AddCommGroup V] [Module ℝ V] :
    Bool × BasisIndex V → V
  | (false, i) => -(Module.Basis.ofVectorSpace ℝ V) i
  | (true, i) => (Module.Basis.ofVectorSpace ℝ V) i

noncomputable def ambient [FiniteDimensional ℝ V] : FinitePositiveFamily V := by
  let I := Bool × BasisIndex V
  exact {
    count := Fintype.card I
    generator := fun i => ambientRawGenerator V ((Fintype.equivFin I).symm i)
  }

theorem ambientRawGenerator_carrier [FiniteDimensional ℝ V] :
    positiveSpan (ambientRawGenerator V) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  let b := Module.Basis.ofVectorSpace ℝ V
  let c : Bool × BasisIndex V → ℝ := fun bi =>
    if bi.1 then max (b.repr x bi.2) 0 else max (-(b.repr x bi.2)) 0
  refine ⟨c, fun bi => by dsimp [c]; split <;> exact le_max_right _ _, ?_⟩
  rw [Fintype.sum_prod_type, Finset.sum_comm, ← Module.Basis.sum_repr b x]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Fintype.sum_bool]
  change max (b.repr x i) 0 • b i + max (-(b.repr x i)) 0 • (-b i) = _
  rw [smul_neg, ← neg_smul]
  by_cases h : 0 ≤ b.repr x i
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    simp
  · have hn : b.repr x i ≤ 0 := le_of_not_ge h
    rw [max_eq_right hn, max_eq_left (neg_nonneg.mpr hn)]
    simp

theorem ambient_carrier [FiniteDimensional ℝ V] :
    (ambient : FinitePositiveFamily V).carrier = Set.univ := by
  classical
  let I := Bool × BasisIndex V
  change positiveSpan (ambientRawGenerator V ∘ (Fintype.equivFin I).symm) = Set.univ
  rw [positiveSpan_comp_equiv, ambientRawGenerator_carrier]

end FinitePositiveFamily

/-- A nonzero supporting functional is strictly positive on the relative
interior of the nonnegative side. -/
theorem linearFunctional_pos_on_intrinsicInterior {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s : Set V) (ell : V →ₗ[ℝ] ℝ)
    (hzero : (0 : V) ∈ s) (hnonneg : ∀ x ∈ s, 0 ≤ ell x)
    (hpos : ∃ z ∈ s, 0 < ell z) {x : V}
    (hx : x ∈ intrinsicInterior ℝ s) : 0 < ell x := by
  let A := affineSpan ℝ s
  obtain ⟨y, hy, rfl⟩ := mem_intrinsicInterior.mp hx
  have hzeroA : (0 : V) ∈ A := subset_affineSpan ℝ s hzero
  letI : Nonempty A := ⟨⟨0, hzeroA⟩⟩
  let f : A →ᵃ[ℝ] ℝ := ell.toAffineMap.comp A.subtype
  have hfcont : Continuous (f : A → ℝ) :=
    AffineMap.continuous_of_finiteDimensional
      (𝕜 := ℝ) (E := A.direction) (F := ℝ) (PE := A) (PF := ℝ) f
  obtain ⟨z, hzs, hzpos⟩ := hpos
  have hzA : z ∈ A := subset_affineSpan ℝ s hzs
  have hfsurj : Function.Surjective f := by
    intro t
    let q : A := ⟨AffineMap.lineMap (0 : V) z (t / ell z),
      AffineMap.lineMap_mem _ hzeroA hzA⟩
    refine ⟨q, ?_⟩
    simp only [f, q, AffineMap.comp_apply, LinearMap.coe_toAffineMap,
      AffineSubspace.coe_subtype, AffineMap.lineMap_apply,
      vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, map_smul]
    rw [smul_eq_mul]
    field_simp [ne_of_gt hzpos]
  have hfopen : IsOpenMap (f : A → ℝ) :=
    AffineMap.isOpenMap (𝕜 := ℝ) (E := A.direction) (F := ℝ)
      (P := A) (Q := ℝ) f hfcont hfsurj
  have hmono : ((↑) ⁻¹' s : Set A) ⊆ f ⁻¹' Set.Ici 0 := by
    intro z hz
    exact hnonneg z hz
  have hy' : y ∈ interior (f ⁻¹' Set.Ici 0) := interior_mono hmono hy
  rw [← hfopen.preimage_interior_eq_interior_preimage hfcont,
    interior_Ici] at hy'
  exact hy'

theorem affineSpan_eq_span_toAffineSubspace_of_zero_mem {V : Type*}
    [AddCommGroup V] [Module ℝ V] {s : Set V} (hzero : (0 : V) ∈ s) :
    affineSpan ℝ s = (Submodule.span ℝ s).toAffineSubspace := by
  apply SetLike.coe_injective
  have h := affineSpan_insert_zero (k := ℝ) s
  rw [Set.insert_eq_of_mem hzero] at h
  exact h

theorem intrinsicInterior_mono_of_span_eq {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s t : Set V} (hs0 : (0 : V) ∈ s) (ht0 : (0 : V) ∈ t)
    (hst : s ⊆ t) (hspan : Submodule.span ℝ s = Submodule.span ℝ t) :
    intrinsicInterior ℝ s ⊆ intrinsicInterior ℝ t := by
  have haff : affineSpan ℝ s = affineSpan ℝ t := by
    rw [affineSpan_eq_span_toAffineSubspace_of_zero_mem hs0,
      affineSpan_eq_span_toAffineSubspace_of_zero_mem ht0, hspan]
  unfold intrinsicInterior
  rw [haff]
  exact Set.image_mono (interior_mono (Set.preimage_mono hst))

namespace FiniteCone

theorem neg_carrier {K : ℕ} (C : FiniteCone K) :
    C.neg.carrier = -C.carrier := by
  ext x
  exact (C.mem_neg_iff x).trans Set.mem_neg.symm

abbrev NonzeroGenerator {K : ℕ} (C : FiniteCone K) :=
  {i : Fin C.generatorCount // C.generator i ≠ 0}

noncomputable instance SphericalPolytope.nonempty_nonzeroGenerator
    {K j : ℕ} (P : SphericalPolytope K j) :
    Nonempty P.cone.NonzeroGenerator := by
  obtain ⟨i, hi⟩ := P.nontrivial
  exact ⟨⟨i, hi⟩⟩

noncomputable def unitGenerator {K : ℕ} (C : FiniteCone K)
    (i : C.NonzeroGenerator) : RootSpace K :=
  ‖C.generator i.1‖⁻¹ • C.generator i.1

@[simp] theorem norm_unitGenerator {K : ℕ} (C : FiniteCone K)
    (i : C.NonzeroGenerator) : ‖C.unitGenerator i‖ = 1 := by
  rw [unitGenerator, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr i.2)]

theorem unitGenerator_ne_zero {K : ℕ} (C : FiniteCone K)
    (i : C.NonzeroGenerator) : C.unitGenerator i ≠ 0 := by
  intro h
  have := congrArg norm h
  rw [norm_unitGenerator, norm_zero] at this
  exact one_ne_zero this

theorem unitGenerator_mem_carrier {K : ℕ} (C : FiniteCone K)
    (i : C.NonzeroGenerator) : C.unitGenerator i ∈ C.carrier := by
  exact C.smul_mem_carrier (inv_nonneg.mpr (norm_nonneg _))
    (C.generator_mem_carrier i.1)

theorem sum_mem_carrier {K : ℕ} (C : FiniteCone K) {ι : Type*}
    (s : Finset ι) (f : ι → RootSpace K) (hf : ∀ i ∈ s, f i ∈ C.carrier) :
    ∑ i ∈ s, f i ∈ C.carrier := by
  classical
  exact sum_mem_positiveSpan C.generator s f hf

/-- A pointed finite cone has a compact normalized base separated from the
origin.  This is the key hidden fact in the affine-model argument of Lemma
4.1. -/
theorem zero_not_mem_convexHull_unitGenerator {K : ℕ} (C : FiniteCone K)
    (hC : C.IsPointed) [Nonempty C.NonzeroGenerator] :
    (0 : RootSpace K) ∉ convexHull ℝ (Set.range C.unitGenerator) := by
  intro hzero
  rw [convexHull_range_eq_exists_affineCombination] at hzero
  obtain ⟨s, w, hw, hwsum, hcomb⟩ := hzero
  have hex : ∃ i ∈ s, 0 < w i := by
    by_contra h
    push_neg at h
    have hall : ∀ i ∈ s, w i = 0 := fun i hi =>
      le_antisymm (h i hi) (hw i hi)
    have : ∑ i ∈ s, w i = 0 := by
      apply Finset.sum_eq_zero
      exact hall
    linarith
  obtain ⟨i, his, hwi⟩ := hex
  have hlinear : ∑ j ∈ s, w j • C.unitGenerator j = 0 := by
    rw [← Finset.affineCombination_eq_linear_combination s C.unitGenerator w hwsum]
    exact hcomb
  let t := s.erase i
  have hrest : ∑ j ∈ t, w j • C.unitGenerator j = -(w i • C.unitGenerator i) := by
    have hiunion : insert i t = s := Finset.insert_erase his
    rw [← hiunion, Finset.sum_insert (Finset.notMem_erase i s)] at hlinear
    exact eq_neg_of_add_eq_zero_right hlinear
  have hrestC : (∑ j ∈ t, w j • C.unitGenerator j) ∈ C.carrier := by
    apply C.sum_mem_carrier
    intro j hj
    exact C.smul_mem_carrier (hw j (Finset.mem_of_mem_erase hj))
      (C.unitGenerator_mem_carrier j)
  have hneg : -C.unitGenerator i ∈ C.carrier := by
    have hs := C.smul_mem_carrier (inv_nonneg.mpr hwi.le)
      hrestC
    rw [hrest, smul_neg, smul_smul, inv_mul_cancel₀ (ne_of_gt hwi), one_smul] at hs
    exact hs
  have hzeroUnit := hC (C.unitGenerator i) (C.unitGenerator_mem_carrier i) hneg
  exact C.unitGenerator_ne_zero i hzeroUnit

def normalizedBase {K : ℕ} (C : FiniteCone K) : Set (RootSpace K) :=
  convexHull ℝ (Set.range C.unitGenerator)

theorem normalizedBase_nonempty {K : ℕ} (C : FiniteCone K)
    [Nonempty C.NonzeroGenerator] : C.normalizedBase.Nonempty := by
  let i : C.NonzeroGenerator := Classical.choice inferInstance
  exact ⟨C.unitGenerator i,
    (subset_convexHull ℝ (Set.range C.unitGenerator)) (Set.mem_range_self i)⟩

theorem normalizedBase_compact {K : ℕ} (C : FiniteCone K) :
    IsCompact C.normalizedBase := by
  apply Set.Finite.isCompact_convexHull
  exact Set.finite_range _

noncomputable def weightedGeneratorNorm {K : ℕ} (C : FiniteCone K)
    (c : Fin C.generatorCount → ℝ) : ℝ :=
  ∑ i, c i * ‖C.generator i‖

theorem weightedGeneratorNorm_nonneg {K : ℕ} (C : FiniteCone K)
    (c : Fin C.generatorCount → ℝ) (hc : ∀ i, 0 ≤ c i) :
    0 ≤ C.weightedGeneratorNorm c := by
  exact Finset.sum_nonneg fun i hi => mul_nonneg (hc i) (norm_nonneg _)

theorem weightedGeneratorNorm_eq_sum_nonzero {K : ℕ} (C : FiniteCone K)
    (c : Fin C.generatorCount → ℝ) :
    C.weightedGeneratorNorm c =
      ∑ i : C.NonzeroGenerator, c i.1 * ‖C.generator i.1‖ := by
  classical
  rw [weightedGeneratorNorm]
  calc
    (∑ i, c i * ‖C.generator i‖) =
        ∑ i ∈ Finset.univ.filter (fun i => C.generator i ≠ 0),
          c i * ‖C.generator i‖ := by
      symm
      apply Finset.sum_filter_of_ne
      intro i hi hterm
      by_contra hzero
      exact hterm (by simp [hzero])
    _ = _ := Finset.sum_subtype
      (Finset.univ.filter fun i => C.generator i ≠ 0) (by simp)
      (fun i => c i * ‖C.generator i‖)

theorem conic_sum_eq_weighted_unit_sum {K : ℕ} (C : FiniteCone K)
    (c : Fin C.generatorCount → ℝ) :
    (∑ i, c i • C.generator i) =
      ∑ i : C.NonzeroGenerator,
        (c i.1 * ‖C.generator i.1‖) • C.unitGenerator i := by
  classical
  calc
    (∑ i, c i • C.generator i) =
        ∑ i ∈ Finset.univ.filter (fun i => C.generator i ≠ 0),
          c i • C.generator i := by
      symm
      apply Finset.sum_filter_of_ne
      intro i hi hterm
      by_contra hzero
      exact hterm (by simp [hzero])
    _ = ∑ i : C.NonzeroGenerator, c i.1 • C.generator i.1 := by
      exact Finset.sum_subtype
        (Finset.univ.filter fun i => C.generator i ≠ 0) (by simp)
        (fun i => c i • C.generator i)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [unitGenerator, smul_smul]
      have hn : ‖C.generator i.1‖ ≠ 0 := norm_ne_zero_iff.mpr i.2
      congr 1
      field_simp

theorem weightedGeneratorNorm_pos_of_conic_sum_ne_zero {K : ℕ}
    (C : FiniteCone K) (c : Fin C.generatorCount → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hne : (∑ i, c i • C.generator i) ≠ 0) :
    0 < C.weightedGeneratorNorm c := by
  apply lt_of_le_of_ne (C.weightedGeneratorNorm_nonneg c hc)
  intro hr
  have hterms : ∀ i, c i * ‖C.generator i‖ = 0 := by
    apply congrFun
    apply (Fintype.sum_eq_zero_iff_of_nonneg (fun i =>
      mul_nonneg (hc i) (norm_nonneg _))).mp
    simpa [weightedGeneratorNorm] using hr.symm
  apply hne
  rw [conic_sum_eq_weighted_unit_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [hterms i.1, zero_smul]

theorem carrier_eq_nonneg_smul_normalizedBase {K : ℕ} (C : FiniteCone K)
    [Nonempty C.NonzeroGenerator] :
    C.carrier = {x | ∃ r : ℝ, 0 ≤ r ∧ ∃ q ∈ C.normalizedBase, x = r • q} := by
  classical
  ext x
  constructor
  · rintro ⟨c, hc, hcx⟩
    by_cases hx : x = 0
    · obtain ⟨q, hq⟩ := C.normalizedBase_nonempty
      exact ⟨0, le_rfl, q, hq, by simp [hx]⟩
    · let r := C.weightedGeneratorNorm c
      have hr : 0 < r := C.weightedGeneratorNorm_pos_of_conic_sum_ne_zero
        c hc (hcx.trans_ne hx)
      let w : C.NonzeroGenerator → ℝ := fun i =>
        c i.1 * ‖C.generator i.1‖ / r
      let q : RootSpace K := ∑ i, w i • C.unitGenerator i
      have hw : ∀ i, 0 ≤ w i := fun i =>
        div_nonneg (mul_nonneg (hc i.1) (norm_nonneg _)) hr.le
      have hwsum : ∑ i, w i = 1 := by
        simp only [w, ← Finset.sum_div, ← C.weightedGeneratorNorm_eq_sum_nonzero c]
        exact div_self (ne_of_gt hr)
      have hq : q ∈ C.normalizedBase := by
        rw [normalizedBase, convexHull_range_eq_exists_affineCombination]
        refine ⟨Finset.univ, w, fun i hi => hw i, by simpa using hwsum, ?_⟩
        rw [Finset.affineCombination_eq_linear_combination
          Finset.univ C.unitGenerator w (by simpa using hwsum)]
      refine ⟨r, hr.le, q, hq, ?_⟩
      rw [← hcx, conic_sum_eq_weighted_unit_sum]
      simp only [q, w, Finset.smul_sum, smul_smul]
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
      field_simp
  · rintro ⟨r, hr, q, hq, rfl⟩
    apply C.smul_mem_carrier hr
    rw [normalizedBase, convexHull_range_eq_exists_affineCombination] at hq
    obtain ⟨s, w, hw, hwsum, hq⟩ := hq
    rw [Finset.affineCombination_eq_linear_combination s C.unitGenerator w hwsum] at hq
    rw [← hq]
    exact C.sum_mem_carrier s (fun i => w i • C.unitGenerator i)
      (fun i hi => C.smul_mem_carrier (hw i hi) (C.unitGenerator_mem_carrier i))

/-- A nontrivial pointed finitely generated cone is closed.  The proof uses
the compact normalized base rather than importing Minkowski--Weyl. -/
theorem isClosed_carrier_of_pointed {K : ℕ} (C : FiniteCone K)
    (hC : C.IsPointed) [Nonempty C.NonzeroGenerator] : IsClosed C.carrier := by
  rw [← closure_eq_iff_isClosed]
  apply Set.Subset.antisymm _ subset_closure
  intro x hx
  obtain ⟨u, huC, hux⟩ := mem_closure_iff_seq_limit.mp hx
  have hrep (n : ℕ) : ∃ r : ℝ, 0 ≤ r ∧ ∃ q ∈ C.normalizedBase, u n = r • q := by
    have h := huC n
    rw [C.carrier_eq_nonneg_smul_normalizedBase] at h
    exact h
  choose r hr q hq hurq using hrep
  obtain ⟨q₀, hq₀, φ, hφ, hqconv⟩ :=
    C.normalizedBase_compact.tendsto_subseq hq
  have hq₀ne : q₀ ≠ 0 := by
    intro hz
    subst q₀
    exact C.zero_not_mem_convexHull_unitGenerator hC hq₀
  have huconv : Filter.Tendsto (u ∘ φ) Filter.atTop (nhds x) :=
    hux.comp hφ.tendsto_atTop
  have hrformula : (r ∘ φ) = fun n => ‖u (φ n)‖ / ‖q (φ n)‖ := by
    funext n
    have hn := congrArg norm (hurq (φ n))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hr (φ n))] at hn
    have hqne : ‖q (φ n)‖ ≠ 0 := by
      intro hzero
      have : q (φ n) = 0 := norm_eq_zero.mp hzero
      exact C.zero_not_mem_convexHull_unitGenerator hC (this ▸ hq (φ n))
    rw [hn]
    field_simp
    rfl
  let r₀ := ‖x‖ / ‖q₀‖
  have hrconv : Filter.Tendsto (r ∘ φ) Filter.atTop (nhds r₀) := by
    rw [hrformula]
    exact huconv.norm.div hqconv.norm (norm_ne_zero_iff.mpr hq₀ne)
  have hr₀ : 0 ≤ r₀ := by
    apply isClosed_Ici.mem_of_tendsto hrconv
    filter_upwards [] with n
    exact hr (φ n)
  have hsmulconv : Filter.Tendsto (fun n => r (φ n) • q (φ n))
      Filter.atTop (nhds (r₀ • q₀)) := hrconv.smul hqconv
  have heqseq : (fun n => r (φ n) • q (φ n)) = u ∘ φ := by
    funext n
    exact (hurq (φ n)).symm
  rw [heqseq] at hsmulconv
  have hxrepr : x = r₀ • q₀ := tendsto_nhds_unique huconv hsmulconv
  rw [C.carrier_eq_nonneg_smul_normalizedBase]
  exact ⟨r₀, hr₀, q₀, hq₀, hxrepr⟩

def toConvexCone {K : ℕ} (C : FiniteCone K) : ConvexCone ℝ (RootSpace K) where
  carrier := C.carrier
  smul_mem' := fun a ha x hx => C.smul_mem_carrier ha.le hx
  add_mem' := fun x hx y hy => add_mem_positiveSpan C.generator hx hy

@[simp] theorem mem_toConvexCone {K : ℕ} (C : FiniteCone K) (x : RootSpace K) :
    x ∈ C.toConvexCone ↔ x ∈ C.carrier := Iff.rfl

noncomputable def toProperCone {K : ℕ} (C : FiniteCone K)
    (hC : C.IsPointed) [Nonempty C.NonzeroGenerator] :
    ProperCone ℝ (RootSpace K) where
  carrier := C.carrier
  zero_mem' := C.zero_mem
  add_mem' := fun hx hy => add_mem_positiveSpan C.generator hx hy
  smul_mem' := fun a x hx => C.smul_mem_carrier a.2 hx
  isClosed' := C.isClosed_carrier_of_pointed hC

@[simp] theorem mem_toProperCone {K : ℕ} (C : FiniteCone K)
    (hC : C.IsPointed) [Nonempty C.NonzeroGenerator] (x : RootSpace K) :
    x ∈ C.toProperCone hC ↔ x ∈ C.carrier := Iff.rfl

/-- Farkas separation for a nontrivial pointed finite cone. -/
theorem exists_separatingFunctional {K : ℕ} (C : FiniteCone K)
    (hC : C.IsPointed) [Nonempty C.NonzeroGenerator] {x : RootSpace K}
    (hx : x ∉ C.carrier) :
    ∃ ell : RootSpace K →ₗ[ℝ] ℝ,
      (∀ y ∈ C.carrier, 0 ≤ ell y) ∧ ell x < 0 := by
  have hx' : x ∉ C.toProperCone hC := hx
  obtain ⟨ell, hell, hellx⟩ :=
    (C.toProperCone hC).hyperplane_separation_point hx'
  exact ⟨ell.toLinearMap, fun y hy => hell y hy, hellx⟩

def generatorEvaluation {K : ℕ} (C : FiniteCone K)
    (i : Fin C.generatorCount) :
    (RootSpace K →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.applyₗ (C.generator i)

/-- A finite generating family for the dual cone.  It is obtained
constructively by cutting the whole algebraic dual by one inequality for each
primal generator. -/
noncomputable def dualFamily {K : ℕ} (C : FiniteCone K) :
    FinitePositiveFamily (RootSpace K →ₗ[ℝ] ℝ) :=
  (FinitePositiveFamily.ambient :
      FinitePositiveFamily (RootSpace K →ₗ[ℝ] ℝ)).intersectHalfspaces
    (List.ofFn C.generatorEvaluation)

theorem dualFamily_carrier {K : ℕ} (C : FiniteCone K) :
    C.dualFamily.carrier =
      {ell | ∀ x ∈ C.carrier, 0 ≤ ell x} := by
  rw [dualFamily, FinitePositiveFamily.intersectHalfspaces_carrier,
    FinitePositiveFamily.ambient_carrier]
  ext ell
  simp only [Set.mem_setOf_eq, Set.mem_univ, true_and]
  constructor
  · intro h x hx
    obtain ⟨c, hc, rfl⟩ := hx
    rw [map_sum]
    apply Finset.sum_nonneg
    intro i hi
    rw [map_smul]
    exact mul_nonneg (hc i) (h _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
  · intro h f hf
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
    exact h _ (C.generator_mem_carrier i)

/-- Finite homogeneous half-space presentation of a nontrivial pointed finite
cone.  This is the precise Minkowski--Weyl direction needed in Lemma 4.2. -/
theorem carrier_eq_dualFamily_halfspaces {K : ℕ} (C : FiniteCone K)
    (hC : C.IsPointed) [Nonempty C.NonzeroGenerator] :
    C.carrier = {x | ∀ i, 0 ≤ C.dualFamily.generator i x} := by
  ext x
  constructor
  · intro hx i
    have hi : C.dualFamily.generator i ∈ C.dualFamily.carrier :=
      generator_mem_positiveSpan' C.dualFamily.generator i
    rw [dualFamily_carrier] at hi
    exact hi x hx
  · intro hall
    by_contra hx
    obtain ⟨ell, hell, hellx⟩ := C.exists_separatingFunctional hC hx
    have hellDual : ell ∈ C.dualFamily.carrier := by
      rw [dualFamily_carrier]
      exact hell
    obtain ⟨c, hc, hcell⟩ := hellDual
    have heval : (∑ i, c i * C.dualFamily.generator i x) = ell x := by
      have heval' := congrArg (LinearMap.applyₗ x) hcell
      rw [map_sum] at heval'
      simpa only [map_smul, smul_eq_mul] using heval'
    have hnonneg : 0 ≤ ell x := by
      rw [← heval]
      apply Finset.sum_nonneg
      intro i hi
      exact mul_nonneg (hc i) (hall i)
    linarith

/-- The sum of a finite dual generating family.  On a pointed nontrivial
cone it is strictly positive away from the vertex; this supplies a convenient
algebraic replacement for the positive affine functional in Lemma 4.1. -/
noncomputable def dualSum {K : ℕ} (C : FiniteCone K) :
    RootSpace K →ₗ[ℝ] ℝ :=
  ∑ i, C.dualFamily.generator i

theorem dualSum_nonneg {K : ℕ} (C : FiniteCone K)
    {x : RootSpace K} (hx : x ∈ C.carrier) : 0 ≤ C.dualSum x := by
  rw [dualSum, LinearMap.sum_apply]
  apply Finset.sum_nonneg
  intro i hi
  have hiDual := generator_mem_positiveSpan' C.dualFamily.generator i
  change C.dualFamily.generator i ∈ C.dualFamily.carrier at hiDual
  rw [C.dualFamily_carrier] at hiDual
  exact hiDual x hx

theorem dualSum_pos_of_mem_ne_zero {K : ℕ} (C : FiniteCone K)
    (hC : C.IsPointed) [Nonempty C.NonzeroGenerator]
    {x : RootSpace K} (hx : x ∈ C.carrier) (hxne : x ≠ 0) :
    0 < C.dualSum x := by
  have hn := C.dualSum_nonneg hx
  apply lt_of_le_of_ne hn
  intro hzero
  have hall : ∀ i, C.dualFamily.generator i x = 0 := by
    have hnonneg : ∀ i, 0 ≤ C.dualFamily.generator i x := by
      intro i
      have hiDual := generator_mem_positiveSpan' C.dualFamily.generator i
      change C.dualFamily.generator i ∈ C.dualFamily.carrier at hiDual
      rw [C.dualFamily_carrier] at hiDual
      exact hiDual x hx
    have hterms := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦
      hnonneg i)).mp (by
          simpa [dualSum, LinearMap.sum_apply] using hzero.symm)
    intro i
    exact hterms i (Finset.mem_univ i)
  have hneg : -x ∈ C.carrier := by
    rw [C.carrier_eq_dualFamily_halfspaces hC]
    intro i
    simp [hall i]
  exact hxne (hC x hx hneg)

theorem dualSum_exists_pos {K : ℕ} (C : FiniteCone K)
    (hC : C.IsPointed) [Nonempty C.NonzeroGenerator] :
    ∃ x ∈ C.carrier, 0 < C.dualSum x := by
  let i : C.NonzeroGenerator := Classical.choice inferInstance
  exact ⟨C.generator i.1, C.generator_mem_carrier i.1,
    C.dualSum_pos_of_mem_ne_zero hC (C.generator_mem_carrier i.1) i.2⟩

theorem intrinsicInterior_ne_zero {K : ℕ} (C : FiniteCone K)
    (hC : C.IsPointed) [Nonempty C.NonzeroGenerator]
    {x : RootSpace K} (hx : x ∈ intrinsicInterior ℝ C.carrier) : x ≠ 0 := by
  have hpos : 0 < C.dualSum x :=
    linearFunctional_pos_on_intrinsicInterior C.carrier C.dualSum C.zero_mem
      (fun y hy ↦ C.dualSum_nonneg hy) (C.dualSum_exists_pos hC) hx
  exact fun h ↦ by simpa [h] using hpos

abbrev AmbientBasisIndex (K : ℕ) :=
  Module.Basis.ofVectorSpaceIndex ℝ (RootSpace K)

noncomputable def ambientRawGenerator (K : ℕ) :
    Bool × AmbientBasisIndex K → RootSpace K
  | (false, i) => -(Module.Basis.ofVectorSpace ℝ (RootSpace K)) i
  | (true, i) => (Module.Basis.ofVectorSpace ℝ (RootSpace K)) i

/-- A finite cone whose carrier is the entire root space, generated by both
signs of a finite basis.  It is the starting cone for a global hyperplane
arrangement. -/
noncomputable def ambient (K : ℕ) : FiniteCone K := by
  let I := Bool × AmbientBasisIndex K
  exact {
    generatorCount := Fintype.card I
    generator := fun i => ambientRawGenerator K ((Fintype.equivFin I).symm i)
  }

theorem ambientRawGenerator_carrier (K : ℕ) :
    positiveSpan (ambientRawGenerator K) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  let b := Module.Basis.ofVectorSpace ℝ (RootSpace K)
  let c : Bool × AmbientBasisIndex K → ℝ := fun bi =>
    if bi.1 then max (b.repr x bi.2) 0 else max (-(b.repr x bi.2)) 0
  refine ⟨c, ?_, ?_⟩
  · intro bi
    dsimp [c]
    split <;> exact le_max_right _ _
  · rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    rw [← Module.Basis.sum_repr b x]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Fintype.sum_bool]
    change max (b.repr x i) 0 • b i + max (-(b.repr x i)) 0 • (-b i) = _
    rw [smul_neg, ← neg_smul]
    by_cases h : 0 ≤ b.repr x i
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      simp
    · have hn : b.repr x i ≤ 0 := le_of_not_ge h
      rw [max_eq_right hn, max_eq_left (neg_nonneg.mpr hn)]
      simp

theorem ambient_carrier (K : ℕ) : (ambient K).carrier = Set.univ := by
  classical
  let I := Bool × AmbientBasisIndex K
  change positiveSpan (ambientRawGenerator K ∘ (Fintype.equivFin I).symm) = Set.univ
  rw [positiveSpan_comp_equiv, ambientRawGenerator_carrier]

/-- Intersect a finitely generated cone with a homogeneous closed half-space,
using the explicit generator construction above. -/
noncomputable def intersectHalfspace {K : ℕ} (C : FiniteCone K)
    (ell : RootSpace K →ₗ[ℝ] ℝ) : FiniteCone K := by
  let I := HalfspaceNonnegative C.generator ell ⊕
    (HalfspacePositive C.generator ell × HalfspaceNegative C.generator ell)
  exact {
    generatorCount := Fintype.card I
    generator := fun i => halfspaceGenerator C.generator ell ((Fintype.equivFin I).symm i)
  }

theorem intersectHalfspace_carrier {K : ℕ} (C : FiniteCone K)
    (ell : RootSpace K →ₗ[ℝ] ℝ) :
    (C.intersectHalfspace ell).carrier = C.carrier ∩ {x | 0 ≤ ell x} := by
  classical
  let I := HalfspaceNonnegative C.generator ell ⊕
    (HalfspacePositive C.generator ell × HalfspaceNegative C.generator ell)
  change positiveSpan
      (halfspaceGenerator C.generator ell ∘ (Fintype.equivFin I).symm) = _
  rw [positiveSpan_comp_equiv, positiveSpan_halfspaceGenerator]
  rfl

theorem intersectHalfspace_carrier_subset {K : ℕ} (C : FiniteCone K)
    (ell : RootSpace K →ₗ[ℝ] ℝ) :
    (C.intersectHalfspace ell).carrier ⊆ C.carrier := by
  rw [intersectHalfspace_carrier]
  exact Set.inter_subset_left

theorem intersectHalfspace_pointed {K : ℕ} (C : FiniteCone K)
    (ell : RootSpace K →ₗ[ℝ] ℝ) (hC : C.IsPointed) :
    (C.intersectHalfspace ell).IsPointed := by
  intro x hx hnx
  exact hC x (C.intersectHalfspace_carrier_subset ell hx)
    (C.intersectHalfspace_carrier_subset ell hnx)

theorem nontrivial_of_mem_ne_zero {K : ℕ} (C : FiniteCone K)
    {x : RootSpace K} (hx : x ∈ C.carrier) (hxne : x ≠ 0) :
    ∃ i, C.generator i ≠ 0 := by
  by_contra h
  push_neg at h
  obtain ⟨c, hc, hsum⟩ := hx
  apply hxne
  rw [← hsum]
  simp [h]

theorem span_intersectHalfspace_eq_of_exists_pos {K : ℕ} (C : FiniteCone K)
    (ell : RootSpace K →ₗ[ℝ] ℝ)
    (hpos : ∃ x ∈ C.carrier, 0 < ell x) :
    Submodule.span ℝ (C.intersectHalfspace ell).carrier =
      Submodule.span ℝ C.carrier := by
  apply le_antisymm
  · apply Submodule.span_mono
    exact C.intersectHalfspace_carrier_subset ell
  · apply Submodule.span_le.mpr
    intro y hy
    obtain ⟨x, hxC, hxpos⟩ := hpos
    let a := max 0 (-ell y / ell x)
    have ha : 0 ≤ a := le_max_left _ _
    have hxD : x ∈ (C.intersectHalfspace ell).carrier := by
      rw [intersectHalfspace_carrier]
      exact ⟨hxC, hxpos.le⟩
    have hzD : y + a • x ∈ (C.intersectHalfspace ell).carrier := by
      rw [intersectHalfspace_carrier]
      refine ⟨add_mem_positiveSpan C.generator hy
        (C.smul_mem_carrier ha hxC), ?_⟩
      change 0 ≤ ell (y + a • x)
      rw [map_add, map_smul]
      dsimp [a]
      by_cases hyneg : 0 ≤ ell y
      · exact add_nonneg hyneg (mul_nonneg ha hxpos.le)
      · rw [max_eq_right]
        · field_simp [ne_of_gt hxpos]
          norm_num
        · exact div_nonneg (neg_nonneg.mpr (le_of_not_ge hyneg)) hxpos.le
    let S := Submodule.span ℝ (C.intersectHalfspace ell).carrier
    have hzspan : y + a • x ∈ S := Submodule.subset_span hzD
    have hxspan : a • x ∈ S := S.smul_mem a (Submodule.subset_span hxD)
    have := S.sub_mem hzspan hxspan
    simpa using this

theorem span_generators_intersectHalfspace_eq_of_exists_pos {K : ℕ}
    (C : FiniteCone K) (ell : RootSpace K →ₗ[ℝ] ℝ)
    (hpos : ∃ x ∈ C.carrier, 0 < ell x) :
    Submodule.span ℝ (Set.range (C.intersectHalfspace ell).generator) =
      Submodule.span ℝ (Set.range C.generator) := by
  rw [← (C.intersectHalfspace ell).span_carrier, ← C.span_carrier]
  exact C.span_intersectHalfspace_eq_of_exists_pos ell hpos

/-- Successively intersect a finite cone with a finite list of homogeneous
closed half-spaces. -/
noncomputable def intersectHalfspaces {K : ℕ} (C : FiniteCone K) :
    List (RootSpace K →ₗ[ℝ] ℝ) → FiniteCone K
  | [] => C
  | ell :: L => (C.intersectHalfspace ell).intersectHalfspaces L

def halfspaceSystemCarrier {K : ℕ} (C : FiniteCone K)
    (L : List (RootSpace K →ₗ[ℝ] ℝ)) : Set (RootSpace K) :=
  {x | x ∈ C.carrier ∧ ∀ ell ∈ L, 0 ≤ ell x}

theorem intersectHalfspaces_carrier {K : ℕ} (C : FiniteCone K)
    (L : List (RootSpace K →ₗ[ℝ] ℝ)) :
    (C.intersectHalfspaces L).carrier = C.halfspaceSystemCarrier L := by
  induction L generalizing C with
  | nil =>
      ext x
      simp [intersectHalfspaces, halfspaceSystemCarrier]
  | cons ell L ih =>
      rw [intersectHalfspaces, ih]
      unfold halfspaceSystemCarrier
      rw [intersectHalfspace_carrier]
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
      constructor
      · rintro ⟨⟨hxC, hxell⟩, hxL⟩
        exact ⟨hxC, fun f hf => by
          rcases List.mem_cons.mp hf with rfl | hf
          · exact hxell
          · exact hxL f hf⟩
      · rintro ⟨hxC, hxall⟩
        exact ⟨⟨hxC, hxall ell (List.mem_cons_self)⟩,
          fun f hf => hxall f (List.mem_cons_of_mem ell hf)⟩

theorem intersectHalfspaces_carrier_subset {K : ℕ} (C : FiniteCone K)
    (L : List (RootSpace K →ₗ[ℝ] ℝ)) :
    (C.intersectHalfspaces L).carrier ⊆ C.carrier := by
  rw [intersectHalfspaces_carrier]
  exact fun x hx => hx.1

theorem intersectHalfspaces_pointed {K : ℕ} (C : FiniteCone K)
    (L : List (RootSpace K →ₗ[ℝ] ℝ)) (hC : C.IsPointed) :
    (C.intersectHalfspaces L).IsPointed := by
  intro x hx hnx
  exact hC x (C.intersectHalfspaces_carrier_subset L hx)
    (C.intersectHalfspaces_carrier_subset L hnx)

end FiniteCone

namespace SphericalPolytope

/-- The full-dimensional positive half of a spherical polytope. -/
noncomputable def positivePart {K j : ℕ} (P : SphericalPolytope K j)
    (ell : RootSpace K →ₗ[ℝ] ℝ)
    (hpos : ∃ x ∈ P.cone.carrier, 0 < ell x) : SphericalPolytope K j where
  cone := P.cone.intersectHalfspace ell
  pointed := P.cone.intersectHalfspace_pointed ell P.pointed
  dimension := by
    rw [P.cone.span_generators_intersectHalfspace_eq_of_exists_pos ell hpos,
      P.dimension]
  nontrivial := by
    obtain ⟨x, hxC, hxpos⟩ := hpos
    have hxD : x ∈ (P.cone.intersectHalfspace ell).carrier := by
      rw [FiniteCone.intersectHalfspace_carrier]
      exact ⟨hxC, hxpos.le⟩
    exact (P.cone.intersectHalfspace ell).nontrivial_of_mem_ne_zero hxD
      (fun hx => by simpa [hx] using hxpos)

theorem positivePart_cone_carrier {K j : ℕ} (P : SphericalPolytope K j)
    (ell : RootSpace K →ₗ[ℝ] ℝ)
    (hpos : ∃ x ∈ P.cone.carrier, 0 < ell x) :
    (P.positivePart ell hpos).cone.carrier =
      P.cone.carrier ∩ {x | 0 ≤ ell x} :=
  P.cone.intersectHalfspace_carrier ell

theorem positivePart_carrier {K j : ℕ} (P : SphericalPolytope K j)
    (ell : RootSpace K →ₗ[ℝ] ℝ)
    (hpos : ∃ x ∈ P.cone.carrier, 0 < ell x) :
    (P.positivePart ell hpos).carrier =
      {x | x ∈ P.carrier ∧ 0 ≤ ell (x : RootSpace K)} := by
  ext x
  exact Set.ext_iff.mp (P.positivePart_cone_carrier ell hpos) x

theorem positivePart_intrinsicInterior_pos {K j : ℕ}
    (P : SphericalPolytope K j) (ell : RootSpace K →ₗ[ℝ] ℝ)
    (hpos : ∃ x ∈ P.cone.carrier, 0 < ell x) {x : RootSpace K}
    (hx : x ∈ intrinsicInterior ℝ (P.positivePart ell hpos).cone.carrier) :
    0 < ell x := by
  apply linearFunctional_pos_on_intrinsicInterior
    (P.positivePart ell hpos).cone.carrier ell
  · exact (P.positivePart ell hpos).cone.zero_mem
  · intro y hy
    change y ∈ (P.cone.intersectHalfspace ell).carrier at hy
    rw [FiniteCone.intersectHalfspace_carrier] at hy
    exact hy.2
  · obtain ⟨y, hyC, hypos⟩ := hpos
    refine ⟨y, ?_, hypos⟩
    change y ∈ (P.cone.intersectHalfspace ell).carrier
    rw [FiniteCone.intersectHalfspace_carrier]
    exact ⟨hyC, hypos.le⟩
  · exact hx

/-- The full-dimensional negative half, implemented as the positive half for
the negated functional. -/
noncomputable def negativePart {K j : ℕ} (P : SphericalPolytope K j)
    (ell : RootSpace K →ₗ[ℝ] ℝ)
    (hneg : ∃ x ∈ P.cone.carrier, ell x < 0) : SphericalPolytope K j :=
  P.positivePart (-ell) (by
    obtain ⟨x, hx, hneg⟩ := hneg
    exact ⟨x, hx, by simpa using hneg⟩)

theorem negativePart_cone_carrier {K j : ℕ} (P : SphericalPolytope K j)
    (ell : RootSpace K →ₗ[ℝ] ℝ)
    (hneg : ∃ x ∈ P.cone.carrier, ell x < 0) :
    (P.negativePart ell hneg).cone.carrier =
      P.cone.carrier ∩ {x | ell x ≤ 0} := by
  rw [negativePart, positivePart_cone_carrier]
  ext x
  simp

theorem negativePart_carrier {K j : ℕ} (P : SphericalPolytope K j)
    (ell : RootSpace K →ₗ[ℝ] ℝ)
    (hneg : ∃ x ∈ P.cone.carrier, ell x < 0) :
    (P.negativePart ell hneg).carrier =
      {x | x ∈ P.carrier ∧ ell (x : RootSpace K) ≤ 0} := by
  ext x
  exact Set.ext_iff.mp (P.negativePart_cone_carrier ell hneg) x

theorem negativePart_intrinsicInterior_neg {K j : ℕ}
    (P : SphericalPolytope K j) (ell : RootSpace K →ₗ[ℝ] ℝ)
    (hneg : ∃ x ∈ P.cone.carrier, ell x < 0) {x : RootSpace K}
    (hx : x ∈ intrinsicInterior ℝ (P.negativePart ell hneg).cone.carrier) :
    ell x < 0 := by
  have := P.positivePart_intrinsicInterior_pos (-ell)
    (by obtain ⟨y, hy, h⟩ := hneg; exact ⟨y, hy, by simpa using h⟩) hx
  simpa using this

theorem positivePart_negativePart_common_face {K j : ℕ}
    (P : SphericalPolytope K j) (ell : RootSpace K →ₗ[ℝ] ℝ)
    (hpos : ∃ x ∈ P.cone.carrier, 0 < ell x)
    (hneg : ∃ x ∈ P.cone.carrier, ell x < 0) :
    ∃ D : FiniteCone K,
      D.carrier = (P.positivePart ell hpos).cone.carrier ∩
          (P.negativePart ell hneg).cone.carrier ∧
      D.IsExposedFaceOf (P.positivePart ell hpos).cone ∧
      D.IsExposedFaceOf (P.negativePart ell hneg).cone := by
  let Cpos := (P.positivePart ell hpos).cone
  let Cneg := (P.negativePart ell hneg).cone
  let D := Cpos.subcone (Cpos.exposedGeneratorSubset ell)
  have hellpos : ∀ x ∈ Cpos.carrier, 0 ≤ ell x := by
    intro x hx
    change x ∈ (P.cone.intersectHalfspace ell).carrier at hx
    rw [FiniteCone.intersectHalfspace_carrier] at hx
    exact hx.2
  have hD : D.carrier = {x | x ∈ Cpos.carrier ∧ ell x = 0} :=
    Cpos.subcone_exposedGeneratorSubset_carrier ell hellpos
  have hinter : D.carrier = Cpos.carrier ∩ Cneg.carrier := by
    rw [hD]
    ext x
    change (x ∈ Cpos.carrier ∧ ell x = 0) ↔
      x ∈ Cpos.carrier ∧ x ∈ Cneg.carrier
    rw [and_congr_right_iff]
    intro hxpos
    change x ∈ (P.cone.intersectHalfspace ell).carrier at hxpos
    rw [FiniteCone.intersectHalfspace_carrier] at hxpos
    rw [negativePart_cone_carrier]
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · intro hz
      exact ⟨hxpos.1, hz.le⟩
    · rintro ⟨hxC, hxle⟩
      exact le_antisymm hxle hxpos.2
  refine ⟨D, hinter, ⟨ell, hellpos, hD⟩, ?_⟩
  refine ⟨-ell, ?_, ?_⟩
  · intro x hx
    rw [negativePart_cone_carrier] at hx
    simpa using hx.2
  · rw [hinter]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hxpos, hxneg⟩
      have hp : 0 ≤ ell x := hellpos x hxpos
      exact ⟨hxneg, by
        change -ell x = 0
        have hn : ell x ≤ 0 := by
          rw [negativePart_cone_carrier] at hxneg
          exact hxneg.2
        rw [le_antisymm hn hp]
        simp⟩
    · rintro ⟨hxneg, hzero⟩
      have hxneg' := hxneg
      have hz : ell x = 0 := by
        change -ell x = 0 at hzero
        linarith
      rw [negativePart_cone_carrier] at hxneg'
      refine ⟨?_, hxneg⟩
      change x ∈ (P.cone.intersectHalfspace ell).carrier
      rw [FiniteCone.intersectHalfspace_carrier]
      exact ⟨hxneg'.1, hz.ge⟩

theorem FiniteCone.isExposedFaceOf_self {K : ℕ} (C : FiniteCone K) :
    C.IsExposedFaceOf C := by
  refine ⟨0, fun x hx => le_rfl, ?_⟩
  ext x
  simp

/-- Cutting a spherical polytope by a hyperplane that meets both sides gives
a genuine two-piece face-to-face subdivision. -/
noncomputable def splitSubdivision {K j : ℕ} (P : SphericalPolytope K j)
    (ell : RootSpace K →ₗ[ℝ] ℝ)
    (hpos : ∃ x ∈ P.cone.carrier, 0 < ell x)
    (hneg : ∃ x ∈ P.cone.carrier, ell x < 0) : SphericalSubdivision P where
  pieceCount := 2
  piece := ![P.positivePart ell hpos, P.negativePart ell hneg]
  nonempty := by omega
  covers := by
    rw [show (⋃ i : Fin 2,
        (![P.positivePart ell hpos, P.negativePart ell hneg] i).carrier) =
        (P.positivePart ell hpos).carrier ∪
          (P.negativePart ell hneg).carrier by
      ext y
      simp]
    ext x
    rw [positivePart_carrier, negativePart_carrier]
    simp only [Set.mem_setOf_eq, Set.mem_union]
    constructor
    · intro hx
      by_cases h : 0 ≤ ell (x : RootSpace K)
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, le_of_not_ge h⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  interiors_disjoint := by
    intro i k hik
    fin_cases i <;> fin_cases k
    · exact (hik rfl).elim
    · rw [Set.disjoint_left]
      intro x hxpos hxneg
      linarith [P.positivePart_intrinsicInterior_pos ell hpos hxpos,
        P.negativePart_intrinsicInterior_neg ell hneg hxneg]
    · rw [Set.disjoint_left]
      intro x hxneg hxpos
      linarith [P.positivePart_intrinsicInterior_pos ell hpos hxpos,
        P.negativePart_intrinsicInterior_neg ell hneg hxneg]
    · exact (hik rfl).elim
  common_face := by
    intro i k hnonempty
    fin_cases i <;> fin_cases k
    · exact ⟨_, Set.inter_self _ |>.symm, FiniteCone.isExposedFaceOf_self _,
        FiniteCone.isExposedFaceOf_self _⟩
    · exact P.positivePart_negativePart_common_face ell hpos hneg
    · obtain ⟨D, hD, hDp, hDn⟩ :=
        P.positivePart_negativePart_common_face ell hpos hneg
      exact ⟨D, by rw [Set.inter_comm]; exact hD, hDn, hDp⟩
    · exact ⟨_, Set.inter_self _ |>.symm, FiniteCone.isExposedFaceOf_self _,
        FiniteCone.isExposedFaceOf_self _⟩

end SphericalPolytope

section Arrangement

variable {K n : ℕ}

def signedFunctional (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ)
    (sign : Fin n → Bool) (i : Fin n) : RootSpace K →ₗ[ℝ] ℝ :=
  if sign i then ell i else -(ell i)

@[simp] theorem signedFunctional_apply (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ)
    (sign : Fin n → Bool) (i : Fin n) :
    signedFunctional ell sign i =
      if sign i = true then ell i else -(ell i) := by
  cases h : sign i <;> simp [signedFunctional, h]

theorem signedFunctional_eq_of_sign_eq
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ) (sign sign' : Fin n → Bool)
    (i : Fin n) (h : sign i = sign' i) :
    signedFunctional ell sign i = signedFunctional ell sign' i := by
  simp [signedFunctional, h]

theorem signedFunctional_eq_neg_of_sign_ne
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ) (sign sign' : Fin n → Bool)
    (i : Fin n) (h : sign i ≠ sign' i) :
    signedFunctional ell sign' i = -signedFunctional ell sign i := by
  cases hs : sign i <;> cases ht : sign' i <;>
    simp [signedFunctional, hs, ht] at h ⊢

/-- The closed chamber of a finite central hyperplane arrangement associated
to a choice of side for every hyperplane. -/
noncomputable def arrangementCone (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ)
    (sign : Fin n → Bool) : FiniteCone K :=
  (FiniteCone.ambient K).intersectHalfspaces
    (List.ofFn (signedFunctional ell sign))

/-- A chamber cut out inside a given finite cone. -/
noncomputable def chamberIn (C : FiniteCone K)
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ) (sign : Fin n → Bool) : FiniteCone K :=
  C.intersectHalfspaces (List.ofFn (signedFunctional ell sign))

theorem arrangementCone_carrier (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ)
    (sign : Fin n → Bool) :
    (arrangementCone ell sign).carrier =
      {x | ∀ i, 0 ≤ signedFunctional ell sign i x} := by
  rw [arrangementCone, FiniteCone.intersectHalfspaces_carrier]
  ext x
  simp only [FiniteCone.halfspaceSystemCarrier, Set.mem_setOf_eq,
    FiniteCone.ambient_carrier, Set.mem_univ, true_and]
  constructor
  · intro h i
    exact h _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  · intro h f hf
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
    exact h i

theorem chamberIn_carrier (C : FiniteCone K)
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ) (sign : Fin n → Bool) :
    (chamberIn C ell sign).carrier = C.carrier ∩
      (arrangementCone ell sign).carrier := by
  rw [chamberIn, FiniteCone.intersectHalfspaces_carrier,
    arrangementCone_carrier]
  ext x
  simp only [FiniteCone.halfspaceSystemCarrier, Set.mem_setOf_eq,
    Set.mem_inter_iff]
  constructor
  · rintro ⟨hxC, hL⟩
    exact ⟨hxC, fun i => hL _ (List.mem_ofFn.mpr ⟨i, rfl⟩)⟩
  · rintro ⟨hxC, hall⟩
    refine ⟨hxC, ?_⟩
    intro f hf
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
    exact hall i

/-- Reversing every side choice and negating the ambient cone negates a
chamber.  This is the elementary symmetry behind the antipodally invariant
refinement in Lemma 4.2. -/
def oppositeSign (sign : Fin n → Bool) : Fin n → Bool := fun i ↦ !(sign i)

theorem signedFunctional_opposite_neg
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ) (sign : Fin n → Bool)
    (i : Fin n) (x : RootSpace K) :
    signedFunctional ell (oppositeSign sign) i (-x) =
      signedFunctional ell sign i x := by
  cases h : sign i <;> simp [signedFunctional, oppositeSign, h]

theorem chamberIn_neg_carrier (C : FiniteCone K)
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ) (sign : Fin n → Bool) :
    (chamberIn C.neg ell (oppositeSign sign)).carrier =
      -(chamberIn C ell sign).carrier := by
  ext x
  rw [Set.mem_neg, chamberIn_carrier, chamberIn_carrier,
    arrangementCone_carrier, arrangementCone_carrier]
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hxC, hs⟩
    refine ⟨(C.mem_neg_iff x).mp hxC, ?_⟩
    intro i
    specialize hs i
    cases h : sign i <;> simp [signedFunctional, oppositeSign, h] at hs ⊢
    · exact hs
    · exact hs
  · rintro ⟨hxC, hs⟩
    refine ⟨(C.mem_neg_iff x).mpr hxC, ?_⟩
    intro i
    specialize hs i
    cases h : sign i <;> simp [signedFunctional, oppositeSign, h] at hs ⊢
    · exact hs
    · exact hs

theorem chamberIn_pointed (C : FiniteCone K) (hC : C.IsPointed)
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ) (sign : Fin n → Bool) :
    (chamberIn C ell sign).IsPointed :=
  C.intersectHalfspaces_pointed _ hC

/-- Every point of a cone lies in a chamber whose linear span is still the
span of the original cone.  Degenerate one-sided cuts are discarded. -/
theorem exists_full_chamber (C : FiniteCone K)
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ) {x : RootSpace K}
    (hx : x ∈ C.carrier) :
    ∃ sign : Fin n → Bool,
      x ∈ (chamberIn C ell sign).carrier ∧
      Submodule.span ℝ (chamberIn C ell sign).carrier =
        Submodule.span ℝ C.carrier := by
  induction n generalizing C with
  | zero =>
      let sign : Fin 0 → Bool := Fin.elim0
      refine ⟨sign, ?_, ?_⟩
      · simpa [chamberIn, FiniteCone.intersectHalfspaces] using hx
      · simp [chamberIn, FiniteCone.intersectHalfspaces]
  | succ n ih =>
      let f := ell 0
      let tail : Fin n → RootSpace K →ₗ[ℝ] ℝ := fun i => ell i.succ
      by_cases hpos : ∃ y ∈ C.carrier, 0 < f y
      · by_cases hxside : 0 ≤ f x
        · let C₁ := C.intersectHalfspace f
          have hx₁ : x ∈ C₁.carrier := by
            change x ∈ (C.intersectHalfspace f).carrier
            rw [FiniteCone.intersectHalfspace_carrier]
            exact ⟨hx, hxside⟩
          obtain ⟨s, hxs, hspan⟩ := ih (C := C₁) tail hx₁
          refine ⟨Fin.cons true s, ?_, ?_⟩
          · simpa [chamberIn, signedFunctional, f, tail, C₁,
              FiniteCone.intersectHalfspaces] using hxs
          · have hfirst := C.span_intersectHalfspace_eq_of_exists_pos f hpos
            calc
              Submodule.span ℝ (chamberIn C ell (Fin.cons true s)).carrier =
                  Submodule.span ℝ (chamberIn C₁ tail s).carrier := by
                    congr 2
                    simp [chamberIn, signedFunctional, f, tail, C₁,
                      FiniteCone.intersectHalfspaces]
                    rw [show (fun i => if s i = true then ell i.succ else -ell i.succ) =
                      signedFunctional (fun i => ell i.succ) s by
                      funext i
                      exact (signedFunctional_apply (K := K) (n := n)
                        (fun i : Fin n => ell i.succ) s i).symm]
              _ = Submodule.span ℝ C₁.carrier := hspan
              _ = Submodule.span ℝ C.carrier := hfirst
        · have hxneg : f x < 0 := lt_of_not_ge hxside
          let C₁ := C.intersectHalfspace (-f)
          have hx₁ : x ∈ C₁.carrier := by
            change x ∈ (C.intersectHalfspace (-f)).carrier
            rw [FiniteCone.intersectHalfspace_carrier]
            exact ⟨hx, by simpa using hxneg.le⟩
          obtain ⟨s, hxs, hspan⟩ := ih (C := C₁) tail hx₁
          refine ⟨Fin.cons false s, ?_, ?_⟩
          · simpa [chamberIn, signedFunctional, f, tail, C₁,
              FiniteCone.intersectHalfspaces] using hxs
          · have hfirst := C.span_intersectHalfspace_eq_of_exists_pos (-f)
                ⟨x, hx, by simpa using hxneg⟩
            calc
              Submodule.span ℝ (chamberIn C ell (Fin.cons false s)).carrier =
                  Submodule.span ℝ (chamberIn C₁ tail s).carrier := by
                    congr 2
                    simp [chamberIn, signedFunctional, f, tail, C₁,
                      FiniteCone.intersectHalfspaces]
                    rw [show (fun i => if s i = true then ell i.succ else -ell i.succ) =
                      signedFunctional (fun i => ell i.succ) s by
                      funext i
                      exact (signedFunctional_apply (K := K) (n := n)
                        (fun i : Fin n => ell i.succ) s i).symm]
              _ = Submodule.span ℝ C₁.carrier := hspan
              _ = Submodule.span ℝ C.carrier := hfirst
      · have hall : ∀ y ∈ C.carrier, f y ≤ 0 := by
          intro y hy
          exact le_of_not_gt (fun h => hpos ⟨y, hy, h⟩)
        let C₁ := C.intersectHalfspace (-f)
        have hC₁ : C₁.carrier = C.carrier := by
          change (C.intersectHalfspace (-f)).carrier = C.carrier
          rw [FiniteCone.intersectHalfspace_carrier]
          ext y
          simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
          exact ⟨fun h => h.1, fun hy => ⟨hy, by simpa using hall y hy⟩⟩
        have hx₁ : x ∈ C₁.carrier := hC₁.symm ▸ hx
        obtain ⟨s, hxs, hspan⟩ := ih (C := C₁) tail hx₁
        refine ⟨Fin.cons false s, ?_, ?_⟩
        · simpa [chamberIn, signedFunctional, f, tail, C₁,
            FiniteCone.intersectHalfspaces] using hxs
        · calc
            Submodule.span ℝ (chamberIn C ell (Fin.cons false s)).carrier =
                Submodule.span ℝ (chamberIn C₁ tail s).carrier := by
                  congr 2
                  simp [chamberIn, signedFunctional, f, tail, C₁,
                    FiniteCone.intersectHalfspaces]
                  rw [show (fun i => if s i = true then ell i.succ else -ell i.succ) =
                      signedFunctional (fun i => ell i.succ) s by
                    funext i
                    exact (signedFunctional_apply (K := K) (n := n)
                      (fun i : Fin n => ell i.succ) s i).symm]
            _ = Submodule.span ℝ C₁.carrier := hspan
            _ = Submodule.span ℝ C.carrier := congrArg (Submodule.span ℝ) hC₁

abbrev FullChamberSign (P : SphericalPolytope K j)
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ) :=
  {sign : Fin n → Bool //
    Submodule.span ℝ (chamberIn P.cone ell sign).carrier =
      Submodule.span ℝ P.cone.carrier}

theorem FullChamberSign.nonempty (P : SphericalPolytope K j)
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ) :
    Nonempty (FullChamberSign P ell) := by
  obtain ⟨x, hx⟩ := P.carrier_nonempty
  obtain ⟨sign, hxs, hspan⟩ := exists_full_chamber P.cone ell hx
  exact ⟨⟨sign, hspan⟩⟩

/-- Negation transports full-dimensional chamber signs between `P` and
`-P`. -/
noncomputable def FullChamberSign.neg (P : SphericalPolytope K j)
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ)
    (sign : FullChamberSign P ell) : FullChamberSign P.neg ell := by
  refine ⟨oppositeSign sign.1, ?_⟩
  have hparent : P.neg.cone.carrier = -P.cone.carrier := by
    ext x
    exact (P.cone.mem_neg_iff x).trans Set.mem_neg.symm
  change Submodule.span ℝ (chamberIn P.cone.neg ell
      (oppositeSign sign.1)).carrier = Submodule.span ℝ P.cone.neg.carrier
  rw [chamberIn_neg_carrier, FiniteCone.neg_carrier, Submodule.span_neg,
    Submodule.span_neg, sign.2]

theorem FullChamberSign.exists_nonzero_generator
    (P : SphericalPolytope K j) (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ)
    (sign : FullChamberSign P ell) :
    ∃ i, (chamberIn P.cone ell sign.1).generator i ≠ 0 := by
  by_contra h
  push_neg at h
  have hzero : Submodule.span ℝ
      (Set.range (chamberIn P.cone ell sign.1).generator) = ⊥ := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro x ⟨i, rfl⟩
      simp [h i]
    · exact bot_le
  have hzeroCarrier : Submodule.span ℝ
      (chamberIn P.cone ell sign.1).carrier = ⊥ := by
    rw [(chamberIn P.cone ell sign.1).span_carrier]
    exact hzero
  have hparentCarrier : Submodule.span ℝ P.cone.carrier = ⊥ := by
    rw [← sign.2]
    exact hzeroCarrier
  have hfin : Module.finrank ℝ
      (Submodule.span ℝ (Set.range P.cone.generator)) = 0 := by
    rw [← P.cone.span_carrier, hparentCarrier]
    exact finrank_bot ℝ (RootSpace K)
  rw [P.dimension] at hfin
  omega

/-- The spherical polytope represented by a full-dimensional arrangement
chamber inside `P`. -/
noncomputable def fullChamberPolytope (P : SphericalPolytope K j)
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ)
    (sign : FullChamberSign P ell) : SphericalPolytope K j where
  cone := chamberIn P.cone ell sign.1
  pointed := chamberIn_pointed P.cone P.pointed ell sign.1
  dimension := by
    rw [← (chamberIn P.cone ell sign.1).span_carrier,
      sign.2, P.cone.span_carrier, P.dimension]
  nontrivial := sign.exists_nonzero_generator P ell

@[simp] theorem fullChamberPolytope_cone
    (P : SphericalPolytope K j) (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ)
    (sign : FullChamberSign P ell) :
    (fullChamberPolytope P ell sign).cone = chamberIn P.cone ell sign.1 := rfl

theorem fullChamberPolytope_neg_carrier
    (P : SphericalPolytope K j) (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ)
    (sign : FullChamberSign P ell) :
    (fullChamberPolytope P.neg ell (sign.neg P ell)).carrier =
      (fullChamberPolytope P ell sign).neg.carrier := by
  ext x
  change (x : RootSpace K) ∈
      (chamberIn P.cone.neg ell (oppositeSign sign.1)).carrier ↔
    (x : RootSpace K) ∈ (chamberIn P.cone ell sign.1).neg.carrier
  rw [chamberIn_neg_carrier]
  rw [FiniteCone.neg_carrier]

theorem fullChamberPolytope_carrier_subset
    (P : SphericalPolytope K j) (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ)
    (sign : FullChamberSign P ell) :
    (fullChamberPolytope P ell sign).carrier ⊆ P.carrier := by
  intro x hx
  change (x : RootSpace K) ∈ (chamberIn P.cone ell sign.1).carrier at hx
  have hc := (Set.ext_iff.mp (chamberIn_carrier P.cone ell sign.1)
    (x : RootSpace K)).mp hx
  exact hc.1

theorem fullChamber_strict_of_not_zero_on_parent
    (P : SphericalPolytope K j) (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ)
    (sign : FullChamberSign P ell) (i : Fin n)
    (hne : ∃ y ∈ P.cone.carrier, signedFunctional ell sign.1 i y ≠ 0) :
    ∃ y ∈ (chamberIn P.cone ell sign.1).carrier,
      0 < signedFunctional ell sign.1 i y := by
  by_contra h
  push_neg at h
  have hzeroChamber : ∀ y ∈ (chamberIn P.cone ell sign.1).carrier,
      signedFunctional ell sign.1 i y = 0 := by
    intro y hy
    have hnonneg : 0 ≤ signedFunctional ell sign.1 i y := by
      rw [chamberIn_carrier] at hy
      rw [arrangementCone_carrier] at hy
      exact hy.2 i
    exact le_antisymm (h y hy) hnonneg
  obtain ⟨z, hzP, hzneq⟩ := hne
  have hzspan : z ∈ Submodule.span ℝ P.cone.carrier :=
    Submodule.subset_span hzP
  rw [← sign.2] at hzspan
  have hmapzero : signedFunctional ell sign.1 i z = 0 := by
    have hzker : z ∈ LinearMap.ker (signedFunctional ell sign.1 i) := by
      apply (Submodule.span_le.mpr ?_) hzspan
      intro y hy
      change signedFunctional ell sign.1 i y = 0
      exact hzeroChamber y hy
    exact hzker
  exact hzneq hmapzero

theorem fullChamber_intrinsicInterior_strict
    (P : SphericalPolytope K j) (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ)
    (sign : FullChamberSign P ell) (i : Fin n)
    (hne : ∃ y ∈ P.cone.carrier, signedFunctional ell sign.1 i y ≠ 0)
    {x : RootSpace K}
    (hx : x ∈ intrinsicInterior ℝ (chamberIn P.cone ell sign.1).carrier) :
    0 < signedFunctional ell sign.1 i x := by
  apply linearFunctional_pos_on_intrinsicInterior
    (chamberIn P.cone ell sign.1).carrier (signedFunctional ell sign.1 i)
  · exact (chamberIn P.cone ell sign.1).zero_mem
  · intro y hy
    rw [chamberIn_carrier, arrangementCone_carrier] at hy
    exact hy.2 i
  · exact fullChamber_strict_of_not_zero_on_parent P ell sign i hne
  · exact hx

theorem fullChamber_interiors_disjoint_of_carrier_ne
    (P : SphericalPolytope K j) (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ)
    (sign sign' : FullChamberSign P ell)
    (hne : (fullChamberPolytope P ell sign).carrier ≠
      (fullChamberPolytope P ell sign').carrier) :
    Disjoint (intrinsicInterior ℝ (chamberIn P.cone ell sign.1).carrier)
      (intrinsicInterior ℝ (chamberIn P.cone ell sign'.1).carrier) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  apply hne
  have hzero_diff (i : Fin n) (hi : sign.1 i ≠ sign'.1 i)
      (z : RootSpace K) (hzP : z ∈ P.cone.carrier) :
      signedFunctional ell sign.1 i z = 0 := by
    by_contra hz
    have hspos := fullChamber_intrinsicInterior_strict P ell sign i
      ⟨z, hzP, hz⟩ hx
    have hzne' : signedFunctional ell sign'.1 i z ≠ 0 := by
      rw [signedFunctional_eq_neg_of_sign_ne ell sign.1 sign'.1 i hi]
      exact neg_ne_zero.mpr hz
    have htpos := fullChamber_intrinsicInterior_strict P ell sign' i
      ⟨z, hzP, hzne'⟩ hx'
    rw [signedFunctional_eq_neg_of_sign_ne ell sign.1 sign'.1 i hi] at htpos
    change 0 < -(signedFunctional ell sign.1 i x) at htpos
    linarith
  have hcone : (chamberIn P.cone ell sign.1).carrier =
      (chamberIn P.cone ell sign'.1).carrier := by
    rw [chamberIn_carrier, chamberIn_carrier,
      arrangementCone_carrier, arrangementCone_carrier]
    ext z
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
    apply and_congr_right
    intro hzP
    constructor
    · intro hs i
      by_cases hi : sign.1 i = sign'.1 i
      · rw [← signedFunctional_eq_of_sign_eq ell sign.1 sign'.1 i hi]
        exact hs i
      · rw [signedFunctional_eq_neg_of_sign_ne ell sign.1 sign'.1 i hi,
          LinearMap.neg_apply, hzero_diff i hi z hzP]
        simp
    · intro hs i
      by_cases hi : sign.1 i = sign'.1 i
      · rw [signedFunctional_eq_of_sign_eq ell sign.1 sign'.1 i hi]
        exact hs i
      · have hz := hzero_diff i hi z hzP
        rw [hz]
  ext z
  change (z : RootSpace K) ∈ (chamberIn P.cone ell sign.1).carrier ↔
    (z : RootSpace K) ∈ (chamberIn P.cone ell sign'.1).carrier
  rw [hcone]

theorem arrangementCone_covers (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ)
    (x : RootSpace K) :
    ∃ sign : Fin n → Bool, x ∈ (arrangementCone ell sign).carrier := by
  let sign : Fin n → Bool := fun i => decide (0 ≤ ell i x)
  refine ⟨sign, ?_⟩
  rw [arrangementCone_carrier]
  intro i
  dsimp [signedFunctional, sign]
  by_cases h : 0 ≤ ell i x
  · simp [h]
  · simp [h, le_of_not_ge h]

theorem chamberIn_covers (C : FiniteCone K)
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ) {x : RootSpace K}
    (hx : x ∈ C.carrier) :
    ∃ sign : Fin n → Bool, x ∈ (chamberIn C ell sign).carrier := by
  obtain ⟨sign, hsign⟩ := arrangementCone_covers ell x
  exact ⟨sign, by rw [chamberIn_carrier]; exact ⟨hx, hsign⟩⟩

noncomputable def chamberFaceFunctional
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ) (sign sign' : Fin n → Bool) :
    RootSpace K →ₗ[ℝ] ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => sign i ≠ sign' i),
    signedFunctional ell sign i

theorem chamberFaceFunctional_apply
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ) (sign sign' : Fin n → Bool)
    (x : RootSpace K) :
    chamberFaceFunctional ell sign sign' x =
      ∑ i ∈ Finset.univ.filter (fun i => sign i ≠ sign' i),
        signedFunctional ell sign i x := by
  simp [chamberFaceFunctional]

theorem chamberFaceFunctional_nonneg
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ) (sign sign' : Fin n → Bool)
    {x : RootSpace K} (hx : x ∈ (arrangementCone ell sign).carrier) :
    0 ≤ chamberFaceFunctional ell sign sign' x := by
  rw [arrangementCone_carrier] at hx
  rw [chamberFaceFunctional_apply]
  exact Finset.sum_nonneg fun i hi => hx i

theorem chamberFaceFunctional_eq_zero_iff
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ) (sign sign' : Fin n → Bool)
    {x : RootSpace K} (hx : x ∈ (arrangementCone ell sign).carrier) :
    chamberFaceFunctional ell sign sign' x = 0 ↔
      x ∈ (arrangementCone ell sign').carrier := by
  rw [arrangementCone_carrier] at hx
  rw [chamberFaceFunctional_apply, arrangementCone_carrier]
  constructor
  · intro hzero i
    by_cases heq : sign i = sign' i
    · rw [← signedFunctional_eq_of_sign_eq ell sign sign' i heq]
      exact hx i
    · have hall := (Finset.sum_eq_zero_iff_of_nonneg
          (fun k hk => hx k)).mp hzero
      have hterm : signedFunctional ell sign i x = 0 :=
        hall i (by simp [heq])
      rw [signedFunctional_eq_neg_of_sign_ne ell sign sign' i heq]
      change 0 ≤ -(signedFunctional ell sign i x)
      rw [hterm]
      norm_num
  · intro hx' 
    apply Finset.sum_eq_zero
    intro i hi
    have hne : sign i ≠ sign' i := by simpa using hi
    have hnonneg := hx i
    have hnonpos : signedFunctional ell sign i x ≤ 0 := by
      have := hx' i
      rw [signedFunctional_eq_neg_of_sign_ne ell sign sign' i hne] at this
      simpa using this
    exact le_antisymm hnonpos hnonneg

/-- Any two closed chambers of a central arrangement meet in a common exposed
face.  This is the face-to-face part of Lemma 4.2. -/
theorem arrangementCone_common_exposed_face
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ) (sign sign' : Fin n → Bool) :
    ∃ D : FiniteCone K,
      D.carrier = (arrangementCone ell sign).carrier ∩
          (arrangementCone ell sign').carrier ∧
      D.IsExposedFaceOf (arrangementCone ell sign) ∧
      D.IsExposedFaceOf (arrangementCone ell sign') := by
  let C := arrangementCone ell sign
  let C' := arrangementCone ell sign'
  let f := chamberFaceFunctional ell sign sign'
  let D := C.subcone (C.exposedGeneratorSubset f)
  have hf : ∀ x ∈ C.carrier, 0 ≤ f x := fun x hx =>
    chamberFaceFunctional_nonneg ell sign sign' hx
  have hD : D.carrier = {x | x ∈ C.carrier ∧ f x = 0} :=
    C.subcone_exposedGeneratorSubset_carrier f hf
  refine ⟨D, ?_, ⟨f, hf, hD⟩, ?_⟩
  · rw [hD]
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
    exact and_congr_right fun hx =>
      chamberFaceFunctional_eq_zero_iff ell sign sign' hx
  · let f' := chamberFaceFunctional ell sign' sign
    have hf' : ∀ x ∈ C'.carrier, 0 ≤ f' x := fun x hx =>
      chamberFaceFunctional_nonneg ell sign' sign hx
    refine ⟨f', hf', ?_⟩
    rw [hD]
    ext x
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨hxC, hfx⟩
      have hxC' := (chamberFaceFunctional_eq_zero_iff ell sign sign' hxC).mp hfx
      exact ⟨hxC',
        (chamberFaceFunctional_eq_zero_iff ell sign' sign hxC').mpr hxC⟩
    · rintro ⟨hxC', hfx'⟩
      have hxC := (chamberFaceFunctional_eq_zero_iff ell sign' sign hxC').mp hfx'
      exact ⟨hxC,
        (chamberFaceFunctional_eq_zero_iff ell sign sign' hxC).mpr hxC'⟩

/-- Chambers cut inside the same cone still meet face-to-face. -/
theorem chamberIn_common_exposed_face (C : FiniteCone K)
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ) (sign sign' : Fin n → Bool) :
    ∃ D : FiniteCone K,
      D.carrier = (chamberIn C ell sign).carrier ∩
          (chamberIn C ell sign').carrier ∧
      D.IsExposedFaceOf (chamberIn C ell sign) ∧
      D.IsExposedFaceOf (chamberIn C ell sign') := by
  let A := chamberIn C ell sign
  let A' := chamberIn C ell sign'
  let f := chamberFaceFunctional ell sign sign'
  let D := A.subcone (A.exposedGeneratorSubset f)
  have hf : ∀ x ∈ A.carrier, 0 ≤ f x := by
    intro x hx
    exact chamberFaceFunctional_nonneg ell sign sign'
      ((chamberIn_carrier C ell sign ▸ hx).2)
  have hD : D.carrier = {x | x ∈ A.carrier ∧ f x = 0} :=
    A.subcone_exposedGeneratorSubset_carrier f hf
  have hzero {x : RootSpace K} (hxA : x ∈ A.carrier) :
      f x = 0 ↔ x ∈ A'.carrier := by
    rw [chamberIn_carrier] at hxA ⊢
    constructor
    · intro hz
      exact ⟨hxA.1,
        (chamberFaceFunctional_eq_zero_iff ell sign sign' hxA.2).mp hz⟩
    · rintro ⟨hxC, hxchamber⟩
      exact (chamberFaceFunctional_eq_zero_iff ell sign sign' hxA.2).mpr hxchamber
  refine ⟨D, ?_, ⟨f, hf, hD⟩, ?_⟩
  · rw [hD]
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
    exact and_congr_right fun hx => hzero hx
  · let f' := chamberFaceFunctional ell sign' sign
    have hf' : ∀ x ∈ A'.carrier, 0 ≤ f' x := by
      intro x hx
      exact chamberFaceFunctional_nonneg ell sign' sign
        ((chamberIn_carrier C ell sign' ▸ hx).2)
    have hzero' {x : RootSpace K} (hxA' : x ∈ A'.carrier) :
        f' x = 0 ↔ x ∈ A.carrier := by
      rw [chamberIn_carrier] at hxA' ⊢
      constructor
      · intro hz
        exact ⟨hxA'.1,
          (chamberFaceFunctional_eq_zero_iff ell sign' sign hxA'.2).mp hz⟩
      · rintro ⟨hxC, hxchamber⟩
        exact (chamberFaceFunctional_eq_zero_iff ell sign' sign hxA'.2).mpr hxchamber
    refine ⟨f', hf', ?_⟩
    rw [hD]
    ext x
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨hxA, hfx⟩
      have hxA' := (hzero hxA).mp hfx
      exact ⟨hxA', (hzero' hxA').mpr hxA⟩
    · rintro ⟨hxA', hfx'⟩
      have hxA := (hzero' hxA').mp hfx'
      exact ⟨hxA, (hzero hxA).mpr hxA'⟩

/-! ### The finite arrangement subdivision -/

/-- The distinct extensional carriers of the full-dimensional chambers of
an arrangement inside `P`.  Taking the image in `PolytopeCarrier` removes
duplicate sign choices caused by functionals vanishing on the span of `P`. -/
noncomputable def fullChamberCarrierSet {j : ℕ}
    (P : SphericalPolytope K j)
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ) :
    Finset (PolytopeCarrier K j) := by
  classical
  exact Finset.univ.image fun sign : FullChamberSign P ell ↦
    Quotient.mk (polytopeSetoid K j) (fullChamberPolytope P ell sign)

theorem mem_fullChamberCarrierSet_iff {j : ℕ}
    (P : SphericalPolytope K j)
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ)
    (q : PolytopeCarrier K j) :
    q ∈ fullChamberCarrierSet P ell ↔
      ∃ sign : FullChamberSign P ell,
        Quotient.mk (polytopeSetoid K j) (fullChamberPolytope P ell sign) = q := by
  classical
  simp [fullChamberCarrierSet]

theorem neg_mem_fullChamberCarrierSet {j : ℕ}
    (P : SphericalPolytope K j)
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ)
    (q : PolytopeCarrier K j)
    (hq : q ∈ fullChamberCarrierSet P ell) :
    q.neg ∈ fullChamberCarrierSet P.neg ell := by
  obtain ⟨sign, hs⟩ :=
    (mem_fullChamberCarrierSet_iff P ell q).mp hq
  apply (mem_fullChamberCarrierSet_iff P.neg ell q.neg).mpr
  refine ⟨sign.neg P ell, ?_⟩
  calc
    Quotient.mk (polytopeSetoid K j)
        (fullChamberPolytope P.neg ell (sign.neg P ell)) =
        Quotient.mk (polytopeSetoid K j)
          (fullChamberPolytope P ell sign).neg :=
      Quotient.sound (fullChamberPolytope_neg_carrier P ell sign)
    _ = PolytopeCarrier.neg (Quotient.mk (polytopeSetoid K j)
          (fullChamberPolytope P ell sign)) := rfl
    _ = q.neg := congrArg PolytopeCarrier.neg hs

theorem mem_fullChamberCarrierSet_neg_iff {j : ℕ}
    (P : SphericalPolytope K j)
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ)
    (q : PolytopeCarrier K j) :
    q.neg ∈ fullChamberCarrierSet P.neg ell ↔
      q ∈ fullChamberCarrierSet P ell := by
  constructor
  · intro h
    have := neg_mem_fullChamberCarrierSet P.neg ell q.neg h
    simpa using this
  · exact neg_mem_fullChamberCarrierSet P ell q

abbrev FullChamberCarrierIndex {j : ℕ} (P : SphericalPolytope K j)
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ) :=
  {q // q ∈ fullChamberCarrierSet P ell}

/-- The chambers of a finite central arrangement, restricted to a spherical
polytope and deduplicated extensionally, form an honest face-to-face
subdivision.  This is the constructive content of Lemma 4.2 for one input
polytope. -/
noncomputable def arrangementSubdivision {j : ℕ}
    (P : SphericalPolytope K j)
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ) :
    SphericalSubdivision P := by
  classical
  let I := FullChamberCarrierIndex P ell
  let e := Fintype.equivFin I
  let Q : Fin (Fintype.card I) → SphericalPolytope K j := fun i ↦
    Quotient.out (e.symm i).1
  have source (i : Fin (Fintype.card I)) :
      ∃ sign : FullChamberSign P ell,
        Quotient.mk (polytopeSetoid K j) (fullChamberPolytope P ell sign) =
          (e.symm i).1 :=
    (mem_fullChamberCarrierSet_iff P ell (e.symm i).1).mp (e.symm i).2
  have carrier_source (i : Fin (Fintype.card I)) :
      ∃ sign : FullChamberSign P ell,
        (Q i).carrier = (fullChamberPolytope P ell sign).carrier := by
    obtain ⟨sign, hs⟩ := source i
    refine ⟨sign, ?_⟩
    change (Quotient.out (e.symm i).1).carrier =
      (fullChamberPolytope P ell sign).carrier
    exact Quotient.exact ((Quotient.out_eq (e.symm i).1).trans hs.symm)
  refine
    { pieceCount := Fintype.card I
      piece := Q
      nonempty := ?_
      covers := ?_
      interiors_disjoint := ?_
      common_face := ?_ }
  · have hI : Nonempty I := by
      let sign := Classical.choice (FullChamberSign.nonempty P ell)
      let q : PolytopeCarrier K j :=
        Quotient.mk (polytopeSetoid K j) (fullChamberPolytope P ell sign)
      exact ⟨⟨q, (mem_fullChamberCarrierSet_iff P ell q).mpr ⟨sign, rfl⟩⟩⟩
    exact Fintype.card_pos_iff.mpr hI
  · ext x
    constructor
    · intro hx
      obtain ⟨sign, hxs, hspan⟩ := exists_full_chamber P.cone ell hx
      let fs : FullChamberSign P ell := ⟨sign, hspan⟩
      let q : PolytopeCarrier K j :=
        Quotient.mk (polytopeSetoid K j) (fullChamberPolytope P ell fs)
      have hq : q ∈ fullChamberCarrierSet P ell :=
        (mem_fullChamberCarrierSet_iff P ell q).mpr ⟨fs, rfl⟩
      let a : I := ⟨q, hq⟩
      let i : Fin (Fintype.card I) := e a
      apply Set.mem_iUnion.mpr
      refine ⟨i, ?_⟩
      have hiq : (e.symm i).1 = q := by
        change (e.symm (e a)).1 = q
        simp [a]
      have hcarrier : (Q i).carrier =
          (fullChamberPolytope P ell fs).carrier := by
        change (Quotient.out (e.symm i).1).carrier =
          (fullChamberPolytope P ell fs).carrier
        exact Quotient.exact ((Quotient.out_eq (e.symm i).1).trans hiq)
      rw [hcarrier]
      exact hxs
    · intro hx
      rw [Set.mem_iUnion] at hx
      obtain ⟨i, hxi⟩ := hx
      obtain ⟨sign, hi⟩ := carrier_source i
      apply fullChamberPolytope_carrier_subset P ell sign
      rwa [← hi]
  · intro i k hik
    have hcarrier_ne : (Q i).carrier ≠ (Q k).carrier := by
      intro hcarrier
      have hq : (e.symm i).1 = (e.symm k).1 := by
        rw [← Quotient.out_eq (e.symm i).1, ← Quotient.out_eq (e.symm k).1]
        exact Quotient.sound hcarrier
      have : i = k := by
        apply e.symm.injective
        exact Subtype.ext hq
      exact hik this
    obtain ⟨sign, his⟩ := carrier_source i
    obtain ⟨sign', hks⟩ := carrier_source k
    have hsne : (fullChamberPolytope P ell sign).carrier ≠
        (fullChamberPolytope P ell sign').carrier := by
      intro h
      exact hcarrier_ne (his.trans (h.trans hks.symm))
    have hd := fullChamber_interiors_disjoint_of_carrier_ne P ell sign sign' hsne
    have hiCone : (Q i).cone.carrier =
        (fullChamberPolytope P ell sign).cone.carrier :=
      SphericalPolytope.cone_carrier_eq_of_carrier_eq his
    have hkCone : (Q k).cone.carrier =
        (fullChamberPolytope P ell sign').cone.carrier :=
      SphericalPolytope.cone_carrier_eq_of_carrier_eq hks
    simpa [hiCone, hkCone] using hd
  · intro i k _
    obtain ⟨sign, his⟩ := carrier_source i
    obtain ⟨sign', hks⟩ := carrier_source k
    obtain ⟨D, hD, hDi, hDk⟩ :=
      chamberIn_common_exposed_face P.cone ell sign.1 sign'.1
    have hiCone : (Q i).cone.carrier =
        (fullChamberPolytope P ell sign).cone.carrier :=
      SphericalPolytope.cone_carrier_eq_of_carrier_eq his
    have hkCone : (Q k).cone.carrier =
        (fullChamberPolytope P ell sign').cone.carrier :=
      SphericalPolytope.cone_carrier_eq_of_carrier_eq hks
    refine ⟨D, ?_, ?_, ?_⟩
    · simpa [hiCone, hkCone] using hD
    · rcases hDi with ⟨f, hf, hface⟩
      refine ⟨f, ?_, ?_⟩
      · simpa [hiCone] using hf
      · simpa [hiCone] using hface
    · rcases hDk with ⟨f, hf, hface⟩
      refine ⟨f, ?_, ?_⟩
      · simpa [hkCone] using hf
      · simpa [hkCone] using hface

/-! ### Simultaneous arrangements for a finite family -/

theorem SphericalSubdivision.piece_cone_carrier_subset {j : ℕ}
    {P : SphericalPolytope K j} (S : SphericalSubdivision P)
    (i : Fin S.pieceCount) : (S.piece i).cone.carrier ⊆ P.cone.carrier := by
  intro x hx
  by_cases hx0 : x = 0
  · simpa [hx0] using P.cone.zero_mem
  · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
    let u : RootSphere K := ⟨‖x‖⁻¹ • x, by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ hn]⟩
    have huPiece : u ∈ (S.piece i).carrier := by
      change ‖x‖⁻¹ • x ∈ (S.piece i).cone.carrier
      exact (S.piece i).cone.smul_mem_carrier (inv_nonneg.mpr (norm_nonneg x)) hx
    have huP : u ∈ P.carrier := by
      rw [S.covers]
      exact Set.mem_iUnion.mpr ⟨i, huPiece⟩
    have hs := P.cone.smul_mem_carrier (norm_nonneg x) huP
    convert hs using 1
    rw [smul_smul, mul_inv_cancel₀ hn, one_smul]

theorem SphericalSubdivision.cone_covers {j : ℕ}
    {P : SphericalPolytope K j} (S : SphericalSubdivision P) :
    P.cone.carrier = ⋃ i, (S.piece i).cone.carrier := by
  apply Set.Subset.antisymm
  · intro x hx
    by_cases hx0 : x = 0
    · let i : Fin S.pieceCount := ⟨0, S.nonempty⟩
      exact Set.mem_iUnion.mpr ⟨i, by simpa [hx0] using (S.piece i).cone.zero_mem⟩
    · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
      let u : RootSphere K := ⟨‖x‖⁻¹ • x, by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ hn]⟩
      have huP : u ∈ P.carrier := by
        change ‖x‖⁻¹ • x ∈ P.cone.carrier
        exact P.cone.smul_mem_carrier (inv_nonneg.mpr (norm_nonneg x)) hx
      rw [S.covers] at huP
      obtain ⟨i, hui⟩ := Set.mem_iUnion.mp huP
      apply Set.mem_iUnion.mpr
      refine ⟨i, ?_⟩
      have hs := (S.piece i).cone.smul_mem_carrier (norm_nonneg x) hui
      convert hs using 1
      rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
  · intro x hx
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
    exact S.piece_cone_carrier_subset i hxi

abbrev IndexedFamilyDualIndex {I : Type*} [Fintype I] {j : ℕ}
    (P : I → SphericalPolytope K j) :=
  Bool × (Σ r : I, Fin (P r).cone.dualFamily.count)

noncomputable def indexedFamilyArrangementFunctional
    {I : Type*} [Fintype I] {j : ℕ}
    (P : I → SphericalPolytope K j) :
    Fin (Fintype.card (IndexedFamilyDualIndex P)) → RootSpace K →ₗ[ℝ] ℝ :=
  fun i ↦
    let a := (Fintype.equivFin (IndexedFamilyDualIndex P)).symm i
    if a.1 then (P a.2.1).cone.dualFamily.generator a.2.2
    else -(P a.2.1).cone.dualFamily.generator a.2.2

noncomputable def indexedFamilyArrangementIndex
    {I : Type*} [Fintype I] {j : ℕ}
    (P : I → SphericalPolytope K j) (b : Bool)
    (r : I) (s : Fin (P r).cone.dualFamily.count) :
    Fin (Fintype.card (IndexedFamilyDualIndex P)) :=
  Fintype.equivFin (IndexedFamilyDualIndex P) ⟨b, r, s⟩

@[simp] theorem indexedFamilyArrangementFunctional_index_true
    {I : Type*} [Fintype I] {j : ℕ}
    (P : I → SphericalPolytope K j) (r : I)
    (s : Fin (P r).cone.dualFamily.count) :
    indexedFamilyArrangementFunctional P
        (indexedFamilyArrangementIndex P true r s) =
      (P r).cone.dualFamily.generator s := by
  unfold indexedFamilyArrangementFunctional indexedFamilyArrangementIndex
  rw [Equiv.symm_apply_apply]
  rfl

/-- Indices for both signs of every supporting functional in the constructive
finite half-space presentations of a finite family of polytopes. -/
abbrev FamilyDualIndex {m j : ℕ} (P : Fin m → SphericalPolytope K j) :=
  Bool × (Σ r : Fin m, Fin (P r).cone.dualFamily.count)

/-- One central arrangement containing every supporting hyperplane used by
every member of the family.  Both signs are included explicitly, which makes
the list closed under negation. -/
noncomputable def familyArrangementFunctional {m j : ℕ}
    (P : Fin m → SphericalPolytope K j) :
    Fin (Fintype.card (FamilyDualIndex P)) → RootSpace K →ₗ[ℝ] ℝ :=
  fun i ↦
    let a := (Fintype.equivFin (FamilyDualIndex P)).symm i
    if a.1 then (P a.2.1).cone.dualFamily.generator a.2.2
    else -(P a.2.1).cone.dualFamily.generator a.2.2

noncomputable def familyArrangementIndex {m j : ℕ}
    (P : Fin m → SphericalPolytope K j) (b : Bool)
    (r : Fin m) (s : Fin (P r).cone.dualFamily.count) :
    Fin (Fintype.card (FamilyDualIndex P)) :=
  Fintype.equivFin (FamilyDualIndex P) ⟨b, r, s⟩

@[simp] theorem familyArrangementFunctional_index_true {m j : ℕ}
    (P : Fin m → SphericalPolytope K j) (r : Fin m)
    (s : Fin (P r).cone.dualFamily.count) :
    familyArrangementFunctional P (familyArrangementIndex P true r s) =
      (P r).cone.dualFamily.generator s := by
  unfold familyArrangementFunctional familyArrangementIndex
  rw [Equiv.symm_apply_apply]
  rfl

@[simp] theorem familyArrangementFunctional_index_false {m j : ℕ}
    (P : Fin m → SphericalPolytope K j) (r : Fin m)
    (s : Fin (P r).cone.dualFamily.count) :
    familyArrangementFunctional P (familyArrangementIndex P false r s) =
      -(P r).cone.dualFamily.generator s := by
  unfold familyArrangementFunctional familyArrangementIndex
  rw [Equiv.symm_apply_apply]
  rfl

/-- Every member of a finite family acquires a subdivision from the same
global central arrangement. -/
noncomputable def familyArrangementSubdivision {m j : ℕ}
    (P : Fin m → SphericalPolytope K j) (r : Fin m) :
    SphericalSubdivision (P r) :=
  arrangementSubdivision (P r) (familyArrangementFunctional P)

/-- Membership in a family member is exactly the conjunction of the
distinguished positive inequalities occurring in the global arrangement. -/
theorem family_member_carrier_iff {m j : ℕ}
    (P : Fin m → SphericalPolytope K j) (r : Fin m)
    (x : RootSpace K) :
    x ∈ (P r).cone.carrier ↔
      ∀ s : Fin (P r).cone.dualFamily.count,
        0 ≤ familyArrangementFunctional P
          (familyArrangementIndex P true r s) x := by
  rw [(P r).cone.carrier_eq_dualFamily_halfspaces (P r).pointed]
  simp

/-- An arrangement contains a finite cone's supporting presentation when
every functional in the constructive dual generating family occurs among
its hyperplanes. -/
def ArrangementContainsDuals {j : ℕ} (R : SphericalPolytope K j)
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ) : Prop :=
  ∀ s : Fin R.cone.dualFamily.count, ∃ t : Fin n,
    ell t = R.cone.dualFamily.generator s

theorem indexedFamilyArrangement_contains_duals
    {I : Type*} [Fintype I] {j : ℕ}
    (P : I → SphericalPolytope K j) (r : I) :
    ArrangementContainsDuals (P r) (indexedFamilyArrangementFunctional P) := by
  intro s
  exact ⟨indexedFamilyArrangementIndex P true r s,
    indexedFamilyArrangementFunctional_index_true P r s⟩

theorem familyArrangement_contains_duals {m j : ℕ}
    (P : Fin m → SphericalPolytope K j) (r : Fin m) :
    ArrangementContainsDuals (P r) (familyArrangementFunctional P) := by
  intro s
  exact ⟨familyArrangementIndex P true r s,
    familyArrangementFunctional_index_true P r s⟩

/-- If an arrangement contains all supporting hyperplanes of `R`, then
membership of one intrinsic-interior point of a full chamber in `R`
propagates to the entire chamber.  On a chamber every supporting functional
has a fixed sign; a wrongly oriented sign must vanish on the whole parent
span. -/
theorem fullChamber_subset_of_interior_mem {j : ℕ}
    (P R : SphericalPolytope K j)
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ)
    (hdual : ArrangementContainsDuals R ell)
    (sign : FullChamberSign P ell) {x : RootSpace K}
    (hx : x ∈ intrinsicInterior ℝ
      (fullChamberPolytope P ell sign).cone.carrier)
    (hxR : x ∈ R.cone.carrier) :
    (fullChamberPolytope P ell sign).cone.carrier ⊆ R.cone.carrier := by
  intro y hy
  rw [R.cone.carrier_eq_dualFamily_halfspaces R.pointed]
  intro s
  obtain ⟨t, ht⟩ := hdual s
  have htH (z : RootSpace K)
      (hz : z ∈ (fullChamberPolytope P ell sign).cone.carrier) :
      0 ≤ signedFunctional ell sign.1 t z := by
    change z ∈ (chamberIn P.cone ell sign.1).carrier at hz
    rw [chamberIn_carrier, arrangementCone_carrier] at hz
    exact hz.2 t
  have halpha_x : 0 ≤ R.cone.dualFamily.generator s x := by
    rw [R.cone.carrier_eq_dualFamily_halfspaces R.pointed] at hxR
    exact hxR s
  by_cases hsign : sign.1 t = true
  · have := htH y hy
    simpa [signedFunctional, hsign, ht] using this
  · have hsigned_x : signedFunctional ell sign.1 t x = 0 := by
      have hneg : 0 ≤ -(R.cone.dualFamily.generator s x) := by
        simpa [signedFunctional, hsign, ht] using htH x
          (intrinsicInterior_subset hx)
      have hz : R.cone.dualFamily.generator s x = 0 :=
        le_antisymm (by linarith) halpha_x
      simp [signedFunctional, hsign, ht, hz]
    have hvanish : ∀ z ∈ P.cone.carrier,
        signedFunctional ell sign.1 t z = 0 := by
      by_contra h
      push_neg at h
      obtain ⟨z, hzP, hz⟩ := h
      have hstrict := fullChamber_intrinsicInterior_strict P ell sign t
        ⟨z, hzP, hz⟩ hx
      linarith
    have hyP : y ∈ P.cone.carrier := by
      change y ∈ (chamberIn P.cone ell sign.1).carrier at hy
      rw [chamberIn_carrier] at hy
      exact hy.1
    have hz := hvanish y hyP
    have hz' : R.cone.dualFamily.generator s y = 0 := by
      simpa [signedFunctional, hsign, ht] using congrArg Neg.neg hz
    exact hz'.ge

theorem fullChamber_subdivision_piece_exists_unique {j : ℕ}
    (P R : SphericalPolytope K j) (S : SphericalSubdivision R)
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ)
    (hdual : ∀ i, ArrangementContainsDuals (S.piece i) ell)
    (sign : FullChamberSign P ell)
    (hR : (fullChamberPolytope P ell sign).cone.carrier ⊆ R.cone.carrier) :
    ∃! i : Fin S.pieceCount,
      (fullChamberPolytope P ell sign).cone.carrier ⊆
        (S.piece i).cone.carrier := by
  let H := (fullChamberPolytope P ell sign).cone
  letI : Nonempty H.NonzeroGenerator := by
    obtain ⟨a, ha⟩ := (fullChamberPolytope P ell sign).nontrivial
    exact ⟨⟨a, ha⟩⟩
  obtain ⟨x, hx⟩ :=
    (intrinsicInterior_nonempty H.convex_carrier).mpr ⟨0, H.zero_mem⟩
  have hxH : x ∈ H.carrier := intrinsicInterior_subset hx
  have hxR : x ∈ R.cone.carrier := hR hxH
  rw [S.cone_covers] at hxR
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hxR
  have hi : H.carrier ⊆ (S.piece i).cone.carrier :=
    fullChamber_subset_of_interior_mem P (S.piece i) ell (hdual i) sign hx hxi
  refine ⟨i, hi, ?_⟩
  intro k hk
  by_contra hik
  have hspanH : Submodule.span ℝ H.carrier =
      Submodule.span ℝ P.cone.carrier := sign.2
  have hspanPR : Submodule.span ℝ P.cone.carrier =
      Submodule.span ℝ R.cone.carrier := by
    apply le_antisymm
    · have hle : Submodule.span ℝ H.carrier ≤
          Submodule.span ℝ R.cone.carrier := Submodule.span_mono hR
      simpa [hspanH] using hle
    · have hfP : Module.finrank ℝ (Submodule.span ℝ P.cone.carrier) = j + 1 := by
        rw [P.cone.span_carrier, P.dimension]
      have hfR : Module.finrank ℝ (Submodule.span ℝ R.cone.carrier) = j + 1 := by
        rw [R.cone.span_carrier, R.dimension]
      have hle : Submodule.span ℝ P.cone.carrier ≤
          Submodule.span ℝ R.cone.carrier := by
        rw [← hspanH]
        exact Submodule.span_mono hR
      exact (Submodule.eq_of_le_of_finrank_le hle
        (hfR.trans hfP.symm).le).ge
  have hspanPiece (a : Fin S.pieceCount) :
      Submodule.span ℝ (S.piece a).cone.carrier =
        Submodule.span ℝ R.cone.carrier := by
    apply le_antisymm
    · exact Submodule.span_mono (S.piece_cone_carrier_subset a)
    · have hfA : Module.finrank ℝ
          (Submodule.span ℝ (S.piece a).cone.carrier) = j + 1 := by
        rw [(S.piece a).cone.span_carrier, (S.piece a).dimension]
      have hfR : Module.finrank ℝ
          (Submodule.span ℝ R.cone.carrier) = j + 1 := by
        rw [R.cone.span_carrier, R.dimension]
      exact (Submodule.eq_of_le_of_finrank_le
        (Submodule.span_mono (S.piece_cone_carrier_subset a))
        (hfR.trans hfA.symm).le).ge
  have hxi' : x ∈ intrinsicInterior ℝ (S.piece i).cone.carrier :=
    intrinsicInterior_mono_of_span_eq H.zero_mem (S.piece i).cone.zero_mem hi
      (hspanH.trans (hspanPR.trans (hspanPiece i).symm)) hx
  have hxk' : x ∈ intrinsicInterior ℝ (S.piece k).cone.carrier :=
    intrinsicInterior_mono_of_span_eq H.zero_mem (S.piece k).cone.zero_mem hk
      (hspanH.trans (hspanPR.trans (hspanPiece k).symm)) hx
  exact (Set.disjoint_left.mp (S.interiors_disjoint i k (Ne.symm hik)) hxi') hxk'

/-! ### Coefficients on a common arrangement -/

/-- The coefficient detected by a fixed full-dimensional refinement chamber:
sum the coefficients of precisely those polytopes which contain it. -/
noncomputable def chamberCoefficient {j : ℕ}
    (H : SphericalPolytope K j) :
    PolytopeCarrier.FreePolyChain K j →ₗ[F₂] F₂ := by
  classical
  exact Finsupp.lift F₂ F₂ (PolytopeCarrier K j) fun Q ↦
    if H.cone.carrier ⊆ Q.representative.cone.carrier then 1 else 0

@[simp] theorem chamberCoefficient_single {j : ℕ}
    (H : SphericalPolytope K j) (Q : PolytopeCarrier K j) (a : F₂) :
    chamberCoefficient H (Finsupp.single Q a) =
      @ite F₂ (H.cone.carrier ⊆ Q.representative.cone.carrier)
        (Classical.propDecidable _) a 0 := by
  classical
  by_cases h : H.cone.carrier ⊆ Q.representative.cone.carrier <;>
    simp [chamberCoefficient, h]

theorem chamberCoefficient_single_mk {j : ℕ}
    (H R : SphericalPolytope K j) (a : F₂) :
    chamberCoefficient H
        (Finsupp.single (Quotient.mk (polytopeSetoid K j) R) a) =
      @ite F₂ (H.cone.carrier ⊆ R.cone.carrier)
        (Classical.propDecidable _) a 0 := by
  classical
  rw [chamberCoefficient_single]
  have hrep : (Quotient.out (Quotient.mk (polytopeSetoid K j) R)).carrier =
      R.carrier := PolytopeCarrier.representative_carrier_mk R
  have hcone := SphericalPolytope.cone_carrier_eq_of_carrier_eq hrep
  simp only [PolytopeCarrier.representative]
  have hiff : (H.cone.carrier ⊆
      (Quotient.out (Quotient.mk (polytopeSetoid K j) R)).cone.carrier) ↔
      H.cone.carrier ⊆ R.cone.carrier := by rw [hcone]
  by_cases h : H.cone.carrier ⊆ R.cone.carrier <;> simp [hiff, h]

/-- Every subdivision relation has zero coefficient on a common-arrangement
chamber, provided the arrangement contains the dual presentations of all
pieces.  This is the local parity statement at the heart of Lemma 4.4. -/
theorem chamberCoefficient_relationVector {j : ℕ}
    (P R : SphericalPolytope K j) (S : SphericalSubdivision R)
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ)
    (hdual : ∀ i, ArrangementContainsDuals (S.piece i) ell)
    (sign : FullChamberSign P ell) :
    chamberCoefficient (fullChamberPolytope P ell sign) S.relationVector = 0 := by
  classical
  rw [SphericalSubdivision.relationVector, map_add, map_sum,
    chamberCoefficient_single_mk]
  simp_rw [chamberCoefficient_single_mk]
  let H := fullChamberPolytope P ell sign
  by_cases hR : H.cone.carrier ⊆ R.cone.carrier
  · obtain ⟨i, hi, huniq⟩ :=
      fullChamber_subdivision_piece_exists_unique P R S ell hdual sign hR
    have hiff (k : Fin S.pieceCount) :
        H.cone.carrier ⊆ (S.piece k).cone.carrier ↔ k = i := by
      constructor
      · exact fun hk ↦ huniq k hk
      · rintro rfl
        exact hi
    change (if H.cone.carrier ⊆ R.cone.carrier then 1 else 0) +
        ∑ k, (if H.cone.carrier ⊆ (S.piece k).cone.carrier then 1 else 0) = 0
    rw [if_pos hR]
    have hsum : (∑ k, (if H.cone.carrier ⊆
        (S.piece k).cone.carrier then 1 else 0 : F₂)) = 1 := by
      rw [Finset.sum_eq_single i]
      · exact if_pos hi
      · intro b _ hbi
        rw [if_neg (fun hb ↦ hbi (hiff b |>.mp hb))]
      · simp
    rw [hsum]
    decide
  · have hnone (i : Fin S.pieceCount) :
        ¬ H.cone.carrier ⊆ (S.piece i).cone.carrier := by
      intro hi
      exact hR (hi.trans (S.piece_cone_carrier_subset i))
    change (if H.cone.carrier ⊆ R.cone.carrier then 1 else 0) +
        ∑ i, (if H.cone.carrier ⊆ (S.piece i).cone.carrier then 1 else 0) = 0
    rw [if_neg hR]
    simp only [zero_add]
    apply Finset.sum_eq_zero
    intro i _
    exact if_neg (hnone i)

theorem neg_cone_carrier_subset_neg_iff {j : ℕ}
    (H R : SphericalPolytope K j) :
    H.cone.carrier ⊆ R.neg.cone.carrier ↔
      H.neg.cone.carrier ⊆ R.cone.carrier := by
  constructor
  · intro h x hx
    have hnx : -x ∈ H.cone.carrier := (H.cone.mem_neg_iff x).mp hx
    have := h hnx
    have := (R.cone.mem_neg_iff (-x)).mp this
    simpa using this
  · intro h x hx
    apply (R.cone.mem_neg_iff x).mpr
    apply h
    exact (H.cone.mem_neg_iff (-x)).mpr (by simpa using hx)

theorem chamberCoefficient_antipode {j : ℕ}
    (H : SphericalPolytope K j) (z : PolytopeCarrier.FreePolyChain K j) :
    chamberCoefficient H (PolytopeCarrier.antipodeLinear K j z) =
      chamberCoefficient H.neg z := by
  classical
  induction z using Finsupp.induction with
  | zero => simp
  | @single_add Q a z hQ ha ih =>
      rw [map_add, map_add, map_add, ih]
      congr 1
      induction Q using Quotient.inductionOn with
      | _ R =>
          rw [show PolytopeCarrier.antipodeLinear K j
              (Finsupp.single (Quotient.mk (polytopeSetoid K j) R) a) =
              Finsupp.single
                (Quotient.mk (polytopeSetoid K j) R.neg) a by
            simp [PolytopeCarrier.antipodeLinear, Finsupp.lmapDomain_apply,
              Finsupp.mapDomain_single, PolytopeCarrier.neg]]
          rw [chamberCoefficient_single_mk, chamberCoefficient_single_mk,
            neg_cone_carrier_subset_neg_iff]

theorem chamberCoefficient_antipodal_relationVector {j : ℕ}
    (P R : SphericalPolytope K j) (S : SphericalSubdivision R)
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ)
    (hdual : ∀ i, ArrangementContainsDuals (S.piece i) ell)
    (sign : FullChamberSign P ell) :
    chamberCoefficient (fullChamberPolytope P ell sign)
        (PolytopeCarrier.antipodeLinear K j S.relationVector) = 0 := by
  classical
  rw [chamberCoefficient_antipode]
  have hcarrier := fullChamberPolytope_neg_carrier P ell sign
  -- Replace the chosen antipodal presentation extensionally, then apply the
  -- already proved relation parity to the opposite chamber.
  have heq : chamberCoefficient
      (fullChamberPolytope P ell sign).neg =
      chamberCoefficient (fullChamberPolytope P.neg ell (sign.neg P ell)) := by
    have hc := SphericalPolytope.cone_carrier_eq_of_carrier_eq hcarrier
    unfold chamberCoefficient
    congr 1
    funext Q
    rw [hc]
  change chamberCoefficient (fullChamberPolytope P ell sign).neg
    S.relationVector = 0
  rw [heq]
  exact chamberCoefficient_relationVector P.neg R S ell hdual (sign.neg P ell)

theorem chamberCoefficient_subdivisionRelationLinear {j : ℕ}
    (P : SphericalPolytope K j)
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ)
    (sign : FullChamberSign P ell)
    (c : SubdivisionRelationIndex K j →₀ F₂)
    (hdual : ∀ r ∈ c.support, ∀ i,
      ArrangementContainsDuals (r.subdivision.piece i) ell) :
    chamberCoefficient (fullChamberPolytope P ell sign)
        (subdivisionRelationLinear K j c) = 0 := by
  classical
  rw [subdivisionRelationLinear, Finsupp.linearCombination_apply,
    Finsupp.sum, map_sum]
  apply Finset.sum_eq_zero
  intro r hr
  rw [map_smul]
  cases h : r.antipodal
  · simp only [SubdivisionRelationIndex.vector, h, Bool.false_eq_true,
      ↓reduceIte, smul_eq_mul]
    rw [chamberCoefficient_relationVector P r.polytope r.subdivision ell
      (hdual r hr) sign, mul_zero]
  · simp only [SubdivisionRelationIndex.vector, h, ↓reduceIte, smul_eq_mul]
    rw [chamberCoefficient_antipodal_relationVector P r.polytope
      r.subdivision ell (hdual r hr) sign, mul_zero]

/-- Replace each free polytope generator by the sum of the full-dimensional
chambers in its arrangement subdivision. -/
noncomputable def arrangementRefinementFree {j : ℕ}
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ) :
    PolytopeCarrier.FreePolyChain K j →ₗ[F₂]
      PolytopeCarrier.FreePolyChain K j :=
  Finsupp.lift (PolytopeCarrier.FreePolyChain K j) F₂
    (PolytopeCarrier K j) fun Q ↦
      ∑ i, Finsupp.single
        (Quotient.mk (polytopeSetoid K j)
          ((arrangementSubdivision Q.representative ell).piece i)) 1

theorem arrangementRefinementFree_single {j : ℕ}
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ)
    (Q : PolytopeCarrier K j) (a : F₂) :
    arrangementRefinementFree ell (Finsupp.single Q a) =
      a • ∑ i, Finsupp.single
        (Quotient.mk (polytopeSetoid K j)
          ((arrangementSubdivision Q.representative ell).piece i)) 1 := by
  simp [arrangementRefinementFree]

theorem arrangementRefinementFree_mk_eq {j : ℕ}
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ)
    (z : PolytopeCarrier.FreePolyChain K j) :
    Submodule.Quotient.mk (arrangementRefinementFree ell z) =
      (Submodule.Quotient.mk z : PolyChain K j) := by
  classical
  induction z using Finsupp.induction with
  | zero => simp
  | @single_add Q a z hQ ha ih =>
      change (subdivisionSubmodule K j).mkQ
          (arrangementRefinementFree ell (Finsupp.single Q a + z)) = _
      rw [map_add]
      change (subdivisionSubmodule K j).mkQ
          (arrangementRefinementFree ell (Finsupp.single Q a)) +
        (subdivisionSubmodule K j).mkQ (arrangementRefinementFree ell z) =
        (subdivisionSubmodule K j).mkQ (Finsupp.single Q a) +
          (subdivisionSubmodule K j).mkQ z
      have hsingle : (subdivisionSubmodule K j).mkQ
          (arrangementRefinementFree ell (Finsupp.single Q a)) =
          (subdivisionSubmodule K j).mkQ (Finsupp.single Q a) := by
        rw [arrangementRefinementFree_single, map_smul, map_sum]
        have hsub := subdivision_relation
          (arrangementSubdivision Q.representative ell)
        change _ = Submodule.Quotient.mk (Finsupp.single Q a)
        have hscalar : Finsupp.single Q a =
            a • (Finsupp.single Q 1 : PolytopeCarrier.FreePolyChain K j) := by
          ext q
          by_cases hq : q = Q <;> simp [hq]
        have hclass : Submodule.Quotient.mk
            (Finsupp.single Q 1 : PolytopeCarrier.FreePolyChain K j) =
            polytopeClass Q.representative := by
          unfold polytopeClass
          congr 2
          exact (Quotient.out_eq Q).symm
        calc
          _ = a • ∑ i, polytopeClass
                ((arrangementSubdivision Q.representative ell).piece i) := rfl
          _ = a • polytopeClass Q.representative :=
            congrArg (fun v ↦ a • v) hsub.symm
          _ = a • Submodule.Quotient.mk
                (Finsupp.single Q 1 : PolytopeCarrier.FreePolyChain K j) :=
            congrArg (fun v ↦ a • v) hclass.symm
          _ = Submodule.Quotient.mk
                (a • (Finsupp.single Q 1 :
                  PolytopeCarrier.FreePolyChain K j)) := by
            change a • (subdivisionSubmodule K j).mkQ
                (Finsupp.single Q 1) =
              (subdivisionSubmodule K j).mkQ (a • Finsupp.single Q 1)
            exact (map_smul ((subdivisionSubmodule K j).mkQ) a
              (Finsupp.single Q 1)).symm
          _ = Submodule.Quotient.mk (Finsupp.single Q a) :=
            congrArg Submodule.Quotient.mk hscalar.symm
      exact congrArg₂ (· + ·) hsingle ih

theorem fullChamberCarrier_mem_iff_subset {j : ℕ}
    (P R : SphericalPolytope K j)
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ)
    (hdualP : ArrangementContainsDuals P ell)
    (hdualR : ArrangementContainsDuals R ell)
    (sign : FullChamberSign P ell) :
    Quotient.mk (polytopeSetoid K j) (fullChamberPolytope P ell sign) ∈
        fullChamberCarrierSet R ell ↔
      (fullChamberPolytope P ell sign).cone.carrier ⊆ R.cone.carrier := by
  classical
  constructor
  · intro h
    obtain ⟨signR, heq⟩ :=
      (mem_fullChamberCarrierSet_iff R ell _).mp h
    have hsphere := Quotient.exact heq.symm
    have hcone := SphericalPolytope.cone_carrier_eq_of_carrier_eq hsphere
    rw [hcone]
    intro x hx
    change x ∈ (chamberIn R.cone ell signR.1).carrier at hx
    rw [chamberIn_carrier] at hx
    exact hx.1
  · intro hsub
    let H := (fullChamberPolytope P ell sign).cone
    have hHchamber : H.carrier = (chamberIn P.cone ell sign.1).carrier := rfl
    have hH_to_Rchamber : H.carrier ⊆
        (chamberIn R.cone ell sign.1).carrier := by
      intro x hx
      rw [chamberIn_carrier]
      refine ⟨hsub hx, ?_⟩
      change x ∈ (chamberIn P.cone ell sign.1).carrier at hx
      rw [chamberIn_carrier] at hx
      exact hx.2
    have hspanPR : Submodule.span ℝ P.cone.carrier =
        Submodule.span ℝ R.cone.carrier := by
      have hle : Submodule.span ℝ P.cone.carrier ≤
          Submodule.span ℝ R.cone.carrier := by
        rw [← sign.2]
        exact Submodule.span_mono hsub
      exact Submodule.eq_of_le_of_finrank_le hle (by
        rw [P.cone.span_carrier, R.cone.span_carrier, P.dimension, R.dimension])
    have hspanRchamber : Submodule.span ℝ
        (chamberIn R.cone ell sign.1).carrier =
        Submodule.span ℝ R.cone.carrier := by
      apply le_antisymm
      · apply Submodule.span_mono
        intro x hx
        rw [chamberIn_carrier] at hx
        exact hx.1
      · have hle : Submodule.span ℝ H.carrier ≤
            Submodule.span ℝ (chamberIn R.cone ell sign.1).carrier :=
          Submodule.span_mono hH_to_Rchamber
        have hp_le : Submodule.span ℝ P.cone.carrier ≤
            Submodule.span ℝ (chamberIn R.cone ell sign.1).carrier := by
          calc
            Submodule.span ℝ P.cone.carrier =
                Submodule.span ℝ H.carrier := sign.2.symm
            _ ≤ Submodule.span ℝ
                (chamberIn R.cone ell sign.1).carrier := hle
        rw [← hspanPR]
        exact hp_le
    let signR : FullChamberSign R ell := ⟨sign.1, hspanRchamber⟩
    letI : Nonempty H.NonzeroGenerator := by
      obtain ⟨a, ha⟩ := (fullChamberPolytope P ell sign).nontrivial
      exact ⟨⟨a, ha⟩⟩
    obtain ⟨x, hx⟩ :=
      (intrinsicInterior_nonempty H.convex_carrier).mpr ⟨0, H.zero_mem⟩
    have hxRint : x ∈ intrinsicInterior ℝ
        (fullChamberPolytope R ell signR).cone.carrier := by
      apply intrinsicInterior_mono_of_span_eq H.zero_mem
        (fullChamberPolytope R ell signR).cone.zero_mem hH_to_Rchamber
      · calc
          Submodule.span ℝ H.carrier =
              Submodule.span ℝ P.cone.carrier := sign.2
          _ = Submodule.span ℝ R.cone.carrier := hspanPR
          _ = Submodule.span ℝ
              (fullChamberPolytope R ell signR).cone.carrier :=
            hspanRchamber.symm
      · exact hx
    have hxP : x ∈ P.cone.carrier := by
      have hxHmem : x ∈ H.carrier := intrinsicInterior_subset hx
      change x ∈ (chamberIn P.cone ell sign.1).carrier at hxHmem
      rw [chamberIn_carrier] at hxHmem
      exact hxHmem.1
    have hR_to_P : (fullChamberPolytope R ell signR).cone.carrier ⊆
        P.cone.carrier :=
      fullChamber_subset_of_interior_mem R P ell hdualP signR hxRint hxP
    have hR_to_H : (fullChamberPolytope R ell signR).cone.carrier ⊆
        H.carrier := by
      intro y hy
      have hy' : y ∈ (chamberIn R.cone ell sign.1).carrier := by
        exact hy
      rw [chamberIn_carrier] at hy'
      rw [hHchamber, chamberIn_carrier]
      exact ⟨hR_to_P hy, hy'.2⟩
    apply (mem_fullChamberCarrierSet_iff R ell _).mpr
    refine ⟨signR, Quotient.sound ?_⟩
    ext u
    exact ⟨fun hu ↦ hR_to_H hu, fun hu ↦ hH_to_Rchamber hu⟩

theorem arrangementSubdivision_pieceCarriers {j : ℕ}
    (R : SphericalPolytope K j)
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ) :
    @Finset.image _ _ (Classical.decEq _) (fun i ↦
      Quotient.mk (polytopeSetoid K j) ((arrangementSubdivision R ell).piece i))
      Finset.univ =
      fullChamberCarrierSet R ell := by
  classical
  letI : DecidableEq (PolytopeCarrier K j) := Classical.decEq _
  let I := FullChamberCarrierIndex R ell
  let e := Fintype.equivFin I
  ext q
  constructor
  · intro hq
    obtain ⟨i, hi, hqi⟩ := Finset.mem_image.mp hq
    have hout : Quotient.mk (polytopeSetoid K j)
        (Quotient.out (e.symm i).1) = (e.symm i).1 :=
      Quotient.out_eq (e.symm i).1
    have hpiece : (arrangementSubdivision R ell).piece i =
        Quotient.out (e.symm i).1 := rfl
    have : q = (e.symm i).1 := by
      calc
        q = Quotient.mk (polytopeSetoid K j)
            ((arrangementSubdivision R ell).piece i) := hqi.symm
        _ = Quotient.mk (polytopeSetoid K j)
            (Quotient.out (e.symm i).1) :=
          congrArg (Quotient.mk (polytopeSetoid K j)) hpiece
        _ = (e.symm i).1 := hout
    rw [this]
    exact (e.symm i).2
  · intro hq
    let a : I := ⟨q, hq⟩
    let i : Fin (Fintype.card I) := e a
    apply Finset.mem_image.mpr
    refine ⟨i, Finset.mem_univ i, ?_⟩
    have hpiece : (arrangementSubdivision R ell).piece i =
        Quotient.out (e.symm i).1 := rfl
    rw [hpiece, Quotient.out_eq]
    change (e.symm (e a)).1 = q
    simp [a]

/-- Evaluation commutes with a finite sum of finitely supported functions.
This explicit coercion lemma avoids fragile rewriting through `Finsupp`'s
function coercion. -/
theorem finsupp_fintype_sum_apply {ι α M : Type*}
    [Fintype ι] [DecidableEq α] [AddCommMonoid M]
    (f : ι → α →₀ M) (a : α) :
    (∑ i, f i) a = ∑ i, f i a := by
  calc
    (∑ i, f i) a = (∑ i, (f i : α → M)) a :=
      congrFun (Finsupp.coe_finset_sum Finset.univ f) a
    _ = ∑ i, f i a :=
      Fintype.sum_apply a (fun i ↦ (f i : α → M))

theorem arrangementRefinementFree_apply_fullChamber {j : ℕ}
    (P : SphericalPolytope K j)
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ)
    (hdualP : ArrangementContainsDuals P ell)
    (sign : FullChamberSign P ell)
    (z : PolytopeCarrier.FreePolyChain K j)
    (hdual : ∀ Q ∈ z.support,
      ArrangementContainsDuals Q.representative ell) :
    arrangementRefinementFree ell z
        (Quotient.mk (polytopeSetoid K j)
          (fullChamberPolytope P ell sign)) =
      chamberCoefficient (fullChamberPolytope P ell sign) z := by
  classical
  letI : DecidableEq (PolytopeCarrier K j) := Classical.decEq _
  induction z using Finsupp.induction with
  | zero => simp
  | @single_add Q a z hQ ha ih =>
      rw [map_add, Finsupp.add_apply, map_add]
      have hzQ : z Q = 0 := by
        simpa [Finsupp.mem_support_iff] using hQ
      have hQmem : Q ∈ (Finsupp.single Q a + z).support := by
        simp [Finsupp.mem_support_iff, hzQ, ha]
      have hdualQ := hdual Q hQmem
      have hdualZ : ∀ R ∈ z.support,
          ArrangementContainsDuals R.representative ell := by
        intro R hR
        apply hdual R
        simp only [Finsupp.mem_support_iff]
        by_cases hRQ : R = Q
        · subst R
          exact (hQ hR).elim
        · simp [hRQ, Finsupp.mem_support_iff.mp hR]
      rw [ih hdualZ, arrangementRefinementFree_single,
        Finsupp.smul_apply,
        chamberCoefficient_single]
      let H := fullChamberPolytope P ell sign
      let qH : PolytopeCarrier K j := Quotient.mk (polytopeSetoid K j) H
      let chamberSum : F₂ := (∑ i, Finsupp.single
        (Quotient.mk (polytopeSetoid K j)
          ((arrangementSubdivision Q.representative ell).piece i)) 1) qH
      have himage := arrangementSubdivision_pieceCarriers Q.representative ell
      have hsum : chamberSum =
          if qH ∈ fullChamberCarrierSet Q.representative ell then 1 else 0 := by
        dsimp only [chamberSum]
        rw [finsupp_fintype_sum_apply]
        rw [← himage]
        split
        next hqmem =>
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hqmem
          rw [Finset.sum_eq_single i]
          · simp [hi]
          · intro b _ hbi
            simp only [Finsupp.single_apply]
            rw [if_neg]
            intro hb
            have hinj : Function.Injective (fun k ↦
                Quotient.mk (polytopeSetoid K j)
                  ((arrangementSubdivision Q.representative ell).piece k)) := by
              intro u v huv
              let I := FullChamberCarrierIndex Q.representative ell
              let e := Fintype.equivFin I
              change Quotient.mk (polytopeSetoid K j)
                  (Quotient.out (e.symm u).1) =
                Quotient.mk (polytopeSetoid K j)
                  (Quotient.out (e.symm v).1) at huv
              rw [Quotient.out_eq, Quotient.out_eq] at huv
              exact e.symm.injective (Subtype.ext huv)
            exact hbi (hinj (hb.trans hi.symm))
          · simp
        next hqmem =>
          apply Finset.sum_eq_zero
          intro i _
          simp only [Finsupp.single_apply]
          rw [if_neg]
          intro hi
          apply hqmem
          exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
      have hmem := fullChamberCarrier_mem_iff_subset P Q.representative ell
        hdualP hdualQ sign
      change a • chamberSum + chamberCoefficient H z =
        (if H.cone.carrier ⊆ Q.representative.cone.carrier then a else 0) +
          chamberCoefficient H z
      rw [hsum]
      by_cases hs : H.cone.carrier ⊆ Q.representative.cone.carrier
      · have hm : qH ∈ fullChamberCarrierSet Q.representative ell :=
          hmem.mpr hs
        simp [hm, hs]
      · have hm : qH ∉ fullChamberCarrierSet Q.representative ell :=
          fun h ↦ hs (hmem.mp h)
        simp [hm, hs]

/-- The parent followed by all top-dimensional pieces of a subdivision. -/
def subdivisionFamily {j : ℕ} {P : SphericalPolytope K j}
    (S : SphericalSubdivision P) :
    Fin (S.pieceCount + 1) → SphericalPolytope K j :=
  Fin.cases P S.piece

@[simp] theorem subdivisionFamily_zero {j : ℕ}
    {P : SphericalPolytope K j} (S : SphericalSubdivision P) :
    subdivisionFamily S 0 = P := rfl

@[simp] theorem subdivisionFamily_succ {j : ℕ}
    {P : SphericalPolytope K j} (S : SphericalSubdivision P)
    (i : Fin S.pieceCount) :
    subdivisionFamily S i.succ = S.piece i := rfl

abbrev FreeSupport {j : ℕ} (z : PolytopeCarrier.FreePolyChain K j) :=
  {Q // Q ∈ z.support}

abbrev RelationSupport {j : ℕ}
    (c : SubdivisionRelationIndex K j →₀ F₂) :=
  {r // r ∈ c.support}

/-- The finite collection needed for one norm-exactness calculation.  It
contains the support polytopes, every parent and piece in the finitely many
subdivision relations witnessing a quotient equality, chosen extensional
representatives of all of those polytopes, and antipodes of everything. -/
abbrev NormRefinementIndex {j : ℕ}
    (z : PolytopeCarrier.FreePolyChain K j)
    (c : SubdivisionRelationIndex K j →₀ F₂) :=
  Bool × (FreeSupport z ⊕
    (Σ r : RelationSupport c, Bool × Fin (r.1.subdivision.pieceCount + 1)))

noncomputable def normRefinementBaseFamily {j : ℕ}
    (z : PolytopeCarrier.FreePolyChain K j)
    (c : SubdivisionRelationIndex K j →₀ F₂) :
    (FreeSupport z ⊕
      (Σ r : RelationSupport c, Bool × Fin (r.1.subdivision.pieceCount + 1))) →
      SphericalPolytope K j
  | Sum.inl Q => Q.1.representative
  | Sum.inr ⟨r, false, k⟩ => subdivisionFamily r.1.subdivision k
  | Sum.inr ⟨r, true, k⟩ =>
      PolytopeCarrier.representative (Quotient.mk (polytopeSetoid K j)
        (subdivisionFamily r.1.subdivision k))

noncomputable def normRefinementFamily {j : ℕ}
    (z : PolytopeCarrier.FreePolyChain K j)
    (c : SubdivisionRelationIndex K j →₀ F₂) :
    NormRefinementIndex z c → SphericalPolytope K j
  | (false, a) => normRefinementBaseFamily z c a
  | (true, a) => (normRefinementBaseFamily z c a).neg

noncomputable def normRefinementSupportIndex {j : ℕ}
    (z : PolytopeCarrier.FreePolyChain K j)
    (c : SubdivisionRelationIndex K j →₀ F₂)
    (Q : FreeSupport z) : NormRefinementIndex z c :=
  ⟨false, Sum.inl Q⟩

noncomputable def normRefinementRelationIndex {j : ℕ}
    (z : PolytopeCarrier.FreePolyChain K j)
    (c : SubdivisionRelationIndex K j →₀ F₂)
    (r : RelationSupport c) (chosenRepresentative antipodal : Bool)
    (k : Fin (r.1.subdivision.pieceCount + 1)) : NormRefinementIndex z c :=
  ⟨antipodal, Sum.inr ⟨r, chosenRepresentative, k⟩⟩

@[simp] theorem normRefinementFamily_support {j : ℕ}
    (z : PolytopeCarrier.FreePolyChain K j)
    (c : SubdivisionRelationIndex K j →₀ F₂)
    (Q : FreeSupport z) :
    normRefinementFamily z c (normRefinementSupportIndex z c Q) =
      Q.1.representative := rfl

@[simp] theorem normRefinementFamily_relation_actual {j : ℕ}
    (z : PolytopeCarrier.FreePolyChain K j)
    (c : SubdivisionRelationIndex K j →₀ F₂)
    (r : RelationSupport c)
    (k : Fin (r.1.subdivision.pieceCount + 1)) :
    normRefinementFamily z c
        (normRefinementRelationIndex z c r false false k) =
      subdivisionFamily r.1.subdivision k := rfl

@[simp] theorem normRefinementFamily_relation_representative {j : ℕ}
    (z : PolytopeCarrier.FreePolyChain K j)
    (c : SubdivisionRelationIndex K j →₀ F₂)
    (r : RelationSupport c)
    (k : Fin (r.1.subdivision.pieceCount + 1)) :
    normRefinementFamily z c
        (normRefinementRelationIndex z c r true false k) =
      PolytopeCarrier.representative (Quotient.mk (polytopeSetoid K j)
        (subdivisionFamily r.1.subdivision k)) := rfl

theorem normRefinement_contains_support {j : ℕ}
    (z : PolytopeCarrier.FreePolyChain K j)
    (c : SubdivisionRelationIndex K j →₀ F₂)
    (Q : PolytopeCarrier K j) (hQ : Q ∈ z.support) :
    ArrangementContainsDuals Q.representative
      (indexedFamilyArrangementFunctional (normRefinementFamily z c)) := by
  let q : FreeSupport z := ⟨Q, hQ⟩
  simpa using indexedFamilyArrangement_contains_duals
    (normRefinementFamily z c) (normRefinementSupportIndex z c q)

theorem normRefinement_contains_relation_piece {j : ℕ}
    (z : PolytopeCarrier.FreePolyChain K j)
    (c : SubdivisionRelationIndex K j →₀ F₂)
    (r : SubdivisionRelationIndex K j) (hr : r ∈ c.support)
    (i : Fin r.subdivision.pieceCount) :
    ArrangementContainsDuals (r.subdivision.piece i)
      (indexedFamilyArrangementFunctional (normRefinementFamily z c)) := by
  let ri : RelationSupport c := ⟨r, hr⟩
  simpa using indexedFamilyArrangement_contains_duals
    (normRefinementFamily z c)
    (normRefinementRelationIndex z c ri false false i.succ)

theorem normRefinement_contains_neg_support {j : ℕ}
    (z : PolytopeCarrier.FreePolyChain K j)
    (c : SubdivisionRelationIndex K j →₀ F₂)
    (Q : PolytopeCarrier K j) (hQ : Q ∈ z.support) :
    ArrangementContainsDuals Q.representative.neg
      (indexedFamilyArrangementFunctional (normRefinementFamily z c)) := by
  let q : FreeSupport z := ⟨Q, hQ⟩
  let a : NormRefinementIndex z c := ⟨true, Sum.inl q⟩
  simpa [normRefinementFamily, normRefinementBaseFamily, a, q] using
    indexedFamilyArrangement_contains_duals (normRefinementFamily z c) a

theorem normRefinement_contains_mk_representative {j : ℕ}
    (z : PolytopeCarrier.FreePolyChain K j)
    (c : SubdivisionRelationIndex K j →₀ F₂)
    (r : SubdivisionRelationIndex K j) (hr : r ∈ c.support)
    (k : Fin (r.subdivision.pieceCount + 1)) :
    ArrangementContainsDuals
      (PolytopeCarrier.representative (Quotient.mk (polytopeSetoid K j)
        (subdivisionFamily r.subdivision k)))
      (indexedFamilyArrangementFunctional (normRefinementFamily z c)) := by
  let ri : RelationSupport c := ⟨r, hr⟩
  simpa using indexedFamilyArrangement_contains_duals
    (normRefinementFamily z c)
    (normRefinementRelationIndex z c ri true false k)

theorem normRefinement_contains_actual {j : ℕ}
    (z : PolytopeCarrier.FreePolyChain K j)
    (c : SubdivisionRelationIndex K j →₀ F₂)
    (r : SubdivisionRelationIndex K j) (hr : r ∈ c.support)
    (k : Fin (r.subdivision.pieceCount + 1)) :
    ArrangementContainsDuals (subdivisionFamily r.subdivision k)
      (indexedFamilyArrangementFunctional (normRefinementFamily z c)) := by
  let ri : RelationSupport c := ⟨r, hr⟩
  simpa using indexedFamilyArrangement_contains_duals
    (normRefinementFamily z c)
    (normRefinementRelationIndex z c ri false false k)

theorem arrangementRefinementFree_ne_zero_source {j : ℕ}
    (ell : Fin n → RootSpace K →ₗ[ℝ] ℝ)
    (z : PolytopeCarrier.FreePolyChain K j) (q : PolytopeCarrier K j)
    (hne : arrangementRefinementFree ell z q ≠ 0) :
    ∃ Q ∈ z.support, q ∈ fullChamberCarrierSet Q.representative ell := by
  classical
  letI : DecidableEq (PolytopeCarrier K j) := Classical.decEq _
  induction z using Finsupp.induction with
  | zero => simp at hne
  | @single_add Q a z hQ ha ih =>
      have hzQ : z Q = 0 := by
        simpa [Finsupp.mem_support_iff] using hQ
      rw [map_add, Finsupp.add_apply] at hne
      by_cases hz : arrangementRefinementFree ell z q = 0
      · have hsingle : arrangementRefinementFree ell (Finsupp.single Q a) q ≠ 0 := by
          simpa [hz] using hne
        rw [arrangementRefinementFree_single, Finsupp.smul_apply] at hsingle
        rw [finsupp_fintype_sum_apply] at hsingle
        have hmem : q ∈ Finset.univ.image (fun i ↦
            Quotient.mk (polytopeSetoid K j)
              ((arrangementSubdivision Q.representative ell).piece i)) := by
          by_contra hnot
          have hzero : (∑ i, (Finsupp.single
              (Quotient.mk (polytopeSetoid K j)
                ((arrangementSubdivision Q.representative ell).piece i))
                  (1 : F₂)) q) = 0 := by
            apply Finset.sum_eq_zero
            intro i _
            simp only [Finsupp.single_apply]
            rw [if_neg]
            intro hi
            apply hnot
            exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
          apply hsingle
          calc
            a • ∑ i, (Finsupp.single
                (Quotient.mk (polytopeSetoid K j)
                  ((arrangementSubdivision Q.representative ell).piece i)) 1) q =
                a • 0 := congrArg (fun v : F₂ ↦ a • v) hzero
            _ = 0 := smul_zero a
        refine ⟨Q, ?_, ?_⟩
        · simp [Finsupp.mem_support_iff, hzQ, ha]
        · have hcar := arrangementSubdivision_pieceCarriers Q.representative ell
          rw [← hcar]
          exact Finset.mem_image.mpr (Finset.mem_image.mp hmem)
      · obtain ⟨R, hR, hRq⟩ := ih hz
        refine ⟨R, ?_, hRq⟩
        simp only [Finsupp.mem_support_iff]
        by_cases hRQ : R = Q
        · subst R
          exact (hQ hR).elim
        · simp [hRQ, Finsupp.mem_support_iff.mp hR]

theorem antipodeLinear_apply (K j : ℕ)
    (z : PolytopeCarrier.FreePolyChain K j) (Q : PolytopeCarrier K j) :
    PolytopeCarrier.antipodeLinear K j z Q = z Q.neg := by
  rw [PolytopeCarrier.antipodeLinear, Finsupp.lmapDomain_apply]
  have h := Finsupp.mapDomain_apply
    (Function.Involutive.injective (@PolytopeCarrier.neg_involutive K j)) z Q.neg
  simpa using h

theorem arrangementRefinementFree_norm_zero_of_relationWitness {j : ℕ}
    (z : PolytopeCarrier.FreePolyChain K j)
    (c : SubdivisionRelationIndex K j →₀ F₂)
    (hc : subdivisionRelationLinear K j c =
      z + PolytopeCarrier.antipodeLinear K j z) :
    let ell := indexedFamilyArrangementFunctional (normRefinementFamily z c)
    arrangementRefinementFree ell z +
      PolytopeCarrier.antipodeLinear K j (arrangementRefinementFree ell z) = 0 := by
  classical
  dsimp only
  let ell := indexedFamilyArrangementFunctional (normRefinementFamily z c)
  let r := arrangementRefinementFree ell z
  have hdualPieces : ∀ a ∈ c.support, ∀ i,
      ArrangementContainsDuals (a.subdivision.piece i) ell := by
    intro a ha i
    exact normRefinement_contains_relation_piece z c a ha i
  have coefficient_symmetry
      (P : SphericalPolytope K j) (sign : FullChamberSign P ell) :
      chamberCoefficient (fullChamberPolytope P ell sign) z =
        chamberCoefficient (fullChamberPolytope P ell sign).neg z := by
    have hzero := chamberCoefficient_subdivisionRelationLinear P ell sign c hdualPieces
    rw [hc, map_add, chamberCoefficient_antipode] at hzero
    exact eq_neg_of_add_eq_zero_left hzero |>.trans (by simp)
  have equal_of_source (q : PolytopeCarrier K j)
      (Q : PolytopeCarrier K j) (hQ : Q ∈ z.support)
      (hq : q ∈ fullChamberCarrierSet Q.representative ell) :
      r q = r q.neg := by
    obtain ⟨sign, hs⟩ :=
      (mem_fullChamberCarrierSet_iff Q.representative ell q).mp hq
    let P := Q.representative
    let H := fullChamberPolytope P ell sign
    have hdualP : ArrangementContainsDuals P ell :=
      normRefinement_contains_support z c Q hQ
    have hdualZ : ∀ R ∈ z.support,
        ArrangementContainsDuals R.representative ell := by
      intro R hR
      exact normRefinement_contains_support z c R hR
    have hrH := arrangementRefinementFree_apply_fullChamber P ell hdualP sign z hdualZ
    have hqH : Quotient.mk (polytopeSetoid K j) H = q := hs
    have hnegCarrier := fullChamberPolytope_neg_carrier P ell sign
    let signNeg := sign.neg P ell
    let Hneg := fullChamberPolytope P.neg ell signNeg
    have hdualPneg : ArrangementContainsDuals P.neg ell :=
      normRefinement_contains_neg_support z c Q hQ
    have hrHneg := arrangementRefinementFree_apply_fullChamber P.neg ell
      hdualPneg signNeg z hdualZ
    have hqHneg : Quotient.mk (polytopeSetoid K j) Hneg = q.neg := by
      calc
        Quotient.mk (polytopeSetoid K j) Hneg =
            Quotient.mk (polytopeSetoid K j) H.neg :=
          Quotient.sound hnegCarrier
        _ = PolytopeCarrier.neg
            (Quotient.mk (polytopeSetoid K j) H) := rfl
        _ = q.neg := congrArg PolytopeCarrier.neg hqH
    have hcoeffNeg : chamberCoefficient Hneg z = chamberCoefficient H.neg z := by
      have hcarr := SphericalPolytope.cone_carrier_eq_of_carrier_eq hnegCarrier
      have hmaps : chamberCoefficient Hneg = chamberCoefficient H.neg := by
        unfold chamberCoefficient
        congr 1
        funext R
        rw [hcarr]
      exact LinearMap.congr_fun hmaps z
    calc
      r q = chamberCoefficient H z := by rw [← hqH]; exact hrH
      _ = chamberCoefficient H.neg z := coefficient_symmetry P sign
      _ = chamberCoefficient Hneg z := hcoeffNeg.symm
      _ = r q.neg := by rw [← hqHneg]; exact hrHneg.symm
  change r + PolytopeCarrier.antipodeLinear K j r = 0
  ext q
  rw [Finsupp.add_apply, antipodeLinear_apply]
  by_cases hq : r q = 0
  · by_cases hqn : r q.neg = 0
    · simp [hq, hqn]
    · obtain ⟨Q, hQ, hsource⟩ :=
        arrangementRefinementFree_ne_zero_source ell z q.neg hqn
      have heq := equal_of_source q.neg Q hQ hsource
      rw [PolytopeCarrier.neg_involutive] at heq
      simp [hq, hqn, heq]
  · obtain ⟨Q, hQ, hsource⟩ :=
      arrangementRefinementFree_ne_zero_source ell z q hq
    have heq := equal_of_source q Q hQ hsource
    rw [heq]
    calc
      r q.neg + r q.neg = ((1 : F₂) + 1) • r q.neg := by
        rw [add_smul, one_smul]
      _ = 0 := by
        rw [show (1 : F₂) + 1 = 0 by decide, zero_smul]

/-- Lemma 4.7: the antipodal norm has equal kernel and image on the actual
subdivision quotient.  The proof chooses finitely many subdivision relations
witnessing invariance, refines every polytope involved by one antipodally
symmetric arrangement, uses the chamber coefficient criterion above, and
then applies fixed-point-free norm exactness on the free chamber basis. -/
theorem polyChain_norm_exact_constructive (K j : ℕ) (x : PolyChain K j)
    (hx : x + polyChainAntipode K j x = 0) :
    ∃ w, w + polyChainAntipode K j w = x := by
  obtain ⟨z, rfl⟩ := (subdivisionSubmodule K j).mkQ_surjective x
  have hzmem : z + PolytopeCarrier.antipodeLinear K j z ∈
      subdivisionSubmodule K j := by
    rw [← Submodule.Quotient.mk_eq_zero]
    simpa only [map_add, polyChainAntipode_mk] using hx
  have hzrange : z + PolytopeCarrier.antipodeLinear K j z ∈
      LinearMap.range (subdivisionRelationLinear K j) := by
    rwa [range_subdivisionRelationLinear]
  obtain ⟨c, hc⟩ := hzrange
  let ell := indexedFamilyArrangementFunctional (normRefinementFamily z c)
  let r := arrangementRefinementFree ell z
  have hrzero : r + PolytopeCarrier.antipodeLinear K j r = 0 := by
    exact arrangementRefinementFree_norm_zero_of_relationWitness z c hc
  obtain ⟨v, hv⟩ := PolytopeCarrier.freePoly_norm_exact K j r hrzero
  refine ⟨Submodule.Quotient.mk v, ?_⟩
  rw [polyChainAntipode_mk]
  calc
    Submodule.Quotient.mk v +
        Submodule.Quotient.mk (PolytopeCarrier.antipodeLinear K j v) =
        (subdivisionSubmodule K j).mkQ
          (v + PolytopeCarrier.antipodeLinear K j v) :=
      (map_add (subdivisionSubmodule K j).mkQ _ _).symm
    _ = (subdivisionSubmodule K j).mkQ r := congrArg _ hv
    _ = (subdivisionSubmodule K j).mkQ z := arrangementRefinementFree_mk_eq ell z

/-- A full-dimensional chamber of the simultaneous arrangement of a
subdivision is contained in one of its top-dimensional pieces.  The proof is
purely conic: choose a nonzero intrinsic-interior point, use coverage, and
then use the chamber sign of every dual inequality to propagate membership
from that point to the whole chamber. -/
theorem fullChamber_subset_subdivision_piece {j : ℕ}
    {P : SphericalPolytope K j} (S : SphericalSubdivision P)
    (sign : FullChamberSign P
      (familyArrangementFunctional (subdivisionFamily S))) :
    ∃ i : Fin S.pieceCount,
      (fullChamberPolytope P
        (familyArrangementFunctional (subdivisionFamily S)) sign).cone.carrier ⊆
        (S.piece i).cone.carrier := by
  let F := subdivisionFamily S
  let ell := familyArrangementFunctional F
  let H := (fullChamberPolytope P ell sign).cone
  letI : Nonempty H.NonzeroGenerator := by
    obtain ⟨i, hi⟩ := (fullChamberPolytope P ell sign).nontrivial
    exact ⟨⟨i, hi⟩⟩
  obtain ⟨x, hx⟩ :=
    (intrinsicInterior_nonempty H.convex_carrier).mpr ⟨0, H.zero_mem⟩
  have hxne : x ≠ 0 := H.intrinsicInterior_ne_zero
    (fullChamberPolytope P ell sign).pointed hx
  have hxH : x ∈ H.carrier := intrinsicInterior_subset hx
  have hxP : x ∈ P.cone.carrier := by
    change x ∈ (chamberIn P.cone ell sign.1).carrier at hxH
    rw [chamberIn_carrier] at hxH
    exact hxH.1
  rw [S.cone_covers] at hxP
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hxP
  refine ⟨i, ?_⟩
  intro y hy
  rw [(S.piece i).cone.carrier_eq_dualFamily_halfspaces (S.piece i).pointed]
  intro s
  let t := familyArrangementIndex F true i.succ s
  have htH (z : RootSpace K) (hz : z ∈ H.carrier) :
      0 ≤ signedFunctional ell sign.1 t z := by
    change z ∈ (chamberIn P.cone ell sign.1).carrier at hz
    rw [chamberIn_carrier, arrangementCone_carrier] at hz
    exact hz.2 t
  have halpha_x : 0 ≤ (S.piece i).cone.dualFamily.generator s x := by
    rw [(S.piece i).cone.carrier_eq_dualFamily_halfspaces (S.piece i).pointed] at hxi
    exact hxi s
  by_cases hsign : sign.1 t = true
  · have := htH y hy
    simpa [signedFunctional, hsign, ell, t, F] using this
  · have hsigned_x : signedFunctional ell sign.1 t x = 0 := by
      have hneg : 0 ≤ -((S.piece i).cone.dualFamily.generator s x) := by
        simpa [signedFunctional, hsign, ell, t, F] using htH x hxH
      have hz : (S.piece i).cone.dualFamily.generator s x = 0 :=
        le_antisymm (by linarith) halpha_x
      simp [signedFunctional, hsign, ell, t, F, hz]
    have hvanish : ∀ z ∈ P.cone.carrier,
        signedFunctional ell sign.1 t z = 0 := by
      by_contra h
      push_neg at h
      obtain ⟨z, hzP, hz⟩ := h
      have hstrict := fullChamber_intrinsicInterior_strict P ell sign t
        ⟨z, hzP, hz⟩ hx
      linarith
    have hyP : y ∈ P.cone.carrier := by
      change y ∈ (chamberIn P.cone ell sign.1).carrier at hy
      rw [chamberIn_carrier] at hy
      exact hy.1
    have hz := hvanish y hyP
    have hz' : (S.piece i).cone.dualFamily.generator s y = 0 := by
      simpa [signedFunctional, hsign, ell, t, F] using congrArg Neg.neg hz
    exact hz'.ge

theorem fullChamber_subset_subdivision_piece_unique {j : ℕ}
    {P : SphericalPolytope K j} (S : SphericalSubdivision P)
    (sign : FullChamberSign P
      (familyArrangementFunctional (subdivisionFamily S)))
    {i k : Fin S.pieceCount}
    (hi : (fullChamberPolytope P
        (familyArrangementFunctional (subdivisionFamily S)) sign).cone.carrier ⊆
      (S.piece i).cone.carrier)
    (hk : (fullChamberPolytope P
        (familyArrangementFunctional (subdivisionFamily S)) sign).cone.carrier ⊆
      (S.piece k).cone.carrier) : i = k := by
  by_contra hik
  let H := (fullChamberPolytope P
    (familyArrangementFunctional (subdivisionFamily S)) sign).cone
  letI : Nonempty H.NonzeroGenerator := by
    obtain ⟨a, ha⟩ := (fullChamberPolytope P
      (familyArrangementFunctional (subdivisionFamily S)) sign).nontrivial
    exact ⟨⟨a, ha⟩⟩
  obtain ⟨x, hx⟩ :=
    (intrinsicInterior_nonempty H.convex_carrier).mpr ⟨0, H.zero_mem⟩
  have hspanH : Submodule.span ℝ H.carrier =
      Submodule.span ℝ P.cone.carrier := sign.2
  have hspanI : Submodule.span ℝ (S.piece i).cone.carrier =
      Submodule.span ℝ P.cone.carrier := by
    apply le_antisymm
    · apply Submodule.span_mono
      exact S.piece_cone_carrier_subset i
    · have hfi : Module.finrank ℝ
          (Submodule.span ℝ (S.piece i).cone.carrier) = j + 1 := by
        rw [(S.piece i).cone.span_carrier, (S.piece i).dimension]
      have hfP : Module.finrank ℝ
          (Submodule.span ℝ P.cone.carrier) = j + 1 := by
        rw [P.cone.span_carrier, P.dimension]
      exact (Submodule.eq_of_le_of_finrank_le
        (Submodule.span_mono (S.piece_cone_carrier_subset i))
        (hfP.trans hfi.symm).le).ge
  have hspanK : Submodule.span ℝ (S.piece k).cone.carrier =
      Submodule.span ℝ P.cone.carrier := by
    apply le_antisymm
    · apply Submodule.span_mono
      exact S.piece_cone_carrier_subset k
    · have hfi : Module.finrank ℝ
          (Submodule.span ℝ (S.piece k).cone.carrier) = j + 1 := by
        rw [(S.piece k).cone.span_carrier, (S.piece k).dimension]
      have hfP : Module.finrank ℝ
          (Submodule.span ℝ P.cone.carrier) = j + 1 := by
        rw [P.cone.span_carrier, P.dimension]
      exact (Submodule.eq_of_le_of_finrank_le
        (Submodule.span_mono (S.piece_cone_carrier_subset k))
        (hfP.trans hfi.symm).le).ge
  have hxi : x ∈ intrinsicInterior ℝ (S.piece i).cone.carrier :=
    intrinsicInterior_mono_of_span_eq H.zero_mem (S.piece i).cone.zero_mem hi
      (hspanH.trans hspanI.symm) hx
  have hxk : x ∈ intrinsicInterior ℝ (S.piece k).cone.carrier :=
    intrinsicInterior_mono_of_span_eq H.zero_mem (S.piece k).cone.zero_mem hk
      (hspanH.trans hspanK.symm) hx
  exact (Set.disjoint_left.mp (S.interiors_disjoint i k hik) hxi) hxk

end Arrangement

end Norine
