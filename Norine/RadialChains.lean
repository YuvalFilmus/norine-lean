import Norine.PolyhedralChains

/-!
# Radial polyhedral chains

The construction of Section 5.3: a linearly independent family whose convex
hull avoids the origin determines the spherical section of its positive cone;
all other families give the zero chain.
-/

namespace Norine

/-- The finitely generated cone of a vector family. -/
def familyCone {K m : ℕ} (v : Fin m → RootSpace K) : FiniteCone K where
  generatorCount := m
  generator := v

@[simp] theorem familyCone_carrier {K m : ℕ} (v : Fin m → RootSpace K) :
    (familyCone v).carrier = positiveSpan v := rfl

/-- An independent family of `j+1` vectors, whose convex hull avoids zero,
defines a spherical `j`-polytope. -/
noncomputable def radialPolytope {K j : ℕ} (v : Fin (j + 1) → RootSpace K)
    (hzero : (0 : RootSpace K) ∉ convexHull ℝ (Set.range v))
    (hli : LinearIndependent ℝ v) : SphericalPolytope K j where
  cone := familyCone v
  pointed := positiveSpan_pointed v hzero
  dimension := by
    simpa using finrank_span_eq_card hli
  nontrivial := ⟨(0 : Fin (j + 1)), by
    simpa [familyCone] using hli.ne_zero (0 : Fin (j + 1))⟩

@[simp] theorem radialPolytope_carrier {K j : ℕ} (v : Fin (j + 1) → RootSpace K)
    (hzero : (0 : RootSpace K) ∉ convexHull ℝ (Set.range v))
    (hli : LinearIndependent ℝ v) :
    (radialPolytope v hzero hli).carrier =
      {x : RootSphere K | (x : RootSpace K) ∈ positiveSpan v} := rfl

/-- The radial chain `R[v₀,...,vⱼ]`.  The first branch is the convention used
by `rho` in Section 5.4; on an origin-avoiding family, the second branch is
the dependent-family convention of Section 5.3. -/
noncomputable def radialChain {K j : ℕ} (v : Fin (j + 1) → RootSpace K) :
    PolyChain K j := by
  classical
  exact if hzero : (0 : RootSpace K) ∈ convexHull ℝ (Set.range v) then 0
    else if hli : LinearIndependent ℝ v then polytopeClass (radialPolytope v hzero hli)
    else 0

@[simp] theorem radialChain_of_zero_mem {K j : ℕ}
    (v : Fin (j + 1) → RootSpace K)
    (hzero : (0 : RootSpace K) ∈ convexHull ℝ (Set.range v)) :
    radialChain v = 0 := by
  simp [radialChain, hzero]

@[simp] theorem radialChain_of_dependent {K j : ℕ}
    (v : Fin (j + 1) → RootSpace K)
    (hzero : (0 : RootSpace K) ∉ convexHull ℝ (Set.range v))
    (hdep : ¬ LinearIndependent ℝ v) : radialChain v = 0 := by
  simp [radialChain, hzero, hdep]

theorem radialChain_of_independent {K j : ℕ}
    (v : Fin (j + 1) → RootSpace K)
    (hzero : (0 : RootSpace K) ∉ convexHull ℝ (Set.range v))
    (hli : LinearIndependent ℝ v) :
    radialChain v = polytopeClass (radialPolytope v hzero hli) := by
  simp [radialChain, hzero, hli]

theorem zero_mem_convexHull_neg_iff {K m : ℕ} (v : Fin m → RootSpace K) :
    (0 : RootSpace K) ∈ convexHull ℝ (Set.range fun i => -v i) ↔
      (0 : RootSpace K) ∈ convexHull ℝ (Set.range v) := by
  have hrange : Set.range (fun i => -v i) = -(Set.range v) := by
    ext x
    change (∃ i, -v i = x) ↔ ∃ i, v i = -x
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨i, ?_⟩
      rw [← hi]
      simp
    · rintro ⟨i, hi⟩
      refine ⟨i, ?_⟩
      rw [hi]
      simp
  rw [hrange, convexHull_neg]
  simp

theorem linearIndependent_neg_iff {K m : ℕ} (v : Fin m → RootSpace K) :
    LinearIndependent ℝ (fun i => -v i) ↔ LinearIndependent ℝ v := by
  simp only [Fintype.linearIndependent_iff]
  constructor
  · intro h g hg i
    apply h g
    have := congrArg Neg.neg hg
    simpa [Finset.sum_neg_distrib] using this
  · intro h g hg i
    apply h g
    have := congrArg Neg.neg hg
    simpa [Finset.sum_neg_distrib] using this

/-- Equation (7): radial chains commute with the antipodal map. -/
theorem radialChain_neg {K j : ℕ} (v : Fin (j + 1) → RootSpace K) :
    polyChainAntipode K j (radialChain v) = radialChain (fun i => -v i) := by
  classical
  by_cases hzero : (0 : RootSpace K) ∈ convexHull ℝ (Set.range v)
  · have hzero' : (0 : RootSpace K) ∈ convexHull ℝ
        (Set.range fun i => -v i) := (zero_mem_convexHull_neg_iff v).mpr hzero
    simp [radialChain, hzero, hzero']
  · have hzero' : (0 : RootSpace K) ∉ convexHull ℝ
        (Set.range fun i => -v i) := by
      simpa [zero_mem_convexHull_neg_iff v] using hzero
    by_cases hli : LinearIndependent ℝ v
    · have hli' : LinearIndependent ℝ (fun i => -v i) :=
        (linearIndependent_neg_iff v).mpr hli
      rw [radialChain_of_independent v hzero hli,
        radialChain_of_independent _ hzero' hli',
        polyChainAntipode_polytopeClass]
      apply polytopeClass_eq_of_carrier_eq
      rfl
    · have hli' : ¬ LinearIndependent ℝ (fun i => -v i) := by
        simpa [linearIndependent_neg_iff v] using hli
      simp [radialChain, hzero, hzero', hli, hli']

theorem range_comp_equiv {ι κ X : Type*} (e : ι ≃ κ) (v : κ → X) :
    Set.range (v ∘ e) = Set.range v := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨e i, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨e.symm k, by simp⟩

theorem positiveSpan_comp_equiv {ι κ V : Type*} [Fintype ι] [Fintype κ]
    [AddCommGroup V] [Module ℝ V] (e : ι ≃ κ) (v : κ → V) :
    positiveSpan (v ∘ e) = positiveSpan v := by
  ext x
  constructor
  · rintro ⟨c, hc, hsum⟩
    refine ⟨fun k => c (e.symm k), fun k => hc (e.symm k), ?_⟩
    rw [← hsum]
    simpa [Function.comp_apply] using
      (e.sum_comp (fun k => c (e.symm k) • v k)).symm
  · rintro ⟨c, hc, hsum⟩
    refine ⟨fun i => c (e i), fun i => hc (e i), ?_⟩
    rw [← hsum]
    simpa [Function.comp_apply] using e.sum_comp (fun k => c k • v k)

/-- Radial chains depend only on the unordered vector family. -/
theorem radialChain_comp_equiv {K j : ℕ} (v : Fin (j + 1) → RootSpace K)
    (e : Fin (j + 1) ≃ Fin (j + 1)) :
    radialChain (v ∘ e) = radialChain v := by
  classical
  have hrange : Set.range (v ∘ e) = Set.range v := range_comp_equiv e v
  by_cases hzero : (0 : RootSpace K) ∈ convexHull ℝ (Set.range v)
  · have hzero' : (0 : RootSpace K) ∈ convexHull ℝ (Set.range (v ∘ e)) := by
      simpa [hrange] using hzero
    simp [radialChain, hzero, hzero']
  · have hzero' : (0 : RootSpace K) ∉ convexHull ℝ (Set.range (v ∘ e)) := by
      simpa [hrange] using hzero
    by_cases hli : LinearIndependent ℝ v
    · have hli' : LinearIndependent ℝ (v ∘ e) :=
        (linearIndependent_equiv e).mpr hli
      rw [radialChain_of_independent _ hzero' hli',
        radialChain_of_independent _ hzero hli]
      apply polytopeClass_eq_of_carrier_eq
      ext x
      exact Set.ext_iff.mp (positiveSpan_comp_equiv e v) (x : RootSpace K)
    · have hli' : ¬ LinearIndependent ℝ (v ∘ e) := by
        simpa [linearIndependent_equiv e] using hli
      simp [radialChain, hzero, hzero', hli, hli']

/-- Delete one entry from a finite vector family. -/
def deleteFamily {K j : ℕ} (v : Fin (j + 2) → RootSpace K)
    (r : Fin (j + 2)) : Fin (j + 1) → RootSpace K :=
  fun i => v (r.succAbove i)

theorem linearIndependent_deleteFamily {K j : ℕ}
    {v : Fin (j + 2) → RootSpace K} (hli : LinearIndependent ℝ v)
    (r : Fin (j + 2)) : LinearIndependent ℝ (deleteFamily v r) := by
  exact hli.comp (Fin.succAboveEmb r) (Fin.succAboveEmb r).injective

theorem convexHull_deleteFamily_subset {K j : ℕ}
    (v : Fin (j + 2) → RootSpace K) (r : Fin (j + 2)) :
    convexHull ℝ (Set.range (deleteFamily v r)) ⊆
      convexHull ℝ (Set.range v) := by
  apply convexHull_min
  · rintro x ⟨i, rfl⟩
    exact subset_convexHull ℝ (Set.range v) (Set.mem_range_self (r.succAbove i))
  · exact convex_convexHull ℝ _

theorem zero_not_mem_convexHull_deleteFamily {K j : ℕ}
    (v : Fin (j + 2) → RootSpace K)
    (hzero : (0 : RootSpace K) ∉ convexHull ℝ (Set.range v))
    (r : Fin (j + 2)) :
    (0 : RootSpace K) ∉ convexHull ℝ (Set.range (deleteFamily v r)) := by
  intro h
  exact hzero (convexHull_deleteFamily_subset v r h)

theorem radialChain_deleteFamily_of_independent {K j : ℕ}
    (v : Fin (j + 2) → RootSpace K)
    (hzero : (0 : RootSpace K) ∉ convexHull ℝ (Set.range v))
    (hli : LinearIndependent ℝ v) (r : Fin (j + 2)) :
    radialChain (deleteFamily v r) =
      polytopeClass (radialPolytope (deleteFamily v r)
        (zero_not_mem_convexHull_deleteFamily v hzero r)
        (linearIndependent_deleteFamily hli r)) := by
  exact radialChain_of_independent _ _ _

theorem deletedFamily_dependent_of_rank_lt {K j : ℕ}
    (v : Fin (j + 1) → RootSpace K)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) < j)
    (r : Fin (j + 1)) :
    ¬ LinearIndependent ℝ (fun i : Fin j => v (Fin.succAbove r i)) := by
  intro hli
  have hspan : Submodule.span ℝ
      (Set.range fun i : Fin j => v (Fin.succAbove r i)) ≤
      Submodule.span ℝ (Set.range v) := by
    apply Submodule.span_mono
    rintro x ⟨i, rfl⟩
    exact ⟨Fin.succAbove r i, rfl⟩
  have hmono := Submodule.finrank_mono hspan
  have heq := finrank_span_eq_card hli
  simp only [Fintype.card_fin] at heq
  omega

theorem radialChain_deleteFamily_sum_zero_of_rank_lt {K j : ℕ}
    (v : Fin (j + 2) → RootSpace K)
    (hzero : (0 : RootSpace K) ∉ convexHull ℝ (Set.range v))
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) < j + 1) :
    (∑ r : Fin (j + 2), radialChain (deleteFamily v r)) =
      (0 : PolyChain K j) := by
  apply Finset.sum_eq_zero
  intro r hr
  exact radialChain_of_dependent _
    (zero_not_mem_convexHull_deleteFamily v hzero r)
    (deletedFamily_dependent_of_rank_lt v hrank r)

end Norine
