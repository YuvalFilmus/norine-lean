import Norine.RadialFacets

/-! # Degenerate radial cancellation (Lemmas 5.3--5.4) -/

namespace Norine

def insertDeleteCoefficients {n : ℕ} (r : Fin (n + 1))
    (a : Fin n → ℝ) : Fin (n + 1) → ℝ := Fin.insertNth r 0 a

@[simp] theorem insertDeleteCoefficients_same {n : ℕ} (r : Fin (n + 1))
    (a : Fin n → ℝ) : insertDeleteCoefficients r a r = 0 := by
  simp [insertDeleteCoefficients]

@[simp] theorem insertDeleteCoefficients_succAbove {n : ℕ} (r : Fin (n + 1))
    (a : Fin n → ℝ) (i : Fin n) :
    insertDeleteCoefficients r a (r.succAbove i) = a i := by
  simp [insertDeleteCoefficients]

theorem sum_insertDeleteCoefficients {K n : ℕ}
    (v : Fin (n + 1) → RootSpace K) (r : Fin (n + 1)) (a : Fin n → ℝ) :
    (∑ i, insertDeleteCoefficients r a i • v i) =
      ∑ i, a i • v (r.succAbove i) := by
  rw [Fin.sum_univ_succAbove
    (fun i => insertDeleteCoefficients r a i • v i) r]
  simp

theorem positiveSpan_deleteFamily_subset {K j : ℕ}
    (v : Fin (j + 2) → RootSpace K) (r : Fin (j + 2)) :
    positiveSpan (deleteFamily v r) ⊆ positiveSpan v := by
  rintro x ⟨a, ha, hax⟩
  refine ⟨insertDeleteCoefficients r a, ?_, ?_⟩
  · intro i
    by_cases hir : i = r
    · subst i
      simp
    · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hir
      subst i
      simpa using ha k
  · rw [sum_insertDeleteCoefficients]
    exact hax

def deleteOne {K n : ℕ} (v : Fin (n + 1) → RootSpace K)
    (r : Fin (n + 1)) : Fin n → RootSpace K := fun i => v (r.succAbove i)

/-- The cone obtained by deleting one vector from any independent family is
an exposed face.  This generic form is needed for the codimension-two faces
where two circuit cells meet. -/
theorem familyCone_deleteOne_isExposedFaceOf {K n : ℕ}
    (v : Fin (n + 1) → RootSpace K) (hli : LinearIndependent ℝ v)
    (r : Fin (n + 1)) :
    (familyCone (deleteOne v r)).IsExposedFaceOf (familyCone v) := by
  let ell := independentCoordinateFunctional v hli r
  refine ⟨ell, ?_, ?_⟩
  · intro x hx
    exact independentCoordinateFunctional_nonnegative_on_positiveSpan v hli r hx
  · ext x
    constructor
    · rintro ⟨c, hc, hsum⟩
      let d := insertDeleteCoefficients r c
      have hd : ∀ i, 0 ≤ d i := by
        intro i
        by_cases hir : i = r
        · subst i; simp [d]
        · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hir
          subst i
          simpa [d] using hc k
      have hdsum : ∑ i, d i • v i = x := by
        rw [sum_insertDeleteCoefficients]
        exact hsum
      refine ⟨⟨d, hd, hdsum⟩, ?_⟩
      change independentCoordinateFunctional v hli r x = 0
      rw [← hdsum, map_sum]
      simp_rw [map_smul, independentCoordinateFunctional_apply]
      simp [d]
    · rintro ⟨⟨c, hc, hsum⟩, hell⟩
      change (∑ i, c i • v i) = x at hsum
      change independentCoordinateFunctional v hli r x = 0 at hell
      have hcr : c r = 0 := by
        apply coefficient_eq_zero_of_coordinate_eq_zero v hli r c
        exact (congrArg (independentCoordinateFunctional v hli r) hsum).trans hell
      refine ⟨fun k => c (r.succAbove k), fun k => hc _, ?_⟩
      change (∑ k, c (r.succAbove k) • v (r.succAbove k)) = x
      calc
        (∑ k, c (r.succAbove k) • v (r.succAbove k)) =
            ∑ i, c i • v i := by
          have hs := Fin.sum_univ_succAbove (fun i => c i • v i) r
          rw [hcr, zero_smul, zero_add] at hs
          exact hs.symm
        _ = x := hsum

theorem positiveSpan_deleteOne_subset {K n : ℕ}
    (v : Fin (n + 1) → RootSpace K) (r : Fin (n + 1)) :
    positiveSpan (deleteOne v r) ⊆ positiveSpan v := by
  rintro x ⟨a, ha, hax⟩
  refine ⟨insertDeleteCoefficients r a, ?_, ?_⟩
  · intro i
    by_cases hir : i = r
    · subst i
      simp
    · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hir
      subst i
      simpa using ha k
  · rw [sum_insertDeleteCoefficients]
    exact hax

theorem deleteFamily_linearIndependent_of_relation_coefficient_ne_zero
    {K j : ℕ} (v : Fin (j + 2) → RootSpace K)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = j + 1)
    (c : Fin (j + 2) → ℝ) (hrel : ∑ i, c i • v i = 0)
    (r : Fin (j + 2)) (hcr : c r ≠ 0) :
    LinearIndependent ℝ (deleteFamily v r) := by
  let W := Submodule.span ℝ (Set.range (deleteFamily v r))
  have hrest : (∑ i : Fin (j + 1), c (r.succAbove i) • v (r.succAbove i)) ∈ W := by
    apply Submodule.sum_mem
    intro i hi
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  have hsplit : c r • v r +
      ∑ i : Fin (j + 1), c (r.succAbove i) • v (r.succAbove i) = 0 := by
    rw [Fin.sum_univ_succAbove (fun i => c i • v i) r] at hrel
    exact hrel
  have hvr : v r ∈ W := by
    have hscaled : c r • v r ∈ W := by
      rw [eq_neg_of_add_eq_zero_left hsplit]
      exact Submodule.neg_mem _ hrest
    have := Submodule.smul_mem W (c r)⁻¹ hscaled
    simpa [smul_smul, inv_mul_cancel₀ hcr] using this
  have hspan_eq : W = Submodule.span ℝ (Set.range v) := by
    apply le_antisymm
    · apply Submodule.span_mono
      rintro x ⟨i, rfl⟩
      exact ⟨r.succAbove i, rfl⟩
    · apply Submodule.span_le.mpr
      rintro x ⟨i, rfl⟩
      by_cases hir : i = r
      · simpa [hir] using hvr
      · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hir
        rw [← hk]
        exact Submodule.subset_span (Set.mem_range_self k)
  rw [linearIndependent_iff_card_eq_finrank_span]
  simp only [Fintype.card_fin]
  change j + 1 = Module.finrank ℝ
    (Submodule.span ℝ (Set.range (deleteFamily v r)))
  rw [show Submodule.span ℝ (Set.range (deleteFamily v r)) = W by rfl,
    hspan_eq, hrank]

theorem relation_coefficient_eq_zero_of_deleteFamily_dependent
    {K j : ℕ} (v : Fin (j + 2) → RootSpace K)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = j + 1)
    (c : Fin (j + 2) → ℝ) (hrel : ∑ i, c i • v i = 0)
    (r : Fin (j + 2)) (hdep : ¬ LinearIndependent ℝ (deleteFamily v r)) :
    c r = 0 := by
  by_contra hcr
  exact hdep (deleteFamily_linearIndependent_of_relation_coefficient_ne_zero
    v hrank c hrel r hcr)

structure CorankOneRelation {K j : ℕ}
    (v : Fin (j + 2) → RootSpace K) where
  coeff : Fin (j + 2) → ℝ
  sum_eq_zero : ∑ i, coeff i • v i = 0
  exists_pos : ∃ i, 0 < coeff i
  exists_neg : ∃ i, coeff i < 0

theorem exists_corankOneRelation {K j : ℕ}
    (v : Fin (j + 2) → RootSpace K)
    (hzero : (0 : RootSpace K) ∉ convexHull ℝ (Set.range v))
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = j + 1) :
    Nonempty (CorankOneRelation v) := by
  have hdep : ¬ LinearIndependent ℝ v := by
    intro hli
    have h := finrank_span_eq_card hli
    rw [hrank] at h
    simp only [Fintype.card_fin] at h
    omega
  obtain ⟨c, hrel, ⟨r, hcr⟩⟩ := Fintype.not_linearIndependent_iff.mp hdep
  have hpos : ∃ i, 0 < c i := by
    by_contra h
    simp only [not_exists, not_lt] at h
    let d : Fin (j + 2) → ℝ := fun i => -c i
    have hd : ∀ i, 0 ≤ d i := fun i => neg_nonneg.mpr (h i)
    have hdr : 0 < d r := lt_of_le_of_ne (hd r) (by
      intro hz
      exact hcr (neg_eq_zero.mp hz.symm))
    have hdsum : 0 < ∑ i, d i := by
      apply Finset.sum_pos'
      · intro i hi
        exact hd i
      · exact ⟨r, Finset.mem_univ r, hdr⟩
    apply hzero
    apply zero_mem_convexHull_of_nonnegative_relation v d hd hdsum
    simpa [d, Finset.sum_neg_distrib] using congrArg Neg.neg hrel
  have hneg : ∃ i, c i < 0 := by
    by_contra h
    simp only [not_exists, not_lt] at h
    have hsum : 0 < ∑ i, c i := by
      obtain ⟨i, hi⟩ := hpos
      apply Finset.sum_pos'
      · intro k hk
        exact h k
      · exact ⟨i, Finset.mem_univ i, hi⟩
    exact hzero (zero_mem_convexHull_of_nonnegative_relation v c h hsum hrel)
  exact ⟨⟨c, hrel, hpos, hneg⟩⟩

theorem CorankOneRelation.deleteFamily_linearIndependent {K j : ℕ}
    {v : Fin (j + 2) → RootSpace K}
    (R : CorankOneRelation v)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = j + 1)
    (r : Fin (j + 2)) (hr : R.coeff r ≠ 0) :
    LinearIndependent ℝ (deleteFamily v r) :=
  deleteFamily_linearIndependent_of_relation_coefficient_ne_zero
    v hrank R.coeff R.sum_eq_zero r hr

theorem CorankOneRelation.deleteFamily_dependent_of_coefficient_eq_zero
    {K j : ℕ} {v : Fin (j + 2) → RootSpace K}
    (R : CorankOneRelation v) (r : Fin (j + 2)) (hr : R.coeff r = 0) :
    ¬ LinearIndependent ℝ (deleteFamily v r) := by
  intro hli
  have hrel : ∑ k, R.coeff (r.succAbove k) •
      deleteFamily v r k = 0 := by
    change (∑ k, R.coeff (r.succAbove k) • v (r.succAbove k)) = 0
    have hs := R.sum_eq_zero
    rw [Fin.sum_univ_succAbove (fun i => R.coeff i • v i) r,
      hr, zero_smul, zero_add] at hs
    exact hs
  have hall : ∀ k, R.coeff (r.succAbove k) = 0 :=
    Fintype.linearIndependent_iff.mp hli _ hrel
  obtain ⟨i, hi⟩ := R.exists_pos
  by_cases hir : i = r
  · subst i
    exact hi.ne' hr
  · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hir
    subst i
    exact hi.ne' (hall k)

theorem CorankOneRelation.relation_eq_smul {K j : ℕ}
    {v : Fin (j + 2) → RootSpace K} (R : CorankOneRelation v)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = j + 1)
    (d : Fin (j + 2) → ℝ) (hd : ∑ i, d i • v i = 0) :
    ∃ t : ℝ, d = fun i => t * R.coeff i := by
  obtain ⟨r, hr⟩ := R.exists_pos
  have hcr : R.coeff r ≠ 0 := hr.ne'
  let t := d r / R.coeff r
  let e : Fin (j + 2) → ℝ := fun i => d i - t * R.coeff i
  have her : e r = 0 := by
    dsimp [e, t]
    rw [div_mul_cancel₀ _ hcr, sub_self]
  have he : ∑ i, e i • v i = 0 := by
    calc
      (∑ i, e i • v i) =
          (∑ i, d i • v i) - t • ∑ i, R.coeff i • v i := by
        change (∑ i, (d i - t * R.coeff i) • v i) = _
        rw [show (∑ i, (d i - t * R.coeff i) • v i) =
            ∑ i, (d i • v i - (t * R.coeff i) • v i) by
          apply Fintype.sum_congr
          intro i
          exact sub_smul (R := ℝ) (d i) (t * R.coeff i) (v i)]
        rw [Finset.sum_sub_distrib, Finset.smul_sum]
        congr 1
        apply Fintype.sum_congr
        intro i
        rw [smul_smul]
      _ = 0 := by rw [hd, R.sum_eq_zero, smul_zero, sub_zero]
  have hedel : ∀ k : Fin (j + 1), e (r.succAbove k) = 0 := by
    apply (Fintype.linearIndependent_iff.mp
      (R.deleteFamily_linearIndependent hrank r hcr))
    change (∑ k, e (r.succAbove k) • v (r.succAbove k)) = 0
    have he' := he
    rw [Fin.sum_univ_succAbove (fun i => e i • v i) r, her,
      zero_smul, zero_add] at he'
    exact he'
  refine ⟨t, funext fun i => ?_⟩
  have hei : e i = 0 := by
    by_cases hir : i = r
    · simpa [hir] using her
    · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hir
      simpa [← hk] using hedel k
  exact sub_eq_zero.mp hei

theorem CorankOneRelation.positiveSpan_delete_inter {K j : ℕ}
    {v : Fin (j + 2) → RootSpace K} (R : CorankOneRelation v)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = j + 1)
    {i k : Fin (j + 2)} (hik : i ≠ k)
    (hi : 0 < R.coeff i) (hk : 0 < R.coeff k) :
    ∃ ik : Fin (j + 1), i.succAbove ik = k ∧
      positiveSpan (deleteFamily v i) ∩ positiveSpan (deleteFamily v k) =
        positiveSpan (deleteOne (deleteFamily v i) ik) := by
  classical
  obtain ⟨ik, hik'⟩ := Fin.exists_succAbove_eq hik.symm
  refine ⟨ik, hik', ?_⟩
  ext x
  constructor
  · rintro ⟨⟨a, ha, hax⟩, ⟨b, hb, hbx⟩⟩
    let A := insertDeleteCoefficients i a
    let B := insertDeleteCoefficients k b
    have hA_nonneg : ∀ r, 0 ≤ A r := by
      intro r
      by_cases hri : r = i
      · subst r
        simp [A]
      · obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq hri
        subst r
        simpa [A] using ha q
    have hB_nonneg : ∀ r, 0 ≤ B r := by
      intro r
      by_cases hrk : r = k
      · subst r
        simp [B]
      · obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq hrk
        subst r
        simpa [B] using hb q
    have hAsum : ∑ r, A r • v r = x := by
      rw [sum_insertDeleteCoefficients]
      exact hax
    have hBsum : ∑ r, B r • v r = x := by
      rw [sum_insertDeleteCoefficients]
      exact hbx
    let d : Fin (j + 2) → ℝ := fun r => A r - B r
    have hd : ∑ r, d r • v r = 0 := by
      change (∑ r, (A r - B r) • v r) = 0
      rw [show (∑ r, (A r - B r) • v r) =
          ∑ r, (A r • v r - B r • v r) by
        apply Fintype.sum_congr
        intro r
        exact sub_smul (R := ℝ) (A r) (B r) (v r),
        Finset.sum_sub_distrib, hAsum, hBsum, sub_self]
    obtain ⟨t, ht⟩ := R.relation_eq_smul hrank d hd
    have hti : t ≤ 0 := by
      have hdi := congrFun ht i
      have hAi : A i = 0 := by simp [A]
      change A i - B i = t * R.coeff i at hdi
      rw [hAi, zero_sub] at hdi
      nlinarith [hB_nonneg i]
    have htk : 0 ≤ t := by
      have hdk := congrFun ht k
      have hBk : B k = 0 := by simp [B]
      change A k - B k = t * R.coeff k at hdk
      rw [hBk, sub_zero] at hdk
      nlinarith [hA_nonneg k]
    have ht0 : t = 0 := le_antisymm hti htk
    have hAB : A = B := by
      funext r
      have hdr := congrFun ht r
      change A r - B r = t * R.coeff r at hdr
      rw [ht0, zero_mul] at hdr
      exact sub_eq_zero.mp hdr
    have haik : a ik = 0 := by
      have hAk : A k = 0 := by rw [hAB]; simp [B]
      rw [← hik'] at hAk
      simpa [A] using hAk
    refine ⟨fun q => a (ik.succAbove q), fun q => ha _, ?_⟩
    change (∑ q, a (ik.succAbove q) •
      deleteFamily v i (ik.succAbove q)) = x
    rw [← hax]
    have hsplit := Fin.sum_univ_succAbove
      (fun r => a r • deleteFamily v i r) ik
    rw [haik, zero_smul, zero_add] at hsplit
    exact hsplit.symm
  · intro hx
    constructor
    · exact positiveSpan_deleteOne_subset (deleteFamily v i) ik hx
    · obtain ⟨z, hz, hzx⟩ := hx
      let a := insertDeleteCoefficients ik z
      let A := insertDeleteCoefficients i a
      have hA_nonneg : ∀ r, 0 ≤ A r := by
        intro r
        by_cases hri : r = i
        · subst r
          simp [A]
        · obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq hri
          subst r
          by_cases hqik : q = ik
          · subst q
            simp [A, a]
          · obtain ⟨p, hp⟩ := Fin.exists_succAbove_eq hqik
            subst q
            simpa [A, a] using hz p
      have hAsum : ∑ r, A r • v r = x := by
        rw [sum_insertDeleteCoefficients, sum_insertDeleteCoefficients]
        exact hzx
      have hAk : A k = 0 := by
        rw [← hik']
        simp [A, a]
      refine ⟨fun q => A (k.succAbove q), fun q => hA_nonneg _, ?_⟩
      rw [← hAsum, Fin.sum_univ_succAbove (fun r => A r • v r) k,
        hAk, zero_smul, zero_add]
      rfl

noncomputable def CorankOneRelation.positiveIndices {K j : ℕ}
    {v : Fin (j + 2) → RootSpace K} (R : CorankOneRelation v) :
    Finset (Fin (j + 2)) := Finset.univ.filter fun i => 0 < R.coeff i

noncomputable def CorankOneRelation.negativeIndices {K j : ℕ}
    {v : Fin (j + 2) → RootSpace K} (R : CorankOneRelation v) :
    Finset (Fin (j + 2)) := Finset.univ.filter fun i => R.coeff i < 0

theorem CorankOneRelation.positiveIndices_nonempty {K j : ℕ}
    {v : Fin (j + 2) → RootSpace K} (R : CorankOneRelation v) :
    R.positiveIndices.Nonempty := by
  obtain ⟨i, hi⟩ := R.exists_pos
  exact ⟨i, by simp [CorankOneRelation.positiveIndices, hi]⟩

theorem CorankOneRelation.negativeIndices_nonempty {K j : ℕ}
    {v : Fin (j + 2) → RootSpace K} (R : CorankOneRelation v) :
    R.negativeIndices.Nonempty := by
  obtain ⟨i, hi⟩ := R.exists_neg
  exact ⟨i, by simp [CorankOneRelation.negativeIndices, hi]⟩

theorem CorankOneRelation.exists_mem_positiveSpan_delete_positive {K j : ℕ}
    {v : Fin (j + 2) → RootSpace K} (R : CorankOneRelation v)
    {x : RootSpace K} (hx : x ∈ positiveSpan v) :
    ∃ r, r ∈ R.positiveIndices ∧ x ∈ positiveSpan (deleteFamily v r) := by
  classical
  obtain ⟨a, ha, hax⟩ := hx
  obtain ⟨r, hr, hmin⟩ := Finset.exists_min_image R.positiveIndices
    (fun i => a i / R.coeff i) R.positiveIndices_nonempty
  have hcr : 0 < R.coeff r := by
    simpa [CorankOneRelation.positiveIndices] using hr
  let t : ℝ := a r / R.coeff r
  have ht : 0 ≤ t := div_nonneg (ha r) hcr.le
  let b : Fin (j + 2) → ℝ := fun i => a i - t * R.coeff i
  have hb : ∀ i, 0 ≤ b i := by
    intro i
    by_cases hi : 0 < R.coeff i
    · have himem : i ∈ R.positiveIndices := by
        simp [CorankOneRelation.positiveIndices, hi]
      have hle := hmin i himem
      have hmul : t * R.coeff i ≤ a i :=
        (le_div_iff₀ hi).mp hle
      exact sub_nonneg.mpr hmul
    · have hci : R.coeff i ≤ 0 := le_of_not_gt hi
      dsimp [b]
      nlinarith [ha i, mul_nonpos_of_nonneg_of_nonpos ht hci]
  have hbr : b r = 0 := by
    dsimp [b, t]
    rw [div_mul_cancel₀ _ hcr.ne']
    exact sub_self _
  have hbsum : ∑ i, b i • v i = x := by
    calc
      (∑ i, b i • v i) =
          (∑ i, a i • v i) - t • ∑ i, R.coeff i • v i := by
        change (∑ i, (a i - t * R.coeff i) • v i) = _
        rw [show (∑ i, (a i - t * R.coeff i) • v i) =
            ∑ i, (a i • v i - (t * R.coeff i) • v i) by
          apply Fintype.sum_congr
          intro i
          exact sub_smul (R := ℝ) (a i) (t * R.coeff i) (v i)]
        rw [Finset.sum_sub_distrib, Finset.smul_sum]
        congr 1
        apply Fintype.sum_congr
        intro i
        rw [smul_smul]
      _ = x := by rw [hax, R.sum_eq_zero, smul_zero, sub_zero]
  refine ⟨r, hr, fun i => b (r.succAbove i), fun i => hb _, ?_⟩
  rw [← hbsum, Fin.sum_univ_succAbove (fun i => b i • v i) r, hbr,
    zero_smul, zero_add]
  rfl

noncomputable def CorankOneRelation.negate {K j : ℕ}
    {v : Fin (j + 2) → RootSpace K} (R : CorankOneRelation v) :
    CorankOneRelation v where
  coeff i := -R.coeff i
  sum_eq_zero := by
    calc
      (∑ i, (-R.coeff i) • v i) = -(∑ i, R.coeff i • v i) := by
        rw [show (∑ i, (-R.coeff i) • v i) =
            ∑ i, -(R.coeff i • v i) by
          apply Fintype.sum_congr
          intro i
          exact neg_smul (R := ℝ) (R.coeff i) (v i)]
        rw [Finset.sum_neg_distrib]
      _ = 0 := by rw [R.sum_eq_zero, neg_zero]
  exists_pos := by
    obtain ⟨i, hi⟩ := R.exists_neg
    exact ⟨i, neg_pos.mpr hi⟩
  exists_neg := by
    obtain ⟨i, hi⟩ := R.exists_pos
    exact ⟨i, neg_neg_of_pos hi⟩

theorem CorankOneRelation.negate_positiveIndices {K j : ℕ}
    {v : Fin (j + 2) → RootSpace K} (R : CorankOneRelation v) :
    R.negate.positiveIndices = R.negativeIndices := by
  ext i
  simp [CorankOneRelation.negate, CorankOneRelation.positiveIndices,
    CorankOneRelation.negativeIndices]

theorem CorankOneRelation.negativeSpan_delete_inter {K j : ℕ}
    {v : Fin (j + 2) → RootSpace K} (R : CorankOneRelation v)
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = j + 1)
    {i k : Fin (j + 2)} (hik : i ≠ k)
    (hi : R.coeff i < 0) (hk : R.coeff k < 0) :
    ∃ ik : Fin (j + 1), i.succAbove ik = k ∧
      positiveSpan (deleteFamily v i) ∩ positiveSpan (deleteFamily v k) =
        positiveSpan (deleteOne (deleteFamily v i) ik) := by
  apply R.negate.positiveSpan_delete_inter hrank hik
  · exact neg_pos.mpr hi
  · exact neg_pos.mpr hk

theorem CorankOneRelation.exists_mem_positiveSpan_delete_negative {K j : ℕ}
    {v : Fin (j + 2) → RootSpace K} (R : CorankOneRelation v)
    {x : RootSpace K} (hx : x ∈ positiveSpan v) :
    ∃ r, r ∈ R.negativeIndices ∧ x ∈ positiveSpan (deleteFamily v r) := by
  obtain ⟨r, hr, hx⟩ := R.negate.exists_mem_positiveSpan_delete_positive hx
  exact ⟨r, by simpa [R.negate_positiveIndices] using hr, hx⟩

noncomputable def dependentRadialPolytope {K j : ℕ}
    (v : Fin (j + 2) → RootSpace K)
    (hzero : (0 : RootSpace K) ∉ convexHull ℝ (Set.range v))
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = j + 1) :
    SphericalPolytope K j where
  cone := familyCone v
  pointed := positiveSpan_pointed v hzero
  dimension := hrank
  nontrivial := by
    change ∃ i : Fin (j + 2), v i ≠ 0
    refine ⟨0, ?_⟩
    intro hv
    apply hzero
    apply subset_convexHull ℝ (Set.range v)
    exact ⟨0, hv⟩

noncomputable def CorankOneRelation.positivePiece {K j : ℕ}
    {v : Fin (j + 2) → RootSpace K} (R : CorankOneRelation v)
    (hzero : (0 : RootSpace K) ∉ convexHull ℝ (Set.range v))
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = j + 1)
    (k : Fin R.positiveIndices.card) : SphericalPolytope K j :=
  let r := (R.positiveIndices.equivFin.symm k).1
  radialPolytope (deleteFamily v r)
    (zero_not_mem_convexHull_deleteFamily v hzero r)
    (R.deleteFamily_linearIndependent hrank r (by
      have hm := (R.positiveIndices.equivFin.symm k).2
      have hp : 0 < R.coeff r :=
        (Finset.mem_filter.mp hm).2
      exact hp.ne'))

theorem CorankOneRelation.positivePieces_cover {K j : ℕ}
    {v : Fin (j + 2) → RootSpace K} (R : CorankOneRelation v)
    (hzero : (0 : RootSpace K) ∉ convexHull ℝ (Set.range v))
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = j + 1) :
    (dependentRadialPolytope v hzero hrank).carrier =
      ⋃ k, (R.positivePiece hzero hrank k).carrier := by
  ext x
  constructor
  · intro hx
    obtain ⟨r, hr, hxr⟩ := R.exists_mem_positiveSpan_delete_positive hx
    let k := R.positiveIndices.equivFin ⟨r, hr⟩
    apply Set.mem_iUnion.mpr
    refine ⟨k, ?_⟩
    change (x : RootSpace K) ∈ positiveSpan
      (deleteFamily v (R.positiveIndices.equivFin.symm k).1)
    simpa [k] using hxr
  · intro hx
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
    let r := (R.positiveIndices.equivFin.symm k).1
    change (x : RootSpace K) ∈ positiveSpan v
    change (x : RootSpace K) ∈ positiveSpan (deleteFamily v r) at hxk
    have hxk' : (x : RootSpace K) ∈
        (familyCone (deleteFamily v r)).carrier := hxk
    rw [← radial_subcone_delete_carrier] at hxk'
    exact (familyCone v).subcone_carrier_subset (Finset.univ.erase r) hxk'

theorem FiniteCone.isExposedFaceOf_self {K : ℕ} (C : FiniteCone K) :
    C.IsExposedFaceOf C := by
  refine ⟨0, fun _ _ => le_rfl, ?_⟩
  ext x
  simp

/-- The positive side of a corank-one circuit is a genuine face-to-face
spherical subdivision of its dependent radial cone. -/
noncomputable def CorankOneRelation.positiveSubdivision {K j : ℕ}
    {v : Fin (j + 2) → RootSpace K} (R : CorankOneRelation v)
    (hzero : (0 : RootSpace K) ∉ convexHull ℝ (Set.range v))
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = j + 1) :
    SphericalSubdivision (dependentRadialPolytope v hzero hrank) where
  pieceCount := R.positiveIndices.card
  piece := R.positivePiece hzero hrank
  nonempty := Finset.card_pos.mpr R.positiveIndices_nonempty
  covers := R.positivePieces_cover hzero hrank
  interiors_disjoint := by
    intro a b hab
    rw [Set.disjoint_left]
    intro x hxa hxb
    let i := (R.positiveIndices.equivFin.symm a).1
    let k := (R.positiveIndices.equivFin.symm b).1
    have hi : 0 < R.coeff i :=
      (Finset.mem_filter.mp (R.positiveIndices.equivFin.symm a).2).2
    have hk : 0 < R.coeff k :=
      (Finset.mem_filter.mp (R.positiveIndices.equivFin.symm b).2).2
    have hik : i ≠ k := by
      intro heq
      apply hab
      apply R.positiveIndices.equivFin.symm.injective
      exact Subtype.ext heq
    obtain ⟨ik, hik', hinter⟩ :=
      R.positiveSpan_delete_inter hrank hik hi hk
    have hxinter : (x : RootSpace K) ∈
        positiveSpan (deleteOne (deleteFamily v i) ik) := by
      rw [← hinter]
      exact ⟨intrinsicInterior_subset hxa, intrinsicInterior_subset hxb⟩
    have hli := R.deleteFamily_linearIndependent hrank i hi.ne'
    have hpos := independentCoordinateFunctional_pos_on_intrinsicInterior
      (deleteFamily v i) hli ik hxa
    have hcoord : independentCoordinateFunctional
        (deleteFamily v i) hli ik x = 0 := by
      obtain ⟨c, hc, hcx⟩ := hxinter
      change (∑ q, c q • deleteFamily v i (ik.succAbove q)) = x at hcx
      rw [← hcx, map_sum]
      simp_rw [map_smul, independentCoordinateFunctional_apply]
      simp
    exact (ne_of_gt hpos) hcoord
  common_face := by
    intro a b _
    by_cases hab : a = b
    · subst b
      refine ⟨(R.positivePiece hzero hrank a).cone, ?_,
        FiniteCone.isExposedFaceOf_self _, FiniteCone.isExposedFaceOf_self _⟩
      exact (Set.inter_self _).symm
    · let i := (R.positiveIndices.equivFin.symm a).1
      let k := (R.positiveIndices.equivFin.symm b).1
      have hi : 0 < R.coeff i :=
        (Finset.mem_filter.mp (R.positiveIndices.equivFin.symm a).2).2
      have hk : 0 < R.coeff k :=
        (Finset.mem_filter.mp (R.positiveIndices.equivFin.symm b).2).2
      have hik : i ≠ k := by
        intro heq
        apply hab
        apply R.positiveIndices.equivFin.symm.injective
        exact Subtype.ext heq
      obtain ⟨ik, hik', hinter⟩ :=
        R.positiveSpan_delete_inter hrank hik hi hk
      let D := familyCone (deleteOne (deleteFamily v i) ik)
      have hlii := R.deleteFamily_linearIndependent hrank i hi.ne'
      have hfacei : D.IsExposedFaceOf (familyCone (deleteFamily v i)) :=
        familyCone_deleteOne_isExposedFaceOf (deleteFamily v i) hlii ik
      obtain ⟨ki, hki', hinter'⟩ :=
        R.positiveSpan_delete_inter hrank hik.symm hk hi
      let D' := familyCone (deleteOne (deleteFamily v k) ki)
      have hlik := R.deleteFamily_linearIndependent hrank k hk.ne'
      have hfacek' : D'.IsExposedFaceOf (familyCone (deleteFamily v k)) :=
        familyCone_deleteOne_isExposedFaceOf (deleteFamily v k) hlik ki
      have hDD' : D.carrier = D'.carrier := by
        change positiveSpan (deleteOne (deleteFamily v i) ik) =
          positiveSpan (deleteOne (deleteFamily v k) ki)
        rw [← hinter, ← hinter', Set.inter_comm]
      have hfacek : D.IsExposedFaceOf (familyCone (deleteFamily v k)) := by
        obtain ⟨ell, hell, heq⟩ := hfacek'
        exact ⟨ell, hell, hDD'.trans heq⟩
      refine ⟨D, ?_, hfacei, hfacek⟩
      change positiveSpan (deleteOne (deleteFamily v i) ik) =
        positiveSpan (deleteFamily v i) ∩ positiveSpan (deleteFamily v k)
      exact hinter.symm

noncomputable def CorankOneRelation.negativePiece {K j : ℕ}
    {v : Fin (j + 2) → RootSpace K} (R : CorankOneRelation v)
    (hzero : (0 : RootSpace K) ∉ convexHull ℝ (Set.range v))
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = j + 1)
    (k : Fin R.negativeIndices.card) : SphericalPolytope K j :=
  let r := (R.negativeIndices.equivFin.symm k).1
  radialPolytope (deleteFamily v r)
    (zero_not_mem_convexHull_deleteFamily v hzero r)
    (R.deleteFamily_linearIndependent hrank r (by
      have hm := (R.negativeIndices.equivFin.symm k).2
      have hn : R.coeff r < 0 :=
        (Finset.mem_filter.mp hm).2
      exact hn.ne))

theorem CorankOneRelation.negativePieces_cover {K j : ℕ}
    {v : Fin (j + 2) → RootSpace K} (R : CorankOneRelation v)
    (hzero : (0 : RootSpace K) ∉ convexHull ℝ (Set.range v))
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = j + 1) :
    (dependentRadialPolytope v hzero hrank).carrier =
      ⋃ k, (R.negativePiece hzero hrank k).carrier := by
  ext x
  constructor
  · intro hx
    obtain ⟨r, hr, hxr⟩ := R.exists_mem_positiveSpan_delete_negative hx
    let k := R.negativeIndices.equivFin ⟨r, hr⟩
    apply Set.mem_iUnion.mpr
    refine ⟨k, ?_⟩
    change (x : RootSpace K) ∈ positiveSpan
      (deleteFamily v (R.negativeIndices.equivFin.symm k).1)
    simpa [k] using hxr
  · intro hx
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
    let r := (R.negativeIndices.equivFin.symm k).1
    change (x : RootSpace K) ∈ positiveSpan v
    change (x : RootSpace K) ∈ positiveSpan (deleteFamily v r) at hxk
    have hxk' : (x : RootSpace K) ∈
        (familyCone (deleteFamily v r)).carrier := hxk
    rw [← radial_subcone_delete_carrier] at hxk'
    exact (familyCone v).subcone_carrier_subset (Finset.univ.erase r) hxk'

/-- The negative side is the positive circuit subdivision for the negated
relation. -/
noncomputable def CorankOneRelation.negativeSubdivision {K j : ℕ}
    {v : Fin (j + 2) → RootSpace K} (R : CorankOneRelation v)
    (hzero : (0 : RootSpace K) ∉ convexHull ℝ (Set.range v))
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = j + 1) :
    SphericalSubdivision (dependentRadialPolytope v hzero hrank) :=
  R.negate.positiveSubdivision hzero hrank

theorem CorankOneRelation.sum_positive_radialChains {K j : ℕ}
    {v : Fin (j + 2) → RootSpace K} (R : CorankOneRelation v)
    (hzero : (0 : RootSpace K) ∉ convexHull ℝ (Set.range v))
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = j + 1) :
    (∑ r ∈ R.positiveIndices, radialChain (deleteFamily v r)) =
      polytopeClass (dependentRadialPolytope v hzero hrank) := by
  classical
  have hsub := subdivision_relation (R.positiveSubdivision hzero hrank)
  calc
    (∑ r ∈ R.positiveIndices, radialChain (deleteFamily v r)) =
        ∑ r : {r // r ∈ R.positiveIndices},
          radialChain (deleteFamily v r.1) := by
      exact Finset.sum_subtype R.positiveIndices (fun _ => Iff.rfl) _
    _ = ∑ k : Fin R.positiveIndices.card,
          radialChain (deleteFamily v (R.positiveIndices.equivFin.symm k).1) := by
      apply Fintype.sum_equiv R.positiveIndices.equivFin
      intro r
      simp
    _ = ∑ k : Fin R.positiveIndices.card,
          polytopeClass (R.positivePiece hzero hrank k) := by
      apply Fintype.sum_congr
      intro k
      let r := (R.positiveIndices.equivFin.symm k).1
      have hr : 0 < R.coeff r :=
        (Finset.mem_filter.mp (R.positiveIndices.equivFin.symm k).2).2
      exact radialChain_of_independent _
        (zero_not_mem_convexHull_deleteFamily v hzero r)
        (R.deleteFamily_linearIndependent hrank r hr.ne')
    _ = polytopeClass (dependentRadialPolytope v hzero hrank) := hsub.symm

theorem CorankOneRelation.sum_negative_radialChains {K j : ℕ}
    {v : Fin (j + 2) → RootSpace K} (R : CorankOneRelation v)
    (hzero : (0 : RootSpace K) ∉ convexHull ℝ (Set.range v))
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = j + 1) :
    (∑ r ∈ R.negativeIndices, radialChain (deleteFamily v r)) =
      polytopeClass (dependentRadialPolytope v hzero hrank) := by
  simpa [R.negate_positiveIndices] using
    R.negate.sum_positive_radialChains hzero hrank

/-- Lemma 5.4 in the corank-one case: the two circuit subdivisions cancel
over `F₂`, while zero-coefficient deletions contribute zero by dependence. -/
theorem CorankOneRelation.sum_radialChains_eq_zero {K j : ℕ}
    {v : Fin (j + 2) → RootSpace K} (R : CorankOneRelation v)
    (hzero : (0 : RootSpace K) ∉ convexHull ℝ (Set.range v))
    (hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = j + 1) :
    (∑ r, radialChain (deleteFamily v r)) = 0 := by
  classical
  have hpoint : ∀ r,
      radialChain (deleteFamily v r) =
        (if 0 < R.coeff r then radialChain (deleteFamily v r) else 0) +
        (if R.coeff r < 0 then radialChain (deleteFamily v r) else 0) := by
    intro r
    by_cases hp : 0 < R.coeff r
    · simp [hp, not_lt.mpr hp.le]
    · by_cases hn : R.coeff r < 0
      · simp [hp, hn]
      · have hz : R.coeff r = 0 := le_antisymm (not_lt.mp hp) (not_lt.mp hn)
        have hdep := R.deleteFamily_dependent_of_coefficient_eq_zero r hz
        rw [radialChain_of_dependent _
          (zero_not_mem_convexHull_deleteFamily v hzero r) hdep]
        simp [hp, hn]
  calc
    (∑ r, radialChain (deleteFamily v r)) =
        ∑ r, ((if 0 < R.coeff r then radialChain (deleteFamily v r) else 0) +
          (if R.coeff r < 0 then radialChain (deleteFamily v r) else 0)) := by
      apply Fintype.sum_congr
      exact hpoint
    _ = (∑ r ∈ R.positiveIndices, radialChain (deleteFamily v r)) +
        ∑ r ∈ R.negativeIndices, radialChain (deleteFamily v r) := by
      rw [Finset.sum_add_distrib]
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      rfl
    _ = polytopeClass (dependentRadialPolytope v hzero hrank) +
        polytopeClass (dependentRadialPolytope v hzero hrank) := by
      rw [R.sum_positive_radialChains hzero hrank,
        R.sum_negative_radialChains hzero hrank]
    _ = 0 := by
      calc
        polytopeClass (dependentRadialPolytope v hzero hrank) +
            polytopeClass (dependentRadialPolytope v hzero hrank) =
            ((1 : F₂) + 1) •
              polytopeClass (dependentRadialPolytope v hzero hrank) := by
          rw [add_smul, one_smul]
        _ = 0 := by
          have htwo : (1 : F₂) + 1 = 0 := by decide
          rw [htwo, zero_smul]

/-- Boundary of a radial generator before the global polyhedral boundary has
been descended through all subdivision relations.  Its nonzero branch is the
intrinsic facet boundary of the represented simplicial cone. -/
noncomputable def radialBoundary {K j : ℕ}
    (v : Fin (j + 2) → RootSpace K) : PolyChain K j := by
  classical
  exact if hzero : (0 : RootSpace K) ∉ convexHull ℝ (Set.range v) then
      if hli : LinearIndependent ℝ v then
        polytopeBoundaryClass (radialPolytope v hzero hli)
      else 0
    else 0

/-- The positive-radial branch of Lemma 5.6, including both types of
degeneracy.  A dependent family has either lower rank, when every deletion
vanishes, or corank one, when the two circuit subdivisions cancel. -/
theorem radialBoundary_eq_sum_of_zero_not_mem {K j : ℕ}
    (v : Fin (j + 2) → RootSpace K)
    (hzero : (0 : RootSpace K) ∉ convexHull ℝ (Set.range v)) :
    radialBoundary v = ∑ r, radialChain (deleteFamily v r) := by
  classical
  by_cases hli : LinearIndependent ℝ v
  · rw [radialBoundary, dif_pos hzero, dif_pos hli,
      polytopeBoundaryClass_radialPolytope]
    apply Fintype.sum_congr
    intro r
    exact (radialChain_deleteFamily_of_independent v hzero hli r).symm
  · rw [radialBoundary, dif_pos hzero, dif_neg hli]
    have hranklt : Module.finrank ℝ
        (Submodule.span ℝ (Set.range v)) < j + 2 := by
      have hle : Module.finrank ℝ
          (Submodule.span ℝ (Set.range v)) ≤ j + 2 := by
        simpa only [Set.finrank, Fintype.card_fin] using
          (finrank_range_le_card (R := ℝ) v)
      apply lt_of_le_of_ne hle
      intro heq
      apply hli
      apply linearIndependent_iff_card_eq_finrank_span.mpr
      simpa only [Fintype.card_fin] using heq.symm
    by_cases hranklow : Module.finrank ℝ
        (Submodule.span ℝ (Set.range v)) < j + 1
    · exact (radialChain_deleteFamily_sum_zero_of_rank_lt v hzero hranklow).symm
    · have hrank : Module.finrank ℝ
          (Submodule.span ℝ (Set.range v)) = j + 1 := by omega
      let R := (exists_corankOneRelation v hzero hrank).some
      exact (R.sum_radialChains_eq_zero hzero hrank).symm

end Norine
