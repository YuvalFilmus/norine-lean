import Norine.PolyhedralDescent

/-!
# Boundary compatibility for elementary splits
-/

namespace Norine

theorem FiniteCone.nonnegative_on_carrier_of_generators {K : ℕ}
    (C : FiniteCone K) (f : RootSpace K →ₗ[ℝ] ℝ)
    (hf : ∀ i, 0 ≤ f (C.generator i)) :
    ∀ x ∈ C.carrier, 0 ≤ f x := by
  rintro x ⟨c, hc, rfl⟩
  rw [map_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [map_smul]
  exact mul_nonneg (hc i) (hf i)

noncomputable def FiniteCone.farkasCoefficient {K : ℕ}
    (C : FiniteCone K) (ell f : RootSpace K →ₗ[ℝ] ℝ) : ℝ := by
  classical
  exact if h : Nonempty (HalfspaceNegative C.generator ell) then
    let values := Finset.univ.image fun k : HalfspaceNegative C.generator ell =>
      max 0 (-f (C.generator k.1) / (-ell (C.generator k.1)))
    values.max' (by
      obtain ⟨k⟩ := h
      exact ⟨_, Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩)
    else 0

theorem FiniteCone.farkasCoefficient_nonneg {K : ℕ}
    (C : FiniteCone K) (ell f : RootSpace K →ₗ[ℝ] ℝ) :
    0 ≤ C.farkasCoefficient ell f := by
  classical
  unfold farkasCoefficient
  split
  next h =>
    let values := Finset.univ.image fun k : HalfspaceNegative C.generator ell =>
      max 0 (-f (C.generator k.1) / (-ell (C.generator k.1)))
    have hm := values.max'_mem (by
      obtain ⟨k⟩ := h
      exact ⟨_, Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩)
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hm
    rw [← hk]
    exact le_max_left _ _
  next h => exact le_rfl

theorem FiniteCone.le_farkasCoefficient {K : ℕ}
    (C : FiniteCone K) (ell f : RootSpace K →ₗ[ℝ] ℝ)
    (k : HalfspaceNegative C.generator ell) :
    -f (C.generator k.1) / (-ell (C.generator k.1)) ≤
      C.farkasCoefficient ell f := by
  classical
  have hn : Nonempty (HalfspaceNegative C.generator ell) := ⟨k⟩
  rw [farkasCoefficient, dif_pos hn]
  let values := Finset.univ.image fun i : HalfspaceNegative C.generator ell =>
    max 0 (-f (C.generator i.1) / (-ell (C.generator i.1)))
  calc
    _ ≤ max 0 (-f (C.generator k.1) / (-ell (C.generator k.1))) :=
      le_max_right _ _
    _ ≤ values.max' (by
        exact ⟨_, Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩) :=
      Finset.le_max' values _
        (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)

theorem FiniteCone.farkasCoefficient_le_positive_ratio {K : ℕ}
    (C : FiniteCone K) (ell f : RootSpace K →ₗ[ℝ] ℝ)
    (hf : ∀ x ∈ (C.intersectHalfspace ell).carrier, 0 ≤ f x)
    (i : HalfspacePositive C.generator ell) :
    C.farkasCoefficient ell f ≤ f (C.generator i.1) / ell (C.generator i.1) := by
  classical
  by_cases hn : Nonempty (HalfspaceNegative C.generator ell)
  · rw [farkasCoefficient, dif_pos hn]
    let values := Finset.univ.image fun k : HalfspaceNegative C.generator ell =>
      max 0 (-f (C.generator k.1) / (-ell (C.generator k.1)))
    apply (Finset.max'_le_iff values _).mpr
    intro y hy
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
    have hiCut : C.generator i.1 ∈ (C.intersectHalfspace ell).carrier := by
      rw [C.intersectHalfspace_carrier ell]
      exact ⟨C.generator_mem_carrier i.1, i.2.le⟩
    have hfi : 0 ≤ f (C.generator i.1) := hf _ hiCut
    have hratio0 : 0 ≤ f (C.generator i.1) / ell (C.generator i.1) :=
      div_nonneg hfi i.2.le
    apply max_le hratio0
    have hcross : halfspaceGenerator C.generator ell (Sum.inr (i, k)) ∈
        (C.intersectHalfspace ell).carrier := by
      rw [C.intersectHalfspace_carrier ell]
      exact positiveSpan_halfspaceGenerator_subset C.generator ell
        (generator_mem_positiveSpan' (halfspaceGenerator C.generator ell)
          (Sum.inr (i, k)))
    have hfcross := hf _ hcross
    simp only [halfspaceGenerator, map_add, map_smul, smul_eq_mul] at hfcross
    have hipos : ell (C.generator i.1) ≠ 0 := ne_of_gt i.2
    have hkpos : -ell (C.generator k.1) ≠ 0 := ne_of_gt (neg_pos.mpr k.2)
    apply (div_le_div_iff₀ (neg_pos.mpr k.2) i.2).mpr
    nlinarith
  · rw [farkasCoefficient, dif_neg hn]
    have hiCut : C.generator i.1 ∈ (C.intersectHalfspace ell).carrier := by
      rw [C.intersectHalfspace_carrier ell]
      exact ⟨C.generator_mem_carrier i.1, i.2.le⟩
    exact div_nonneg (hf _ hiCut) i.2.le

/-- Constructive finite-cone Farkas decomposition for one extra
half-space. -/
theorem FiniteCone.nonnegative_on_intersectHalfspace_decomposition {K : ℕ}
    (C : FiniteCone K) (ell f : RootSpace K →ₗ[ℝ] ℝ)
    (hf : ∀ x ∈ (C.intersectHalfspace ell).carrier, 0 ≤ f x) :
    ∃ g : RootSpace K →ₗ[ℝ] ℝ, (∀ x ∈ C.carrier, 0 ≤ g x) ∧
      ∃ a : ℝ, 0 ≤ a ∧ f = g + a • ell := by
  classical
  let a := C.farkasCoefficient ell f
  let g := f - a • ell
  have hgen : ∀ i, 0 ≤ g (C.generator i) := by
    intro i
    by_cases hi : 0 ≤ ell (C.generator i)
    · have hx : C.generator i ∈ (C.intersectHalfspace ell).carrier := by
        rw [C.intersectHalfspace_carrier ell]
        exact ⟨C.generator_mem_carrier i, hi⟩
      have hfi := hf _ hx
      dsimp [g]
      by_cases hell : ell (C.generator i) = 0
      · simp [hell, hfi]
      · have hellpos : 0 < ell (C.generator i) := lt_of_le_of_ne hi (Ne.symm hell)
        let ip : HalfspacePositive C.generator ell := ⟨i, hellpos⟩
        have ha := C.farkasCoefficient_le_positive_ratio ell f hf ip
        have hmul := mul_le_mul_of_nonneg_right ha hellpos.le
        rw [div_mul_cancel₀ _ (ne_of_gt hellpos)] at hmul
        linarith
    · let k : HalfspaceNegative C.generator ell :=
        ⟨i, lt_of_not_ge hi⟩
      have hkden : 0 < -ell (C.generator k.1) := neg_pos.mpr k.2
      have hle := C.le_farkasCoefficient ell f k
      have hmul := mul_le_mul_of_nonneg_right hle hkden.le
      have hcalc : -f (C.generator k.1) ≤
          a * (-ell (C.generator k.1)) := by
        rw [div_mul_cancel₀ _ (ne_of_gt hkden)] at hmul
        exact hmul
      dsimp [g]
      change 0 ≤ f (C.generator k.1) - a * ell (C.generator k.1)
      linarith
  refine ⟨g, C.nonnegative_on_carrier_of_generators g hgen,
    a, C.farkasCoefficient_nonneg ell f, ?_⟩
  simp [g]

theorem FiniteCone.exposedFace_finrank_lt_of_ne {K : ℕ}
    (C : FiniteCone K) (f : RootSpace K →ₗ[ℝ] ℝ)
    (hf : ∀ x ∈ C.carrier, 0 ≤ f x)
    (hne : {x | x ∈ C.carrier ∧ f x = 0} ≠ C.carrier) :
    Module.finrank ℝ (Submodule.span ℝ
        {x | x ∈ C.carrier ∧ f x = 0}) <
      Module.finrank ℝ (Submodule.span ℝ C.carrier) := by
  let S := Submodule.span ℝ {x | x ∈ C.carrier ∧ f x = 0}
  let T := Submodule.span ℝ C.carrier
  have hST : S ≤ T := Submodule.span_mono fun x hx => hx.1
  have hneST : S ≠ T := by
    intro heq
    apply hne
    ext x
    constructor
    · exact And.left
    · intro hxC
      have hxT : x ∈ T := Submodule.subset_span hxC
      rw [← heq] at hxT
      have hker : S ≤ LinearMap.ker f := by
        apply Submodule.span_le.mpr
        intro y hy
        exact hy.2
      exact ⟨hxC, LinearMap.mem_ker.mp (hker hxT)⟩
  exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hST hneST)

theorem FiniteCone.exposedFace_finrank_le_pred {K d : ℕ}
    (C : FiniteCone K) (f : RootSpace K →ₗ[ℝ] ℝ)
    (hf : ∀ x ∈ C.carrier, 0 ≤ f x)
    (hdim : Module.finrank ℝ (Submodule.span ℝ C.carrier) = d + 1)
    (hne : {x | x ∈ C.carrier ∧ f x = 0} ≠ C.carrier) :
    Module.finrank ℝ (Submodule.span ℝ
      {x | x ∈ C.carrier ∧ f x = 0}) ≤ d := by
  have hlt := C.exposedFace_finrank_lt_of_ne f hf hne
  rw [hdim] at hlt
  omega

theorem FiniteCone.mem_span_carrier_iff_exists_sub {K : ℕ}
    (C : FiniteCone K) (x : RootSpace K) :
    x ∈ Submodule.span ℝ C.carrier ↔
      ∃ u ∈ C.carrier, ∃ v ∈ C.carrier, u - v = x := by
  constructor
  · intro hx
    rw [C.span_carrier] at hx
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
    let u := ∑ i, max (c i) 0 • C.generator i
    let v := ∑ i, max (-c i) 0 • C.generator i
    have hu : u ∈ C.carrier := by
      exact ⟨fun i => max (c i) 0, fun i => le_max_right _ _, rfl⟩
    have hv : v ∈ C.carrier := by
      exact ⟨fun i => max (-c i) 0, fun i => le_max_right _ _, rfl⟩
    refine ⟨u, hu, v, hv, ?_⟩
    rw [← hc]
    simp only [u, v, ← Finset.sum_sub_distrib, ← sub_smul]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    by_cases hi : 0 ≤ c i
    · rw [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi)]
      simp
    · have hi' : c i ≤ 0 := le_of_not_ge hi
      rw [max_eq_right hi', max_eq_left (neg_nonneg.mpr hi')]
      rw [zero_smul, zero_sub]
      module
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact (Submodule.span ℝ C.carrier).sub_mem
      (Submodule.subset_span hu) (Submodule.subset_span hv)

theorem FiniteCone.span_kernel_section {K : ℕ}
    (C : FiniteCone K) (ell : RootSpace K →ₗ[ℝ] ℝ)
    (hpos : ∃ p ∈ C.carrier, 0 < ell p)
    (hneg : ∃ n ∈ C.carrier, ell n < 0) :
    Submodule.span ℝ {x | x ∈ C.carrier ∧ ell x = 0} =
      (Submodule.span ℝ C.carrier) ⊓ LinearMap.ker ell := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro x hx
    exact ⟨Submodule.subset_span hx.1, LinearMap.mem_ker.mpr hx.2⟩
  · intro x hx
    obtain ⟨u, hu, v, hv, huv⟩ :=
      (C.mem_span_carrier_iff_exists_sub x).mp hx.1
    have helluv : ell u = ell v := by
      have := LinearMap.mem_ker.mp hx.2
      rw [← huv, map_sub, sub_eq_zero] at this
      exact this
    let t := ell u
    obtain ⟨p, hpC, hppos⟩ := hpos
    obtain ⟨n, hnC, hnneg⟩ := hneg
    let w : RootSpace K :=
      if 0 ≤ t then (t / (-ell n)) • n else ((-t) / ell p) • p
    have hwC : w ∈ C.carrier := by
      dsimp [w]
      split
      next ht =>
        exact C.smul_mem_carrier (div_nonneg ht (neg_nonneg.mpr hnneg.le)) hnC
      next ht =>
        exact C.smul_mem_carrier
          (div_nonneg (neg_nonneg.mpr (le_of_not_ge ht)) hppos.le) hpC
    have hellw : ell w = -t := by
      dsimp [w]
      split
      next ht =>
        rw [map_smul, smul_eq_mul]
        rw [div_mul_eq_mul_div, div_neg,
          mul_div_cancel_right₀ t (ne_of_lt hnneg)]
      next ht =>
        rw [map_smul, smul_eq_mul]
        field_simp [ne_of_gt hppos]
    have huwC : u + w ∈ C.carrier := add_mem_positiveSpan C.generator hu hwC
    have hvwC : v + w ∈ C.carrier := add_mem_positiveSpan C.generator hv hwC
    have huw0 : ell (u + w) = 0 := by simp [map_add, hellw, t]
    have hvw0 : ell (v + w) = 0 := by
      rw [map_add, ← helluv, hellw]
      simp [t]
    have huSpan : u + w ∈ Submodule.span ℝ
        {y | y ∈ C.carrier ∧ ell y = 0} :=
      Submodule.subset_span ⟨huwC, huw0⟩
    have hvSpan : v + w ∈ Submodule.span ℝ
        {y | y ∈ C.carrier ∧ ell y = 0} :=
      Submodule.subset_span ⟨hvwC, hvw0⟩
    have hd := (Submodule.span ℝ
      {y | y ∈ C.carrier ∧ ell y = 0}).sub_mem huSpan hvSpan
    rw [add_sub_add_right_eq_sub, huv] at hd
    exact hd

noncomputable def FiniteCone.restrictedKernelEquivInf {K : ℕ}
    (C : FiniteCone K) (ell : RootSpace K →ₗ[ℝ] ℝ) :
    (ell.domRestrict (Submodule.span ℝ C.carrier)).ker ≃ₗ[ℝ]
      ↥((Submodule.span ℝ C.carrier) ⊓ LinearMap.ker ell) where
  toFun x := ⟨x.1.1, x.1.2, x.2⟩
  invFun x := ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem FiniteCone.finrank_span_kernel_section {K d : ℕ}
    (C : FiniteCone K) (ell : RootSpace K →ₗ[ℝ] ℝ)
    (hdim : Module.finrank ℝ (Submodule.span ℝ C.carrier) = d + 1)
    (hpos : ∃ p ∈ C.carrier, 0 < ell p)
    (hneg : ∃ n ∈ C.carrier, ell n < 0) :
    Module.finrank ℝ (Submodule.span ℝ
      {x | x ∈ C.carrier ∧ ell x = 0}) = d := by
  let T := Submodule.span ℝ C.carrier
  let L : T →ₗ[ℝ] ℝ := ell.domRestrict T
  have hpos0 := hpos
  obtain ⟨p, hpC, hppos⟩ := hpos
  have hrange : LinearMap.range L = ⊤ := by
    apply eq_top_iff.mpr
    intro y _
    let x : T := ⟨(y / ell p) • p,
      T.smul_mem (y / ell p) (Submodule.subset_span hpC)⟩
    refine ⟨x, ?_⟩
    change ell ((y / ell p) • p) = y
    rw [map_smul, smul_eq_mul]
    exact div_mul_cancel₀ y (ne_of_gt hppos)
  have hrank := LinearMap.finrank_range_add_finrank_ker
    (K := ℝ) (V := T) (V₂ := ℝ) L
  have hker : Module.finrank ℝ ↥L.ker = d := by
    have htop : Module.finrank ℝ ↥(⊤ : Submodule ℝ ℝ) = 1 := by simp
    rw [hrange, htop,
      show Module.finrank ℝ T = d + 1 by simpa [T] using hdim] at hrank
    omega
  rw [C.span_kernel_section ell hpos0 hneg]
  rw [← C.restrictedKernelEquivInf ell |>.finrank_eq]
  exact hker

noncomputable def FacetPresentation.ofFunctional {K j : ℕ}
    (P : SphericalPolytope K (j + 1))
    (f : RootSpace K →ₗ[ℝ] ℝ)
    (hf : ∀ x ∈ P.cone.carrier, 0 ≤ f x)
    (hdim : Module.finrank ℝ (Submodule.span ℝ
      {x | x ∈ P.cone.carrier ∧ f x = 0}) = j + 1) :
    FacetPresentation P := by
  let s := P.cone.exposedGeneratorSubset f
  have hcarrier : (P.cone.subcone s).carrier =
      {x | x ∈ P.cone.carrier ∧ f x = 0} :=
    P.cone.subcone_exposedGeneratorSubset_carrier f hf
  have hdim' : Module.finrank ℝ
      (Submodule.span ℝ (Set.range (P.cone.subcone s).generator)) = j + 1 := by
    rw [← (P.cone.subcone s).span_carrier, hcarrier, hdim]
  refine
    { generators := s
      exposed := ⟨f, hf, hcarrier⟩
      dimension := hdim'
      nontrivial := ?_ }
  by_contra h
  simp only [not_exists, not_not] at h
  have hz : (P.cone.subcone s).generator = 0 := funext h
  have hspan : Submodule.span ℝ
      (Set.range (P.cone.subcone s).generator) = ⊥ := by
    rw [hz]
    simp
  rw [hspan, finrank_bot] at hdim'
  omega

theorem FacetPresentation.ofFunctional_cone_carrier {K j : ℕ}
    (P : SphericalPolytope K (j + 1))
    (f : RootSpace K →ₗ[ℝ] ℝ)
    (hf : ∀ x ∈ P.cone.carrier, 0 ≤ f x)
    (hdim : Module.finrank ℝ (Submodule.span ℝ
      {x | x ∈ P.cone.carrier ∧ f x = 0}) = j + 1) :
    (FacetPresentation.ofFunctional P f hf hdim).toPolytope.cone.carrier =
      {x | x ∈ P.cone.carrier ∧ f x = 0} := by
  exact P.cone.subcone_exposedGeneratorSubset_carrier f hf

noncomputable def SphericalPolytope.positiveCutFacet {K j : ℕ}
    (P : SphericalPolytope K (j + 1))
    (ell : RootSpace K →ₗ[ℝ] ℝ)
    (hpos : ∃ x ∈ P.cone.carrier, 0 < ell x)
    (hneg : ∃ x ∈ P.cone.carrier, ell x < 0) :
    FacetPresentation (P.positivePart ell hpos) := by
  apply FacetPresentation.ofFunctional (P.positivePart ell hpos) ell
  · intro x hx
    rw [P.positivePart_cone_carrier ell hpos] at hx
    exact hx.2
  · have hdimC : Module.finrank ℝ
        (Submodule.span ℝ P.cone.carrier) = (j + 1) + 1 := by
      rw [P.cone.span_carrier, P.dimension]
    have hk := P.cone.finrank_span_kernel_section ell hdimC hpos hneg
    have hset : {x | x ∈ (P.positivePart ell hpos).cone.carrier ∧ ell x = 0} =
        {x | x ∈ P.cone.carrier ∧ ell x = 0} := by
      rw [P.positivePart_cone_carrier ell hpos]
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
      constructor
      · rintro ⟨⟨hxP, _⟩, hx0⟩
        exact ⟨hxP, hx0⟩
      · rintro ⟨hxP, hx0⟩
        exact ⟨⟨hxP, hx0.ge⟩, hx0⟩
    rw [hset, hk]

noncomputable def SphericalPolytope.negativeCutFacet {K j : ℕ}
    (P : SphericalPolytope K (j + 1))
    (ell : RootSpace K →ₗ[ℝ] ℝ)
    (hpos : ∃ x ∈ P.cone.carrier, 0 < ell x)
    (hneg : ∃ x ∈ P.cone.carrier, ell x < 0) :
    FacetPresentation (P.negativePart ell hneg) := by
  apply FacetPresentation.ofFunctional (P.negativePart ell hneg) (-ell)
  · intro x hx
    rw [P.negativePart_cone_carrier ell hneg] at hx
    simpa using hx.2
  · have hdimC : Module.finrank ℝ
        (Submodule.span ℝ P.cone.carrier) = (j + 1) + 1 := by
      rw [P.cone.span_carrier, P.dimension]
    have hk := P.cone.finrank_span_kernel_section ell hdimC hpos hneg
    have hset : {x | x ∈ (P.negativePart ell hneg).cone.carrier ∧ (-ell) x = 0} =
        {x | x ∈ P.cone.carrier ∧ ell x = 0} := by
      rw [P.negativePart_cone_carrier ell hneg]
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, LinearMap.neg_apply,
        neg_eq_zero]
      constructor
      · rintro ⟨⟨hxP, _⟩, hx0⟩
        exact ⟨hxP, hx0⟩
      · rintro ⟨hxP, hx0⟩
        exact ⟨⟨hxP, hx0.le⟩, hx0⟩
    rw [hset, hk]

theorem SphericalPolytope.positiveCutFacet_cone_carrier {K j : ℕ}
    (P : SphericalPolytope K (j + 1))
    (ell : RootSpace K →ₗ[ℝ] ℝ)
    (hpos : ∃ x ∈ P.cone.carrier, 0 < ell x)
    (hneg : ∃ x ∈ P.cone.carrier, ell x < 0) :
    (P.positiveCutFacet ell hpos hneg).toPolytope.cone.carrier =
      {x | x ∈ P.cone.carrier ∧ ell x = 0} := by
  change ((P.positivePart ell hpos).cone.subcone
    ((P.positivePart ell hpos).cone.exposedGeneratorSubset ell)).carrier = _
  rw [(P.positivePart ell hpos).cone.subcone_exposedGeneratorSubset_carrier ell
    (fun x hx => by
      rw [P.positivePart_cone_carrier ell hpos] at hx
      exact hx.2)]
  rw [P.positivePart_cone_carrier ell hpos]
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
  constructor
  · rintro ⟨⟨hxP, _⟩, hx0⟩; exact ⟨hxP, hx0⟩
  · rintro ⟨hxP, hx0⟩; exact ⟨⟨hxP, hx0.ge⟩, hx0⟩

theorem SphericalPolytope.negativeCutFacet_cone_carrier {K j : ℕ}
    (P : SphericalPolytope K (j + 1))
    (ell : RootSpace K →ₗ[ℝ] ℝ)
    (hpos : ∃ x ∈ P.cone.carrier, 0 < ell x)
    (hneg : ∃ x ∈ P.cone.carrier, ell x < 0) :
    (P.negativeCutFacet ell hpos hneg).toPolytope.cone.carrier =
      {x | x ∈ P.cone.carrier ∧ ell x = 0} := by
  change ((P.negativePart ell hneg).cone.subcone
    ((P.negativePart ell hneg).cone.exposedGeneratorSubset (-ell))).carrier = _
  rw [(P.negativePart ell hneg).cone.subcone_exposedGeneratorSubset_carrier (-ell)
    (fun x hx => by
      rw [P.negativePart_cone_carrier ell hneg] at hx
      simpa using hx.2)]
  rw [P.negativePart_cone_carrier ell hneg]
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_inter_iff, LinearMap.neg_apply,
    neg_eq_zero]
  constructor
  · rintro ⟨⟨hxP, _⟩, hx0⟩; exact ⟨hxP, hx0⟩
  · rintro ⟨hxP, hx0⟩; exact ⟨⟨hxP, hx0.le⟩, hx0⟩

theorem FiniteCone.facetSpan_not_le_cutKernel {K d : ℕ}
    (C : FiniteCone K) (ell g : RootSpace K →ₗ[ℝ] ℝ)
    (hg : ∀ x ∈ C.carrier, 0 ≤ g x)
    (hdimC : Module.finrank ℝ (Submodule.span ℝ C.carrier) = d + 1)
    (hdimG : Module.finrank ℝ (Submodule.span ℝ
      {x | x ∈ C.carrier ∧ g x = 0}) = d)
    (hpos : ∃ p ∈ C.carrier, 0 < ell p)
    (hneg : ∃ n ∈ C.carrier, ell n < 0) :
    ¬ Submodule.span ℝ {x | x ∈ C.carrier ∧ g x = 0} ≤
      LinearMap.ker ell := by
  intro hle
  let G := Submodule.span ℝ {x | x ∈ C.carrier ∧ g x = 0}
  let H := Submodule.span ℝ {x | x ∈ C.carrier ∧ ell x = 0}
  have hGH : G ≤ H := by
    change Submodule.span ℝ {x | x ∈ C.carrier ∧ g x = 0} ≤
      Submodule.span ℝ {x | x ∈ C.carrier ∧ ell x = 0}
    rw [C.span_kernel_section ell hpos hneg]
    intro x hx
    exact ⟨Submodule.span_mono (fun y hy => hy.1) hx, hle hx⟩
  have hdimH : Module.finrank ℝ H = d :=
    C.finrank_span_kernel_section ell hdimC hpos hneg
  have hGEqH : G = H := by
    exact Submodule.eq_of_le_of_finrank_le hGH (by rw [hdimG, hdimH])
  obtain ⟨p, hpC, hppos⟩ := hpos
  obtain ⟨n, hnC, hnneg⟩ := hneg
  let w := (-ell n) • p + ell p • n
  have hwC : w ∈ C.carrier := add_mem_positiveSpan C.generator
    (C.smul_mem_carrier (neg_nonneg.mpr hnneg.le) hpC)
    (C.smul_mem_carrier hppos.le hnC)
  have hw0 : ell w = 0 := by
    simp [w]
    ring
  have hwH : w ∈ H := Submodule.subset_span ⟨hwC, hw0⟩
  have hwG : w ∈ G := by rw [hGEqH]; exact hwH
  have hgzero : g w = 0 := by
    have hker : G ≤ LinearMap.ker g := by
      apply Submodule.span_le.mpr
      intro x hx
      exact hx.2
    exact LinearMap.mem_ker.mp (hker hwG)
  have hgp : g p = 0 := by
    have hgp0 := hg p hpC
    have hgn0 := hg n hnC
    dsimp [w] at hgzero
    simp only [map_add, map_smul, smul_eq_mul] at hgzero
    nlinarith
  have hpG : p ∈ G := Submodule.subset_span ⟨hpC, hgp⟩
  have hpker := LinearMap.mem_ker.mp (hle hpG)
  linarith

/-- A parent facet which meets the open positive half-space induces a facet
of the positive cut polytope. -/
noncomputable def FacetPresentation.positivePart {K j : ℕ}
    {P : SphericalPolytope K (j + 1)} (F : FacetPresentation P)
    (ell : RootSpace K →ₗ[ℝ] ℝ)
    (hPpos : ∃ x ∈ P.cone.carrier, 0 < ell x)
    (hFpos : ∃ x ∈ F.toPolytope.cone.carrier, 0 < ell x) :
    FacetPresentation (P.positivePart ell hPpos) := by
  let g := Classical.choose F.exposed
  have hg := (Classical.choose_spec F.exposed).1
  have hF := (Classical.choose_spec F.exposed).2
  apply FacetPresentation.ofFunctional (P.positivePart ell hPpos) g
  · intro x hx
    rw [P.positivePart_cone_carrier ell hPpos] at hx
    exact hg x hx.1
  · have hzero : {x | x ∈ (P.positivePart ell hPpos).cone.carrier ∧ g x = 0} =
        (F.toPolytope.positivePart ell hFpos).cone.carrier := by
      rw [P.positivePart_cone_carrier ell hPpos,
        F.toPolytope.positivePart_cone_carrier ell hFpos]
      rw [show F.toPolytope.cone.carrier =
        {x | x ∈ P.cone.carrier ∧ g x = 0} from hF]
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
      constructor
      · rintro ⟨⟨hxC, hxell⟩, hxg⟩
        exact ⟨⟨hxC, hxg⟩, hxell⟩
      · rintro ⟨⟨hxC, hxg⟩, hxell⟩
        exact ⟨⟨hxC, hxell⟩, hxg⟩
    rw [hzero, (F.toPolytope.positivePart ell hFpos).cone.span_carrier,
      (F.toPolytope.positivePart ell hFpos).dimension]

theorem FacetPresentation.positivePart_cone_carrier {K j : ℕ}
    {P : SphericalPolytope K (j + 1)} (F : FacetPresentation P)
    (ell : RootSpace K →ₗ[ℝ] ℝ)
    (hPpos : ∃ x ∈ P.cone.carrier, 0 < ell x)
    (hFpos : ∃ x ∈ F.toPolytope.cone.carrier, 0 < ell x) :
    (F.positivePart ell hPpos hFpos).toPolytope.cone.carrier =
      (F.toPolytope.positivePart ell hFpos).cone.carrier := by
  unfold FacetPresentation.positivePart
  rw [FacetPresentation.ofFunctional_cone_carrier]
  rw [P.positivePart_cone_carrier ell hPpos,
    F.toPolytope.positivePart_cone_carrier ell hFpos]
  rw [show F.toPolytope.cone.carrier =
    {x | x ∈ P.cone.carrier ∧ (Classical.choose F.exposed) x = 0} from
      (Classical.choose_spec F.exposed).2]
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
  constructor
  · rintro ⟨⟨hxC, hxell⟩, hxg⟩
    exact ⟨⟨hxC, hxg⟩, hxell⟩
  · rintro ⟨⟨hxC, hxg⟩, hxell⟩
    exact ⟨⟨hxC, hxell⟩, hxg⟩

/-- Facets of a positive half-space cut are precisely the new section and
the positive pieces of old facets.  This is the local geometric heart of
boundary descent. -/
theorem FacetPresentation.positivePart_cases {K j : ℕ}
    {P : SphericalPolytope K (j + 1)}
    (ell : RootSpace K →ₗ[ℝ] ℝ)
    (hPpos : ∃ x ∈ P.cone.carrier, 0 < ell x)
    (hPneg : ∃ x ∈ P.cone.carrier, ell x < 0)
    (F : FacetPresentation (P.positivePart ell hPpos)) :
    F.toPolytope.cone.carrier =
        (P.positiveCutFacet ell hPpos hPneg).toPolytope.cone.carrier ∨
      ∃ G : FacetPresentation P,
        ∃ hGpos : ∃ x ∈ G.toPolytope.cone.carrier, 0 < ell x,
          F.toPolytope.cone.carrier =
            (G.positivePart ell hPpos hGpos).toPolytope.cone.carrier := by
  classical
  obtain ⟨f, hf, hF⟩ := F.exposed
  obtain ⟨g, hg, a, ha, hfg⟩ :=
    P.cone.nonnegative_on_intersectHalfspace_decomposition ell f (by
      intro x hx
      apply hf x
      exact hx)
  let ZF : Set (RootSpace K) :=
    {x | x ∈ (P.positivePart ell hPpos).cone.carrier ∧ f x = 0}
  let ZG : Set (RootSpace K) := {x | x ∈ P.cone.carrier ∧ g x = 0}
  have hdimC : Module.finrank ℝ (Submodule.span ℝ P.cone.carrier) =
      (j + 1) + 1 := by rw [P.cone.span_carrier, P.dimension]
  have hdimF : Module.finrank ℝ (Submodule.span ℝ ZF) = j + 1 := by
    rw [show ZF = F.toPolytope.cone.carrier from hF.symm,
      F.toPolytope.cone.span_carrier, F.toPolytope.dimension]
  have hZF : ZF = {x | x ∈ P.cone.carrier ∧ 0 ≤ ell x ∧
      g x + a * ell x = 0} := by
    ext x
    simp only [ZF, Set.mem_setOf_eq]
    rw [P.positivePart_cone_carrier ell hPpos]
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
    rw [hfg]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    tauto
  by_cases ha0 : a = 0
  · have hZF0 : ZF = {x | x ∈ ZG ∧ 0 ≤ ell x} := by
      rw [hZF]
      ext x
      simp only [ZG, Set.mem_setOf_eq, ha0, zero_mul, add_zero]
      tauto
    have hZGne : ZG ≠ P.cone.carrier := by
      intro heq
      have hfull : ZF = (P.positivePart ell hPpos).cone.carrier := by
        rw [hZF0, heq, P.positivePart_cone_carrier ell hPpos]
        rfl
      rw [hfull, (P.positivePart ell hPpos).cone.span_carrier,
        (P.positivePart ell hPpos).dimension] at hdimF
      omega
    have hdimGle : Module.finrank ℝ (Submodule.span ℝ ZG) ≤ j + 1 :=
      P.cone.exposedFace_finrank_le_pred g hg hdimC hZGne
    have hFG : Submodule.span ℝ ZF ≤ Submodule.span ℝ ZG :=
      Submodule.span_mono (by rw [hZF0]; exact fun _ hx => hx.1)
    have hdimGge : j + 1 ≤ Module.finrank ℝ (Submodule.span ℝ ZG) := by
      rw [← hdimF]
      exact Submodule.finrank_mono hFG
    have hdimG : Module.finrank ℝ (Submodule.span ℝ ZG) = j + 1 :=
      le_antisymm hdimGle hdimGge
    let G : FacetPresentation P := FacetPresentation.ofFunctional P g hg hdimG
    have hGcarrier : G.toPolytope.cone.carrier = ZG := by
      exact FacetPresentation.ofFunctional_cone_carrier P g hg hdimG
    have hGpos : ∃ x ∈ G.toPolytope.cone.carrier, 0 < ell x := by
      by_contra hn
      push_neg at hn
      have hnonpos : ∀ x ∈ ZG, ell x ≤ 0 := by
        intro x hx
        exact hn x (by rw [hGcarrier]; exact hx)
      have hnotle : ¬ Submodule.span ℝ ZG ≤ LinearMap.ker ell :=
        P.cone.facetSpan_not_le_cutKernel ell g hg hdimC hdimG hPpos hPneg
      have hproper0 : {x | x ∈ G.toPolytope.cone.carrier ∧ (-ell) x = 0} ≠
          G.toPolytope.cone.carrier := by
        intro heq
        apply hnotle
        apply Submodule.span_le.mpr
        intro x hx
        have hxG : x ∈ G.toPolytope.cone.carrier := by rw [hGcarrier]; exact hx
        have hz := Set.ext_iff.mp heq x |>.mpr hxG
        exact LinearMap.mem_ker.mpr (by simpa using hz.2)
      have hminus : ∀ x ∈ G.toPolytope.cone.carrier, 0 ≤ (-ell) x := by
        intro x hx
        simp only [LinearMap.neg_apply]
        exact neg_nonneg.mpr (hn x hx)
      have hsmall := G.toPolytope.cone.exposedFace_finrank_le_pred
        (-ell) hminus (by
          rw [G.toPolytope.cone.span_carrier, G.toPolytope.dimension]) hproper0
      have hsets : ZF =
          {x | x ∈ G.toPolytope.cone.carrier ∧ (-ell) x = 0} := by
        rw [hZF0]
        ext x
        simp only [Set.mem_setOf_eq, LinearMap.neg_apply, neg_eq_zero]
        rw [hGcarrier]
        constructor
        · rintro ⟨hx, hxell⟩
          exact ⟨hx, le_antisymm (hnonpos x hx) hxell⟩
        · rintro ⟨hx, hxell⟩
          exact ⟨hx, hxell.ge⟩
      rw [← hsets, hdimF] at hsmall
      omega
    right
    refine ⟨G, hGpos, ?_⟩
    have hFcarrier : F.toPolytope.cone.carrier = ZF := hF
    rw [hFcarrier, FacetPresentation.positivePart_cone_carrier]
    rw [(G.toPolytope.positivePart_cone_carrier ell hGpos), hGcarrier]
    exact hZF0
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    by_cases hZGfull : ZG = P.cone.carrier
    · left
      have hFcarrier : F.toPolytope.cone.carrier = ZF := hF
      rw [hFcarrier, P.positiveCutFacet_cone_carrier]
      rw [hZF]
      ext x
      simp only [Set.mem_setOf_eq]
      constructor
      · rintro ⟨hx, hxell, hzero⟩
        have hgzero : g x = 0 := by
          have : x ∈ ZG := by rw [hZGfull]; exact hx
          exact this.2
        exact ⟨hx, by nlinarith⟩
      · rintro ⟨hx, hxell⟩
        have hgzero : g x = 0 := by
          have : x ∈ ZG := by rw [hZGfull]; exact hx
          exact this.2
        exact ⟨hx, hxell.ge, by rw [hgzero, hxell]; simp⟩
    · have hdimGle : Module.finrank ℝ (Submodule.span ℝ ZG) ≤ j + 1 :=
        P.cone.exposedFace_finrank_le_pred g hg hdimC hZGfull
      have hsubG : ZF ⊆ ZG := by
        rw [hZF]
        rintro x ⟨hx, hxell, hz⟩
        have hg0 := hg x hx
        have : g x = 0 := by nlinarith
        exact ⟨hx, this⟩
      have hFG : Submodule.span ℝ ZF ≤ Submodule.span ℝ ZG :=
        Submodule.span_mono hsubG
      have hdimGge : j + 1 ≤ Module.finrank ℝ (Submodule.span ℝ ZG) := by
        rw [← hdimF]
        exact Submodule.finrank_mono hFG
      have hdimG : Module.finrank ℝ (Submodule.span ℝ ZG) = j + 1 :=
        le_antisymm hdimGle hdimGge
      have hspanEq : Submodule.span ℝ ZF = Submodule.span ℝ ZG :=
        Submodule.eq_of_le_of_finrank_le hFG (by rw [hdimF, hdimG])
      have hFker : Submodule.span ℝ ZF ≤ LinearMap.ker ell := by
        apply Submodule.span_le.mpr
        intro x hx
        rw [hZF] at hx
        have hg0 := hg x hx.1
        exact LinearMap.mem_ker.mpr (by nlinarith [hx.2.1, hx.2.2])
      have hGker : Submodule.span ℝ ZG ≤ LinearMap.ker ell := by
        rw [← hspanEq]
        exact hFker
      exact (P.cone.facetSpan_not_le_cutKernel ell g hg hdimC hdimG
        hPpos hPneg hGker).elim

/-- Negative inherited facet, symmetric to `FacetPresentation.positivePart`. -/
noncomputable def FacetPresentation.negativePart {K j : ℕ}
    {P : SphericalPolytope K (j + 1)} (F : FacetPresentation P)
    (ell : RootSpace K →ₗ[ℝ] ℝ)
    (hPneg : ∃ x ∈ P.cone.carrier, ell x < 0)
    (hFneg : ∃ x ∈ F.toPolytope.cone.carrier, ell x < 0) :
    FacetPresentation (P.negativePart ell hPneg) := by
  let g := Classical.choose F.exposed
  have hg := (Classical.choose_spec F.exposed).1
  have hF := (Classical.choose_spec F.exposed).2
  apply FacetPresentation.ofFunctional (P.negativePart ell hPneg) g
  · intro x hx
    rw [P.negativePart_cone_carrier ell hPneg] at hx
    exact hg x hx.1
  · have hzero : {x | x ∈ (P.negativePart ell hPneg).cone.carrier ∧ g x = 0} =
        (F.toPolytope.negativePart ell hFneg).cone.carrier := by
      rw [P.negativePart_cone_carrier ell hPneg,
        F.toPolytope.negativePart_cone_carrier ell hFneg]
      rw [show F.toPolytope.cone.carrier =
        {x | x ∈ P.cone.carrier ∧ g x = 0} from hF]
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
      constructor
      · rintro ⟨⟨hxC, hxell⟩, hxg⟩
        exact ⟨⟨hxC, hxg⟩, hxell⟩
      · rintro ⟨⟨hxC, hxg⟩, hxell⟩
        exact ⟨⟨hxC, hxell⟩, hxg⟩
    rw [hzero, (F.toPolytope.negativePart ell hFneg).cone.span_carrier,
      (F.toPolytope.negativePart ell hFneg).dimension]

theorem FacetPresentation.negativePart_cone_carrier {K j : ℕ}
    {P : SphericalPolytope K (j + 1)} (F : FacetPresentation P)
    (ell : RootSpace K →ₗ[ℝ] ℝ)
    (hPneg : ∃ x ∈ P.cone.carrier, ell x < 0)
    (hFneg : ∃ x ∈ F.toPolytope.cone.carrier, ell x < 0) :
    (F.negativePart ell hPneg hFneg).toPolytope.cone.carrier =
      (F.toPolytope.negativePart ell hFneg).cone.carrier := by
  unfold FacetPresentation.negativePart
  rw [FacetPresentation.ofFunctional_cone_carrier]
  rw [P.negativePart_cone_carrier ell hPneg,
    F.toPolytope.negativePart_cone_carrier ell hFneg]
  rw [show F.toPolytope.cone.carrier =
    {x | x ∈ P.cone.carrier ∧ (Classical.choose F.exposed) x = 0} from
      (Classical.choose_spec F.exposed).2]
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
  constructor
  · rintro ⟨⟨hxC, hxell⟩, hxg⟩
    exact ⟨⟨hxC, hxg⟩, hxell⟩
  · rintro ⟨⟨hxC, hxg⟩, hxell⟩
    exact ⟨⟨hxC, hxell⟩, hxg⟩

theorem FacetPresentation.negativePart_cases {K j : ℕ}
    {P : SphericalPolytope K (j + 1)}
    (ell : RootSpace K →ₗ[ℝ] ℝ)
    (hPpos : ∃ x ∈ P.cone.carrier, 0 < ell x)
    (hPneg : ∃ x ∈ P.cone.carrier, ell x < 0)
    (F : FacetPresentation (P.negativePart ell hPneg)) :
    F.toPolytope.cone.carrier =
        (P.negativeCutFacet ell hPpos hPneg).toPolytope.cone.carrier ∨
      ∃ G : FacetPresentation P,
        ∃ hGneg : ∃ x ∈ G.toPolytope.cone.carrier, ell x < 0,
          F.toPolytope.cone.carrier =
            (G.negativePart ell hPneg hGneg).toPolytope.cone.carrier := by
  classical
  have hneg' : ∃ x ∈ P.cone.carrier, 0 < (-ell) x := by
    obtain ⟨x, hx, hxe⟩ := hPneg
    exact ⟨x, hx, by simpa using hxe⟩
  have hpos' : ∃ x ∈ P.cone.carrier, (-ell) x < 0 := by
    obtain ⟨x, hx, hxe⟩ := hPpos
    exact ⟨x, hx, by simpa using hxe⟩
  have hparts : (P.negativePart ell hPneg).carrier =
      (P.positivePart (-ell) hneg').carrier := by
    rw [P.negativePart_carrier ell hPneg,
      P.positivePart_carrier (-ell) hneg']
    ext x
    simp only [Set.mem_setOf_eq, LinearMap.neg_apply]
    constructor <;> rintro ⟨hx, he⟩ <;> exact ⟨hx, by linarith⟩
  obtain ⟨F', hFF'⟩ := F.transfer hparts
  have hFF'cone : F.toPolytope.cone.carrier = F'.toPolytope.cone.carrier :=
    SphericalPolytope.cone_carrier_eq_of_carrier_eq hFF'
  rcases F'.positivePart_cases (-ell) hneg' hpos' with hcut | hinherit
  · left
    rw [hFF'cone, hcut, P.positiveCutFacet_cone_carrier,
      P.negativeCutFacet_cone_carrier]
    ext x
    simp only [Set.mem_setOf_eq, LinearMap.neg_apply, neg_eq_zero]
  · obtain ⟨G, hGneg', hFG⟩ := hinherit
    have hGneg : ∃ x ∈ G.toPolytope.cone.carrier, ell x < 0 := by
      obtain ⟨x, hx, hxe⟩ := hGneg'
      exact ⟨x, hx, by simpa using hxe⟩
    right
    refine ⟨G, hGneg, ?_⟩
    rw [hFF'cone, hFG, FacetPresentation.positivePart_cone_carrier,
      FacetPresentation.negativePart_cone_carrier,
      G.toPolytope.positivePart_cone_carrier,
      G.toPolytope.negativePart_cone_carrier]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, LinearMap.neg_apply]
    constructor <;> rintro ⟨hx, he⟩ <;> exact ⟨hx, by linarith⟩

theorem mem_facetCarriers_positivePart_iff {K j : ℕ}
    (P : SphericalPolytope K (j + 1))
    (ell : RootSpace K →ₗ[ℝ] ℝ)
    (hPpos : ∃ x ∈ P.cone.carrier, 0 < ell x)
    (hPneg : ∃ x ∈ P.cone.carrier, ell x < 0)
    (Q : PolytopeCarrier K j) :
    Q ∈ facetCarriers (P.positivePart ell hPpos) ↔
      Q = Quotient.mk (polytopeSetoid K j)
          (P.positiveCutFacet ell hPpos hPneg).toPolytope ∨
      ∃ G : FacetPresentation P,
        ∃ hGpos : ∃ x ∈ G.toPolytope.cone.carrier, 0 < ell x,
          Q = Quotient.mk (polytopeSetoid K j)
            (G.positivePart ell hPpos hGpos).toPolytope := by
  classical
  simp only [facetCarriers, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨F, rfl⟩
    rcases F.positivePart_cases ell hPpos hPneg with hcut | hinherit
    · left
      apply Quotient.sound
      ext x
      exact Set.ext_iff.mp hcut x
    · obtain ⟨G, hGpos, hFG⟩ := hinherit
      right
      refine ⟨G, hGpos, ?_⟩
      apply Quotient.sound
      ext x
      exact Set.ext_iff.mp hFG x
  · rintro (rfl | ⟨G, hGpos, rfl⟩)
    · exact ⟨P.positiveCutFacet ell hPpos hPneg, rfl⟩
    · exact ⟨G.positivePart ell hPpos hGpos, rfl⟩

theorem mem_facetCarriers_negativePart_iff {K j : ℕ}
    (P : SphericalPolytope K (j + 1))
    (ell : RootSpace K →ₗ[ℝ] ℝ)
    (hPpos : ∃ x ∈ P.cone.carrier, 0 < ell x)
    (hPneg : ∃ x ∈ P.cone.carrier, ell x < 0)
    (Q : PolytopeCarrier K j) :
    Q ∈ facetCarriers (P.negativePart ell hPneg) ↔
      Q = Quotient.mk (polytopeSetoid K j)
          (P.negativeCutFacet ell hPpos hPneg).toPolytope ∨
      ∃ G : FacetPresentation P,
        ∃ hGneg : ∃ x ∈ G.toPolytope.cone.carrier, ell x < 0,
          Q = Quotient.mk (polytopeSetoid K j)
            (G.negativePart ell hPneg hGneg).toPolytope := by
  classical
  simp only [facetCarriers, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨F, rfl⟩
    rcases F.negativePart_cases ell hPpos hPneg with hcut | hinherit
    · left
      apply Quotient.sound
      ext x
      exact Set.ext_iff.mp hcut x
    · obtain ⟨G, hGneg, hFG⟩ := hinherit
      right
      refine ⟨G, hGneg, ?_⟩
      apply Quotient.sound
      ext x
      exact Set.ext_iff.mp hFG x
  · rintro (rfl | ⟨G, hGneg, rfl⟩)
    · exact ⟨P.negativeCutFacet ell hPpos hPneg, rfl⟩
    · exact ⟨G.negativePart ell hPneg hGneg, rfl⟩

/-- A full-dimensional cone contained in two facets forces the facets to be
the same extensional face. -/
theorem FacetPresentation.cone_carrier_eq_of_full_subset {K j : ℕ}
    {P : SphericalPolytope K (j + 1)} (F G : FacetPresentation P)
    (D : FiniteCone K)
    (hdimD : Module.finrank ℝ (Submodule.span ℝ D.carrier) = j + 1)
    (hDF : D.carrier ⊆ F.toPolytope.cone.carrier)
    (hDG : D.carrier ⊆ G.toPolytope.cone.carrier) :
    F.toPolytope.cone.carrier = G.toPolytope.cone.carrier := by
  have hspanDF : Submodule.span ℝ D.carrier ≤
      Submodule.span ℝ F.toPolytope.cone.carrier := Submodule.span_mono hDF
  have hspanDG : Submodule.span ℝ D.carrier ≤
      Submodule.span ℝ G.toPolytope.cone.carrier := Submodule.span_mono hDG
  have hdimF : Module.finrank ℝ
      (Submodule.span ℝ F.toPolytope.cone.carrier) = j + 1 := by
    rw [F.toPolytope.cone.span_carrier, F.toPolytope.dimension]
  have hdimG : Module.finrank ℝ
      (Submodule.span ℝ G.toPolytope.cone.carrier) = j + 1 := by
    rw [G.toPolytope.cone.span_carrier, G.toPolytope.dimension]
  have hspanF : Submodule.span ℝ D.carrier =
      Submodule.span ℝ F.toPolytope.cone.carrier :=
    Submodule.eq_of_le_of_finrank_le hspanDF (by rw [hdimD, hdimF])
  have hspanG : Submodule.span ℝ D.carrier =
      Submodule.span ℝ G.toPolytope.cone.carrier :=
    Submodule.eq_of_le_of_finrank_le hspanDG (by rw [hdimD, hdimG])
  obtain ⟨f, hf, hFcarr⟩ := F.exposed
  obtain ⟨g, hg, hGcarr⟩ := G.exposed
  have hfaceSpan (H : FacetPresentation P)
      (u : RootSpace K →ₗ[ℝ] ℝ)
      (hu : ∀ x ∈ P.cone.carrier, 0 ≤ u x)
      (hH : H.toPolytope.cone.carrier =
        {x | x ∈ P.cone.carrier ∧ u x = 0}) :
      H.toPolytope.cone.carrier =
        P.cone.carrier ∩ Submodule.span ℝ H.toPolytope.cone.carrier := by
    ext x
    constructor
    · intro hx
      exact ⟨(hH ▸ hx).1, Submodule.subset_span hx⟩
    · rintro ⟨hxP, hxspan⟩
      have hker : Submodule.span ℝ H.toPolytope.cone.carrier ≤
          LinearMap.ker u := by
        apply Submodule.span_le.mpr
        intro y hy
        exact LinearMap.mem_ker.mpr (hH ▸ hy).2
      rw [hH]
      exact ⟨hxP, LinearMap.mem_ker.mp (hker hxspan)⟩
  rw [hfaceSpan F f hf hFcarr, hfaceSpan G g hg hGcarr,
    ← hspanF, ← hspanG]

theorem cutFacetPredecessor_unique {K j : ℕ}
    (P : SphericalPolytope K (j + 1))
    (ell : RootSpace K →ₗ[ℝ] ℝ)
    (Q R S : PolytopeCarrier K j)
    (hR : R ∈ facetCarriers P) (hS : S ∈ facetCarriers P)
    (hQR : cutPolytopeFree R.representative ell Q ≠ 0)
    (hQS : cutPolytopeFree S.representative ell Q ≠ 0) : R = S := by
  let RF : FacetCarrierOf P := ⟨R, hR⟩
  let SF : FacetCarrierOf P := ⟨S, hS⟩
  have hqR := cutPolytopeFree_nonzero_carrier_subset
    R.representative ell Q hQR
  have hqS := cutPolytopeFree_nonzero_carrier_subset
    S.representative ell Q hQS
  have hdimQ : Module.finrank ℝ
      (Submodule.span ℝ Q.representative.cone.carrier) = j + 1 := by
    rw [Q.representative.cone.span_carrier, Q.representative.dimension]
  have hpres := RF.presentation.cone_carrier_eq_of_full_subset SF.presentation
    Q.representative.cone hdimQ
    (by rw [RF.presentation_cone_carrier]; exact hqR)
    (by rw [SF.presentation_cone_carrier]; exact hqS)
  have hrep : R.representative.cone.carrier = S.representative.cone.carrier := by
    rw [← RF.presentation_cone_carrier, ← SF.presentation_cone_carrier]
    exact hpres
  have hsphere : R.representative.carrier = S.representative.carrier := by
    ext x
    exact Set.ext_iff.mp hrep x
  calc
    R = Quotient.mk (polytopeSetoid K j) R.representative :=
      (Quotient.out_eq R).symm
    _ = Quotient.mk (polytopeSetoid K j) S.representative :=
      Quotient.sound hsphere
    _ = S := Quotient.out_eq S

theorem cutPolytopeFree_nonzero_cases {K j : ℕ}
    (P : SphericalPolytope K j) (ell : RootSpace K →ₗ[ℝ] ℝ)
    (Q : PolytopeCarrier K j) (hQ : cutPolytopeFree P ell Q ≠ 0) :
    (∃ hpos : ∃ x ∈ P.cone.carrier, 0 < ell x,
        Q = Quotient.mk (polytopeSetoid K j) (P.positivePart ell hpos)) ∨
    (∃ hneg : ∃ x ∈ P.cone.carrier, ell x < 0,
        Q = Quotient.mk (polytopeSetoid K j) (P.negativePart ell hneg)) ∨
    Q = Quotient.mk (polytopeSetoid K j) P := by
  classical
  by_cases hpos : ∃ x ∈ P.cone.carrier, 0 < ell x
  · by_cases hneg : ∃ x ∈ P.cone.carrier, ell x < 0
    · rw [cutPolytopeFree, dif_pos hpos, dif_pos hneg] at hQ
      simp only [SphericalPolytope.splitSubdivision,
        finsupp_fintype_sum_apply, Fin.sum_univ_two] at hQ
      by_cases hp : Q = Quotient.mk (polytopeSetoid K j)
          (P.positivePart ell hpos)
      · exact Or.inl ⟨hpos, hp⟩
      · have hn : Q = Quotient.mk (polytopeSetoid K j)
            (P.negativePart ell hneg) := by
          by_contra hn
          simp [hp, hn] at hQ
        exact Or.inr (Or.inl ⟨hneg, hn⟩)
    · rw [cutPolytopeFree, dif_pos hpos, dif_neg hneg] at hQ
      have hself : Q = Quotient.mk (polytopeSetoid K j) P := by
        by_contra h
        simp [h] at hQ
      exact Or.inr (Or.inr hself)
  · rw [cutPolytopeFree, dif_neg hpos] at hQ
    have hself : Q = Quotient.mk (polytopeSetoid K j) P := by
      by_contra h
      simp [h] at hQ
    exact Or.inr (Or.inr hself)

def HasFacetCutPredecessor {K j : ℕ}
    (P : SphericalPolytope K (j + 1))
    (ell : RootSpace K →ₗ[ℝ] ℝ) (Q : PolytopeCarrier K j) : Prop :=
  ∃ R ∈ facetCarriers P, cutPolytopeFree R.representative ell Q ≠ 0

theorem sharedCut_not_hasFacetCutPredecessor {K j : ℕ}
    (P : SphericalPolytope K (j + 1))
    (ell : RootSpace K →ₗ[ℝ] ℝ)
    (hPpos : ∃ x ∈ P.cone.carrier, 0 < ell x)
    (hPneg : ∃ x ∈ P.cone.carrier, ell x < 0) :
    ¬ HasFacetCutPredecessor P ell
      (Quotient.mk (polytopeSetoid K j)
        (P.positiveCutFacet ell hPpos hPneg).toPolytope) := by
  rintro ⟨R, hR, hcut⟩
  let RF : FacetCarrierOf P := ⟨R, hR⟩
  let Q : PolytopeCarrier K j := Quotient.mk (polytopeSetoid K j)
    (P.positiveCutFacet ell hPpos hPneg).toPolytope
  have hsubRep := cutPolytopeFree_nonzero_carrier_subset
    R.representative ell Q hcut
  have hQcone : Q.representative.cone.carrier =
      {x | x ∈ P.cone.carrier ∧ ell x = 0} := by
    calc
      Q.representative.cone.carrier =
          (P.positiveCutFacet ell hPpos hPneg).toPolytope.cone.carrier :=
        SphericalPolytope.cone_carrier_eq_of_carrier_eq
          (PolytopeCarrier.representative_carrier_mk _)
      _ = _ := P.positiveCutFacet_cone_carrier ell hPpos hPneg
  have hsub : Q.representative.cone.carrier ⊆
      RF.presentation.toPolytope.cone.carrier := by
    rw [RF.presentation_cone_carrier]
    exact hsubRep
  have hdimQ : Module.finrank ℝ
      (Submodule.span ℝ Q.representative.cone.carrier) = j + 1 := by
    rw [Q.representative.cone.span_carrier, Q.representative.dimension]
  have hdimF : Module.finrank ℝ
      (Submodule.span ℝ RF.presentation.toPolytope.cone.carrier) = j + 1 := by
    rw [RF.presentation.toPolytope.cone.span_carrier,
      RF.presentation.toPolytope.dimension]
  have hspan : Submodule.span ℝ Q.representative.cone.carrier =
      Submodule.span ℝ RF.presentation.toPolytope.cone.carrier :=
    Submodule.eq_of_le_of_finrank_le (Submodule.span_mono hsub)
      (by rw [hdimQ, hdimF])
  have hle : Submodule.span ℝ RF.presentation.toPolytope.cone.carrier ≤
      LinearMap.ker ell := by
    rw [← hspan]
    apply Submodule.span_le.mpr
    intro x hx
    rw [hQcone] at hx
    exact LinearMap.mem_ker.mpr hx.2
  obtain ⟨g, hg, hFcarr⟩ := RF.presentation.exposed
  have hdimC : Module.finrank ℝ (Submodule.span ℝ P.cone.carrier) =
      (j + 1) + 1 := by rw [P.cone.span_carrier, P.dimension]
  have hdimZ : Module.finrank ℝ (Submodule.span ℝ
      {x | x ∈ P.cone.carrier ∧ g x = 0}) = j + 1 := by
    rw [← hFcarr, (P.cone.subcone RF.presentation.generators).span_carrier,
      RF.presentation.dimension]
  apply P.cone.facetSpan_not_le_cutKernel ell g hg hdimC hdimZ hPpos hPneg
  rw [← hFcarr]
  change Submodule.span ℝ RF.presentation.toPolytope.cone.carrier ≤ _
  exact hle

theorem inheritedFacet_hasCutPredecessor {K j : ℕ}
    (P : SphericalPolytope K (j + 1))
    (ell : RootSpace K →ₗ[ℝ] ℝ)
    (hPpos : ∃ x ∈ P.cone.carrier, 0 < ell x)
    (hPneg : ∃ x ∈ P.cone.carrier, ell x < 0)
    (Q : PolytopeCarrier K j)
    (hQ : (Q ∈ facetCarriers (P.positivePart ell hPpos) ∧
          Q ≠ Quotient.mk (polytopeSetoid K j)
            (P.positiveCutFacet ell hPpos hPneg).toPolytope) ∨
        (Q ∈ facetCarriers (P.negativePart ell hPneg) ∧
          Q ≠ Quotient.mk (polytopeSetoid K j)
            (P.negativeCutFacet ell hPpos hPneg).toPolytope)) :
    HasFacetCutPredecessor P ell Q := by
  classical
  rcases hQ with ⟨hQmem, hQne⟩ | ⟨hQmem, hQne⟩
  · rcases (mem_facetCarriers_positivePart_iff P ell hPpos hPneg Q).mp hQmem with
      hshared | ⟨G, hGpos, rfl⟩
    · exact (hQne hshared).elim
    · let R : PolytopeCarrier K j :=
        Quotient.mk (polytopeSetoid K j) G.toPolytope
      have hR : R ∈ facetCarriers P := by
        simp only [facetCarriers, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨G, rfl⟩
      refine ⟨R, hR, ?_⟩
      have hrep : R.representative.carrier = G.toPolytope.carrier :=
        PolytopeCarrier.representative_carrier_mk G.toPolytope
      rw [cutPolytopeFree_eq_of_carrier_eq R.representative G.toPolytope ell hrep]
      rw [show Quotient.mk (polytopeSetoid K j)
          (G.positivePart ell hPpos hGpos).toPolytope =
          Quotient.mk (polytopeSetoid K j)
            (G.toPolytope.positivePart ell hGpos) by
        apply Quotient.sound
        ext x
        exact Set.ext_iff.mp (G.positivePart_cone_carrier ell hPpos hGpos) x]
      exact cutPolytopeFree_apply_positive_ne_zero G.toPolytope ell hGpos
  · rcases (mem_facetCarriers_negativePart_iff P ell hPpos hPneg Q).mp hQmem with
      hshared | ⟨G, hGneg, rfl⟩
    · exact (hQne hshared).elim
    · let R : PolytopeCarrier K j :=
        Quotient.mk (polytopeSetoid K j) G.toPolytope
      have hR : R ∈ facetCarriers P := by
        simp only [facetCarriers, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨G, rfl⟩
      refine ⟨R, hR, ?_⟩
      have hrep : R.representative.carrier = G.toPolytope.carrier :=
        PolytopeCarrier.representative_carrier_mk G.toPolytope
      rw [cutPolytopeFree_eq_of_carrier_eq R.representative G.toPolytope ell hrep]
      rw [show Quotient.mk (polytopeSetoid K j)
          (G.negativePart ell hPneg hGneg).toPolytope =
          Quotient.mk (polytopeSetoid K j)
            (G.toPolytope.negativePart ell hGneg) by
        apply Quotient.sound
        ext x
        exact Set.ext_iff.mp (G.negativePart_cone_carrier ell hPneg hGneg) x]
      exact cutPolytopeFree_apply_negative_ne_zero G.toPolytope ell hGneg

theorem FacetPresentation.exists_cut_sign {K j : ℕ}
    {P : SphericalPolytope K (j + 1)} (F : FacetPresentation P)
    (ell : RootSpace K →ₗ[ℝ] ℝ)
    (hPpos : ∃ x ∈ P.cone.carrier, 0 < ell x)
    (hPneg : ∃ x ∈ P.cone.carrier, ell x < 0) :
    (∃ x ∈ F.toPolytope.cone.carrier, 0 < ell x) ∨
      (∃ x ∈ F.toPolytope.cone.carrier, ell x < 0) := by
  by_contra hn
  push_neg at hn
  obtain ⟨g, hg, hFcarr⟩ := F.exposed
  have hdimC : Module.finrank ℝ (Submodule.span ℝ P.cone.carrier) =
      (j + 1) + 1 := by rw [P.cone.span_carrier, P.dimension]
  have hdimF : Module.finrank ℝ (Submodule.span ℝ
      {x | x ∈ P.cone.carrier ∧ g x = 0}) = j + 1 := by
    rw [← hFcarr, (P.cone.subcone F.generators).span_carrier, F.dimension]
  apply P.cone.facetSpan_not_le_cutKernel ell g hg hdimC hdimF hPpos hPneg
  apply Submodule.span_le.mpr
  intro x hx
  have hxF : x ∈ F.toPolytope.cone.carrier := by
    change x ∈ (P.cone.subcone F.generators).carrier
    rw [hFcarr]
    exact hx
  exact LinearMap.mem_ker.mpr (le_antisymm (hn.1 x hxF) (hn.2 x hxF))

theorem hasCutPredecessor_inheritedFacet {K j : ℕ}
    (P : SphericalPolytope K (j + 1))
    (ell : RootSpace K →ₗ[ℝ] ℝ)
    (hPpos : ∃ x ∈ P.cone.carrier, 0 < ell x)
    (hPneg : ∃ x ∈ P.cone.carrier, ell x < 0)
    (Q : PolytopeCarrier K j) (hQ : HasFacetCutPredecessor P ell Q) :
    (Q ∈ facetCarriers (P.positivePart ell hPpos) ∧
        Q ≠ Quotient.mk (polytopeSetoid K j)
          (P.positiveCutFacet ell hPpos hPneg).toPolytope) ∨
      (Q ∈ facetCarriers (P.negativePart ell hPneg) ∧
        Q ≠ Quotient.mk (polytopeSetoid K j)
          (P.negativeCutFacet ell hPpos hPneg).toPolytope) := by
  classical
  obtain ⟨R, hR, hcut⟩ := hQ
  let RF : FacetCarrierOf P := ⟨R, hR⟩
  have hrep : RF.presentation.toPolytope.cone.carrier =
      R.representative.cone.carrier := RF.presentation_cone_carrier
  have hnotPos : Q ≠ Quotient.mk (polytopeSetoid K j)
      (P.positiveCutFacet ell hPpos hPneg).toPolytope := by
    intro h
    subst Q
    exact sharedCut_not_hasFacetCutPredecessor P ell hPpos hPneg ⟨R, hR, hcut⟩
  have hshared : Quotient.mk (polytopeSetoid K j)
        (P.positiveCutFacet ell hPpos hPneg).toPolytope =
      Quotient.mk (polytopeSetoid K j)
        (P.negativeCutFacet ell hPpos hPneg).toPolytope := by
    apply Quotient.sound
    ext x
    have hp := P.positiveCutFacet_cone_carrier ell hPpos hPneg
    have hn := P.negativeCutFacet_cone_carrier ell hPpos hPneg
    exact Set.ext_iff.mp (hp.trans hn.symm) x
  have hnotNeg : Q ≠ Quotient.mk (polytopeSetoid K j)
      (P.negativeCutFacet ell hPpos hPneg).toPolytope := by
    rw [← hshared]
    exact hnotPos
  have positive_mem
      (hrpos : ∃ x ∈ R.representative.cone.carrier, 0 < ell x)
      (hQeq : Q = Quotient.mk (polytopeSetoid K j)
        (R.representative.positivePart ell hrpos)) :
      Q ∈ facetCarriers (P.positivePart ell hPpos) := by
    have hFpos : ∃ x ∈ RF.presentation.toPolytope.cone.carrier, 0 < ell x := by
      simpa [hrep] using hrpos
    apply (mem_facetCarriers_positivePart_iff P ell hPpos hPneg Q).mpr
    right
    refine ⟨RF.presentation, hFpos, ?_⟩
    rw [hQeq]
    apply Quotient.sound
    ext x
    change ((x : RootSpace K) ∈
      (R.representative.positivePart ell hrpos).cone.carrier) ↔
      ((x : RootSpace K) ∈
        (RF.presentation.positivePart ell hPpos hFpos).toPolytope.cone.carrier)
    have hleft := R.representative.positivePart_cone_carrier ell hrpos
    have hright := RF.presentation.positivePart_cone_carrier ell hPpos hFpos
    rw [hleft, hright,
      RF.presentation.toPolytope.positivePart_cone_carrier ell hFpos, hrep]
  have negative_mem
      (hrneg : ∃ x ∈ R.representative.cone.carrier, ell x < 0)
      (hQeq : Q = Quotient.mk (polytopeSetoid K j)
        (R.representative.negativePart ell hrneg)) :
      Q ∈ facetCarriers (P.negativePart ell hPneg) := by
    have hFneg : ∃ x ∈ RF.presentation.toPolytope.cone.carrier, ell x < 0 := by
      simpa [hrep] using hrneg
    apply (mem_facetCarriers_negativePart_iff P ell hPpos hPneg Q).mpr
    right
    refine ⟨RF.presentation, hFneg, ?_⟩
    rw [hQeq]
    apply Quotient.sound
    ext x
    change ((x : RootSpace K) ∈
      (R.representative.negativePart ell hrneg).cone.carrier) ↔
      ((x : RootSpace K) ∈
        (RF.presentation.negativePart ell hPneg hFneg).toPolytope.cone.carrier)
    have hleft := R.representative.negativePart_cone_carrier ell hrneg
    have hright := RF.presentation.negativePart_cone_carrier ell hPneg hFneg
    rw [hleft, hright,
      RF.presentation.toPolytope.negativePart_cone_carrier ell hFneg, hrep]
  by_cases hrpos : ∃ x ∈ R.representative.cone.carrier, 0 < ell x
  · by_cases hrneg : ∃ x ∈ R.representative.cone.carrier, ell x < 0
    · have hcases : Q = Quotient.mk (polytopeSetoid K j)
          (R.representative.positivePart ell hrpos) ∨
        Q = Quotient.mk (polytopeSetoid K j)
          (R.representative.negativePart ell hrneg) := by
        by_contra hn
        push_neg at hn
        apply hcut
        rw [cutPolytopeFree, dif_pos hrpos, dif_pos hrneg,
          SphericalPolytope.splitSubdivision, finsupp_fintype_sum_apply,
          Fin.sum_univ_two]
        simp [hn.1, hn.2]
      rcases hcases with hqpos | hqneg
      · exact Or.inl ⟨positive_mem hrpos hqpos, hnotPos⟩
      · exact Or.inr ⟨negative_mem hrneg hqneg, hnotNeg⟩
    · have hqself : Q = Quotient.mk (polytopeSetoid K j) R.representative := by
        by_contra hn
        apply hcut
        rw [cutPolytopeFree, dif_pos hrpos, dif_neg hrneg]
        simp [hn]
      have hpSelf := R.representative.positivePart_carrier_eq_self_of_no_negative
        ell hrpos hrneg
      have hqpos : Q = Quotient.mk (polytopeSetoid K j)
          (R.representative.positivePart ell hrpos) := by
        rw [hqself]
        exact (Quotient.sound hpSelf).symm
      exact Or.inl ⟨positive_mem hrpos hqpos, hnotPos⟩
  · have hRFpos : ¬ ∃ x ∈ RF.presentation.toPolytope.cone.carrier, 0 < ell x := by
      simpa [hrep] using hrpos
    have hRFneg := (RF.presentation.exists_cut_sign ell hPpos hPneg).resolve_left hRFpos
    have hrneg : ∃ x ∈ R.representative.cone.carrier, ell x < 0 := by
      simpa [hrep] using hRFneg
    have hqself : Q = Quotient.mk (polytopeSetoid K j) R.representative := by
      by_contra hn
      apply hcut
      rw [cutPolytopeFree, dif_neg hrpos]
      simp [hn]
    have hnSelf := R.representative.negativePart_carrier_eq_self_of_no_positive
      ell hrneg hrpos
    have hqneg : Q = Quotient.mk (polytopeSetoid K j)
        (R.representative.negativePart ell hrneg) := by
      rw [hqself]
      exact (Quotient.sound hnSelf).symm
    exact Or.inr ⟨negative_mem hrneg hqneg, hnotNeg⟩

theorem inheritedPositive_negative_disjoint {K j : ℕ}
    (P : SphericalPolytope K (j + 1))
    (ell : RootSpace K →ₗ[ℝ] ℝ)
    (hPpos : ∃ x ∈ P.cone.carrier, 0 < ell x)
    (hPneg : ∃ x ∈ P.cone.carrier, ell x < 0)
    (Q : PolytopeCarrier K j)
    (hQpos : Q ∈ facetCarriers (P.positivePart ell hPpos))
    (hQneg : Q ∈ facetCarriers (P.negativePart ell hPneg))
    (hQshared : Q ≠ Quotient.mk (polytopeSetoid K j)
      (P.positiveCutFacet ell hPpos hPneg).toPolytope) : False := by
  classical
  rcases (mem_facetCarriers_positivePart_iff P ell hPpos hPneg Q).mp hQpos with
    hshared | ⟨G, hGpos, hQG⟩
  · exact hQshared hshared
  rcases (mem_facetCarriers_negativePart_iff P ell hPpos hPneg Q).mp hQneg with
    hshared | ⟨H, hHneg, hQH⟩
  · apply hQshared
    rw [hshared]
    apply Quotient.sound
    ext x
    exact Set.ext_iff.mp ((P.negativeCutFacet_cone_carrier ell hPpos hPneg).trans
      (P.positiveCutFacet_cone_carrier ell hPpos hPneg).symm) x
  let R : PolytopeCarrier K j := Quotient.mk (polytopeSetoid K j) G.toPolytope
  let S : PolytopeCarrier K j := Quotient.mk (polytopeSetoid K j) H.toPolytope
  have hR : R ∈ facetCarriers P := by
    simp only [facetCarriers, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨G, rfl⟩
  have hS : S ∈ facetCarriers P := by
    simp only [facetCarriers, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨H, rfl⟩
  have hcutR : cutPolytopeFree R.representative ell Q ≠ 0 := by
    have hrepG : R.representative.carrier = G.toPolytope.carrier :=
      PolytopeCarrier.representative_carrier_mk G.toPolytope
    rw [cutPolytopeFree_eq_of_carrier_eq R.representative G.toPolytope ell hrepG]
    rw [hQG]
    rw [show Quotient.mk (polytopeSetoid K j)
        (G.positivePart ell hPpos hGpos).toPolytope =
        Quotient.mk (polytopeSetoid K j)
          (G.toPolytope.positivePart ell hGpos) by
      apply Quotient.sound
      ext x
      exact Set.ext_iff.mp (G.positivePart_cone_carrier ell hPpos hGpos) x]
    exact cutPolytopeFree_apply_positive_ne_zero G.toPolytope ell hGpos
  have hcutS : cutPolytopeFree S.representative ell Q ≠ 0 := by
    have hrepH : S.representative.carrier = H.toPolytope.carrier :=
      PolytopeCarrier.representative_carrier_mk H.toPolytope
    rw [cutPolytopeFree_eq_of_carrier_eq S.representative H.toPolytope ell hrepH]
    rw [hQH]
    rw [show Quotient.mk (polytopeSetoid K j)
        (H.negativePart ell hPneg hHneg).toPolytope =
        Quotient.mk (polytopeSetoid K j)
          (H.toPolytope.negativePart ell hHneg) by
      apply Quotient.sound
      ext x
      exact Set.ext_iff.mp (H.negativePart_cone_carrier ell hPneg hHneg) x]
    exact cutPolytopeFree_apply_negative_ne_zero H.toPolytope ell hHneg
  have hRS := cutFacetPredecessor_unique P ell Q R S hR hS hcutR hcutS
  have hGHsphere : G.toPolytope.carrier = H.toPolytope.carrier := by
    exact Quotient.exact hRS
  have hGH : G.toPolytope.cone.carrier = H.toPolytope.cone.carrier :=
    SphericalPolytope.cone_carrier_eq_of_carrier_eq hGHsphere
  have hGneg : ∃ x ∈ G.toPolytope.cone.carrier, ell x < 0 := by
    rw [hGH]
    exact hHneg
  have hparts : Quotient.mk (polytopeSetoid K j)
      (G.toPolytope.positivePart ell hGpos) =
      Quotient.mk (polytopeSetoid K j)
        (G.toPolytope.negativePart ell hGneg) := by
    calc
      _ = Quotient.mk (polytopeSetoid K j)
          (G.positivePart ell hPpos hGpos).toPolytope := by
        apply Quotient.sound
        ext x
        exact Set.ext_iff.mp (G.positivePart_cone_carrier ell hPpos hGpos).symm x
      _ = Q := hQG.symm
      _ = Quotient.mk (polytopeSetoid K j)
          (H.negativePart ell hPneg hHneg).toPolytope := hQH
      _ = Quotient.mk (polytopeSetoid K j)
          (H.toPolytope.negativePart ell hHneg) := by
        apply Quotient.sound
        ext x
        exact Set.ext_iff.mp (H.negativePart_cone_carrier ell hPneg hHneg) x
      _ = _ := by
        apply Quotient.sound
        ext x
        change ((x : RootSpace K) ∈
          (H.toPolytope.negativePart ell hHneg).cone.carrier) ↔
          ((x : RootSpace K) ∈
            (G.toPolytope.negativePart ell hGneg).cone.carrier)
        rw [H.toPolytope.negativePart_cone_carrier ell hHneg,
          G.toPolytope.negativePart_cone_carrier ell hGneg, hGH]
  exact G.toPolytope.positivePart_mk_ne_negativePart_mk ell hGpos hGneg hparts

theorem facetFreeSum_apply {K j : ℕ}
    (P : SphericalPolytope K (j + 1)) (Q : PolytopeCarrier K j) :
    facetFreeSum P Q =
      @ite F₂ (Q ∈ facetCarriers P) (Classical.propDecidable _) 1 0 := by
  classical
  rw [facetFreeSum]
  change Finsupp.lapply (R := F₂) Q
    (∑ R ∈ facetCarriers P, Finsupp.single R 1) = _
  rw [map_sum]
  by_cases hQ : Q ∈ facetCarriers P
  · rw [if_pos hQ]
    have h := Finset.sum_ite_eq' (facetCarriers P) Q (fun _ => (1 : F₂))
    rw [if_pos hQ] at h
    simpa only [Finsupp.lapply_apply, Finsupp.single_apply] using h
  · rw [if_neg hQ]
    have h := Finset.sum_ite_eq' (facetCarriers P) Q (fun _ => (1 : F₂))
    rw [if_neg hQ] at h
    simpa only [Finsupp.lapply_apply, Finsupp.single_apply] using h

theorem cutFree_facetFreeSum_apply {K j : ℕ}
    (P : SphericalPolytope K (j + 1))
    (ell : RootSpace K →ₗ[ℝ] ℝ) (Q : PolytopeCarrier K j) :
    cutFree K j ell (facetFreeSum P) Q =
      @ite F₂ (HasFacetCutPredecessor P ell Q) (Classical.propDecidable _) 1 0 := by
  classical
  rw [facetFreeSum, map_sum]
  simp_rw [cutFree_single, one_smul]
  change Finsupp.lapply (R := F₂) Q
    (∑ R ∈ facetCarriers P, cutPolytopeFree R.representative ell) = _
  rw [map_sum]
  change (∑ R ∈ facetCarriers P,
    cutPolytopeFree R.representative ell Q) = _
  by_cases hpred : HasFacetCutPredecessor P ell Q
  · rw [if_pos hpred]
    obtain ⟨R, hR, hRQ⟩ := hpred
    rw [Finset.sum_eq_single R]
    · exact cutPolytopeFree_apply_eq_one_of_ne_zero R.representative ell Q hRQ
    · intro S hS hSR
      have hz : cutPolytopeFree S.representative ell Q = 0 := by
        by_contra hn
        have hRS := cutFacetPredecessor_unique P ell Q R S hR hS hRQ hn
        exact hSR hRS.symm
      exact hz
    · exact fun h => (h hR).elim
  · rw [if_neg hpred]
    apply Finset.sum_eq_zero
    intro R hR
    by_contra hn
    exact hpred ⟨R, hR, hn⟩

/-- Free-chain boundary identity for a genuine two-sided split.  The shared
section occurs twice and cancels over `F₂`; every other facet is the unique
cut piece of an old facet. -/
theorem facetFreeSum_positive_add_negative {K j : ℕ}
    (P : SphericalPolytope K (j + 1))
    (ell : RootSpace K →ₗ[ℝ] ℝ)
    (hPpos : ∃ x ∈ P.cone.carrier, 0 < ell x)
    (hPneg : ∃ x ∈ P.cone.carrier, ell x < 0) :
    facetFreeSum (P.positivePart ell hPpos) +
        facetFreeSum (P.negativePart ell hPneg) =
      cutFree K j ell (facetFreeSum P) := by
  classical
  ext Q
  rw [Finsupp.add_apply,
    facetFreeSum_apply (P.positivePart ell hPpos) Q,
    facetFreeSum_apply (P.negativePart ell hPneg) Q,
    cutFree_facetFreeSum_apply P ell Q]
  let H : PolytopeCarrier K j := Quotient.mk (polytopeSetoid K j)
    (P.positiveCutFacet ell hPpos hPneg).toPolytope
  have hshared : H = Quotient.mk (polytopeSetoid K j)
      (P.negativeCutFacet ell hPpos hPneg).toPolytope := by
    apply Quotient.sound
    ext x
    exact Set.ext_iff.mp ((P.positiveCutFacet_cone_carrier ell hPpos hPneg).trans
      (P.negativeCutFacet_cone_carrier ell hPpos hPneg).symm) x
  by_cases hQH : Q = H
  · have hQpos : Q ∈ facetCarriers (P.positivePart ell hPpos) := by
      apply (mem_facetCarriers_positivePart_iff P ell hPpos hPneg Q).mpr
      exact Or.inl hQH
    have hQneg : Q ∈ facetCarriers (P.negativePart ell hPneg) := by
      apply (mem_facetCarriers_negativePart_iff P ell hPpos hPneg Q).mpr
      exact Or.inl (hQH.trans hshared)
    have hpred : ¬ HasFacetCutPredecessor P ell Q := by
      intro hp
      apply sharedCut_not_hasFacetCutPredecessor P ell hPpos hPneg
      simpa [H, hQH] using hp
    simp [hQpos, hQneg, hpred]
    decide
  · have hQnotNeg : Q ≠ Quotient.mk (polytopeSetoid K j)
        (P.negativeCutFacet ell hPpos hPneg).toPolytope := by
      rw [← hshared]
      exact hQH
    by_cases hpred : HasFacetCutPredecessor P ell Q
    · rcases hasCutPredecessor_inheritedFacet P ell hPpos hPneg Q hpred with
        ⟨hQpos, _⟩ | ⟨hQneg, _⟩
      · have hQneg : Q ∉ facetCarriers (P.negativePart ell hPneg) := by
          intro hn
          exact inheritedPositive_negative_disjoint P ell hPpos hPneg Q
            hQpos hn hQH
        simp [hQpos, hQneg, hpred]
      · have hQpos : Q ∉ facetCarriers (P.positivePart ell hPpos) := by
          intro hp
          exact inheritedPositive_negative_disjoint P ell hPpos hPneg Q
            hp hQneg hQH
        simp [hQpos, hQneg, hpred]
    · have hQpos : Q ∉ facetCarriers (P.positivePart ell hPpos) := by
        intro hp
        apply hpred
        exact inheritedFacet_hasCutPredecessor P ell hPpos hPneg Q
          (Or.inl ⟨hp, hQH⟩)
      have hQneg : Q ∉ facetCarriers (P.negativePart ell hPneg) := by
        intro hn
        apply hpred
        exact inheritedFacet_hasCutPredecessor P ell hPpos hPneg Q
          (Or.inr ⟨hn, hQnotNeg⟩)
      simp [hQpos, hQneg, hpred]

theorem polytopeBoundaryClass_positive_add_negative {K j : ℕ}
    (P : SphericalPolytope K (j + 1))
    (ell : RootSpace K →ₗ[ℝ] ℝ)
    (hPpos : ∃ x ∈ P.cone.carrier, 0 < ell x)
    (hPneg : ∃ x ∈ P.cone.carrier, ell x < 0) :
    polytopeBoundaryClass (P.positivePart ell hPpos) +
        polytopeBoundaryClass (P.negativePart ell hPneg) =
      polytopeBoundaryClass P := by
  let z := facetFreeSum P
  have hmemSplit : z + cutFree K j ell z ∈ splitSubmodule K j :=
    add_cutFree_mem_splitSubmodule K j ell z
  have hmem : z + cutFree K j ell z ∈ subdivisionSubmodule K j := by
    rw [← splitSubmodule_eq_subdivisionSubmodule K j]
    exact hmemSplit
  have hneg : -z = z := by
    apply (eq_neg_of_add_eq_zero_left ?_).symm
    calc
      z + z = ((1 : F₂) + 1) • z := by rw [add_smul, one_smul]
      _ = 0 := by
        have htwo : (1 : F₂) + 1 = 0 := by decide
        rw [htwo, zero_smul]
  have hmk : (Submodule.Quotient.mk (cutFree K j ell z) : PolyChain K j) =
      Submodule.Quotient.mk z := by
    apply (Submodule.Quotient.eq (subdivisionSubmodule K j)).mpr
    change cutFree K j ell z - z ∈ subdivisionSubmodule K j
    rw [sub_eq_add_neg, hneg, add_comm]
    exact hmem
  rw [polytopeBoundaryClass_eq_mk_facetFreeSum,
    polytopeBoundaryClass_eq_mk_facetFreeSum,
    polytopeBoundaryClass_eq_mk_facetFreeSum]
  change (subdivisionSubmodule K j).mkQ
      (facetFreeSum (P.positivePart ell hPpos)) +
    (subdivisionSubmodule K j).mkQ
      (facetFreeSum (P.negativePart ell hPneg)) =
    (subdivisionSubmodule K j).mkQ (facetFreeSum P)
  rw [← map_add, facetFreeSum_positive_add_negative P ell hPpos hPneg]
  exact hmk

theorem freePolyBoundary_splitRelation_zero {K j : ℕ}
    (P : SphericalPolytope K (j + 1))
    (ell : RootSpace K →ₗ[ℝ] ℝ)
    (hPpos : ∃ x ∈ P.cone.carrier, 0 < ell x)
    (hPneg : ∃ x ∈ P.cone.carrier, ell x < 0) :
    freePolyBoundary K j
      ((P.splitSubdivision ell hPpos hPneg).relationVector) = 0 := by
  rw [SphericalSubdivision.relationVector, map_add, map_sum,
    freePolyBoundary_single_mk]
  simp only [SphericalPolytope.splitSubdivision]
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    freePolyBoundary_single_mk]
  have hboundary := polytopeBoundaryClass_positive_add_negative
    P ell hPpos hPneg
  have htwo : (1 : F₂) + 1 = 0 := by decide
  calc
    polytopeBoundaryClass P +
        (polytopeBoundaryClass (P.positivePart ell hPpos) +
          polytopeBoundaryClass (P.negativePart ell hPneg)) =
      polytopeBoundaryClass P + polytopeBoundaryClass P := by rw [hboundary]
    _ = ((1 : F₂) + 1) • polytopeBoundaryClass P := by
      rw [add_smul, one_smul]
    _ = 0 := by rw [htwo, zero_smul]

theorem freePolyBoundary_antipodeLinear (K j : ℕ)
    (z : PolytopeCarrier.FreePolyChain K (j + 1)) :
    freePolyBoundary K j (PolytopeCarrier.antipodeLinear K (j + 1) z) =
      polyChainAntipode K j (freePolyBoundary K j z) := by
  classical
  induction z using Finsupp.induction with
  | zero => simp
  | @single_add Q a z hQ ha ih =>
      rw [map_add, map_add, map_add, ih]
      congr 1
      have hanti : PolytopeCarrier.antipodeLinear K (j + 1)
          (Finsupp.single Q a) = Finsupp.single Q.neg a := by
        simp [PolytopeCarrier.antipodeLinear, Finsupp.lmapDomain_apply,
          Finsupp.mapDomain_single]
      rw [hanti]
      have hsingle (R : PolytopeCarrier K (j + 1)) :
          freePolyBoundary K j (Finsupp.single R a) =
            a • polytopeBoundaryClass R.representative := by
        have hs : Finsupp.single R a =
            a • (Finsupp.single R 1 : PolytopeCarrier.FreePolyChain K (j + 1)) := by
          ext S
          by_cases hS : S = R <;> simp [hS]
        rw [hs, map_smul, freePolyBoundary_single]
      rw [hsingle, hsingle, map_add, map_smul]
      congr 1
      have hmk : Quotient.mk (polytopeSetoid K (j + 1)) Q.representative.neg =
          Q.neg := by
        calc
          _ = PolytopeCarrier.neg
              (Quotient.mk (polytopeSetoid K (j + 1)) Q.representative) := rfl
          _ = Q.neg := congrArg PolytopeCarrier.neg (Quotient.out_eq Q)
      have hcarrier : Q.neg.representative.carrier = Q.representative.neg.carrier :=
        Quotient.exact ((Quotient.out_eq Q.neg).trans hmk.symm)
      rw [polytopeBoundaryClass_eq_of_carrier_eq hcarrier,
        polytopeBoundaryClass_neg]

theorem splitSubmodule_le_ker_freePolyBoundary (K j : ℕ) :
    splitSubmodule K (j + 1) ≤ LinearMap.ker (freePolyBoundary K j) := by
  rw [splitSubmodule, Submodule.span_le]
  rintro z ⟨r, rfl⟩
  change freePolyBoundary K j r.vector = 0
  cases h : r.antipodal
  · simp only [SplitRelationIndex.vector, h, Bool.false_eq_true,
      ↓reduceIte, SplitRelationIndex.baseVector,
      SplitRelationIndex.subdivision]
    exact freePolyBoundary_splitRelation_zero r.polytope r.functional
      r.positive r.negative
  · simp only [SplitRelationIndex.vector, h, ↓reduceIte,
      SplitRelationIndex.baseVector, SplitRelationIndex.subdivision]
    rw [freePolyBoundary_antipodeLinear,
      freePolyBoundary_splitRelation_zero r.polytope r.functional
        r.positive r.negative, map_zero]

theorem subdivisionSubmodule_le_ker_freePolyBoundary (K j : ℕ) :
    subdivisionSubmodule K (j + 1) ≤
      LinearMap.ker (freePolyBoundary K j) := by
  rw [← splitSubmodule_eq_subdivisionSubmodule K (j + 1)]
  exact splitSubmodule_le_ker_freePolyBoundary K j

/-- The cellular boundary on subdivision-invariant polyhedral chains. -/
noncomputable def polyBoundary (K j : ℕ) :
    PolyChain K (j + 1) →ₗ[F₂] PolyChain K j :=
  Submodule.liftQ (subdivisionSubmodule K (j + 1))
    (freePolyBoundary K j)
    (subdivisionSubmodule_le_ker_freePolyBoundary K j)

@[simp] theorem polyBoundary_mk (K j : ℕ)
    (z : PolytopeCarrier.FreePolyChain K (j + 1)) :
    polyBoundary K j (Submodule.Quotient.mk z) = freePolyBoundary K j z := by
  simp [polyBoundary, Submodule.liftQ_apply]

@[simp] theorem polyBoundary_polytopeClass {K j : ℕ}
    (P : SphericalPolytope K (j + 1)) :
    polyBoundary K j (polytopeClass P) = polytopeBoundaryClass P := by
  rw [polytopeClass, polyBoundary_mk, freePolyBoundary_single_mk]

end Norine
