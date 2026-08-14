import Norine.SimplicialAction

/-! # Antipodal symmetry of the Freudenthal subdivision -/

namespace Norine

noncomputable def CubeFace.antipodeFreeEquiv {K : ℕ} (F : CubeFace K) :
    {i // i ∈ F.freeCoords} ≃ {i // i ∈ F.antipode.freeCoords} where
  toFun i := ⟨i.1, by simpa only [CubeFace.freeCoords_antipode] using i.2⟩
  invFun i := ⟨i.1, by simpa only [CubeFace.freeCoords_antipode] using i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Antipode reverses the order in which the free coordinates are switched. -/
noncomputable def FreudenthalSimplex.antipode {K j : ℕ}
    (sigma : FreudenthalSimplex K j) : FreudenthalSimplex K j where
  face := sigma.face.antipode
  degree := sigma.face.dim_antipode.trans sigma.degree
  order := Fin.revPerm.trans (sigma.order.trans sigma.face.antipodeFreeEquiv)

@[simp] theorem FreudenthalSimplex.antipode_coords {K j : ℕ}
    (sigma : FreudenthalSimplex K j) (t : Fin j) :
    sigma.antipode.coords t = sigma.coords t.rev := rfl

theorem CubeFace.lowerVertex_antipode {K : ℕ} (F : CubeFace K) (i : Fin K)
    (hi : F i ≠ none) :
    F.antipode.lowerVertex i = !F.lowerVertex i := by
  cases h : F i with
  | none => exact (hi h).elim
  | some b => cases b <;> simp [CubeFace.antipode, CubeFace.lowerVertex, h]

/-- Pointwise form of the reversal of a Freudenthal path. -/
theorem FreudenthalSimplex.antipode_monotoneVertex {K j : ℕ}
    (sigma : FreudenthalSimplex K j) (r : Fin (j + 1)) :
    Norine.antipode (sigma.toCubeSimplex.vertex r) =
      sigma.antipode.toCubeSimplex.vertex r.rev := by
  funext i
  simp only [FreudenthalSimplex.toCubeSimplex, CubeSimplex.vertex,
    CubeFace.monotoneVertex, FreudenthalSimplex.antipode_coords,
    Norine.antipode]
  have hfree_iff : i ∈ sigma.face.freeCoords ↔
      ∃ u : Fin j, sigma.coords u = i := by
    constructor
    · intro hi
      obtain ⟨u, hu⟩ := sigma.order.surjective ⟨i, hi⟩
      exact ⟨u, congrArg Subtype.val hu⟩
    · rintro ⟨u, rfl⟩
      exact (sigma.order u).2
  by_cases hi : i ∈ sigma.face.freeCoords
  · obtain ⟨u, hu⟩ := hfree_iff.mp hi
    have hu_unique : ∀ t : Fin j, sigma.coords t = i ↔ t = u := by
      intro t
      constructor
      · intro ht
        exact sigma.coords_injective (ht.trans hu.symm)
      · rintro rfl
        exact hu
    have hleft : (∃ t : Fin j, t.val < r.val ∧ sigma.coords t = i) ↔
        u.val < r.val := by simp [hu_unique]
    have hright : (∃ t : Fin j, t.val < r.rev.val ∧ sigma.coords t.rev = i) ↔
        r.val ≤ u.val := by
      constructor
      · rintro ⟨t, ht, hcoord⟩
        have htu : t.rev = u := (hu_unique t.rev).mp hcoord
        have htuval := congrArg Fin.val htu
        simp [Fin.rev] at htuval ht ⊢
        omega
      · intro hru
        refine ⟨u.rev, ?_, ?_⟩
        · simp [Fin.rev]
          omega
        · simpa using hu
    have hface : sigma.face i = none := (CubeFace.mem_freeCoords _ _).mp hi
    have hlower : sigma.face.lowerVertex i = false := by
      simp [CubeFace.lowerVertex, hface]
    have hlowerAnti : sigma.antipode.face.lowerVertex i = false := by
      change sigma.face.antipode.lowerVertex i = false
      simp [CubeFace.lowerVertex, CubeFace.antipode, hface]
    rw [hlower, hlowerAnti, if_congr hleft rfl rfl, if_congr hright rfl rfl]
    by_cases hur : u.val < r.val
    · have hnru : ¬ r.val ≤ u.val := by omega
      simp [hur, hnru]
    · have hru : r.val ≤ u.val := by omega
      simp [hur, hru]
  · have hnone : ¬ ∃ t : Fin j, sigma.coords t = i := by
      simpa [hfree_iff] using hi
    have hpref : ¬ ∃ t : Fin j, t.val < r.val ∧ sigma.coords t = i := by
      rintro ⟨t, ht, hti⟩
      exact hnone ⟨t, hti⟩
    have hsuff : ¬ ∃ t : Fin j, t.val < r.rev.val ∧ sigma.coords t.rev = i := by
      rintro ⟨t, ht, hti⟩
      exact hnone ⟨t.rev, hti⟩
    rw [if_neg hpref, if_neg hsuff]
    change (!sigma.face.lowerVertex i) = sigma.face.antipode.lowerVertex i
    exact (CubeFace.lowerVertex_antipode sigma.face i
      (by simpa [CubeFace.mem_freeCoords] using hi)).symm

theorem FreudenthalSimplex.toCell_antipode {K j : ℕ}
    (sigma : FreudenthalSimplex K j) :
    sigma.antipode.toCubeSimplex.toCell = sigma.toCubeSimplex.toCell.antipode := by
  apply CubeSimplexCell.ext
  ext x
  simp only [CubeSimplex.toCell, CubeSimplexCell.antipode, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r, rfl⟩
    refine ⟨sigma.toCubeSimplex.vertex r.rev, ⟨r.rev, rfl⟩, ?_⟩
    simpa using sigma.antipode_monotoneVertex r.rev
  · rintro ⟨y, ⟨r, rfl⟩, rfl⟩
    refine ⟨r.rev, ?_⟩
    exact (sigma.antipode_monotoneVertex r).symm

noncomputable def freudenthalOrderAntipodeEquiv {K j : ℕ} (F : CubeFace K) :
    (Fin j ≃ {i // i ∈ F.freeCoords}) ≃
      (Fin j ≃ {i // i ∈ F.antipode.freeCoords}) where
  toFun order := Fin.revPerm.trans (order.trans F.antipodeFreeEquiv)
  invFun order := Fin.revPerm.trans (order.trans F.antipodeFreeEquiv.symm)
  left_inv order := by
    ext t
    simp [CubeFace.antipodeFreeEquiv]
  right_inv order := by
    ext t
    simp [CubeFace.antipodeFreeEquiv]

theorem BoundaryCubeCell.unorderedFreudenthalChain_antipode {K j : ℕ}
    (F : BoundaryCubeCell K j) :
    F.antipode.unorderedFreudenthalChain =
      unorderedSimplicialAntipode K j F.unorderedFreudenthalChain := by
  classical
  rw [BoundaryCubeCell.unorderedFreudenthalChain,
    BoundaryCubeCell.unorderedFreudenthalChain, map_sum]
  simp_rw [unorderedSimplicialAntipode_single]
  let e := freudenthalOrderAntipodeEquiv (j := j) F.face
  let g : (Fin j ≃ {i // i ∈ F.face.antipode.freeCoords}) →
      UnorderedSimplicialChain K j := fun order =>
    Finsupp.single
      (FreudenthalSimplex.toCubeSimplex
        ⟨F.face.antipode, F.face.dim_antipode.trans F.degree, order⟩).toCell 1
  calc
    _ = ∑ order : Fin j ≃ {i // i ∈ F.face.freeCoords}, g (e order) := by
      exact (e.sum_comp g).symm
    _ = _ := by
      apply Fintype.sum_congr
      intro order
      let sigma : FreudenthalSimplex K j := ⟨F.face, F.degree, order⟩
      have h := congrArg (fun cell : CubeSimplexCell K j =>
        Finsupp.single cell (1 : F₂)) sigma.toCell_antipode
      simpa [g, e, freudenthalOrderAntipodeEquiv, sigma,
        FreudenthalSimplex.antipode] using h

theorem unorderedFreudenthalMap_antipode (K j : ℕ)
    (z : BoundaryCubeChain K j) :
    unorderedFreudenthalMap K j (boundaryCubeAntipode K j z) =
      unorderedSimplicialAntipode K j (unorderedFreudenthalMap K j z) := by
  classical
  induction z using Finsupp.induction with
  | zero => simp
  | @single_add F a z hF ha ih =>
      simp only [map_add, ih]
      congr 1
      rw [boundaryCubeAntipode_single]
      simp [unorderedFreudenthalMap,
        BoundaryCubeCell.unorderedFreudenthalChain_antipode]

end Norine
