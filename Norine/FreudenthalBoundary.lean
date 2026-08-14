import Norine.CubicalComplex
import Norine.FreudenthalAction

/-! # Boundary compatibility of Freudenthal subdivision -/

namespace Norine

noncomputable def freudenthalOrderTail {K j : ℕ} (F : CubeFace K)
    (order : Fin (j + 1) ≃ {i // i ∈ F.freeCoords}) :
    Fin j ≃ {i // i ∈ F.freeCoords.erase (order 0).1} where
  toFun t := ⟨(order t.succ).1, Finset.mem_erase.mpr ⟨by
    intro h
    have heq : order t.succ = order 0 := Subtype.ext h
    have := order.injective heq
    have hv := congrArg Fin.val this
    simp at hv, (order t.succ).2⟩⟩
  invFun x :=
    let y : {i // i ∈ F.freeCoords} :=
      ⟨x.1, Finset.mem_of_mem_erase x.2⟩
    let hzero : order.symm y ≠ 0 := by
      intro h
      have hy : y = order 0 := by
        rw [← order.apply_symm_apply y, h]
      exact (Finset.mem_erase.mp x.2).1 (congrArg Subtype.val hy)
    (order.symm y).pred hzero
  left_inv t := by
    apply Fin.ext
    simp only
    have hu : order.symm
        (⟨(order t.succ).1, Finset.mem_of_mem_erase
          (Finset.mem_erase.mpr ⟨by
            intro h
            have heq : order t.succ = order 0 := Subtype.ext h
            have hv := congrArg Fin.val (order.injective heq)
            simp at hv, (order t.succ).2⟩)⟩ : {i // i ∈ F.freeCoords}) =
        t.succ := by
      apply order.injective
      apply Subtype.ext
      simp
    simpa only [hu, Fin.pred_succ]
  right_inv x := by
    apply Subtype.ext
    simp only
    rw [Fin.succ_pred, order.apply_symm_apply]

noncomputable def freudenthalOrderInit {K j : ℕ} (F : CubeFace K)
    (order : Fin (j + 1) ≃ {i // i ∈ F.freeCoords}) :
    Fin j ≃ {i // i ∈ F.freeCoords.erase (order (Fin.last j)).1} where
  toFun t := ⟨(order t.castSucc).1, Finset.mem_erase.mpr ⟨by
    intro h
    have heq : order t.castSucc = order (Fin.last j) := Subtype.ext h
    have := order.injective heq
    have hv := congrArg Fin.val this
    simp at hv
    omega, (order t.castSucc).2⟩⟩
  invFun x :=
    let y : {i // i ∈ F.freeCoords} :=
      ⟨x.1, Finset.mem_of_mem_erase x.2⟩
    let hlast : order.symm y ≠ Fin.last j := by
      intro h
      have hy : y = order (Fin.last j) := by
        rw [← order.apply_symm_apply y, h]
      exact (Finset.mem_erase.mp x.2).1 (congrArg Subtype.val hy)
    (order.symm y).castPred hlast
  left_inv t := by
    apply Fin.ext
    simp only
    have hu : order.symm
        (⟨(order t.castSucc).1, Finset.mem_of_mem_erase
          (Finset.mem_erase.mpr ⟨by
            intro h
            have heq : order t.castSucc = order (Fin.last j) := Subtype.ext h
            have hv := congrArg Fin.val (order.injective heq)
            simp at hv
            omega, (order t.castSucc).2⟩)⟩ : {i // i ∈ F.freeCoords}) =
        t.castSucc := by
      apply order.injective
      apply Subtype.ext
      simp
    simpa only [hu, Fin.castPred_castSucc]
  right_inv x := by
    apply Subtype.ext
    simp only
    rw [Fin.castSucc_castPred, order.apply_symm_apply]

noncomputable def freudenthalOrderTailFixed {K j : ℕ} (F : CubeFace K)
    (order : Fin (j + 1) ≃ {i // i ∈ F.freeCoords}) (b : Bool) :
    Fin j ≃ {i // i ∈ (F.fix (order 0).1 b).freeCoords} :=
  (freudenthalOrderTail F order).trans (Equiv.setCongr (by
    ext i
    rw [CubeFace.freeCoords_fix F (order 0).2 b]))

@[simp] theorem freudenthalOrderTailFixed_apply_val {K j : ℕ} (F : CubeFace K)
    (order : Fin (j + 1) ≃ {i // i ∈ F.freeCoords}) (b : Bool) (t : Fin j) :
    (freudenthalOrderTailFixed F order b t).1 = (order t.succ).1 := rfl

noncomputable def freudenthalOrderInitFixed {K j : ℕ} (F : CubeFace K)
    (order : Fin (j + 1) ≃ {i // i ∈ F.freeCoords}) (b : Bool) :
    Fin j ≃ {i // i ∈ (F.fix (order (Fin.last j)).1 b).freeCoords} :=
  (freudenthalOrderInit F order).trans (Equiv.setCongr (by
    ext i
    rw [CubeFace.freeCoords_fix F (order (Fin.last j)).2 b]))

@[simp] theorem freudenthalOrderInitFixed_apply_val {K j : ℕ} (F : CubeFace K)
    (order : Fin (j + 1) ≃ {i // i ∈ F.freeCoords}) (b : Bool) (t : Fin j) :
    (freudenthalOrderInitFixed F order b t).1 = (order t.castSucc).1 := rfl

noncomputable def CubeSimplex.toCellVertexEquiv {K j : ℕ}
    (σ : CubeSimplex K j) : Fin (j + 1) ≃ {x // x ∈ σ.toCell.vertices} :=
  Equiv.ofBijective
    (fun r => ⟨σ.vertex r, by simp [CubeSimplex.toCell]⟩)
    ⟨fun r s h => σ.injective (congrArg Subtype.val h), fun x => by
      have hx := x.2
      simp only [CubeSimplex.toCell, Finset.mem_image, Finset.mem_univ,
        true_and] at hx
      obtain ⟨r, hr⟩ := hx
      exact ⟨r, Subtype.ext hr⟩⟩

theorem CubeSimplex.toCell_delete_position {K j : ℕ}
    (σ : CubeSimplex K (j + 1)) (r : Fin (j + 2)) :
    σ.toCell.delete (σ.toCellVertexEquiv r) = (σ.deleteVertex r).toCell := by
  apply CubeSimplexCell.ext
  ext x
  simp only [CubeSimplexCell.delete, CubeSimplex.toCell,
    Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hne, t, ht⟩
    change x ≠ σ.vertex r at hne
    have hrt : r ≠ t := by
      intro h
      subst t
      exact hne ht.symm
    obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq hrt.symm
    refine ⟨u, ?_⟩
    change σ.vertex (r.succAbove u) = x
    rw [hu]
    exact ht
  · rintro ⟨u, hu⟩
    refine ⟨?_, r.succAbove u, hu⟩
    change x ≠ σ.vertex r
    intro h
    exact Fin.succAbove_ne r u (σ.injective (hu.trans h))

theorem CubeSimplexCell.boundaryChain_toCell {K j : ℕ}
    (σ : CubeSimplex K (j + 1)) :
    σ.toCell.boundaryChain =
      ∑ r : Fin (j + 2), Finsupp.single (σ.deleteVertex r).toCell 1 := by
  classical
  rw [CubeSimplexCell.boundaryChain]
  let e := σ.toCellVertexEquiv
  let g : {x // x ∈ σ.toCell.vertices} → UnorderedSimplicialChain K j :=
    fun x => Finsupp.single (σ.toCell.delete x) 1
  calc
    _ = ∑ r : Fin (j + 2), g (e r) := (e.sum_comp g).symm
    _ = _ := by
      apply Fintype.sum_congr
      intro r
      rw [show g (e r) = Finsupp.single (σ.deleteVertex r).toCell 1 by
        simp [g, e, CubeSimplex.toCell_delete_position]]

theorem CubeFace.monotoneVertex_tail {K j : ℕ} (F : CubeFace K)
    (order : Fin (j + 1) ≃ {i // i ∈ F.freeCoords}) (r : Fin (j + 1)) :
    F.monotoneVertex (fun t => (order t).1) r.succ =
      (F.fix (order 0).1 true).monotoneVertex
        (fun t => (freudenthalOrderTailFixed F order true t).1) r := by
  funext k
  simp only [CubeFace.monotoneVertex, freudenthalOrderTailFixed_apply_val]
  by_cases hk : k = (order 0).1
  · subst k
    have hleft : ∃ t : Fin (j + 1), t.val < r.succ.val ∧
        (order t).1 = (order 0).1 := ⟨0, by simp, rfl⟩
    have hright : ¬ ∃ t : Fin j, t.val < r.val ∧
        (order t.succ).1 = (order 0).1 := by
      rintro ⟨t, ht, heq⟩
      have heq' : order t.succ = order 0 := Subtype.ext heq
      have hv := congrArg Fin.val (order.injective heq')
      simp at hv
    rw [if_pos hleft, if_neg hright]
    simp [CubeFace.lowerVertex, CubeFace.fix]
  · have hiff : (∃ t : Fin (j + 1), t.val < r.succ.val ∧ (order t).1 = k) ↔
        ∃ t : Fin j, t.val < r.val ∧ (order t.succ).1 = k := by
      constructor
      · rintro ⟨t, ht, heq⟩
        have ht0 : t ≠ 0 := by
          intro h
          subst t
          exact hk heq.symm
        refine ⟨t.pred ht0, ?_, ?_⟩
        · simp only [Fin.val_pred]
          have htpos : 0 < t.val := Fin.pos_iff_ne_zero.mpr ht0
          change t.val < r.val + 1 at ht
          omega
        · simpa only [Fin.succ_pred] using heq
      · rintro ⟨t, ht, heq⟩
        exact ⟨t.succ, by simpa using ht, heq⟩
    rw [if_congr hiff rfl rfl]
    congr 1
    simp [CubeFace.lowerVertex, CubeFace.fix, hk]

theorem CubeFace.monotoneVertex_init {K j : ℕ} (F : CubeFace K)
    (order : Fin (j + 1) ≃ {i // i ∈ F.freeCoords}) (r : Fin (j + 1)) :
    F.monotoneVertex (fun t => (order t).1) r.castSucc =
      (F.fix (order (Fin.last j)).1 false).monotoneVertex
        (fun t => (freudenthalOrderInitFixed F order false t).1) r := by
  funext k
  simp only [CubeFace.monotoneVertex, freudenthalOrderInitFixed_apply_val]
  have hiff : (∃ t : Fin (j + 1), t.val < r.castSucc.val ∧ (order t).1 = k) ↔
      ∃ t : Fin j, t.val < r.val ∧ (order t.castSucc).1 = k := by
    constructor
    · rintro ⟨t, ht, heq⟩
      have htlast : t ≠ Fin.last j := by
        intro h
        subst t
        have hrlt := r.isLt
        simp only [Fin.val_last, Fin.val_castSucc] at ht
        omega
      refine ⟨t.castPred htlast, ?_, ?_⟩
      · simpa using ht
      · simpa only [Fin.castSucc_castPred] using heq
    · rintro ⟨t, ht, heq⟩
      exact ⟨t.castSucc, by simpa using ht, heq⟩
  rw [if_congr hiff rfl rfl]
  congr 1
  by_cases hk : k = (order (Fin.last j)).1
  · subst k
    have hfree : F (order (Fin.last j)).1 = none :=
      (CubeFace.mem_freeCoords F _).mp (order (Fin.last j)).2
    simp [CubeFace.lowerVertex, CubeFace.fix, hfree]
  · simp [CubeFace.lowerVertex, CubeFace.fix, hk]

noncomputable def BoundaryCubeCell.tailFreudenthalSimplex {K j : ℕ}
    (F : BoundaryCubeCell K (j + 1))
    (order : Fin (j + 1) ≃ {i // i ∈ F.face.freeCoords}) :
    FreudenthalSimplex K j :=
  ⟨(F.fixed (order 0).1 (order 0).2 true).face,
    (F.fixed (order 0).1 (order 0).2 true).degree,
    freudenthalOrderTailFixed F.face order true⟩

noncomputable def BoundaryCubeCell.initFreudenthalSimplex {K j : ℕ}
    (F : BoundaryCubeCell K (j + 1))
    (order : Fin (j + 1) ≃ {i // i ∈ F.face.freeCoords}) :
    FreudenthalSimplex K j :=
  ⟨(F.fixed (order (Fin.last j)).1 (order (Fin.last j)).2 false).face,
    (F.fixed (order (Fin.last j)).1 (order (Fin.last j)).2 false).degree,
    freudenthalOrderInitFixed F.face order false⟩

theorem BoundaryCubeCell.deleteVertex_zero_freudenthal {K j : ℕ}
    (F : BoundaryCubeCell K (j + 1))
    (order : Fin (j + 1) ≃ {i // i ∈ F.face.freeCoords}) :
    (FreudenthalSimplex.toCubeSimplex ⟨F.face, F.degree, order⟩).deleteVertex 0 =
      (F.tailFreudenthalSimplex order).toCubeSimplex := by
  apply CubeSimplex.ext
  funext r
  change F.face.monotoneVertex (fun t => (order t).1) (Fin.succAbove 0 r) = _
  rw [Fin.zero_succAbove]
  exact F.face.monotoneVertex_tail order r

theorem BoundaryCubeCell.deleteVertex_last_freudenthal {K j : ℕ}
    (F : BoundaryCubeCell K (j + 1))
    (order : Fin (j + 1) ≃ {i // i ∈ F.face.freeCoords}) :
    (FreudenthalSimplex.toCubeSimplex ⟨F.face, F.degree, order⟩).deleteVertex
        (Fin.last (j + 1)) =
      (F.initFreudenthalSimplex order).toCubeSimplex := by
  apply CubeSimplex.ext
  funext r
  change F.face.monotoneVertex (fun t => (order t).1)
    ((Fin.last (j + 1)).succAbove r) = _
  rw [Fin.succAbove_last_apply]
  exact F.face.monotoneVertex_init order r

theorem FreudenthalSimplex.delete_zero_antipode {K j : ℕ}
    (σ : FreudenthalSimplex K (j + 1)) :
    (σ.antipode.toCubeSimplex.deleteVertex 0).toCell =
      (σ.toCubeSimplex.deleteVertex (Fin.last (j + 1))).toCell.antipode := by
  apply CubeSimplexCell.ext
  ext x
  simp [CubeSimplex.toCell, CubeSimplexCell.antipode,
    CubeSimplex.deleteVertex, FreudenthalSimplex.antipode_monotoneVertex]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a.rev, ?_⟩
    have hidx : a.rev.castSucc.rev = a.succ := by
      apply Fin.ext
      simp [Fin.rev]
      omega
    rw [hidx]
    exact ha
  · rintro ⟨a, ha⟩
    refine ⟨a.rev, ?_⟩
    have hidx : a.rev.succ = a.castSucc.rev := by
      apply Fin.ext
      simp [Fin.rev]
      omega
    rw [hidx]
    exact ha

noncomputable def freudenthalOrderCons {K j : ℕ} (F : CubeFace K)
    (head : {i // i ∈ F.freeCoords})
    (tail : Fin j ≃ {i // i ∈ F.freeCoords.erase head.1}) :
    Fin (j + 1) ≃ {i // i ∈ F.freeCoords} where
  toFun := Fin.cases head fun t =>
    ⟨(tail t).1, Finset.mem_of_mem_erase (tail t).2⟩
  invFun x := if h : x = head then 0 else
    (tail.symm ⟨x.1, Finset.mem_erase.mpr ⟨fun hv => h (Subtype.ext hv), x.2⟩⟩).succ
  left_inv x := by
    refine Fin.cases ?_ (fun t => ?_) x
    · simp
    · have hne : (⟨(tail t).1, Finset.mem_of_mem_erase (tail t).2⟩ :
          {i // i ∈ F.freeCoords}) ≠ head := by
        intro h
        exact (Finset.mem_erase.mp (tail t).2).1 (congrArg Subtype.val h)
      simp [hne]
  right_inv x := by
    by_cases h : x = head
    · simp [h]
    · simp only [h, dite_false, Fin.cases_succ, tail.apply_symm_apply]

noncomputable def freudenthalOrderHeadEquiv {K j : ℕ} (F : CubeFace K) :
    (Fin (j + 1) ≃ {i // i ∈ F.freeCoords}) ≃
      (Σ head : {i // i ∈ F.freeCoords},
        Fin j ≃ {i // i ∈ F.freeCoords.erase head.1}) where
  toFun order := ⟨order 0, freudenthalOrderTail F order⟩
  invFun p := freudenthalOrderCons F p.1 p.2
  left_inv order := by
    ext r
    refine Fin.cases ?_ (fun t => ?_) r
    · rfl
    · rfl
  right_inv p := by
    cases p with
    | mk head tail =>
      let q : Σ h : {i // i ∈ F.freeCoords},
          Fin j ≃ {i // i ∈ F.freeCoords.erase h.1} :=
        ⟨(freudenthalOrderCons F head tail) 0,
          freudenthalOrderTail F (freudenthalOrderCons F head tail)⟩
      have hfst : q.1 = head := rfl
      apply Sigma.ext hfst
      have hsnd : q.2 = tail := by
        apply Equiv.ext
        intro t
        apply Subtype.ext
        rfl
      exact heq_of_eq hsnd

structure FreudenthalInternalDeletion (K j : ℕ) where
  face : CubeFace K
  degree : face.dim = j + 1
  order : Fin (j + 1) ≃ {i // i ∈ face.freeCoords}
  cut : Fin j

namespace FreudenthalInternalDeletion

noncomputable def swap (p : FreudenthalInternalDeletion K j) :
    FreudenthalInternalDeletion K j where
  face := p.face
  degree := p.degree
  order := (Equiv.swap p.cut.castSucc p.cut.succ).trans p.order
  cut := p.cut

@[simp] theorem swap_swap (p : FreudenthalInternalDeletion K j) :
    p.swap.swap = p := by
  cases p
  simp only [swap]
  congr 1
  ext t
  simp

theorem swap_ne (p : FreudenthalInternalDeletion K j) : p.swap ≠ p := by
  intro h
  have happ := congrArg
    (fun q : FreudenthalInternalDeletion K j => (q.order q.cut.castSucc).1) h
  simp only [swap, Equiv.trans_apply, Equiv.swap_apply_left] at happ
  change (p.order p.cut.succ).1 = (p.order p.cut.castSucc).1 at happ
  have hind : p.cut.succ = p.cut.castSucc :=
    p.order.injective (Subtype.ext happ)
  have hv := congrArg Fin.val hind
  simp at hv

noncomputable def cell (p : FreudenthalInternalDeletion K j) :
    CubeSimplexCell K j :=
  (FreudenthalSimplex.toCubeSimplex ⟨p.face, p.degree, p.order⟩).deleteVertex
    p.cut.succ.castSucc |>.toCell

theorem monotoneVertex_swap {K j : ℕ} (p : FreudenthalInternalDeletion K j)
    (r : Fin (j + 2)) (hr : r ≠ p.cut.succ.castSucc) :
    p.face.monotoneVertex (fun t => (p.swap.order t).1) r =
      p.face.monotoneVertex (fun t => (p.order t).1) r := by
  funext k
  simp only [CubeFace.monotoneVertex, swap, Equiv.trans_apply]
  let s : Equiv.Perm (Fin (j + 1)) :=
    Equiv.swap p.cut.castSucc p.cut.succ
  have hrv : r.val ≠ p.cut.val + 1 := by
    intro h
    apply hr
    apply Fin.ext
    simpa using h
  have hprefix (t : Fin (j + 1)) : (s t).val < r.val ↔ t.val < r.val := by
    by_cases ha : t = p.cut.castSucc
    · subst t
      simp [s]
      omega
    · by_cases hb : t = p.cut.succ
      · subst t
        simp [s]
        omega
      · simp [s, Equiv.swap_apply_def, ha, hb]
  apply if_congr
  · constructor <;> rintro ⟨t, ht, heq⟩
    · refine ⟨s t, (hprefix t).mpr ht, ?_⟩
      simpa [s] using heq
    · refine ⟨s t, (hprefix t).mpr ht, ?_⟩
      simpa [s] using heq
  · rfl
  · rfl

theorem cell_swap (p : FreudenthalInternalDeletion K j) : p.swap.cell = p.cell := by
  apply CubeSimplexCell.ext
  apply Finset.image_congr
  intro r hr
  change p.face.monotoneVertex (fun t => (p.swap.order t).1)
      (Fin.succAbove p.cut.succ.castSucc r) =
    p.face.monotoneVertex (fun t => (p.order t).1)
      (Fin.succAbove p.cut.succ.castSucc r)
  exact p.monotoneVertex_swap _ (Fin.succAbove_ne _ _)

end FreudenthalInternalDeletion

structure FreudenthalInternalIndex {K j : ℕ} (F : BoundaryCubeCell K (j + 1)) where
  order : Fin (j + 1) ≃ {i // i ∈ F.face.freeCoords}
  cut : Fin j

namespace FreudenthalInternalIndex

noncomputable instance {K j : ℕ} (F : BoundaryCubeCell K (j + 1)) :
    Fintype (FreudenthalInternalIndex F) :=
  Fintype.ofEquiv
    ((Fin (j + 1) ≃ {i // i ∈ F.face.freeCoords}) × Fin j)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun p => (p.order, p.cut)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

noncomputable instance {K j : ℕ} (F : BoundaryCubeCell K (j + 1)) :
    DecidableEq (FreudenthalInternalIndex F) := Classical.decEq _

noncomputable def data {K j : ℕ} {F : BoundaryCubeCell K (j + 1)}
    (p : FreudenthalInternalIndex F) : FreudenthalInternalDeletion K j :=
  ⟨F.face, F.degree, p.order, p.cut⟩

noncomputable def swap {K j : ℕ} {F : BoundaryCubeCell K (j + 1)}
    (p : FreudenthalInternalIndex F) : FreudenthalInternalIndex F :=
  ⟨p.data.swap.order, p.cut⟩

@[simp] theorem swap_swap {K j : ℕ} {F : BoundaryCubeCell K (j + 1)}
    (p : FreudenthalInternalIndex F) : p.swap.swap = p := by
  cases p
  simp only [swap, data, FreudenthalInternalDeletion.swap]
  congr 1
  ext t
  simp

theorem swap_ne {K j : ℕ} {F : BoundaryCubeCell K (j + 1)}
    (p : FreudenthalInternalIndex F) : p.swap ≠ p := by
  intro h
  have happ := congrArg
    (fun q : FreudenthalInternalIndex F => (q.order q.cut.castSucc).1) h
  simp only [swap, data, FreudenthalInternalDeletion.swap, Equiv.trans_apply,
    Equiv.swap_apply_left] at happ
  have hind : p.cut.succ = p.cut.castSucc :=
    p.order.injective (Subtype.ext happ)
  have hv := congrArg Fin.val hind
  simp at hv

noncomputable def cell {K j : ℕ} {F : BoundaryCubeCell K (j + 1)}
    (p : FreudenthalInternalIndex F) : CubeSimplexCell K j := p.data.cell

theorem cell_swap {K j : ℕ} {F : BoundaryCubeCell K (j + 1)}
    (p : FreudenthalInternalIndex F) : p.swap.cell = p.cell := by
  exact p.data.cell_swap

end FreudenthalInternalIndex

theorem BoundaryCubeCell.freudenthal_internal_sum_zero {K j : ℕ}
    (F : BoundaryCubeCell K (j + 1)) :
    (∑ order : Fin (j + 1) ≃ {i // i ∈ F.face.freeCoords},
      ∑ cut : Fin j,
        Finsupp.single
          ((FreudenthalSimplex.toCubeSimplex
            ⟨F.face, F.degree, order⟩).deleteVertex cut.succ.castSucc).toCell
          (1 : F₂)) = (0 : UnorderedSimplicialChain K j) := by
  classical
  let g : FreudenthalInternalIndex F → UnorderedSimplicialChain K j :=
    fun p => Finsupp.single p.cell (1 : F₂)
  have hpair : (∑ p : FreudenthalInternalIndex F, g p) = 0 := by
    apply Finset.sum_ninvolution FreudenthalInternalIndex.swap
    · intro p
      rw [show g p.swap = Finsupp.single p.swap.cell (1 : F₂) by rfl,
        p.cell_swap]
      let x : UnorderedSimplicialChain K j := Finsupp.single p.cell (1 : F₂)
      change x + x = 0
      have htwo : (1 : F₂) + 1 = 0 := by decide
      calc
        x + x = ((1 : F₂) + 1) • x := by
          rw [add_smul, one_smul]
        _ = 0 := by rw [htwo, zero_smul]
    · intro p hp
      exact p.swap_ne
    · intro p
      simp
    · exact FreudenthalInternalIndex.swap_swap
  calc
    _ = ∑ p : (Fin (j + 1) ≃ {i // i ∈ F.face.freeCoords}) × Fin j,
        Finsupp.single
          ((FreudenthalSimplex.toCubeSimplex
            ⟨F.face, F.degree, p.1⟩).deleteVertex p.2.succ.castSucc).toCell
          (1 : F₂) := by
      rw [Fintype.sum_prod_type]
    _ = ∑ p : FreudenthalInternalIndex F, g p := by
      let e : ((Fin (j + 1) ≃ {i // i ∈ F.face.freeCoords}) × Fin j) ≃
          FreudenthalInternalIndex F :=
        { toFun := fun p => ⟨p.1, p.2⟩
          invFun := fun p => (p.order, p.cut)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      change (∑ p, g (e p)) = ∑ p, g p
      exact e.sum_comp g
    _ = 0 := hpair

theorem BoundaryCubeCell.freudenthal_head_sum {K j : ℕ}
    (F : BoundaryCubeCell K (j + 1)) :
    (∑ order : Fin (j + 1) ≃ {i // i ∈ F.face.freeCoords},
      Finsupp.single
        ((FreudenthalSimplex.toCubeSimplex
          ⟨F.face, F.degree, order⟩).deleteVertex 0).toCell (1 : F₂)) =
      ∑ i : {i // i ∈ F.face.freeCoords},
        (F.fixed i.1 i.2 true).unorderedFreudenthalChain := by
  classical
  let S (i : {i // i ∈ F.face.freeCoords}) :
      {k // k ∈ F.face.freeCoords.erase i.1} ≃
        {k // k ∈ (F.face.fix i.1 true).freeCoords} := Equiv.setCongr (by
    ext k
    rw [CubeFace.freeCoords_fix F.face i.2 true])
  let g : (Σ i : {i // i ∈ F.face.freeCoords},
      Fin j ≃ {k // k ∈ F.face.freeCoords.erase i.1}) →
      UnorderedSimplicialChain K j := fun p =>
    Finsupp.single
      (FreudenthalSimplex.toCubeSimplex
        ⟨(F.fixed p.1.1 p.1.2 true).face,
          (F.fixed p.1.1 p.1.2 true).degree,
          p.2.trans (S p.1)⟩).toCell 1
  let e := freudenthalOrderHeadEquiv (j := j) F.face
  calc
    _ = ∑ order : Fin (j + 1) ≃ {i // i ∈ F.face.freeCoords},
        g (e order) := by
      apply Fintype.sum_congr
      intro order
      rw [F.deleteVertex_zero_freudenthal order]
      congr 1
    _ = ∑ p : (Σ i : {i // i ∈ F.face.freeCoords},
        Fin j ≃ {k // k ∈ F.face.freeCoords.erase i.1}), g p :=
      e.sum_comp g
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Fintype.sum_congr
      intro i
      rw [BoundaryCubeCell.unorderedFreudenthalChain]
      let ei : (Fin j ≃ {k // k ∈ F.face.freeCoords.erase i.1}) ≃
          (Fin j ≃ {k // k ∈ (F.fixed i.1 i.2 true).face.freeCoords}) :=
        Equiv.equivCongr (Equiv.refl _) (S i)
      let h : (Fin j ≃ {k // k ∈ (F.fixed i.1 i.2 true).face.freeCoords}) →
          UnorderedSimplicialChain K j := fun order =>
        Finsupp.single
          (FreudenthalSimplex.toCubeSimplex
            ⟨(F.fixed i.1 i.2 true).face,
              (F.fixed i.1 i.2 true).degree, order⟩).toCell 1
      exact ei.sum_comp h

noncomputable def BoundaryCubeCell.freudenthalLastEndpoint {K j : ℕ}
    (F : BoundaryCubeCell K (j + 1)) : UnorderedSimplicialChain K j :=
  ∑ order : Fin (j + 1) ≃ {i // i ∈ F.face.freeCoords},
    Finsupp.single
      ((FreudenthalSimplex.toCubeSimplex
        ⟨F.face, F.degree, order⟩).deleteVertex (Fin.last (j + 1))).toCell 1

noncomputable def BoundaryCubeCell.freudenthalHeadEndpoint {K j : ℕ}
    (F : BoundaryCubeCell K (j + 1)) : UnorderedSimplicialChain K j :=
  ∑ order : Fin (j + 1) ≃ {i // i ∈ F.face.freeCoords},
    Finsupp.single
      ((FreudenthalSimplex.toCubeSimplex
        ⟨F.face, F.degree, order⟩).deleteVertex 0).toCell 1

theorem BoundaryCubeCell.freudenthalLastEndpoint_antipode {K j : ℕ}
    (F : BoundaryCubeCell K (j + 1)) :
    unorderedSimplicialAntipode K j F.freudenthalLastEndpoint =
      F.antipode.freudenthalHeadEndpoint := by
  classical
  rw [BoundaryCubeCell.freudenthalLastEndpoint,
    BoundaryCubeCell.freudenthalHeadEndpoint, map_sum]
  simp_rw [unorderedSimplicialAntipode_single]
  let e := freudenthalOrderAntipodeEquiv (j := j + 1) F.face
  let g : (Fin (j + 1) ≃ {i // i ∈ F.face.antipode.freeCoords}) →
      UnorderedSimplicialChain K j := fun order =>
    Finsupp.single
      ((FreudenthalSimplex.toCubeSimplex
        ⟨F.face.antipode, F.face.dim_antipode.trans F.degree, order⟩).deleteVertex 0).toCell 1
  calc
    _ = ∑ order : Fin (j + 1) ≃ {i // i ∈ F.face.freeCoords},
        g (e order) := by
      apply Fintype.sum_congr
      intro order
      let σ : FreudenthalSimplex K (j + 1) := ⟨F.face, F.degree, order⟩
      have h := σ.delete_zero_antipode
      rw [show g (e order) =
          Finsupp.single
            ((σ.antipode.toCubeSimplex.deleteVertex 0).toCell) 1 by rfl,
        h]
    _ = _ := e.sum_comp g

theorem BoundaryCubeCell.freudenthal_last_sum {K j : ℕ}
    (F : BoundaryCubeCell K (j + 1)) :
    F.freudenthalLastEndpoint =
      ∑ i : {i // i ∈ F.face.freeCoords},
        (F.fixed i.1 i.2 false).unorderedFreudenthalChain := by
  classical
  have hAinj : Function.Injective (unorderedSimplicialAntipode K j) := by
    intro x y h
    have := congrArg (unorderedSimplicialAntipode K j) h
    simpa [unorderedSimplicialAntipode_involutive] using this
  apply hAinj
  rw [F.freudenthalLastEndpoint_antipode, map_sum,
    BoundaryCubeCell.freudenthalHeadEndpoint,
    F.antipode.freudenthal_head_sum]
  symm
  let e := F.face.antipodeFreeEquiv
  let g : {i // i ∈ F.face.antipode.freeCoords} →
      UnorderedSimplicialChain K j := fun i =>
    (F.antipode.fixed i.1 i.2 true).unorderedFreudenthalChain
  calc
    (∑ i : {i // i ∈ F.face.freeCoords},
        unorderedSimplicialAntipode K j
          (F.fixed i.1 i.2 false).unorderedFreudenthalChain) =
      ∑ i : {i // i ∈ F.face.freeCoords}, g (e i) := by
        apply Fintype.sum_congr
        intro i
        rw [← BoundaryCubeCell.unorderedFreudenthalChain_antipode,
          F.antipode_fixed i.1 i.2 false]
        rfl
    _ = ∑ i : {i // i ∈ F.face.antipode.freeCoords}, g i := e.sum_comp g

theorem fin_sum_endpoints_internal {j : ℕ} {A : Type*} [AddCommMonoid A]
    (f : Fin (j + 2) → A) :
    (∑ r, f r) =
      f 0 + (∑ cut : Fin j, f cut.succ.castSucc) + f (Fin.last (j + 1)) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  calc
    f 0 + ((∑ cut : Fin j, f cut.castSucc.succ) + f (Fin.last j).succ) =
        f 0 + ((∑ cut : Fin j, f cut.succ.castSucc) +
          f (Fin.last (j + 1))) := by
      apply congrArg (f 0 + ·)
      apply congrArg₂ (· + ·)
      · apply Fintype.sum_congr
        intro cut
        apply congrArg f
        apply Fin.ext
        rfl
      · apply congrArg f
        apply Fin.ext
        rfl
    _ = _ := (add_assoc _ _ _).symm

theorem BoundaryCubeCell.freudenthal_boundary_positions {K j : ℕ}
    (F : BoundaryCubeCell K (j + 1)) :
    unorderedSimplicialBoundary K j F.unorderedFreudenthalChain =
      F.freudenthalHeadEndpoint +
        (∑ order : Fin (j + 1) ≃ {i // i ∈ F.face.freeCoords},
          ∑ cut : Fin j,
            Finsupp.single
              ((FreudenthalSimplex.toCubeSimplex
                ⟨F.face, F.degree, order⟩).deleteVertex cut.succ.castSucc).toCell 1) +
        F.freudenthalLastEndpoint := by
  classical
  rw [BoundaryCubeCell.unorderedFreudenthalChain, map_sum]
  simp_rw [unorderedSimplicialBoundary_single, one_smul,
    CubeSimplexCell.boundaryChain_toCell, fin_sum_endpoints_internal]
  simp only [Finset.sum_add_distrib]
  rfl

@[simp] theorem unorderedFreudenthalMap_single {K j : ℕ}
    (F : BoundaryCubeCell K j) (a : F₂) :
    unorderedFreudenthalMap K j (Finsupp.single F a) =
      a • F.unorderedFreudenthalChain := by
  simp [unorderedFreudenthalMap]

theorem BoundaryCubeCell.unorderedFreudenthalChain_boundary {K j : ℕ}
    (F : BoundaryCubeCell K (j + 1)) :
    unorderedSimplicialBoundary K j F.unorderedFreudenthalChain =
      unorderedFreudenthalMap K j F.boundaryChain := by
  classical
  rw [F.freudenthal_boundary_positions, F.freudenthal_internal_sum_zero,
    add_zero]
  have hhead : F.freudenthalHeadEndpoint =
      ∑ i : {i // i ∈ F.face.freeCoords},
        (F.fixed i.1 i.2 true).unorderedFreudenthalChain :=
    F.freudenthal_head_sum
  rw [hhead, F.freudenthal_last_sum]
  rw [BoundaryCubeCell.boundaryChain, map_sum]
  simp_rw [map_add]
  simp [unorderedFreudenthalMap, Finset.sum_add_distrib]
  ac_rfl

theorem unorderedFreudenthalMap_boundary (K j : ℕ)
    (z : BoundaryCubeChain K (j + 1)) :
    unorderedSimplicialBoundary K j (unorderedFreudenthalMap K (j + 1) z) =
      unorderedFreudenthalMap K j (boundaryCubeBoundary K j z) := by
  classical
  induction z using Finsupp.induction with
  | zero => simp
  | @single_add F a z hF ha ih =>
      rw [map_add, map_add, map_add, ih,
        unorderedFreudenthalMap_single, boundaryCubeBoundary_single_smul,
        map_smul, F.unorderedFreudenthalChain_boundary, map_add, map_smul]

theorem BoundaryCubeCell.unorderedFreudenthalChain_augmentation
    (K : ℕ) (F : BoundaryCubeCell K 0) :
    unorderedSimplicialAugmentation K F.unorderedFreudenthalChain = 1 := by
  classical
  simp [BoundaryCubeCell.unorderedFreudenthalChain]
  have hc : Fintype.card (Fin 0 ≃ {i // i ∈ F.face.freeCoords}) = 1 := by
    apply Fintype.card_eq_one_iff.mpr
    let e : Fin 0 ≃ {i // i ∈ F.face.freeCoords} :=
      (finCongr F.degree.symm).trans F.face.freeCoords.equivFin.symm
    exact ⟨e, fun y => by ext x; exact Fin.elim0 x⟩
  rw [hc]
  rfl

theorem unorderedFreudenthalMap_augmentation (K : ℕ)
    (z : BoundaryCubeChain K 0) :
    unorderedSimplicialAugmentation K (unorderedFreudenthalMap K 0 z) =
      boundaryCubeAugmentation K z := by
  classical
  induction z using Finsupp.induction with
  | zero => simp
  | @single_add F a z hF ha ih =>
      simp only [map_add, ih]
      congr 1
      fin_cases a
      · simp
      · simp [unorderedFreudenthalMap,
          BoundaryCubeCell.unorderedFreudenthalChain_augmentation]

end Norine
