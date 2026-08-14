import Norine.CubicalChains

/-! # Chain identities for the cubical boundary -/

namespace Norine

@[ext] theorem BoundaryCubeCell.ext {K j : ℕ} {F G : BoundaryCubeCell K j}
    (h : F.face = G.face) : F = G := by
  cases F
  cases G
  simp_all

@[simp] theorem boundaryCubeBoundary_single_smul {K j : ℕ}
    (F : BoundaryCubeCell K (j + 1)) (a : F₂) :
    boundaryCubeBoundary K j (Finsupp.single F a) = a • F.boundaryChain := by
  simp [boundaryCubeBoundary]

theorem BoundaryCubeCell.boundaryChain_eq_sum_bool {K j : ℕ}
    (F : BoundaryCubeCell K (j + 1)) :
    F.boundaryChain = ∑ i : F.face.freeCoords, ∑ b : Bool,
      Finsupp.single (F.fixed i.1 i.2 b) 1 := by
  rw [BoundaryCubeCell.boundaryChain]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Fintype.sum_bool]
  exact add_comm _ _

structure BoundaryFixPair {K j : ℕ} (F : BoundaryCubeCell K (j + 2)) where
  first : {i // i ∈ F.face.freeCoords}
  firstValue : Bool
  second : {i // i ∈ (F.fixed first.1 first.2 firstValue).face.freeCoords}
  secondValue : Bool

noncomputable instance {K j : ℕ} (F : BoundaryCubeCell K (j + 2)) :
    Fintype (BoundaryFixPair F) :=
  Fintype.ofInjective
    (fun p => (p.first.1, p.firstValue, p.second.1, p.secondValue)) (by
      intro p q h
      rcases p with ⟨pfirst, pb, psecond, pc⟩
      rcases q with ⟨qfirst, qb, qsecond, qc⟩
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨hfirst, hb, hsecond, hc⟩
      have hfirst' : pfirst = qfirst := Subtype.ext hfirst
      subst qfirst
      subst qb
      subst qc
      have : psecond = qsecond := Subtype.ext hsecond
      subst qsecond
      rfl)

noncomputable instance {K j : ℕ} (F : BoundaryCubeCell K (j + 2)) :
    DecidableEq (BoundaryFixPair F) := Classical.decEq _

namespace BoundaryFixPair

abbrev Nested {K j : ℕ} (F : BoundaryCubeCell K (j + 2)) :=
  Σ i : {i // i ∈ F.face.freeCoords},
    Σ b : Bool, {k // k ∈ (F.fixed i.1 i.2 b).face.freeCoords} × Bool

def equivNested {K j : ℕ} (F : BoundaryCubeCell K (j + 2)) :
    BoundaryFixPair F ≃ Nested F where
  toFun p := ⟨p.first, p.firstValue, p.second, p.secondValue⟩
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem second_mem_original {K j : ℕ} {F : BoundaryCubeCell K (j + 2)}
    (p : BoundaryFixPair F) : p.second.1 ∈ F.face.freeCoords := by
  have h := p.second.2
  change p.second.1 ∈ (F.face.fix p.first.1 p.firstValue).freeCoords at h
  rw [CubeFace.freeCoords_fix F.face p.first.2 p.firstValue] at h
  exact (Finset.mem_erase.mp h).2

theorem second_ne_first {K j : ℕ} {F : BoundaryCubeCell K (j + 2)}
    (p : BoundaryFixPair F) : p.second.1 ≠ p.first.1 := by
  have h := p.second.2
  change p.second.1 ∈ (F.face.fix p.first.1 p.firstValue).freeCoords at h
  rw [CubeFace.freeCoords_fix F.face p.first.2 p.firstValue] at h
  exact (Finset.mem_erase.mp h).1

def swap {K j : ℕ} {F : BoundaryCubeCell K (j + 2)}
    (p : BoundaryFixPair F) : BoundaryFixPair F where
  first := ⟨p.second.1, p.second_mem_original⟩
  firstValue := p.secondValue
  second := ⟨p.first.1, by
    change p.first.1 ∈ (F.face.fix p.second.1 p.secondValue).freeCoords
    rw [CubeFace.freeCoords_fix F.face p.second_mem_original p.secondValue]
    exact Finset.mem_erase.mpr ⟨p.second_ne_first.symm, p.first.2⟩⟩
  secondValue := p.firstValue

@[simp] theorem swap_involutive {K j : ℕ} {F : BoundaryCubeCell K (j + 2)}
    (p : BoundaryFixPair F) : p.swap.swap = p := by
  cases p
  simp [swap]

theorem swap_ne {K j : ℕ} {F : BoundaryCubeCell K (j + 2)}
    (p : BoundaryFixPair F) : p.swap ≠ p := by
  intro h
  exact p.second_ne_first (congrArg (fun q : BoundaryFixPair F => q.first.1) h)

def result {K j : ℕ} {F : BoundaryCubeCell K (j + 2)}
    (p : BoundaryFixPair F) : BoundaryCubeCell K j :=
  (F.fixed p.first.1 p.first.2 p.firstValue).fixed
    p.second.1 p.second.2 p.secondValue

theorem result_swap {K j : ℕ} {F : BoundaryCubeCell K (j + 2)}
    (p : BoundaryFixPair F) : p.swap.result = p.result := by
  cases p with
  | mk first firstValue second secondValue =>
      cases first with
      | mk i hi =>
        cases second with
        | mk k hk =>
          have hne : k ≠ i :=
            second_ne_first ⟨⟨i, hi⟩, firstValue, ⟨k, hk⟩, secondValue⟩
          simp [result, swap, BoundaryCubeCell.fixed, CubeFace.fix,
            Function.update_comm hne]

end BoundaryFixPair

theorem boundaryCubeBoundary_boundary (K j : ℕ)
    (z : BoundaryCubeChain K (j + 2)) :
    boundaryCubeBoundary K j (boundaryCubeBoundary K (j + 1) z) = 0 := by
  classical
  induction z using Finsupp.induction with
  | zero => simp
  | @single_add F a z hF ha ih =>
      rw [map_add, map_add, ih, add_zero, boundaryCubeBoundary_single_smul,
        BoundaryCubeCell.boundaryChain_eq_sum_bool, map_smul, map_sum, Finset.smul_sum]
      simp only [map_sum, boundaryCubeBoundary_single, one_smul]
      simp_rw [BoundaryCubeCell.boundaryChain_eq_sum_bool, Finset.smul_sum]
      let g : BoundaryFixPair.Nested F → BoundaryCubeChain K j := fun p =>
        a • Finsupp.single
          ((F.fixed p.1.1 p.1.2 p.2.1).fixed p.2.2.1.1 p.2.2.1.2 p.2.2.2) 1
      have hpair : (∑ p : BoundaryFixPair F,
          g (BoundaryFixPair.equivNested F p)) = 0 := by
        apply Finset.sum_ninvolution BoundaryFixPair.swap
        · intro p
          rw [show g (BoundaryFixPair.equivNested F p) =
              a • Finsupp.single p.result 1 by rfl,
            show g (BoundaryFixPair.equivNested F p.swap) =
              a • Finsupp.single p.swap.result 1 by rfl,
            p.result_swap]
          ext G
          simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
            Finsupp.single_apply]
          split_ifs <;> simp
          fin_cases a <;> rfl
        · intro p hp
          exact p.swap_ne
        · intro p
          simp
        · exact BoundaryFixPair.swap_involutive
      calc
        _ = ∑ p : BoundaryFixPair.Nested F, g p := by
          simp only [BoundaryFixPair.Nested, Fintype.sum_sigma,
            Fintype.sum_prod_type]
          rfl
        _ = ∑ p : BoundaryFixPair F, g (BoundaryFixPair.equivNested F p) :=
          ((BoundaryFixPair.equivNested F).sum_comp g).symm
        _ = 0 := hpair

end Norine
