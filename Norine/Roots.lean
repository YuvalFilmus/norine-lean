import Norine.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Root vectors and rook galleries

Definitions from Section 5.1 of Wu--Yang.  A label `(a,b)` is sent to the
type-A root `eₐ-eᵦ` in the sum-zero hyperplane.
-/

namespace Norine

/-- The ambient hyperplane `W_K = {z : ℝ^K | ∑ zᵢ = 0}`. -/
def rootSpaceSubmodule (K : ℕ) : Submodule ℝ (Fin K → ℝ) where
  carrier := {z | ∑ i, z i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change (∑ i, x i) = 0 at hx
    change (∑ i, y i) = 0 at hy
    change (∑ i, (x + y) i) = 0
    simp [Finset.sum_add_distrib, hx, hy]
  smul_mem' := by
    intro a x hx
    change (∑ i, x i) = 0 at hx
    change (∑ i, (a • x) i) = 0
    simp [← Finset.mul_sum, hx]

abbrev RootSpace (K : ℕ) := ↥(rootSpaceSubmodule K)

/-- Sum of the coordinates, whose kernel is `W_K`. -/
noncomputable def coordinateSum (K : ℕ) : (Fin K → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i, LinearMap.proj i

@[simp] theorem coordinateSum_apply (K : ℕ) (x : Fin K → ℝ) :
    coordinateSum K x = ∑ i, x i := by
  simp [coordinateSum]

theorem coordinateSum_ker (K : ℕ) :
    LinearMap.ker (coordinateSum K) = rootSpaceSubmodule K := by
  ext x
  simp [LinearMap.mem_ker, rootSpaceSubmodule]

/-- The root hyperplane has its expected dimension. -/
theorem rootSpace_finrank (K : ℕ) : Module.finrank ℝ (RootSpace K) = K - 1 := by
  cases K with
  | zero =>
      haveI : Subsingleton (RootSpace 0) :=
        ⟨fun x y => Subtype.ext (Subsingleton.elim x.1 y.1)⟩
      exact Module.finrank_zero_of_subsingleton
  | succ K =>
      have hsurj : Function.Surjective (coordinateSum (K + 1)) := by
        intro r
        let x : Fin (K + 1) → ℝ := fun i => if i = 0 then r else 0
        refine ⟨x, ?_⟩
        simp [x]
      have hrange : LinearMap.range (coordinateSum (K + 1)) = ⊤ :=
        LinearMap.range_eq_top.mpr hsurj
      have hrank := LinearMap.finrank_range_add_finrank_ker (coordinateSum (K + 1))
      rw [hrange, coordinateSum_ker, finrank_top, Module.finrank_fin_fun,
        Module.finrank_self] at hrank
      have hdim : Module.finrank ℝ (RootSpace (K + 1)) = K :=
        Nat.add_left_cancel (by simpa [Nat.add_comm] using hrank)
      simpa using hdim

/-- The standard coordinate vector. -/
noncomputable def coordinateVector {K : ℕ} (a : Fin K) : Fin K → ℝ :=
  Pi.single a 1

@[simp] theorem coordinateVector_apply_same {K : ℕ} (a : Fin K) :
    coordinateVector a a = 1 := by simp [coordinateVector]

theorem sum_coordinateVector {K : ℕ} (a : Fin K) :
    ∑ i, coordinateVector a i = 1 := by
  simp [coordinateVector]

/-- The root `eₐ-eᵦ` associated with an ordered rook label. -/
noncomputable def root {K : ℕ} (q : RookLabel (Fin K)) : RootSpace K :=
  ⟨coordinateVector q.fst - coordinateVector q.snd, by
    change (∑ i, (coordinateVector q.fst - coordinateVector q.snd) i) = 0
    simp [Pi.sub_apply, Finset.sum_sub_distrib, sum_coordinateVector]⟩

/-- The same difference vector, allowing equal endpoints. -/
noncomputable def rootDifference {K : ℕ} (a b : Fin K) : RootSpace K :=
  ⟨coordinateVector a - coordinateVector b, by
    change (∑ i, (coordinateVector a - coordinateVector b) i) = 0
    simp [Pi.sub_apply, Finset.sum_sub_distrib, sum_coordinateVector]⟩

theorem root_eq_difference {K : ℕ} (q : RookLabel (Fin K)) :
    root q = rootDifference q.fst q.snd := rfl

theorem rootDifference_decompose {K : ℕ} (a b u : Fin K) :
    rootDifference a b = rootDifference a u - rootDifference b u := by
  apply Subtype.ext
  funext i
  change coordinateVector a i - coordinateVector b i =
    (coordinateVector a i - coordinateVector u i) -
      (coordinateVector b i - coordinateVector u i)
  ring

@[simp] theorem rootDifference_self {K : ℕ} (a : Fin K) :
    rootDifference a a = 0 := by
  apply Subtype.ext
  simp [rootDifference]

@[simp] theorem root_apply {K : ℕ} (q : RookLabel (Fin K)) (i : Fin K) :
    (root q).1 i = coordinateVector q.fst i - coordinateVector q.snd i := rfl

/-- Swapping the entries of a label negates its root. -/
@[simp] theorem root_transpose {K : ℕ} (q : RookLabel (Fin K)) :
    root q.transpose = -root q := by
  apply Subtype.ext
  funext i
  change coordinateVector q.snd i - coordinateVector q.fst i =
    -(coordinateVector q.fst i - coordinateVector q.snd i)
  ring

theorem root_ne_zero {K : ℕ} (q : RookLabel (Fin K)) : root q ≠ 0 := by
  intro h
  have hcoord := congrArg (fun z : RootSpace K => z.1 q.fst) h
  simp [root_apply, coordinateVector, q.ne] at hcoord

theorem root_coordinate_formula {K : ℕ} (q : RookLabel (Fin K)) (a : Fin K) :
    (root q).1 a = (if a = q.fst then 1 else 0) - (if a = q.snd then 1 else 0) := by
  rw [root_apply]
  simp only [coordinateVector, Pi.single_apply]

/-- A finite sequence in which consecutive labels make legal rook moves. -/
def IsRookGallery {K m : ℕ} (q : Fin m → RookLabel (Fin K)) : Prop :=
  ∀ (i : Fin m) (hi : i.val + 1 < m),
    RookRelated (q i) (q ⟨i.val + 1, hi⟩)

private def splitRoles {K : ℕ} (q : RookLabel (Fin K)) :
    Finset (Sum (Fin K) (Fin K)) := {Sum.inl q.fst, Sum.inr q.snd}

private theorem splitRoles_card {K : ℕ} (q : RookLabel (Fin K)) :
    (splitRoles q).card = 2 := by simp [splitRoles]

private theorem splitRoles_meet_of_rookRelated {K : ℕ}
    {p q : RookLabel (Fin K)} (h : RookRelated p q) :
    ((splitRoles p) ∩ (splitRoles q)).Nonempty := by
  rcases h with h | h
  · exact ⟨Sum.inl p.fst, by simp [splitRoles, h]⟩
  · exact ⟨Sum.inr p.snd, by simp [splitRoles, h]⟩

def tailSymbols {K m : ℕ} (q : Fin m → RookLabel (Fin K)) : Finset (Fin K) :=
  Finset.univ.image fun i => (q i).fst

def headSymbols {K m : ℕ} (q : Fin m → RookLabel (Fin K)) : Finset (Fin K) :=
  Finset.univ.image fun i => (q i).snd

def usedSymbols {K m : ℕ} (q : Fin m → RookLabel (Fin K)) : Finset (Fin K) :=
  tailSymbols q ∪ headSymbols q

def mixedSymbols {K m : ℕ} (q : Fin m → RookLabel (Fin K)) : Finset (Fin K) :=
  tailSymbols q ∩ headSymbols q

/-- The exact assertion of Lemma 5.1, phrased with `finrank` of the root span. -/
def RookGalleryRankStatement : Prop :=
  ∀ {K m : ℕ} (q : Fin m → RookLabel (Fin K)), 1 ≤ m → IsRookGallery q →
    (0 : RootSpace K) ∈ convexHull ℝ (Set.range fun i => root (q i)) →
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun i => root (q i))) ≤ m - 2

/-- Expand membership of zero in the convex hull of a finite root sequence into
the nonnegative flow coefficients used in the proof of Lemma 5.1. -/
theorem exists_root_flow_of_zero_mem_convexHull {K m : ℕ}
    (q : Fin m → RookLabel (Fin K))
    (hzero : (0 : RootSpace K) ∈ convexHull ℝ (Set.range fun i => root (q i))) :
    ∃ (s : Finset (Fin m)) (w : Fin m → ℝ),
      (∀ i ∈ s, 0 ≤ w i) ∧
      (∑ i ∈ s, w i) = 1 ∧
      (∑ i ∈ s, w i • root (q i)) = 0 := by
  rw [convexHull_range_eq_exists_affineCombination] at hzero
  obtain ⟨s, w, hw_nonneg, hw_sum, hw_comb⟩ := hzero
  refine ⟨s, w, hw_nonneg, hw_sum, ?_⟩
  calc
    (∑ i ∈ s, w i • root (q i)) =
        (Finset.affineCombination ℝ s (fun i => root (q i))) w :=
      (Finset.affineCombination_eq_linear_combination s _ _ hw_sum).symm
    _ = 0 := hw_comb

/-- Some gallery entry has strictly positive flow weight. -/
theorem exists_positive_root_flow {K m : ℕ} (q : Fin m → RookLabel (Fin K))
    {s : Finset (Fin m)} {w : Fin m → ℝ}
    (hw_nonneg : ∀ i ∈ s, 0 ≤ w i) (hw_sum : (∑ i ∈ s, w i) = 1) :
    ∃ i ∈ s, 0 < w i := by
  by_contra h
  push_neg at h
  have hz : ∀ i ∈ s, w i = 0 := fun i hi =>
    le_antisymm (h i hi) (hw_nonneg i hi)
  have : (∑ i ∈ s, w i) = 0 := Finset.sum_eq_zero fun i hi => hz i hi
  linarith

/-- The weighted root equation is flow conservation at every coordinate. -/
theorem root_flow_conservation {K m : ℕ} (q : Fin m → RookLabel (Fin K))
    {s : Finset (Fin m)} {w : Fin m → ℝ}
    (hflow : (∑ i ∈ s, w i • root (q i)) = 0) (a : Fin K) :
    (∑ i ∈ s.filter fun i => (q i).fst = a, w i) =
      ∑ i ∈ s.filter fun i => (q i).snd = a, w i := by
  have h := congrArg (fun z : RootSpace K => z.1 a) hflow
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
    Pi.smul_apply, smul_eq_mul, root_coordinate_formula, Submodule.coe_zero,
    Pi.zero_apply] at h
  simp only [Finset.sum_filter]
  simp only [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib] at h
  have heq := sub_eq_zero.mp h
  simpa only [eq_comm] using heq

private theorem exists_positive_of_sum_positive {α : Type*} [DecidableEq α]
    (s : Finset α) (w : α → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hsum : 0 < ∑ i ∈ s, w i) : ∃ i ∈ s, 0 < w i := by
  by_contra h
  push_neg at h
  have hz : ∀ i ∈ s, w i = 0 := fun i hi => le_antisymm (h i hi) (hw i hi)
  rw [Finset.sum_eq_zero fun i hi => hz i hi] at hsum
  exact lt_irrefl 0 hsum

private def unionList {α : Type*} [DecidableEq α] : List (Finset α) → Finset α
  | [] => ∅
  | s :: l => s ∪ unionList l

private theorem mem_unionList {α : Type*} [DecidableEq α] (x : α)
    (l : List (Finset α)) : x ∈ unionList l ↔ ∃ s ∈ l, x ∈ s := by
  induction l with
  | nil => simp [unionList]
  | cons s l ih => simp [unionList, ih]

private theorem mem_unionList_of_mem {α : Type*} [DecidableEq α]
    {s : Finset α} {l : List (Finset α)} (hs : s ∈ l) : s ⊆ unionList l := by
  induction l with
  | nil => simp at hs
  | cons t l ih =>
      simp only [List.mem_cons] at hs
      rcases hs with rfl | hs
      · exact fun x hx => by simp [unionList, hx]
      · exact fun x hx => by simp [unionList, ih hs hx]

private theorem card_unionList_le_length_add_one {α : Type*} [DecidableEq α]
    (l : List (Finset α)) (hne : l ≠ [])
    (hcard : ∀ s ∈ l, s.card ≤ 2)
    (hchain : l.IsChain fun s t => (s ∩ t).Nonempty) :
    (unionList l).card ≤ l.length + 1 := by
  induction l with
  | nil => exact (hne rfl).elim
  | cons a l ih =>
      cases l with
      | nil =>
          simpa [unionList] using hcard a (by simp)
      | cons b l =>
          have hab : (a ∩ b).Nonempty := (List.chain'_cons.mp hchain).1
          have htailchain : (b :: l).IsChain fun s t => (s ∩ t).Nonempty :=
            (List.chain'_cons.mp hchain).2
          have htailcard : ∀ s ∈ b :: l, s.card ≤ 2 := by
            intro s hs
            exact hcard s (by simp [hs])
          have htail := ih (by simp) htailcard htailchain
          have hbsub : b ⊆ unionList (b :: l) := by
            intro x hx
            simp [unionList, hx]
          have hinter : 1 ≤ (a ∩ unionList (b :: l)).card := by
            rw [Finset.one_le_card]
            obtain ⟨x, hx⟩ := hab
            have ⟨hxa, hxb⟩ := Finset.mem_inter.mp hx
            exact ⟨x, Finset.mem_inter.mpr ⟨hxa, hbsub hxb⟩⟩
          have ha : a.card ≤ 2 := hcard a (by simp)
          have hformula := Finset.card_union_add_card_inter a (unionList (b :: l))
          change (a ∪ unionList (b :: l)).card ≤ (b :: l).length + 2
          omega

private theorem splitRoleUnion_card {K m : ℕ} (q : Fin m → RookLabel (Fin K)) :
    (unionList (List.ofFn fun i => splitRoles (q i))).card =
      (tailSymbols q).card + (headSymbols q).card := by
  let L := unionList (List.ofFn fun i => splitRoles (q i))
  have hL : L = (tailSymbols q).image Sum.inl ∪ (headSymbols q).image Sum.inr := by
    ext x
    cases x with
    | inl a => simp [L, mem_unionList, splitRoles, tailSymbols, headSymbols, eq_comm]
    | inr b => simp [L, mem_unionList, splitRoles, tailSymbols, headSymbols, eq_comm]
  change L.card = _
  rw [hL, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective]
  · exact Finset.disjoint_left.mpr fun x hx hy => by
      simp only [Finset.mem_image] at hx hy
      obtain ⟨a, _, rfl⟩ := hx
      obtain ⟨b, _, h⟩ := hy
      cases h

/-- Connectedness of the split gallery gives inequality (1) in Lemma 5.1. -/
theorem tail_card_add_head_card_le {K m : ℕ} (q : Fin m → RookLabel (Fin K))
    (hm : 1 ≤ m) (hgallery : IsRookGallery q) :
    (tailSymbols q).card + (headSymbols q).card ≤ m + 1 := by
  let l := List.ofFn fun i => splitRoles (q i)
  have hlne : l ≠ [] := by simp [l, Nat.ne_of_gt hm]
  have hlcard : ∀ s ∈ l, s.card ≤ 2 := by
    intro s hs
    simp only [l, List.mem_ofFn] at hs
    obtain ⟨i, rfl⟩ := hs
    simp [splitRoles_card]
  have hlchain : l.IsChain fun s t => (s ∩ t).Nonempty := by
    change (List.ofFn fun i => splitRoles (q i)).IsChain _
    rw [List.isChain_ofFn]
    intro i hi
    apply splitRoles_meet_of_rookRelated
    exact hgallery ⟨i, by omega⟩ hi
  have h := card_unionList_le_length_add_one l hlne hlcard hlchain
  rw [splitRoleUnion_card q] at h
  simpa [l] using h

/-- A nonzero nonnegative root flow uses at least two different coordinate
symbols in both tail and head roles. This is the `t ≥ 2` step in Lemma 5.1. -/
theorem exists_two_mixed_coordinates {K m : ℕ} (q : Fin m → RookLabel (Fin K))
    {s : Finset (Fin m)} {w : Fin m → ℝ}
    (hw_nonneg : ∀ i ∈ s, 0 ≤ w i) (hw_sum : (∑ i ∈ s, w i) = 1)
    (hflow : (∑ i ∈ s, w i • root (q i)) = 0) :
    ∃ a b : Fin K, a ≠ b ∧
      (∃ i ∈ s, 0 < w i ∧ (q i).fst = a) ∧
      (∃ i ∈ s, 0 < w i ∧ (q i).snd = a) ∧
      (∃ i ∈ s, 0 < w i ∧ (q i).fst = b) ∧
      (∃ i ∈ s, 0 < w i ∧ (q i).snd = b) := by
  obtain ⟨i, hi, hwi⟩ := exists_positive_root_flow q hw_nonneg hw_sum
  let a := (q i).fst
  let b := (q i).snd
  have hout_a : 0 < ∑ j ∈ s.filter fun j => (q j).fst = a, w j := by
    apply lt_of_lt_of_le hwi
    apply Finset.single_le_sum
    · intro j hj
      exact hw_nonneg j (Finset.mem_filter.mp hj).1
    · exact Finset.mem_filter.mpr ⟨hi, rfl⟩
  have hin_a : 0 < ∑ j ∈ s.filter fun j => (q j).snd = a, w j := by
    rw [← root_flow_conservation q hflow a]
    exact hout_a
  obtain ⟨ia, hia, hwia⟩ := exists_positive_of_sum_positive _ _
    (fun j hj => hw_nonneg j (Finset.mem_filter.mp hj).1) hin_a
  have hin_b : 0 < ∑ j ∈ s.filter fun j => (q j).snd = b, w j := by
    apply lt_of_lt_of_le hwi
    apply Finset.single_le_sum
    · intro j hj
      exact hw_nonneg j (Finset.mem_filter.mp hj).1
    · exact Finset.mem_filter.mpr ⟨hi, rfl⟩
  have hout_b : 0 < ∑ j ∈ s.filter fun j => (q j).fst = b, w j := by
    rw [root_flow_conservation q hflow b]
    exact hin_b
  obtain ⟨ib, hib, hwib⟩ := exists_positive_of_sum_positive _ _
    (fun j hj => hw_nonneg j (Finset.mem_filter.mp hj).1) hout_b
  refine ⟨a, b, q i |>.ne, ⟨i, hi, hwi, rfl⟩, ?_, ?_, ⟨i, hi, hwi, rfl⟩⟩
  · exact ⟨ia, (Finset.mem_filter.mp hia).1, hwia, (Finset.mem_filter.mp hia).2⟩
  · exact ⟨ib, (Finset.mem_filter.mp hib).1, hwib, (Finset.mem_filter.mp hib).2⟩

theorem mixedSymbols_card_two_le_of_flow {K m : ℕ}
    (q : Fin m → RookLabel (Fin K)) {s : Finset (Fin m)} {w : Fin m → ℝ}
    (hw_nonneg : ∀ i ∈ s, 0 ≤ w i) (hw_sum : (∑ i ∈ s, w i) = 1)
    (hflow : (∑ i ∈ s, w i • root (q i)) = 0) :
    2 ≤ (mixedSymbols q).card := by
  obtain ⟨a, b, hab, ⟨ia, _, _, hia⟩, ⟨ja, _, _, hja⟩,
    ⟨ib, _, _, hib⟩, ⟨jb, _, _, hjb⟩⟩ :=
    exists_two_mixed_coordinates q hw_nonneg hw_sum hflow
  have hsub : {a, b} ⊆ mixedSymbols q := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨by simp [tailSymbols, ← hia], by simp [headSymbols, ← hja]⟩
    · exact Finset.mem_inter.mpr ⟨by simp [tailSymbols, ← hib], by simp [headSymbols, ← hjb]⟩
  have hc := Finset.card_le_card hsub
  simpa [hab] using hc

/-- The gallery and circulation estimates imply that at most `m-1`
coordinate symbols occur. -/
theorem usedSymbols_card_le {K m : ℕ} (q : Fin m → RookLabel (Fin K))
    (hm : 1 ≤ m) (hgallery : IsRookGallery q)
    (hzero : (0 : RootSpace K) ∈ convexHull ℝ (Set.range fun i => root (q i))) :
    (usedSymbols q).card ≤ m - 1 := by
  obtain ⟨s, w, hw_nonneg, hw_sum, hflow⟩ :=
    exists_root_flow_of_zero_mem_convexHull q hzero
  have hmixed := mixedSymbols_card_two_le_of_flow q hw_nonneg hw_sum hflow
  have hroles := tail_card_add_head_card_le q hm hgallery
  have hcard := Finset.card_union_add_card_inter (tailSymbols q) (headSymbols q)
  change 2 ≤ (tailSymbols q ∩ headSymbols q).card at hmixed
  change (tailSymbols q ∪ headSymbols q).card ≤ m - 1
  have hm_eq : m - 1 + 1 = m := by omega
  omega

/-- Roots supported on `v` used symbols span a space of dimension at most
`v-1`; use differences from one fixed used symbol as generators. -/
theorem root_span_finrank_le_used_minus_one {K m : ℕ}
    (q : Fin m → RookLabel (Fin K)) (hm : 1 ≤ m) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun i => root (q i))) ≤
      (usedSymbols q).card - 1 := by
  let i₀ : Fin m := ⟨0, by omega⟩
  let u := (q i₀).fst
  have hu : u ∈ usedSymbols q := by
    simp [u, usedSymbols, tailSymbols, i₀]
  let generators : Finset (RootSpace K) :=
    ((usedSymbols q).erase u).image fun a => rootDifference a u
  have hroot : Set.range (fun i => root (q i)) ⊆
    Submodule.span ℝ (generators : Set (RootSpace K)) := by
    rintro x ⟨i, rfl⟩
    change root (q i) ∈ Submodule.span ℝ (generators : Set (RootSpace K))
    rw [root_eq_difference, rootDifference_decompose]
    apply Submodule.sub_mem
    · by_cases h : (q i).fst = u
      · rw [h, rootDifference_self]
        exact Submodule.zero_mem _
      · apply Submodule.subset_span
        simp only [Finset.mem_coe, generators, Finset.mem_image]
        refine ⟨(q i).fst, ?_, rfl⟩
        exact Finset.mem_erase.mpr ⟨h, by simp [usedSymbols, tailSymbols]⟩
    · by_cases h : (q i).snd = u
      · rw [h, rootDifference_self]
        exact Submodule.zero_mem _
      · apply Submodule.subset_span
        simp only [Finset.mem_coe, generators, Finset.mem_image]
        refine ⟨(q i).snd, ?_, rfl⟩
        exact Finset.mem_erase.mpr ⟨h, by simp [usedSymbols, headSymbols]⟩
  have hspan : Submodule.span ℝ (Set.range fun i => root (q i)) ≤
      Submodule.span ℝ (generators : Set (RootSpace K)) :=
    Submodule.span_le.mpr hroot
  have hmono := Submodule.finrank_mono hspan
  have hgen := finrank_span_finset_le_card (R := ℝ) generators
  have hgen' : Module.finrank ℝ
      (Submodule.span ℝ (generators : Set (RootSpace K))) ≤ generators.card := by
    simpa [Set.finrank] using hgen
  have himage : generators.card ≤ ((usedSymbols q).erase u).card :=
    Finset.card_image_le
  have herase : ((usedSymbols q).erase u).card = (usedSymbols q).card - 1 := by
    rw [Finset.card_erase_of_mem hu]
  omega

/-- Lemma 5.1 (rook-gallery rank). -/
theorem rookGallery_rank {K m : ℕ} (q : Fin m → RookLabel (Fin K))
    (hm : 1 ≤ m) (hgallery : IsRookGallery q)
    (hzero : (0 : RootSpace K) ∈ convexHull ℝ (Set.range fun i => root (q i))) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun i => root (q i))) ≤ m - 2 := by
  have hrank := root_span_finrank_le_used_minus_one q hm
  have hused := usedSymbols_card_le q hm hgallery hzero
  omega

theorem rookGalleryRankStatement : RookGalleryRankStatement := by
  intro K m q hm hgallery hzero
  exact rookGallery_rank q hm hgallery hzero

/-- On a gallery of `j+1` roots, containing the origin in the convex hull
forces linear dependence. This is the exact consequence of Lemma 5.1 used in
the proof of (10). -/
theorem rookGallery_dependent_of_zero_mem {K j : ℕ}
    (q : Fin (j + 1) → RookLabel (Fin K)) (hgallery : IsRookGallery q)
    (hzero : (0 : RootSpace K) ∈ convexHull ℝ (Set.range fun i => root (q i))) :
    ¬ LinearIndependent ℝ (fun i => root (q i)) := by
  intro hli
  have hrank := rookGallery_rank q (by omega) hgallery hzero
  have heq := finrank_span_eq_card hli
  simp only [Fintype.card_fin] at heq
  omega

end Norine
