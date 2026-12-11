module

public import TopComb.PLMfd.LinearSimplicial
public import TauCeti.Analysis.Convex.Polyhedron.Simplex

@[expose] public section

/-!
# The combinatorial-equivalence lemma (CE) for families of convex cells

Lemma CE (for slicing), in a form that needs no separate theory of derived subdivisions of
polytopal complexes.

A **cell family** (`TopComb.MW.L4.Slicing.IsCellFamily`) is a finite family of compact convex cells
`P i` such that:
* the intrinsic interiors of the cells are pairwise disjoint;
* every point of a cell lies in the intrinsic interior of a subcell;
* each cell has a prescribed point `c i` in its intrinsic interior.

Every point `z` of the union has a unique **chain representation** `z = ∑ wᵢ cᵢ`: nonnegative
weights summing to `1`, supported on a chain of cells.
* Existence (`exists_isChainRep`): follow the ray from the prescribed point of the carrier cell
  through `z` to its exit point (TauCeti's `exists_lineMap_mem_intrinsicFrontier`), and recurse.
* Uniqueness (`eq_of_isChainRep`): the top cell is the carrier of `z`. The exit point of the ray
  is unique, since an earlier point of the frontier would be interior by the open-segment lemma.
  So the top weight and the rest are determined.

For a second family `(P', c')` with the same inclusion order, the **CE map**
`ceMap P c c' : ∑ wᵢ cᵢ ↦ ∑ wᵢ c′ᵢ` satisfies:
* (i) it is a bijection with inverse `ceMap P' c' c` (`ceMap_ceMap`), it maps `P i` onto `P' i`
  (`ceMap_mem_iff`), and it is piecewise affine (`isPiecewiseAffineOn_ceMap`). The pieces are the
  simplices of TauCeti's prescribed-point subdivision, which are chain simplices;
* (ii) affine maps matching at the prescribed points are intertwined (`affine_ceMap`).

## References

* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology* (1972), 2.9.
-/

noncomputable section

open Set Finset

namespace TopComb.MW.L4.Slicing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Affine maps with prescribed values on an affinely independent set -/

theorem exists_affineMap_eq [FiniteDimensional ℝ E] {F : Type*} [AddCommGroup F] [Module ℝ F]
    {s : Set E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (g : E → F) :
    ∃ A : E →ᵃ[ℝ] F, ∀ x ∈ s, A x = g x := by
  classical
  obtain ⟨t, hst, ht, hspan⟩ := exists_subset_affineIndependent_affineSpan_eq_top hs
  let b : AffineBasis t ℝ E := ⟨Subtype.val, ht, by simpa using hspan⟩
  have : Finite t := (finiteDimensional_iff_finite ℝ ht).1 inferInstance
  have := Fintype.ofFinite t
  let A : E →ᵃ[ℝ] F :=
    (Fintype.linearCombination ℝ (fun i : t => g i)).toAffineMap.comp b.coords
  refine ⟨A, fun x hx => ?_⟩
  have hbx : b ⟨x, hst hx⟩ = x := rfl
  rw [← hbx]
  simp only [A, AffineMap.coe_comp, Function.comp_apply, LinearMap.coe_toAffineMap,
    Fintype.linearCombination_apply, AffineBasis.coords_apply]
  rw [Finset.sum_eq_single ⟨x, hst hx⟩]
  · rw [b.coord_apply_eq, one_smul]
    rfl
  · intro j _ hj
    simp [AffineBasis.coord_apply_ne _ hj]
  · simp

/-! ### Cell families -/

variable {ι : Type*} {P : ι → Set E} {c : ι → E}

/-- A **cell family**: compact convex cells with disjoint intrinsic interiors, each point of a cell
in the intrinsic interior of a subcell, and a prescribed point in the intrinsic interior of each
cell. -/
structure IsCellFamily (P : ι → Set E) (c : ι → E) : Prop where
  isCompact : ∀ i, IsCompact (P i)
  convex : ∀ i, Convex ℝ (P i)
  mem : ∀ i, c i ∈ intrinsicInterior ℝ (P i)
  disjoint : Pairwise fun i j => Disjoint (intrinsicInterior ℝ (P i)) (intrinsicInterior ℝ (P j))
  carrier : ∀ i, ∀ x ∈ P i, ∃ j, x ∈ intrinsicInterior ℝ (P j) ∧ P j ⊆ P i

namespace IsCellFamily

variable (hP : IsCellFamily P c)
include hP

theorem eq_of_mem_intrinsicInterior {i j : ι} {x : E} (hi : x ∈ intrinsicInterior ℝ (P i))
    (hj : x ∈ intrinsicInterior ℝ (P j)) : i = j := by
  by_contra h
  exact disjoint_left.1 (hP.disjoint h) hi hj

/-- If the open cell of `j` meets `P i`, then `P j ⊆ P i`. -/
theorem subset_of_mem {i j : ι} {x : E} (hj : x ∈ intrinsicInterior ℝ (P j)) (hi : x ∈ P i) :
    P j ⊆ P i := by
  obtain ⟨k, hk, hki⟩ := hP.carrier i x hi
  rw [hP.eq_of_mem_intrinsicInterior hj hk]
  exact hki

/-- A proper subcell misses the open cell. -/
theorem disjoint_of_subset {i j : ι} (hji : P j ⊆ P i) (hne : j ≠ i) :
    Disjoint (P j) (intrinsicInterior ℝ (P i)) := by
  refine disjoint_left.2 fun x hxj hxi => hne ?_
  have heq : P i = P j := (hP.subset_of_mem hxi hxj).antisymm hji
  exact hP.eq_of_mem_intrinsicInterior (hP.mem j) (heq ▸ hP.mem j)

theorem injective (hP' : ∀ i, (intrinsicInterior ℝ (P i)).Nonempty) {i j : ι} (h : P i = P j) :
    i = j := by
  obtain ⟨x, hx⟩ := hP' i
  exact hP.eq_of_mem_intrinsicInterior hx (h ▸ hx)

end IsCellFamily

/-! ### Chain representations -/

section Rep

open Classical

variable [Fintype ι]

/-- `z = ∑ wᵢ cᵢ` is a **chain representation**: nonnegative weights summing to `1`, supported on
a chain of cells. -/
def IsChainRep (P : ι → Set E) (c : ι → E) (z : E) (w : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • c i = z ∧
    ∀ i j, w i ≠ 0 → w j ≠ 0 → P i ⊆ P j ∨ P j ⊆ P i

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] in
/-- A chain has a top cell. -/
theorem exists_top_of_chain (S : Finset ι) (hS : S.Nonempty)
    (hch : ∀ i ∈ S, ∀ j ∈ S, P i ⊆ P j ∨ P j ⊆ P i) : ∃ i₀ ∈ S, ∀ j ∈ S, P j ⊆ P i₀ := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hS (by simp)
  | insert a S haS ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨a, by simp, fun j hj => by simp at hj; rw [hj]⟩
    obtain ⟨t, ht, htop⟩ := ih hne fun i hi j hj =>
      hch i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    rcases hch a (Finset.mem_insert_self _ _) t (Finset.mem_insert_of_mem ht) with h | h
    · refine ⟨t, Finset.mem_insert_of_mem ht, fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact h
      · exact htop j hj
    · refine ⟨a, Finset.mem_insert_self _ _, fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact subset_rfl
      · exact (htop j hj).trans h

namespace IsChainRep

variable {z : E} {w : ι → ℝ}

theorem exists_top (h : IsChainRep P c z w) : ∃ i₀, w i₀ ≠ 0 ∧ ∀ j, w j ≠ 0 → P j ⊆ P i₀ := by
  have hne : (Finset.univ.filter fun i => w i ≠ 0).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
    have := h.2.1
    rw [Finset.sum_eq_zero fun i _ => not_not.1 (hemp (Finset.mem_univ i))] at this
    exact zero_ne_one this
  obtain ⟨i₀, hi₀, htop⟩ := exists_top_of_chain _ hne fun i hi j hj =>
    h.2.2.2 i j (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2
  exact ⟨i₀, (Finset.mem_filter.1 hi₀).2, fun j hj =>
    htop j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)⟩

/-- A chain representation lies in its top cell. -/
theorem mem_of_top (hP : IsCellFamily P c) (h : IsChainRep P c z w) {i₀ : ι}
    (htop : ∀ j, w j ≠ 0 → P j ⊆ P i₀) : z ∈ P i₀ := by
  rw [← h.2.2.1, ← Finset.sum_filter_of_ne (p := fun i => w i ≠ 0)
    fun i _ hi => left_ne_zero_of_smul hi]
  refine (hP.convex i₀).sum_mem (fun i _ => h.1 i) (by rw [Finset.sum_filter_ne_zero, h.2.1])
    fun i hi => htop i (Finset.mem_filter.1 hi).2 (intrinsicInterior_subset (hP.mem i))

theorem ite_neg' {α : Type*} {p : Prop} [Decidable p] (h : ¬p) {a b : α} :
    (if p then a else b) = b := by simp [h]

/-- The rest of a chain representation after removing the top cell. -/
def rest (w : ι → ℝ) (i₀ : ι) : ι → ℝ := fun j => if j = i₀ then 0 else w j / (1 - w i₀)

theorem sum_eq_top_add (i₀ : ι) {M : Type*} [AddCommGroup M] (f : ι → M) :
    ∑ j, f j = f i₀ + ∑ j : {j // j ≠ i₀}, f j :=
  Fintype.sum_eq_add_sum_subtype_ne f i₀

theorem rest_spec (h : IsChainRep P c z w) {i₀ : ι} (hlt : w i₀ < 1) :
    IsChainRep P c (∑ j, rest w i₀ j • c j) (rest w i₀) ∧
      z = w i₀ • c i₀ + (1 - w i₀) • ∑ j, rest w i₀ j • c j := by
  have hpos : 0 < 1 - w i₀ := by linarith
  have hsum : ∑ j : {j // j ≠ i₀}, w j = 1 - w i₀ := by
    have := h.2.1
    rw [sum_eq_top_add i₀] at this
    linarith
  have hr : ∀ j : {j // j ≠ i₀}, rest w i₀ j = w j / (1 - w i₀) := fun j => by
    simp [rest, j.2]
  have hrsum : ∑ j, rest w i₀ j • c j = (1 - w i₀)⁻¹ • ∑ j : {j // j ≠ i₀}, w j • c j := by
    rw [sum_eq_top_add i₀, Finset.smul_sum]
    simp only [rest, ↓reduceIte, zero_smul, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ite_neg' j.2, smul_smul, div_eq_inv_mul]
  refine ⟨⟨fun j => ?_, ?_, rfl, fun i j hi hj => ?_⟩, ?_⟩
  · by_cases hj : j = i₀
    · simp [rest, hj]
    · simp only [rest, hj, ↓reduceIte]; exact div_nonneg (h.1 j) hpos.le
  · rw [sum_eq_top_add i₀]
    simp only [rest, ↓reduceIte, zero_add]
    rw [Finset.sum_congr rfl fun j _ => ite_neg' j.2, ← Finset.sum_div, hsum, div_self hpos.ne']
  · have hi' : w i ≠ 0 := fun h0 => hi (by simp [rest, h0])
    have hj' : w j ≠ 0 := fun h0 => hj (by simp [rest, h0])
    exact h.2.2.2 i j hi' hj'
  · rw [hrsum, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, ← h.2.2.1, sum_eq_top_add i₀]

theorem eq_single_of_eq_one (h : IsChainRep P c z w) {i₀ : ι} (ha : w i₀ = 1) :
    ∀ j, j ≠ i₀ → w j = 0 := by
  have hsum : ∑ j : {j // j ≠ i₀}, w j = 0 := by
    have := h.2.1
    rw [sum_eq_top_add i₀, ha] at this
    linarith
  intro j hj
  exact (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (f := fun k : {j // j ≠ i₀} => w k)
    fun k _ => h.1 k).1 hsum ⟨j, hj⟩ (Finset.mem_univ _)

theorem eq_of_eq_one (h : IsChainRep P c z w) {i₀ : ι} (ha : w i₀ = 1) : z = c i₀ := by
  rw [← h.2.2.1, sum_eq_top_add i₀, ha, one_smul,
    Finset.sum_eq_zero fun j _ => by rw [eq_single_of_eq_one h ha j j.2, zero_smul], add_zero]

/-- The top cell carries the point in its open cell, and the rest lies on its frontier. -/
theorem top_spec (hP : IsCellFamily P c) (h : IsChainRep P c z w) {i₀ : ι} (hi₀ : w i₀ ≠ 0)
    (htop : ∀ j, w j ≠ 0 → P j ⊆ P i₀) :
    z ∈ intrinsicInterior ℝ (P i₀) ∧ (w i₀ < 1 →
      (∑ j, rest w i₀ j • c j) ∈ P i₀ ∧ (∑ j, rest w i₀ j • c j) ∉ intrinsicInterior ℝ (P i₀)) := by
  have hle : w i₀ ≤ 1 := by
    have := h.2.1
    rw [sum_eq_top_add i₀] at this
    have := Finset.sum_nonneg fun (j : {j // j ≠ i₀}) (_ : j ∈ Finset.univ) => h.1 j
    linarith
  have hrest : w i₀ < 1 → (∑ j, rest w i₀ j • c j) ∈ P i₀ ∧
      (∑ j, rest w i₀ j • c j) ∉ intrinsicInterior ℝ (P i₀) := by
    intro hlt
    obtain ⟨hr, -⟩ := rest_spec h hlt
    obtain ⟨k, hk, hktop⟩ := hr.exists_top
    have hk' : w k ≠ 0 := fun h0 => hk (by simp [rest, h0])
    have hki : k ≠ i₀ := fun hki => hk (by simp [rest, hki])
    have hmem := mem_of_top hP hr hktop
    exact ⟨htop k hk' hmem, fun hri =>
      disjoint_left.1 (hP.disjoint_of_subset (htop k hk') hki) hmem hri⟩
  refine ⟨?_, hrest⟩
  rcases hle.lt_or_eq with hlt | heq
  · obtain ⟨-, hz⟩ := rest_spec h hlt
    obtain ⟨h1, -⟩ := hrest hlt
    have hpos : 0 < w i₀ := lt_of_le_of_ne (h.1 i₀) (Ne.symm hi₀)
    refine mem_intrinsicInterior_of_mem_openSegment (hP.convex i₀) (hP.mem i₀) h1 ?_
    exact ⟨w i₀, 1 - w i₀, hpos, by linarith, by ring, hz.symm⟩
  · rw [eq_of_eq_one h heq]
    exact hP.mem i₀

end IsChainRep

/-- **Uniqueness of chain representations.** -/
theorem eq_of_isChainRep (hP : IsCellFamily P c) :
    ∀ n (z : E) (w w' : ι → ℝ), IsChainRep P c z w → IsChainRep P c z w' →
      (Finset.univ.filter fun i => w i ≠ 0).card = n → w = w' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro z w w' h h' hn
  obtain ⟨i₀, hi₀, htop⟩ := h.exists_top
  obtain ⟨i₀', hi₀', htop'⟩ := h'.exists_top
  obtain ⟨hz, hrest⟩ := h.top_spec hP hi₀ htop
  obtain ⟨hz', hrest'⟩ := h'.top_spec hP hi₀' htop'
  obtain rfl := hP.eq_of_mem_intrinsicInterior hz hz'
  have hle : ∀ v : ι → ℝ, IsChainRep P c z v → v i₀ ≤ 1 := fun v hv => by
    have := hv.2.1
    rw [IsChainRep.sum_eq_top_add i₀] at this
    have := Finset.sum_nonneg fun (j : {j // j ≠ i₀}) (_ : j ∈ Finset.univ) => hv.1 j
    linarith
  -- a single cell against a proper chain: the rest would be the prescribed point
  have one_lt : ∀ v v' : ι → ℝ, IsChainRep P c z v → IsChainRep P c z v' → v i₀ = 1 →
      v' i₀ < 1 → (∑ j, IsChainRep.rest v' i₀ j • c j) = c i₀ := fun v v' hv hv' ha ha' => by
    obtain ⟨-, hz'eq⟩ := IsChainRep.rest_spec hv' ha'
    rw [hv.eq_of_eq_one ha] at hz'eq
    have hpos : (1 - v' i₀) ≠ 0 := by linarith
    refine smul_right_injective E hpos ?_
    calc (1 - v' i₀) • (∑ j, IsChainRep.rest v' i₀ j • c j) = c i₀ - v' i₀ • c i₀ :=
          eq_sub_of_add_eq' hz'eq.symm
      _ = (1 - v' i₀) • c i₀ := by rw [sub_smul, one_smul]
  -- the ray argument
  have key : ∀ (a a' : ℝ) (y y' : E), a < 1 → a' < 1 → a < a' →
      z = a • c i₀ + (1 - a) • y → z = a' • c i₀ + (1 - a') • y' → y' ∈ P i₀ →
        y ∈ intrinsicInterior ℝ (P i₀) := by
    intro a a' y y' ha ha' haa' hy hy' hy'P
    have h1 : (0 : ℝ) < 1 - a := by linarith
    have h2 : (0 : ℝ) < 1 - a' := by linarith
    have hyeq : y = AffineMap.lineMap (c i₀) y' ((1 - a') / (1 - a)) := by
      rw [AffineMap.lineMap_apply_module']
      have : (1 - a) • (y - c i₀) = (1 - a') • (y' - c i₀) := by
        have e1 : (1 - a) • (y - c i₀) = z - c i₀ := by rw [hy]; module
        have e2 : (1 - a') • (y' - c i₀) = z - c i₀ := by rw [hy']; module
        rw [e1, e2]
      have : y - c i₀ = ((1 - a') / (1 - a)) • (y' - c i₀) := by
        rw [div_eq_inv_mul, mul_smul, ← this, smul_smul, inv_mul_cancel₀ h1.ne', one_smul]
      rw [← this]
      abel
    rw [hyeq]
    exact mem_intrinsicInterior_of_mem_openSegment (hP.convex i₀) (hP.mem i₀) hy'P
      (lineMap_mem_openSegment (div_pos h2 h1) (by rw [div_lt_one h1]; linarith))
  by_cases ha : w i₀ = 1 <;> by_cases ha' : w' i₀ = 1
  · funext j
    by_cases hj : j = i₀
    · rw [hj, ha, ha']
    · rw [h.eq_single_of_eq_one ha j hj, h'.eq_single_of_eq_one ha' j hj]
  · exfalso
    have hlt' : w' i₀ < 1 := lt_of_le_of_ne (hle w' h') ha'
    exact (hrest' hlt').2 (one_lt w w' h h' ha hlt' ▸ hP.mem i₀)
  · exfalso
    have hlt : w i₀ < 1 := lt_of_le_of_ne (hle w h) ha
    exact (hrest hlt).2 (one_lt w' w h' h ha' hlt ▸ hP.mem i₀)
  · have hlt : w i₀ < 1 := lt_of_le_of_ne (hle w h) ha
    have hlt' : w' i₀ < 1 := lt_of_le_of_ne (hle w' h') ha'
    obtain ⟨hr, hz1⟩ := IsChainRep.rest_spec h hlt
    obtain ⟨hr', hz1'⟩ := IsChainRep.rest_spec h' hlt'
    have haa : w i₀ = w' i₀ := by
      rcases lt_trichotomy (w i₀) (w' i₀) with hlt2 | heq | hgt
      · exact absurd (key _ _ _ _ hlt hlt' hlt2 hz1 hz1' (hrest' hlt').1) (hrest hlt).2
      · exact heq
      · exact absurd (key _ _ _ _ hlt' hlt hgt hz1' hz1 (hrest hlt).1) (hrest' hlt').2
    have hzz : (∑ j, IsChainRep.rest w i₀ j • c j) = ∑ j, IsChainRep.rest w' i₀ j • c j := by
      have hpos : (1 - w i₀) ≠ 0 := by linarith
      refine smul_right_injective E hpos ?_
      calc (1 - w i₀) • (∑ j, IsChainRep.rest w i₀ j • c j) = z - w i₀ • c i₀ :=
            eq_sub_of_add_eq' hz1.symm
        _ = z - w' i₀ • c i₀ := by rw [haa]
        _ = (1 - w' i₀) • (∑ j, IsChainRep.rest w' i₀ j • c j) := (eq_sub_of_add_eq' hz1'.symm).symm
        _ = (1 - w i₀) • (∑ j, IsChainRep.rest w' i₀ j • c j) := by rw [haa]
    have hcard : (Finset.univ.filter fun i => IsChainRep.rest w i₀ i ≠ 0) =
        (Finset.univ.filter fun i => w i ≠ 0).erase i₀ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        IsChainRep.rest]
      by_cases hj : j = i₀
      · simp [hj]
      · have hpos : (1 - w i₀) ≠ 0 := by linarith
        simp [hj, hpos]
    have hrr := ih _ (by
      rw [← hn, hcard]
      exact Finset.card_erase_lt_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₀⟩))
      _ _ _ hr (hzz ▸ hr') rfl
    funext j
    by_cases hj : j = i₀
    · rw [hj, haa]
    · have := congrFun hrr j
      simp only [IsChainRep.rest, hj, ↓reduceIte, haa] at this
      have hpos : (1 - w' i₀) ≠ 0 := by rw [← haa]; linarith
      exact (div_left_inj₀ hpos).1 this

/-- **Existence of chain representations**, supported on cells inside a given cell. -/
theorem exists_isChainRep (hP : IsCellFamily P c) :
    ∀ n (j : ι), (Finset.univ.filter fun m => P m ⊆ P j).card = n → ∀ z ∈ P j,
      ∃ w, IsChainRep P c z w ∧ ∀ i, w i ≠ 0 → P i ⊆ P j := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro j hn z hz
  obtain ⟨j', hzj', hj'j⟩ := hP.carrier j z hz
  have hcj' : c j' ∈ P j' := intrinsicInterior_subset (hP.mem j')
  by_cases hzc : z = c j'
  · refine ⟨Pi.single j' 1, ⟨fun i => ?_, by simp, by simp [hzc], fun i k hi hk => ?_⟩,
      fun i hi => ?_⟩
    · by_cases h : i = j' <;> simp [h]
    · have : i = j' := by by_contra h; exact hi (by simp [h])
      have : k = j' := by by_contra h; exact hk (by simp [h])
      subst_vars; exact Or.inl subset_rfl
    · have : i = j' := by by_contra h; exact hi (by simp [h])
      rw [this]; exact hj'j
  obtain ⟨T, hT, hfr⟩ := (hP.isCompact j').exists_lineMap_mem_intrinsicFrontier hcj'
    (intrinsicInterior_subset hzj') hzc
  set z₁ := AffineMap.lineMap (c j') z T
  rw [← (hP.isCompact j').isClosed.sdiff_intrinsicInterior] at hfr
  obtain ⟨hz₁, hz₁ri⟩ := hfr
  obtain ⟨k, hz₁k, hkj'⟩ := hP.carrier j' z₁ hz₁
  have hkne : ¬ P j' ⊆ P k := fun h => hz₁ri (by
    rw [show P j' = P k from h.antisymm hkj']; exact hz₁k)
  have hlt : (Finset.univ.filter fun m => P m ⊆ P k).card < n := by
    rw [← hn]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun m hm => ?_, fun h => ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
      exact hm.trans (hkj'.trans hj'j)
    · have : j' ∈ Finset.univ.filter fun m => P m ⊆ P j := by simp [hj'j]
      rw [← h] at this
      exact hkne (Finset.mem_filter.1 this).2
  obtain ⟨w₁, hw₁, hw₁k⟩ := ih _ hlt k rfl z₁ (intrinsicInterior_subset hz₁k)
  have hT0 : (0 : ℝ) < T := by linarith
  have hTinv : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hT
  have hz : z = T⁻¹ • z₁ + (1 - T⁻¹) • c j' := by
    simp only [z₁, AffineMap.lineMap_apply_module']
    rw [smul_add, smul_smul, inv_mul_cancel₀ hT0.ne', one_smul, sub_smul, one_smul]
    module
  set W : ι → ℝ := T⁻¹ • w₁ + (1 - T⁻¹) • (Pi.single j' (1 : ℝ) : ι → ℝ) with hW
  refine ⟨W, ⟨fun i => ?_, ?_, ?_, fun i i' hi hi' => ?_⟩, fun i hi => ?_⟩
  · simp only [hW, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg (inv_nonneg.2 hT0.le) (hw₁.1 i))
      (mul_nonneg (by linarith) (by by_cases h : i = j' <;> simp [h]))
  · simp only [hW, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hw₁.2.1]
    simp
  · simp only [hW, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib,
      mul_smul, ← Finset.smul_sum, hw₁.2.2.1]
    rw [hz]
    congr 1
    simp [Pi.single_apply]
  · have key : ∀ m, W m ≠ 0 → P m ⊆ P j' := by
      intro m hm
      by_cases h : m = j'
      · rw [h]
      · have : w₁ m ≠ 0 := fun h0 => hm (by simp [hW, h0, h])
        exact (hw₁k m this).trans hkj'
    by_cases h1 : i = j'
    · subst h1; exact Or.inr (key i' hi')
    by_cases h2 : i' = j'
    · subst h2; exact Or.inl (key i hi)
    have a1 : w₁ i ≠ 0 := fun h0 => hi (by simp [hW, h0, h1])
    have a2 : w₁ i' ≠ 0 := fun h0 => hi' (by simp [hW, h0, h2])
    exact hw₁.2.2.2 i i' a1 a2
  · by_cases h : i = j'
    · rw [h]; exact hj'j
    · have : w₁ i ≠ 0 := fun h0 => hi (by simp [hW, h0, h])
      exact ((hw₁k i this).trans hkj').trans hj'j

/-- A chain representation supported on a given chain. -/
theorem isChainRep_of_support {S : Finset ι} (hS : ∀ i ∈ S, ∀ j ∈ S, P i ⊆ P j ∨ P j ⊆ P i)
    {v : ι → ℝ} (hv0 : ∀ i, 0 ≤ v i) (hv1 : ∑ i, v i = 1) (hvS : ∀ i ∉ S, v i = 0) :
    IsChainRep P c (∑ i, v i • c i) v :=
  ⟨hv0, hv1, rfl, fun i j hi hj => hS i (by by_contra h; exact hi (hvS i h)) j
    (by by_contra h; exact hj (hvS j h))⟩


end Rep

/-! ### The CE map -/

section CEMap

open Classical

variable [Fintype ι] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {P' : ι → Set E'} {c' : ι → E'}

/-- The chain representation of `z`, if it has one. -/
def rep (P : ι → Set E) (c : ι → E) (z : E) : ι → ℝ :=
  if h : ∃ w, IsChainRep P c z w then h.choose else 0

/-- **The CE map** `∑ wᵢ cᵢ ↦ ∑ wᵢ c′ᵢ` (chain representations). -/
def ceMap (P : ι → Set E) (c : ι → E) (c' : ι → E') (z : E) : E' :=
  ∑ i, rep P c z i • c' i

theorem isChainRep_rep (hP : IsCellFamily P c) {z : E} (hz : z ∈ ⋃ i, P i) :
    IsChainRep P c z (rep P c z) := by
  obtain ⟨i, hzi⟩ := mem_iUnion.1 hz
  obtain ⟨w, hw, -⟩ := exists_isChainRep hP _ i rfl z hzi
  have h : ∃ w, IsChainRep P c z w := ⟨w, hw⟩
  have hrep : rep P c z = h.choose := by simp only [rep, h, ↓reduceDIte]
  rw [hrep]
  exact h.choose_spec

theorem rep_eq (hP : IsCellFamily P c) {z : E} {w : ι → ℝ} (h : IsChainRep P c z w) :
    rep P c z = w := by
  have hz : z ∈ ⋃ i, P i := by
    obtain ⟨i₀, hi₀, htop⟩ := h.exists_top
    exact mem_iUnion.2 ⟨i₀, IsChainRep.mem_of_top hP h htop⟩
  exact eq_of_isChainRep hP _ z _ _ (isChainRep_rep hP hz) h rfl

theorem isChainRep_ceMap (hP : IsCellFamily P c) (hord : ∀ i j, P i ⊆ P j ↔ P' i ⊆ P' j)
    {z : E} (hz : z ∈ ⋃ i, P i) : IsChainRep P' c' (ceMap P c c' z) (rep P c z) := by
  obtain ⟨h0, h1, -, h3⟩ := isChainRep_rep hP hz
  exact ⟨h0, h1, rfl, fun i j hi hj => (h3 i j hi hj).imp (hord i j).1 (hord j i).1⟩

theorem ceMap_mem_iUnion (hP : IsCellFamily P c) (hP' : IsCellFamily P' c')
    (hord : ∀ i j, P i ⊆ P j ↔ P' i ⊆ P' j) {z : E} (hz : z ∈ ⋃ i, P i) :
    ceMap P c c' z ∈ ⋃ i, P' i := by
  have h := isChainRep_ceMap hP hord hz (c' := c')
  obtain ⟨i₀, -, htop⟩ := h.exists_top
  exact mem_iUnion.2 ⟨i₀, IsChainRep.mem_of_top hP' h htop⟩

theorem ceMap_ceMap (hP : IsCellFamily P c) (hP' : IsCellFamily P' c')
    (hord : ∀ i j, P i ⊆ P j ↔ P' i ⊆ P' j) {z : E} (hz : z ∈ ⋃ i, P i) :
    ceMap P' c' c (ceMap P c c' z) = z := by
  rw [ceMap, rep_eq hP' (isChainRep_ceMap hP hord hz)]
  exact (isChainRep_rep hP hz).2.2.1

theorem ceMap_mem_of_mem (hP : IsCellFamily P c) (hP' : IsCellFamily P' c')
    (hord : ∀ i j, P i ⊆ P j ↔ P' i ⊆ P' j) {i : ι} {z : E} (hz : z ∈ P i) :
    ceMap P c c' z ∈ P' i := by
  obtain ⟨w, hw, hsub⟩ := exists_isChainRep hP _ i rfl z hz
  have hz' : z ∈ ⋃ j, P j := mem_iUnion.2 ⟨i, hz⟩
  have h := isChainRep_ceMap hP hord hz' (c' := c')
  rw [rep_eq hP hw] at h
  exact IsChainRep.mem_of_top hP' h fun j hj => (hord j i).1 (hsub j hj)

theorem ceMap_mem_iff (hP : IsCellFamily P c) (hP' : IsCellFamily P' c')
    (hord : ∀ i j, P i ⊆ P j ↔ P' i ⊆ P' j) {z : E} (hz : z ∈ ⋃ i, P i) (i : ι) :
    ceMap P c c' z ∈ P' i ↔ z ∈ P i := by
  constructor
  · intro h
    have := ceMap_mem_of_mem hP' hP (fun i j => (hord i j).symm) h (c' := c)
    rwa [ceMap_ceMap hP hP' hord hz] at this
  · exact ceMap_mem_of_mem hP hP' hord

/-- **CE (ii)**: affine maps matching at the prescribed points are intertwined by the CE map. -/
theorem affine_ceMap (hP : IsCellFamily P c) {F : Type*} [AddCommGroup F] [Module ℝ F]
    (ℓ : E →ᵃ[ℝ] F) (ℓ' : E' →ᵃ[ℝ] F) (hℓ : ∀ i, ℓ' (c' i) = ℓ (c i)) {z : E}
    (hz : z ∈ ⋃ i, P i) : ℓ' (ceMap P c c' z) = ℓ z := by
  have h := isChainRep_rep hP hz
  have h1 := h.2.1
  conv_rhs => rw [← h.2.2.1]
  rw [ceMap, ← Finset.affineCombination_eq_linear_combination _ _ _ h1,
    ← Finset.affineCombination_eq_linear_combination _ _ _ h1,
    Finset.map_affineCombination _ _ _ h1,
    Finset.map_affineCombination _ _ _ h1]
  simp only [Function.comp_def, hℓ]

theorem ceMap_point (hP : IsCellFamily P c) (i : ι) : ceMap P c c' (c i) = c' i := by
  have h : IsChainRep P c (c i) (Pi.single i 1) :=
    ⟨fun j => by by_cases h : j = i <;> simp [h], by simp, by simp,
      fun j k hj hk => by
        have : j = i := by by_contra h; exact hj (by simp [h])
        have : k = i := by by_contra h; exact hk (by simp [h])
        subst_vars; exact Or.inl subset_rfl⟩
  rw [ceMap, rep_eq hP h]
  simp

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem sum_ite_mem_eq {c : ι → E} (hcinj : ∀ i j, c i = c j → i = j) {s : Finset E}
    (hv : ∀ v ∈ s, ∃ i, c i = v) {M : Type*} [AddCommMonoid M] (f : E → M) :
    ∑ i, (if c i ∈ s then f (c i) else 0) = ∑ v ∈ s, f v := by
  rw [← Finset.sum_filter]
  have himg : (Finset.univ.filter fun i => c i ∈ s).image c = s := by
    ext v
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi, hiv⟩ => hiv ▸ hi, fun h => by
      obtain ⟨i, rfl⟩ := hv v h; exact ⟨i, h, rfl⟩⟩
  conv_rhs => rw [← himg]
  rw [Finset.sum_image fun i _ j _ h => hcinj i j h]

/-- **CE (i), PL part**: the CE map is piecewise affine on the union of the cells. -/
theorem isPiecewiseAffineOn_ceMap [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (hP : IsCellFamily P c) :
    TauCeti.IsPiecewiseAffineOn (ceMap P c c') (⋃ i, P i) := by
  -- the prescribed-point subdivision of the cells
  have hfr : ∀ i, intrinsicFrontier ℝ (P i) ⊆ ⋃ (j) (_ : j ≠ i ∧ P j ⊆ P i), P j := fun i =>
    TauCeti.intrinsicFrontier_subset_iUnion_of_exists_mem_intrinsicInterior i
      (hP.isCompact i).isClosed (hP.carrier i)
  obtain ⟨K, hKs, hKP, hKf, -⟩ := Geometry.SimplicialComplex.exists_subdivision P hP.isCompact
    hP.convex c hP.mem (locallyFinite_of_finite P) hP.disjoint hfr
  have hKfin : K.faces.Finite := by
    refine (Set.finite_iUnion fun i => (hKP i).2).subset fun s hs => ?_
    obtain ⟨i, -, hsi⟩ := hKf s hs
    exact mem_iUnion.2 ⟨i, Geometry.SimplicialComplex.mem_restrict_faces.2 ⟨hs, hsi⟩⟩
  have : Finite K.faces := hKfin.to_subtype
  have hcinj : ∀ i j, c i = c j → i = j := fun i j h =>
    hP.eq_of_mem_intrinsicInterior (hP.mem i) (h ▸ hP.mem j)
  -- vertices are prescribed points, and their cells form a chain
  have hvert : ∀ s ∈ K.faces, ∀ v ∈ s, ∃ i, c i = v := fun s hs v hv => by
    obtain ⟨i, hi, -⟩ := hKf {v}
      (K.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v))
    exact ⟨i, Finset.mem_singleton.1 hi⟩
  have hchain : ∀ s ∈ K.faces, ∀ i j, c i ∈ s → c j ∈ s → P i ⊆ P j ∨ P j ⊆ P i := by
    intro s hs i j hi hj
    have he : ({c i, c j} : Finset E) ∈ K.faces := K.down_closed hs
      (Finset.insert_subset hi (Finset.singleton_subset_iff.2 hj)) (Finset.insert_nonempty _ _)
    obtain ⟨k, hk, hkP⟩ := hKf _ he
    rcases Finset.mem_insert.1 hk with h | h
    · obtain rfl := hcinj _ _ h
      exact Or.inr (hP.subset_of_mem (hP.mem j) (hkP (by simp)))
    · obtain rfl := hcinj _ _ (Finset.mem_singleton.1 h)
      exact Or.inl (hP.subset_of_mem (hP.mem i) (hkP (by simp)))
  -- affine maps on the simplices
  have hA : ∀ s : K.faces, ∃ A : E →ᵃ[ℝ] E', ∀ x ∈ (s : Set E), A x = ceMap P c c' x :=
    fun s => exists_affineMap_eq (K.indep s.2) _
  choose A hA using hA
  have heq : ∀ s : K.faces, EqOn (ceMap P c c') (A s)
      ((⋃ i, P i) ∩ convexHull ℝ ((s : Finset E) : Set E)) := by
    rintro ⟨s, hs⟩ z ⟨-, hz⟩
    obtain ⟨β, hβ0, hβ1, hβz⟩ := Finset.mem_convexHull'.1 hz
    -- the weights on cells
    let γ : ι → ℝ := fun i => if c i ∈ s then β (c i) else 0
    have hv := hvert s hs
    have hγ : IsChainRep P c z γ := by
      refine ⟨fun i => ?_, ?_, ?_, fun i j hi hj => ?_⟩
      · by_cases h : c i ∈ s <;> simp [γ, h, hβ0]
      · rw [← hβ1, ← sum_ite_mem_eq hcinj hv β]
      · have := sum_ite_mem_eq hcinj hv (fun v => β v • v)
        rw [← hβz, ← this]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : c i ∈ s <;> simp [γ, h]
      · have hi' : c i ∈ s := by by_contra h; exact hi (by simp [γ, h])
        have hj' : c j ∈ s := by by_contra h; exact hj (by simp [γ, h])
        exact hchain s hs i j hi' hj'
    rw [ceMap, rep_eq hP hγ]
    have hAz : A ⟨s, hs⟩ z = ∑ v ∈ s, β v • A ⟨s, hs⟩ v := by
      rw [← hβz, ← Finset.affineCombination_eq_linear_combination _ _ _ hβ1,
        Finset.map_affineCombination _ _ _ hβ1, Finset.affineCombination_eq_linear_combination _ _ _
          hβ1]
      rfl
    rw [hAz, ← sum_ite_mem_eq hcinj hv (fun v => β v • A ⟨s, hs⟩ v)]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : c i ∈ s
    · simp only [γ, h, ↓reduceIte, hA ⟨s, hs⟩ (c i) h, ceMap_point hP]
    · simp [γ, h]
  -- package
  have := Fintype.ofFinite K.faces
  let e := Fintype.equivFin K.faces
  refine TauCeti.isPiecewiseAffineOn_iff.2 ⟨Fintype.card K.faces,
    fun k => convexHull ℝ ((e.symm k : Finset E) : Set E),
    fun k => ⟨A (e.symm k), (A (e.symm k)).continuous_of_finiteDimensional⟩, fun k => ?_, ?_,
    fun k => heq (e.symm k)⟩
  · exact (K.indep (e.symm k).2).isConvexPolyhedron_convexHull
  · intro z hz
    have hzK : z ∈ K.space := hKs ▸ hz
    obtain ⟨s, hs, hzs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hzK
    exact mem_iUnion.2 ⟨e ⟨s, hs⟩, by simpa using hzs⟩

end CEMap

end TopComb.MW.L4.Slicing
