module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Topology.Algebra.Module.Basic
public import PaperLib.AlgebraicTopology.PersistentHomology.SimplicialFiltration
public import TopComb.Nerve.Polyhedron
import TopComb.OverlapHelly.DominanceWeight

/-!
# Overlap properties and the fractional Helly theorem for fibers of maps

A simplicial complex `K` has the `s`-overlap property in dimension `k` for maps to `Y` if for every
continuous map `f : |K| → Y` some fiber of `f` meets at least the fraction `s` of the
`k`-dimensional faces of `K` (`HasOverlapProperty`).

Let `Cᵢ` be `n` convex sets in a real topological vector space `E` with nerve `K`.

* `exists_map_poly_mem_of_mem_support`: there is a continuous map `g : |K| → E` such that every
  point `g x` lies in `Cᵢ` for a vertex `i` of the face that contains `x` in its interior. This is
  Lemma 14 of A. F. Holmsen, A. Hubard, *Overlap-Helly theorems*, arXiv:2609.10023.
* `HasOverlapProperty.exists_mul_card_le`: if `K` has the `s`-overlap property in dimension `d`,
  then for every continuous map `f : E → Y` some fiber of `f` meets `m` of the sets `Cᵢ`, where
  `m · C(n - 1, d)` is at least `s` times the number of the `d`-dimensional faces of `K`.
* `HasOverlapProperty.exists_fiber_meets_fraction`: hence, if at least `α · C(n, d + 1)` of the
  subfamilies with `d + 1` members have a common point, some fiber of `f` meets at least
  `s α / (d + 1) · n` of the sets. This is Proposition 10 of the paper, with the density `α` of the
  `d`-dimensional faces in the constant.
* `exists_intervals_hasOverlapProperty_one`: the constant depends on the density. For every `n ≥ 2`
  there are `n` nonempty compact intervals in `ℝ` such that the nerve has an edge and has the
  `1`-overlap property in dimension `1` for maps to `ℝ`, but no point lies in more than two of them.
-/

@[expose] public section

noncomputable section

open Finset
open AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex

namespace TopComb.OverlapHelly

variable {ι : Type*} [Fintype ι] {d : ℕ}

open scoped Classical in
/-- The faces of dimension `k` of a simplicial complex with finitely many vertices. -/
def facesOfDim (K : PreAbstractSimplicialComplex ι) (k : ℕ) : Finset (Finset ι) :=
  univ.filter fun σ => σ ∈ K ∧ #σ = k + 1

theorem mem_facesOfDim {K : PreAbstractSimplicialComplex ι} {k : ℕ} {σ : Finset ι} :
    σ ∈ facesOfDim K k ↔ σ ∈ K ∧ #σ = k + 1 := by
  simp [facesOfDim]

open scoped Classical in
/-- **The overlap property.** For every continuous map `f` from the polyhedron of `K` to `Y` there
is a point `y` such that the fiber of `y` meets at least the fraction `s` of the closed faces of
dimension `k` of `K`. -/
def HasOverlapProperty (K : PreAbstractSimplicialComplex ι) (Y : Type*) [TopologicalSpace Y] (s : ℝ)
    (k : ℕ) : Prop :=
  ∀ f : C(Nerve.Poly K, Y), ∃ y : Y, s * #(facesOfDim K k) ≤
    #((facesOfDim K k).filter fun σ => ∃ x : Nerve.Poly K, x.1.1.support ⊆ σ ∧ f x = y)

section

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] {Y : Type*} [TopologicalSpace Y] {C : ι → Set E}

/-- **Maps from the nerve of convex sets** (Lemma 14 of A. F. Holmsen, A. Hubard, arXiv:2609.10023).
Let `C i` be finitely many convex sets with nerve `K`. There is a continuous map `g` from `|K|` such
that every point `g x` lies in `C i` for a vertex `i` in the support of `x`. In particular, `g` maps
a closed face `σ` into the union of the sets `C i` with `i ∈ σ`. -/
theorem exists_map_poly_mem_of_mem_support (hC : ∀ i, Convex ℝ (C i)) :
    ∃ g : C(Nerve.Poly (PreAbstractSimplicialComplex.nerve Set.univ C), E),
      ∀ x, ∃ i ∈ x.1.1.support, g x ∈ C i := by
  classical
  set K := PreAbstractSimplicialComplex.nerve Set.univ C with hK
  -- a common point of the sets of every face
  have hp : ∀ S : Finset ι, ∃ p : E, S ∈ K → ∀ i ∈ S, p ∈ C i := fun S => by
    by_cases hS : S ∈ K
    · obtain ⟨p, hp⟩ := hS.2.2
      exact ⟨p, fun _ i hi => Set.mem_iInter₂.1 hp i hi⟩
    · exact ⟨0, fun h => (hS h).elim⟩
  choose p hp using hp
  let T : Finset (Finset ι) := univ.filter (· ∈ K)
  let w : Nerve.Poly K → Finset ι → ℝ := fun x S => dominanceWeight (fun i => x.1.1 i) S
  have hw0 : ∀ x S, 0 ≤ w x S := fun x S => dominanceWeight_nonneg _ _
  have hwc : ∀ S, Continuous fun x => w x S := fun S => (continuous_dominanceWeight S).comp
    ((continuous_realization_coe _).comp continuous_subtype_val)
  have hx0 : ∀ (x : Nerve.Poly K) i, 0 ≤ x.1.1 i := fun x i => Realization.nonneg _ x.1 i
  have hwx : ∀ x : Nerve.Poly K, 0 < w x x.1.1.support := fun x =>
    dominanceWeight_support_pos (hx0 x) fun i => by
      rw [Finsupp.mem_support_iff, (hx0 x i).lt_iff_ne']
  have hsum : ∀ x, 0 < ∑ S ∈ T, w x S := fun x =>
    sum_pos' (fun S _ => hw0 x S) ⟨_, mem_filter.2 ⟨mem_univ _, x.2⟩, hwx x⟩
  refine ⟨⟨fun x => T.centerMass (w x) p, ?_⟩, fun x => ?_⟩
  · unfold Finset.centerMass
    exact ((continuous_finsetSum _ fun S _ => hwc S).inv₀ fun x => (hsum x).ne').smul
      (continuous_finsetSum _ fun S _ => (hwc S).smul continuous_const)
  · -- the smallest set of positive weight
    obtain ⟨S₀, hS₀, hmin⟩ := exists_min_image (T.filter fun S => w x S ≠ 0) Finset.card
      ⟨_, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, x.2⟩, (hwx x).ne'⟩⟩
    obtain ⟨hS₀T, hS₀w⟩ := mem_filter.1 hS₀
    have hpos : 0 < w x S₀ := (hw0 x S₀).lt_of_ne' hS₀w
    obtain ⟨i, hi⟩ : S₀.Nonempty := (mem_filter.1 hS₀T).2.1
    refine ⟨i, Finsupp.mem_support_iff.2 ((dominanceWeight_pos_iff.1 hpos).1 i hi).ne', ?_⟩
    change T.centerMass (w x) p ∈ C i
    rw [← centerMass_filter_ne_zero]
    refine (hC i).centerMass_mem (fun S _ => hw0 x S) ?_ fun S hS => ?_
    · rw [sum_filter_ne_zero]
      exact hsum x
    · obtain ⟨hST, hSw⟩ := mem_filter.1 hS
      refine hp S (mem_filter.1 hST).2 i ?_
      rcases subset_or_subset_of_dominanceWeight_pos hpos ((hw0 x S).lt_of_ne' hSw) with h | h
      · exact h hi
      · exact eq_of_subset_of_card_le h (hmin S hS) ▸ hi

open scoped Classical in
/-- **From overlaps of faces to overlaps of convex sets.** Let `C i` be `n` convex sets whose nerve
`K` has the `s`-overlap property in dimension `d` for maps to `Y`. For every continuous map `f` to
`Y` there is a point `y` whose fiber meets `m` of the sets `C i`, where `m · C(n - 1, d)` is at
least `s` times the number of the `d`-dimensional faces of `K`. -/
theorem HasOverlapProperty.exists_mul_card_le {s : ℝ} (hC : ∀ i, Convex ℝ (C i))
    (h : HasOverlapProperty (PreAbstractSimplicialComplex.nerve Set.univ C) Y s d) {f : E → Y}
    (hf : Continuous f) :
    ∃ y : Y, s * #(facesOfDim (PreAbstractSimplicialComplex.nerve Set.univ C) d) ≤
      #(univ.filter fun i => ∃ x ∈ C i, f x = y) * (Fintype.card ι - 1).choose d := by
  obtain ⟨g, hg⟩ := exists_map_poly_mem_of_mem_support hC
  obtain ⟨y, hy⟩ := h ⟨fun x => f (g x), hf.comp g.continuous⟩
  refine ⟨y, hy.trans ?_⟩
  rw [← Nat.cast_mul, Nat.cast_le]
  refine (card_le_card (t := (univ.filter fun i => ∃ x ∈ C i, f x = y).biUnion fun i =>
    ((univ.erase i).powersetCard d).image (insert i)) fun σ hσ => ?_).trans
    (card_biUnion_le_card_mul _ _ _ fun i _ => card_image_le.trans ?_)
  · obtain ⟨hσK, x, hxσ, hxy⟩ := mem_filter.1 hσ
    obtain ⟨i, hi, hix⟩ := hg x
    refine mem_biUnion.2 ⟨i, mem_filter.2 ⟨mem_univ _, g x, hix, hxy⟩,
      mem_image.2 ⟨σ.erase i, mem_powersetCard.2 ⟨erase_subset_erase i (subset_univ _), ?_⟩,
        insert_erase (hxσ hi)⟩⟩
    rw [card_erase_of_mem (hxσ hi), (mem_facesOfDim.1 hσK).2, Nat.add_sub_cancel]
  · rw [card_powersetCard, card_erase_of_mem (mem_univ i), card_univ]

open scoped Classical in
/-- **A fractional Helly theorem for fibers of maps** (Proposition 10 of A. F. Holmsen, A. Hubard,
arXiv:2609.10023, with the density of the faces in the constant). Let `C i` be `n > d` convex sets
such that at least `α · C(n, d + 1)` of the subfamilies with `d + 1` members have a common point. If
the nerve has the `s`-overlap property in dimension `d` for maps to `Y`, then for every continuous
map `f` to `Y` some fiber of `f` meets at least `s α / (d + 1) · n` of the sets `C i`. -/
theorem HasOverlapProperty.exists_fiber_meets_fraction {s α : ℝ} (hs : 0 ≤ s)
    (hC : ∀ i, Convex ℝ (C i)) (hd : d < Fintype.card ι)
    (h : HasOverlapProperty (PreAbstractSimplicialComplex.nerve Set.univ C) Y s d)
    (hα : α * (Fintype.card ι).choose (d + 1) ≤
      #((univ.powersetCard (d + 1)).filter fun σ => (⋂ i ∈ σ, C i).Nonempty)) {f : E → Y}
    (hf : Continuous f) :
    ∃ y : Y, s * α / (d + 1) * Fintype.card ι ≤ #(univ.filter fun i => ∃ x ∈ C i, f x = y) := by
  obtain ⟨y, hy⟩ := h.exists_mul_card_le hC hf
  refine ⟨y, ?_⟩
  have h1 : facesOfDim (PreAbstractSimplicialComplex.nerve Set.univ C) d =
      (univ.powersetCard (d + 1)).filter fun σ => (⋂ i ∈ σ, C i).Nonempty := by
    ext σ
    rw [mem_facesOfDim, mem_filter, mem_powersetCard]
    exact ⟨fun h => ⟨⟨subset_univ _, h.2⟩, h.1.2.2⟩, fun h =>
      ⟨⟨card_pos.1 (h.1.2.symm ▸ Nat.succ_pos d : 0 < #σ), Set.subset_univ _, h.2⟩, h.1.2⟩⟩
  rw [h1] at hy
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card ι = n + 1 := ⟨Fintype.card ι - 1, by omega⟩
  rw [hn] at hα hy hd ⊢
  rw [Nat.add_sub_cancel] at hy
  have h2 : (0 : ℝ) < n.choose d := by exact_mod_cast Nat.choose_pos (by omega)
  have h3 : ((n : ℝ) + 1) * n.choose d = (n + 1).choose (d + 1) * (d + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n d
  refine le_of_mul_le_mul_right (le_trans ?_ hy) h2
  calc _ = s * α / (d + 1) * (((n : ℝ) + 1) * n.choose d) := by push_cast; ring
    _ = s * (α * (n + 1).choose (d + 1)) := by rw [h3]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hα hs

end

open scoped Classical in
/-- **The dependence on the density.** For every `n ≥ 2` there are `n` nonempty compact intervals
in `ℝ` whose nerve has an edge and has the `1`-overlap property in dimension `1` for maps to `ℝ`,
such that no point lies in more than two of them. The intervals are the points
`1, 1, 2, …, n - 1`, and the nerve has only one edge. So in
`HasOverlapProperty.exists_fiber_meets_fraction`, for `d = 1` and the identity of `ℝ`, the constant
`s α / (d + 1)` cannot be replaced by a positive number that depends only on `s` and `d`. -/
theorem exists_intervals_hasOverlapProperty_one {n : ℕ} (hn : 2 ≤ n) :
    ∃ C : Fin n → Set ℝ, (∀ i, Convex ℝ (C i)) ∧ (∀ i, IsCompact (C i)) ∧ (∀ i, (C i).Nonempty) ∧
      (facesOfDim (PreAbstractSimplicialComplex.nerve Set.univ C) 1).Nonempty ∧
      HasOverlapProperty (PreAbstractSimplicialComplex.nerve Set.univ C) ℝ 1 1 ∧
      ∀ y : ℝ, #(univ.filter fun i => y ∈ C i) ≤ 2 := by
  let g : Fin n → ℕ := fun i => max 1 i
  let C : Fin n → Set ℝ := fun i => {(g i : ℝ)}
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b]
  have hg : ∀ {i j}, g i = g j → i ≠ j → i ∈ ({a, b} : Finset (Fin n)) := by
    intro i j h hij
    have h1 : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    simp only [g] at h
    simp only [mem_insert, mem_singleton, Fin.ext_iff, a, b]
    omega
  have hedge : ∀ σ ∈ facesOfDim (PreAbstractSimplicialComplex.nerve Set.univ C) 1, σ = {a, b} := by
    intro σ hσ
    obtain ⟨⟨-, -, x, hx⟩, hcard⟩ := mem_facesOfDim.1 hσ
    have hx : ∀ i ∈ σ, x = g i := fun i hi => Set.mem_iInter₂.1 hx i hi
    refine eq_of_subset_of_card_le (fun i hi => ?_) (by rw [card_pair hab, hcard])
    obtain ⟨j, hj, hji⟩ := exists_mem_ne (by omega : 1 < #σ) i
    exact hg (Nat.cast_injective (R := ℝ) ((hx i hi).symm.trans (hx j hj))) hji.symm
  refine ⟨C, fun i => convex_singleton _, fun i => isCompact_singleton, fun i =>
    Set.singleton_nonempty _, ⟨{a, b}, mem_facesOfDim.2 ⟨⟨⟨a, by simp⟩, Set.subset_univ _, 1,
      Set.mem_iInter₂.2 fun i hi => ?_⟩, card_pair hab⟩⟩, fun f => ?_, fun y => ?_⟩
  · rcases mem_insert.1 hi with rfl | hi
    · simp [C, g, a]
    · rw [mem_singleton.1 hi]
      simp [C, g, b]
  · let x : Nerve.Poly (PreAbstractSimplicialComplex.nerve Set.univ C) :=
      ⟨vertex ⊤ a, by
        rw [mem_poly, support_vertex]
        exact ⟨singleton_nonempty a, Set.subset_univ _, g a, by simp [C]⟩⟩
    refine ⟨f x, ?_⟩
    rw [one_mul, Nat.cast_le]
    refine card_le_card fun σ hσ => mem_filter.2 ⟨hσ, x, ?_, rfl⟩
    change (vertex ⊤ a).1.support ⊆ σ
    rw [support_vertex, hedge σ hσ]
    simp
  · by_cases h : ∃ i j, i ≠ j ∧ y ∈ C i ∧ y ∈ C j
    · obtain ⟨i, j, hij, hi, hj⟩ := h
      refine (card_le_card fun k hk => ?_).trans (card_pair hab).le
      have hk : y ∈ C k := (mem_filter.1 hk).2
      by_cases hki : k = i
      · exact hg (Nat.cast_injective (R := ℝ) (Eq.trans (Eq.symm hk) hj)) (hki ▸ hij)
      · exact hg (Nat.cast_injective (R := ℝ) (Eq.trans (Eq.symm hk) hi)) hki
    · push Not at h
      refine (card_le_one.2 fun i hi j hj => ?_).trans one_le_two
      by_contra hij
      exact h i j hij (mem_filter.1 hi).2 (mem_filter.1 hj).2

end TopComb.OverlapHelly
