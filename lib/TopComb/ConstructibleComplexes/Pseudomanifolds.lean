module

public import TopComb.CellShelling.Pseudomanifolds
public import TopComb.ConstructibleComplexes.Basic
public import TopComb.StellarMoves.Alexander
import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.StellarGluing

/-!
# Constructible pseudomanifolds are balls or spheres

Let `K` be a constructible complex of dimension `d` in which every set of `d` vertices is contained
in at most two facets. Then `K` is a combinatorial ball or a combinatorial sphere.

* `TopComb.IsConstructible.isCombinatorialBall_or_isCombinatorialSphere`: `K` is a ball or a sphere.
* `TopComb.IsConstructible.isCombinatorialSphere`: if every face with `d` vertices is contained in
  exactly two facets, then `K` is a combinatorial sphere.
* `TopComb.IsConstructible.isCombinatorialBall`: if some face with `d` vertices is contained in only
  one facet, then `K` is a combinatorial ball.
* `TopComb.IsConstructible.isPLSphere`, `TopComb.IsConstructible.isPLBall`: the forms for the
  polyhedron, which is a piecewise linear sphere or ball, and
  `TopComb.IsConstructible.nonempty_homeomorph_sphere`,
  `TopComb.IsConstructible.nonempty_homeomorph_closedBall`.

For `d = 0` the empty set counts as a face with `d` vertices. The proof is by induction. If `K` is
the union of `Y` and `Z`, which are constructible of dimension `d` and meet in a constructible
complex `D` of dimension `d - 1`, then `D` lies in the boundary of `Y` and in that of `Z`. So `Y`
and `Z` are balls. Since `D` is a part of a sphere of dimension `d - 1`, it is again a ball or a
sphere. In the first case `K` is a ball, in the second case `D` is the whole boundary of `Y` and of
`Z`, and `K` is a sphere. For shellable complexes see
`TopComb.isCombinatorialBall_or_isCombinatorialSphere_of_isShellable`.

## References

* A. Björner, *Topological methods*, in: Handbook of Combinatorics, Elsevier (1995), 1819–1872,
  Theorem 11.4.
* G. Danaraj, V. Klee, *Shellings of spheres and polytopes*, Duke Math. J. 41 (1974), 443–451.
-/

public section

open Finset PreAbstractSimplicialComplex PaperLib.PreAbstractSimplicialComplex TauCeti
  TauCeti.PreAbstractSimplicialComplex

namespace TopComb

variable {ι : Type*} {K L : PreAbstractSimplicialComplex ι} {d : ℕ}

namespace ConstructibleComplexes

theorem incidentFacets_mono (h : K ≤ L) (ρ : Finset ι) :
    K.incidentFacets d ρ ⊆ L.incidentFacets d ρ := fun _ hσ =>
  mem_incidentFacets_iff.2 ⟨h (mem_incidentFacets_iff.1 hσ).1, (mem_incidentFacets_iff.1 hσ).2⟩

/-- If two complexes of dimension `d` meet in a complex of dimension `d - 1`, and every set of `d`
vertices is contained in at most two facets of their union, then the intersection is contained in
the boundary of each of the two complexes. -/
theorem inf_le_pseudomanifoldBoundary {Y Z : PreAbstractSimplicialComplex ι} (hY : Y.IsPure (d + 1))
    (hZ : Z.IsPure (d + 1)) (hYZ : (Y ⊓ Z).IsPure d)
    (h : ∀ ρ, ρ.card = d + 1 → ((Y ⊔ Z).incidentFacets (d + 1) ρ).encard ≤ 2) :
    Y ⊓ Z ≤ Y.pseudomanifoldBoundary (d + 1) := by
  intro σ hσ
  obtain ⟨ρ, hρ, hσρ, hc⟩ := hYZ.exists_coface hσ
  refine mem_pseudomanifoldBoundary_iff.2 ⟨((Y ⊓ Z).isRelLowerSet_faces hσ).1, ρ,
    isBoundaryRidge_iff.2 ⟨isRidge_iff.2 ⟨hρ.1, hc⟩, ?_⟩, hσρ⟩
  have hdis : Disjoint (Y.incidentFacets (d + 1) ρ) (Z.incidentFacets (d + 1) ρ) := by
    refine Set.disjoint_left.2 fun τ h₁ h₂ => ?_
    obtain ⟨h₁, -, hτ⟩ := mem_incidentFacets_iff.1 h₁
    have := hYZ.card_le (⟨h₁, (mem_incidentFacets_iff.1 h₂).1⟩ : τ ∈ Y ⊓ Z)
    omega
  have hone : ∀ {X : PreAbstractSimplicialComplex ι}, X.IsPure (d + 1) → ρ ∈ X →
      1 ≤ (X.incidentFacets (d + 1) ρ).encard := fun hX hρX => by
    obtain ⟨τ, hτ, hsub, hτc⟩ := hX.exists_coface hρX
    exact Set.one_le_encard_iff_nonempty.2 ⟨τ, mem_incidentFacets_iff.2 ⟨hτ, hsub, hτc⟩⟩
  have h₂ := (Set.encard_le_encard (Set.union_subset (incidentFacets_mono le_sup_left ρ)
    (incidentFacets_mono (d := d + 1) (le_sup_right : Z ≤ Y ⊔ Z) ρ))).trans (h ρ hc)
  rw [Set.encard_union_eq hdis] at h₂
  have h₃ := hone hZ hρ.2
  refine le_antisymm ?_ (hone hY hρ.1)
  have h₄ : (Y.incidentFacets (d + 1) ρ).encard + 1 ≤ 1 + 1 :=
    (add_le_add_right h₃ _).trans (h₂.trans one_add_one_eq_two.ge)
  exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 h₄

variable [DecidableEq ι]

/-- In a combinatorial sphere of dimension `d`, every face with `d` vertices is contained in exactly
two facets, also the empty face for `d = 0`. -/
theorem encard_incidentFacets_of_isCombinatorialSphere (h : IsCombinatorialSphere K d)
    {ρ : Finset ι} (hρ : ρ ∈ augFaces K) (hc : ρ.card = d) :
    (K.incidentFacets d ρ).encard = 2 := by
  rcases hρ with rfl | hρ
  · obtain rfl : d = 0 := by simpa using hc.symm
    obtain ⟨v, w, hvw, rfl⟩ := isCombinatorialSphere_zero_iff.1 h
    refine Set.encard_eq_two.2 ⟨{v}, {w}, singleton_injective.ne hvw, ?_⟩
    ext σ
    rw [mem_incidentFacets_iff, PreAbstractSimplicialComplex.mem_simplexBoundary,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨-, hσ⟩, -, hc⟩
      obtain ⟨u, rfl⟩ := card_eq_one.1 hc
      simpa using hσ.subset
    · have hs : ∀ u ∈ ({v, w} : Finset ι), ({u} : Finset ι) ⊂ {v, w} := fun u hu => by
        refine (singleton_subset_iff.2 hu).ssubset_of_ne fun h => ?_
        have := congrArg card h
        rw [card_singleton, card_pair hvw] at this
        omega
      rintro (rfl | rfl)
      · exact ⟨⟨singleton_nonempty _, hs _ (by simp)⟩, empty_subset _, card_singleton _⟩
      · exact ⟨⟨singleton_nonempty _, hs _ (by simp)⟩, empty_subset _, card_singleton _⟩
  · obtain ⟨h₁, h₂⟩ := isClosedWeakPseudomanifold_iff.1 h.isClosedWeakPseudomanifold
    have hr : K.IsRidge d ρ := isRidge_iff.2 ⟨hρ, hc⟩
    exact (isInteriorRidge_iff.1 ((h₁.isBoundaryRidge_or_isInteriorRidge hr).resolve_left
      (pseudomanifoldBoundary_eq_bot_iff.1 h₂ ρ))).2

/-- In a combinatorial ball of dimension `d`, some face with `d` vertices is contained in only one
facet; for `d = 0` this is the empty face. -/
theorem exists_encard_incidentFacets_of_isCombinatorialBall (h : IsCombinatorialBall K d) :
    ∃ ρ ∈ augFaces K, ρ.card = d ∧ (K.incidentFacets d ρ).encard = 1 := by
  rcases d with _ | d
  · obtain ⟨v, rfl⟩ := isCombinatorialBall_zero_iff.1 h
    refine ⟨∅, empty_mem_augFaces, card_empty, Set.encard_eq_one.2 ⟨{v}, ?_⟩⟩
    ext σ
    rw [mem_incidentFacets_iff, mem_simplex, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, -⟩
      exact (subset_singleton_iff.1 h₂).resolve_left h₁.ne_empty
    · rintro rfl
      exact ⟨⟨singleton_nonempty v, Subset.rfl⟩, empty_subset _, card_singleton v⟩
  · have hS := IsCombinatorialBall.isCombinatorialSphere_pseudomanifoldBoundary h
      (Nat.le_add_left 1 d)
    obtain ⟨σ, hσ⟩ := exists_mem_of_ne_bot hS.ne_bot
    obtain ⟨-, ρ, hρ, -⟩ := mem_pseudomanifoldBoundary_iff.1 hσ
    obtain ⟨h₁, h₂⟩ := isBoundaryRidge_iff.1 hρ
    exact ⟨ρ, .inr (isRidge_iff.1 h₁).1, (isRidge_iff.1 h₁).2, h₂⟩

/-- A complex that consists of one or two points is a ball or a sphere of dimension `0`. -/
theorem isCombinatorialBall_or_isCombinatorialSphere_zero (hK : IsConstructible K 1)
    (h : (K.incidentFacets 0 ∅).encard ≤ 2) :
    IsCombinatorialBall K 0 ∨ IsCombinatorialSphere K 0 := by
  obtain ⟨hne, -, hcard⟩ := isConstructible_one_iff.1 hK
  obtain ⟨σ, hσ⟩ := exists_mem_of_ne_bot hne
  obtain ⟨v, rfl⟩ := card_eq_one.1 (hcard σ hσ)
  have hmem : ∀ u, ({u} : Finset ι) ∈ K → {u} ∈ K.incidentFacets 0 ∅ := fun u hu =>
    mem_incidentFacets_iff.2 ⟨hu, empty_subset _, card_singleton u⟩
  by_cases hw : ∃ w, ({w} : Finset ι) ∈ K ∧ v ≠ w
  · obtain ⟨w, hwK, hvw⟩ := hw
    refine .inr (isCombinatorialSphere_zero_iff.2 ⟨v, w, hvw, SetLike.ext fun τ => ?_⟩)
    have hall : ∀ u, ({u} : Finset ι) ∈ K → u = v ∨ u = w := fun u hu => by
      by_contra! hne
      have hs : ({{v}, {w}, {u}} : Set (Finset ι)) ⊆ K.incidentFacets 0 ∅ := by
        rintro _ (rfl | rfl | rfl)
        exacts [hmem _ hσ, hmem _ hwK, hmem _ hu]
      have h₃ : ({{v}, {w}, {u}} : Set (Finset ι)).encard = 3 :=
        Set.encard_eq_three.2 ⟨{v}, {w}, {u}, singleton_injective.ne hvw,
          singleton_injective.ne hne.1.symm, singleton_injective.ne hne.2.symm, rfl⟩
      exact absurd (h₃.symm.le.trans ((Set.encard_le_encard hs).trans h)) (by decide)
    rw [PreAbstractSimplicialComplex.mem_simplexBoundary]
    constructor
    · intro hτ
      obtain ⟨u, rfl⟩ := card_eq_one.1 (hcard τ hτ)
      refine ⟨singleton_nonempty u,
        (singleton_subset_iff.2 (by simpa using hall u hτ)).ssubset_of_ne
        fun h => ?_⟩
      have := congrArg card h
      rw [card_singleton, card_pair hvw] at this
      omega
    · rintro ⟨hne, hτ⟩
      have hc := card_lt_card hτ
      rw [card_pair hvw] at hc
      obtain ⟨u, rfl⟩ := card_eq_one.1 (le_antisymm (Nat.lt_succ_iff.1 hc) hne.card_pos)
      rcases mem_insert.1 (singleton_subset_iff.1 hτ.subset) with rfl | hu
      · exact hσ
      · exact mem_singleton.1 hu ▸ hwK
  · push Not at hw
    refine .inl (isCombinatorialBall_zero_iff.2 ⟨v, SetLike.ext fun τ => ?_⟩)
    rw [mem_simplex]
    constructor
    · intro hτ
      obtain ⟨u, rfl⟩ := card_eq_one.1 (hcard τ hτ)
      exact ⟨singleton_nonempty u, by rw [hw u hτ]⟩
    · rintro ⟨hne, hτ⟩
      exact (subset_singleton_iff.1 hτ).resolve_left hne.ne_empty ▸ hσ

end ConstructibleComplexes

namespace IsConstructible

open ConstructibleComplexes

variable [DecidableEq ι]

/-- **A constructible pseudomanifold is a ball or a sphere.** Let `K` be a constructible complex of
dimension `d` such that every set of `d` vertices is contained in at most two facets. Then `K` is a
combinatorial ball or a combinatorial sphere of dimension `d`. For `d = 0` the condition says that
`K` has at most two vertices. -/
theorem isCombinatorialBall_or_isCombinatorialSphere (hK : IsConstructible K (d + 1))
    (h : ∀ ρ, ρ.card = d → (K.incidentFacets d ρ).encard ≤ 2) :
    IsCombinatorialBall K d ∨ IsCombinatorialSphere K d := by
  generalize hm : d + 1 = m at hK
  induction hK generalizing d with
  | simplex V => exact .inl (isCombinatorialBall_simplex hm.symm)
  | @sup Y Z n hY hZ hYZ ih₁ ih₂ ih₃ =>
    obtain rfl : d = n := by omega
    rcases d with _ | d
    · exact isCombinatorialBall_or_isCombinatorialSphere_zero (hY.sup hZ hYZ) (h ∅ card_empty)
    have hle₁ := inf_le_pseudomanifoldBoundary hY.isPure hZ.isPure hYZ.isPure h
    have hle₂ : Y ⊓ Z ≤ Z.pseudomanifoldBoundary (d + 1) := by
      rw [inf_comm]
      exact inf_le_pseudomanifoldBoundary hZ.isPure hY.isPure (inf_comm Y Z ▸ hYZ.isPure)
        (sup_comm Y Z ▸ h)
    -- a sphere has no boundary, so both parts are balls
    have hball : ∀ {X : PreAbstractSimplicialComplex ι}, Y ⊓ Z ≤ X.pseudomanifoldBoundary (d + 1) →
        IsCombinatorialBall X (d + 1) ∨ IsCombinatorialSphere X (d + 1) →
          IsCombinatorialBall X (d + 1) := fun {X} hle hX => by
      refine hX.resolve_right fun hS => hYZ.ne_bot (eq_bot_iff.2 ?_)
      rwa [(isClosedWeakPseudomanifold_iff.1 hS.isClosedWeakPseudomanifold).2] at hle
    have hBY := hball hle₁ (ih₁ (fun ρ hρ =>
      (Set.encard_le_encard (incidentFacets_mono le_sup_left ρ)).trans (h ρ hρ)) rfl)
    have hBZ := hball hle₂ (ih₂ (fun ρ hρ =>
      (Set.encard_le_encard (incidentFacets_mono le_sup_right ρ)).trans (h ρ hρ)) rfl)
    have hSY := IsCombinatorialBall.isCombinatorialSphere_pseudomanifoldBoundary hBY
      (Nat.le_add_left 1 d)
    have hSZ := IsCombinatorialBall.isCombinatorialSphere_pseudomanifoldBoundary hBZ
      (Nat.le_add_left 1 d)
    rw [Nat.add_sub_cancel] at hSY hSZ
    have hD : ∀ ρ, ρ.card = d → ((Y ⊓ Z).incidentFacets d ρ).encard ≤ 2 := fun ρ hρ => by
      rcases ((Y ⊓ Z).incidentFacets d ρ).eq_empty_or_nonempty with he | ⟨σ, hσ⟩
      · rw [he, Set.encard_empty]
        exact zero_le
      · obtain ⟨hσ, hsub, -⟩ := mem_incidentFacets_iff.1 hσ
        exact (Set.encard_le_encard (incidentFacets_mono hle₁ ρ)).trans
          (encard_incidentFacets_of_isCombinatorialSphere hSY
            (augFaces_down σ (.inr (hle₁ hσ)) ρ hsub) hρ).le
    rcases ih₃ hD rfl with hB | hS
    · exact .inl (hBY.sup_of_inf_isCombinatorialBall hBZ hB hle₁ hle₂)
    · exact .inr (.of_sup_isCombinatorialBall (Nat.le_add_left 1 d) hBY hBZ
        (eq_of_le_of_isCombinatorialSphere hle₁ hS hSY)
        (eq_of_le_of_isCombinatorialSphere hle₂ hS hSZ))

/-- **Constructible closed pseudomanifolds are spheres.** Let `K` be a constructible complex of
dimension `d` such that every face with `d` vertices is contained in exactly two facets. Then `K` is
a combinatorial sphere of dimension `d`. For `d = 0` the condition is that on the empty face: `K`
has two vertices. This is Theorem 11.4 (i) of A. Björner, *Topological methods* (1995). -/
theorem isCombinatorialSphere (hK : IsConstructible K (d + 1))
    (h : ∀ ρ ∈ augFaces K, ρ.card = d → (K.incidentFacets d ρ).encard = 2) :
    IsCombinatorialSphere K d := by
  refine (hK.isCombinatorialBall_or_isCombinatorialSphere fun ρ hρ => ?_).resolve_left fun hB => ?_
  · rcases (K.incidentFacets d ρ).eq_empty_or_nonempty with he | ⟨σ, hσ⟩
    · rw [he, Set.encard_empty]
      exact zero_le
    · obtain ⟨hσ, hsub, -⟩ := mem_incidentFacets_iff.1 hσ
      exact (h ρ (augFaces_down σ (.inr hσ) ρ hsub) hρ).le
  · obtain ⟨ρ, hρ, hc, h₁⟩ := exists_encard_incidentFacets_of_isCombinatorialBall hB
    exact absurd (h₁.symm.trans (h ρ hρ hc)) (by decide)

/-- **Constructible pseudomanifolds with boundary are balls.** Let `K` be a constructible complex of
dimension `d` such that every set of `d` vertices is contained in at most two facets, and one face
with `d` vertices is contained in only one facet. Then `K` is a combinatorial ball of dimension `d`.
This is Theorem 11.4 (ii) of A. Björner, *Topological methods* (1995). -/
theorem isCombinatorialBall (hK : IsConstructible K (d + 1))
    (h : ∀ ρ, ρ.card = d → (K.incidentFacets d ρ).encard ≤ 2)
    (h' : ∃ ρ, ρ.card = d ∧ (K.incidentFacets d ρ).encard = 1) : IsCombinatorialBall K d := by
  refine (hK.isCombinatorialBall_or_isCombinatorialSphere h).resolve_right fun hS => ?_
  obtain ⟨ρ, hc, h₁⟩ := h'
  obtain ⟨σ, hσ⟩ := Set.one_le_encard_iff_nonempty.1 h₁.ge
  obtain ⟨hσ, hsub, -⟩ := mem_incidentFacets_iff.1 hσ
  exact absurd (h₁.symm.trans (encard_incidentFacets_of_isCombinatorialSphere hS
    (augFaces_down σ (.inr hσ) ρ hsub) hc)) (by decide)

/-- A constructible complex of dimension `d` is a combinatorial sphere if and only if every face
with `d` vertices is contained in exactly two facets. -/
theorem isCombinatorialSphere_iff (hK : IsConstructible K (d + 1)) : IsCombinatorialSphere K d ↔
    ∀ ρ ∈ augFaces K, ρ.card = d → (K.incidentFacets d ρ).encard = 2 :=
  ⟨fun h _ hρ hc => encard_incidentFacets_of_isCombinatorialSphere h hρ hc,
    hK.isCombinatorialSphere⟩

/-- For `d ≥ 1`: a constructible closed weak pseudomanifold of dimension `d` is a combinatorial
sphere. -/
theorem isCombinatorialSphere_of_isClosedWeakPseudomanifold (hK : IsConstructible K (d + 1))
    (hd : 1 ≤ d) (h : K.IsClosedWeakPseudomanifold d) : IsCombinatorialSphere K d := by
  refine hK.isCombinatorialSphere fun ρ hρ hc => ?_
  obtain ⟨h₁, h₂⟩ := isClosedWeakPseudomanifold_iff.1 h
  have hr : K.IsRidge d ρ :=
    isRidge_iff.2 ⟨(mem_augFaces_of_nonempty (card_pos.1 (hc ▸ hd))).1 hρ, hc⟩
  exact (isInteriorRidge_iff.1 ((h₁.isBoundaryRidge_or_isInteriorRidge hr).resolve_left
    (pseudomanifoldBoundary_eq_bot_iff.1 h₂ ρ))).2

/-! ### The polyhedron -/

/-- **Constructible closed pseudomanifolds are piecewise linear spheres.** The conditions are those
of `TopComb.IsConstructible.isCombinatorialSphere`. -/
theorem isPLSphere [Fintype ι] (hK : IsConstructible K (d + 1))
    (h : ∀ ρ ∈ augFaces K, ρ.card = d → (K.incidentFacets d ρ).encard = 2) :
    IsPLSphere d (realizedCoords K) :=
  StellarMoves.isCombinatorialSphere_iff_isPLSphere.1 (hK.isCombinatorialSphere h)

/-- **Constructible pseudomanifolds with boundary are piecewise linear balls.** The conditions are
those of `TopComb.IsConstructible.isCombinatorialBall`. -/
theorem isPLBall [Fintype ι] (hK : IsConstructible K (d + 1))
    (h : ∀ ρ, ρ.card = d → (K.incidentFacets d ρ).encard ≤ 2)
    (h' : ∃ ρ, ρ.card = d ∧ (K.incidentFacets d ρ).encard = 1) :
    IsPLBallE d (realizedCoords K) :=
  StellarMoves.isCombinatorialBall_iff_isPLBall.1 (hK.isCombinatorialBall h h')

/-- The space of a constructible closed pseudomanifold is homeomorphic to a sphere. -/
theorem nonempty_homeomorph_sphere (hK : IsConstructible K (d + 1))
    (h : ∀ ρ ∈ augFaces K, ρ.card = d → (K.incidentFacets d ρ).encard = 2) :
    Nonempty (Nerve.Poly K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  obtain ⟨e⟩ := (hK.isCombinatorialSphere h).nonempty_homeomorph_sphere
    (A := (⊤ : AbstractSimplicialComplex ι)) (PreAbstractSimplicialComplex.le_top K)
  exact ⟨e⟩

/-- The space of a constructible pseudomanifold with boundary is homeomorphic to a ball. -/
theorem nonempty_homeomorph_closedBall [Finite ι] (hK : IsConstructible K (d + 1))
    (h : ∀ ρ, ρ.card = d → (K.incidentFacets d ρ).encard ≤ 2)
    (h' : ∃ ρ, ρ.card = d ∧ (K.incidentFacets d ρ).encard = 1) :
    Nonempty (Nerve.Poly K ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  CellShelling.nonempty_homeomorph_closedBall_of_isCombinatorialBall (hK.isCombinatorialBall h h')

end IsConstructible

end TopComb
