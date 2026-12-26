module

public import TopComb.CellPosets.CWPosets
public import TopComb.ConstructibleComplexes.Pseudomanifolds
public import TopComb.ConstructibleComplexes.Wedges

/-!
# Thin posets with a constructible order complex

A graded poset is thin if every interval of rank two has four elements. If the order complex of a
thin poset without its least element is constructible, then the poset without its least element is
the face poset of a regular CW complex.

* `TopComb.ConstructibleComplexes.isConstructible_Iio`: if the order complex of a poset is
  constructible, so are the order complexes of the sets `{p | p < q}`.
* `TopComb.ConstructibleComplexes.nonempty_homeomorph_sphere_Ioo`: in a thin poset, an open interval
  with a constructible order complex is a sphere.
* `TopComb.ConstructibleComplexes.exists_regular_sphereWedge_of_isThinPoset`: if `P` is thin with
  least element `⊥` and the order complex of `P ∖ {⊥}` is constructible of dimension `d`, then
  `P ∖ {⊥}` is the face poset of a regular CW complex that is homotopy equivalent to a wedge of
  spheres of dimension `d`.
* `TopComb.ConstructibleComplexes.exists_regular_sphere_of_isThinPoset`: if `P` is thin with least
  element `⊥` and greatest element `⊤` and the order complex of the open interval between them is
  constructible, then this interval is the face poset of a regular CW decomposition of a sphere.

For shellable order complexes see `TopComb.CellPosets.exists_regular_sphere_of_isThinPoset`.

## References

* A. Björner, *Topological methods*, in: Handbook of Combinatorics, Elsevier (1995), 1819–1872,
  Theorem 12.6.
* A. Björner, *Posets, regular CW complexes and Bruhat order*, European J. Combin. 5 (1984), 7–16.
-/

public section

open Set Metric Topology AbstractSimplicialComplex TauCeti
open TauCeti.AbstractSimplicialComplex (orderComplex mem_orderComplex_iff)
open scoped ContinuousMap

universe u

namespace TopComb.ConstructibleComplexes

open CellPosets

/-- An order isomorphism maps chains to chains. -/
theorem image_mem_orderComplex {A B : Type*} [PartialOrder A] [PartialOrder B] [DecidableEq B]
    (f : A ≃o B) (σ : Finset A) (hσ : σ ∈ orderComplex A) : σ.image f ∈ orderComplex B := by
  obtain ⟨h₁, h₂⟩ := mem_orderComplex_iff.1 hσ
  refine mem_orderComplex_iff.2 ⟨h₁.image _, ?_⟩
  rw [Finset.coe_image]
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ -
  exact (h₂.total ha hb).imp (fun h => f.monotone h) fun h => f.monotone h

/-- Isomorphic posets have order complexes that are both constructible or both not. -/
theorem isConstructible_orderComplex_of_orderIso {Q Q' : Type*} [PartialOrder Q] [PartialOrder Q']
    (e : Q ≃o Q') {n : ℕ} (h : IsConstructible (orderComplex Q).toPreAbstractSimplicialComplex n) :
    IsConstructible (orderComplex Q').toPreAbstractSimplicialComplex n := by
  classical
  have hmap : (orderComplex Q).toPreAbstractSimplicialComplex.map e =
      (orderComplex Q').toPreAbstractSimplicialComplex := SetLike.ext fun σ => by
    rw [PreAbstractSimplicialComplex.mem_map_iff]
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      exact image_mem_orderComplex e τ hτ
    · intro hσ
      refine ⟨σ.image e.symm, image_mem_orderComplex e.symm σ hσ, ?_⟩
      ext x
      simp
  rw [← hmap]
  exact (isConstructible_map_iff e.injective).2 h

/-- If the order complex of a poset is constructible, the order complex of the elements below `q`
is constructible. -/
theorem isConstructible_Iio {Q : Type*} [PartialOrder Q] {n : ℕ}
    (hQ : IsConstructible (orderComplex Q).toPreAbstractSimplicialComplex n) (q : Q) :
    ∃ m, IsConstructible (orderComplex (Iio q)).toPreAbstractSimplicialComplex m := by
  classical
  have hcard : ∀ τ ∈ orderComplex Q, τ.card ≤ n := fun τ hτ => by
    obtain ⟨ρ, -, hsub, hc⟩ := hQ.exists_card_eq τ hτ
    exact hc ▸ Finset.card_le_card hsub
  obtain ⟨σ, hσ⟩ := exists_link_eq_Iio hcard q
  have hmap : (orderComplex Q).toPreAbstractSimplicialComplex.link σ =
      (orderComplex (Iio q)).toPreAbstractSimplicialComplex.map Subtype.val := by
    rw [hσ]
    refine SetLike.ext fun τ => ?_
    rw [Order.mem_map_orderComplex_subtype_iff]
    exact Iff.rfl
  by_cases h : σ ∈ augFaces (orderComplex Q).toPreAbstractSimplicialComplex
  · exact ⟨_, (isConstructible_map_iff Subtype.val_injective).1 (hmap ▸ hQ.link h)⟩
  · refine ⟨0, (isConstructible_map_iff Subtype.val_injective).1 ?_⟩
    rw [← hmap, link_eq_bot_of_notMem_augFaces h]
    exact .bot

section Thin

variable {P : Type u} [PartialOrder P] [GradeOrder ℕ P]

/-- **Constructible open intervals in thin posets are spheres.** Here `n` is the number of elements
of the maximal chains in the interval; for `n = 0` the interval and the sphere are empty. -/
theorem nonempty_homeomorph_sphere_Ioo (hP : Order.IsThinPoset P) {x y : P} {n : ℕ}
    (h : IsConstructible (orderComplex (Ioo x y)).toPreAbstractSimplicialComplex n) :
    Nonempty ((orderComplex (Ioo x y)).Realization ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  classical
  rcases n with _ | d
  · have : IsEmpty (Ioo x y) := ⟨fun p => notMem_bot
      (h.eq_bot_of_zero ▸ (orderComplex (Ioo x y)).singleton_mem p)⟩
    exact nonempty_homeomorph_sphere_of_isEmpty _
  suffices hS : PreAbstractSimplicialComplex.IsCombinatorialSphere
      (orderComplex (Ioo x y)).toPreAbstractSimplicialComplex d by
    obtain ⟨e⟩ := hS.nonempty_homeomorph_sphere (A := (⊤ : AbstractSimplicialComplex (Ioo x y)))
      (PreAbstractSimplicialComplex.le_top _)
    exact ⟨(Nerve.realizationHomeomorph _).trans e⟩
  -- the dimension is given by the grades of the ends
  have h1 := Order.isPure_orderComplex_Ioo x y
  obtain ⟨τ₀, hτ₀⟩ := exists_mem_of_ne_bot h.ne_bot
  obtain ⟨p, -⟩ := (mem_orderComplex_iff.1 hτ₀).1
  have h2 := grade_strictMono (𝕆 := ℕ) p.2.1
  have h3 := grade_strictMono (𝕆 := ℕ) p.2.2
  have hgrade : grade ℕ y = grade ℕ x + (d + 2) := by
    obtain ⟨τ, hτ, -, hc⟩ := h1.exists_coface hτ₀
    obtain ⟨τ', hτ', -, hc'⟩ := h.isPure.exists_coface hτ₀
    have h4 := h1.card_le hτ'
    have h5 := h.isPure.card_le hτ
    omega
  have hd : grade ℕ y - grade ℕ x - 2 = d := by omega
  rcases Nat.eq_zero_or_pos d with rfl | hpos
  · refine h.isCombinatorialSphere fun ρ _ hc => ?_
    obtain rfl := Finset.card_eq_zero.1 hc
    obtain ⟨a, b, hab, hoo⟩ := Order.isThinPoset_iff_exists_Ioo_eq_pair.1 hP x y
      (p.2.1.trans p.2.2).le hgrade
    let a' : Ioo x y := ⟨a, hoo ▸ mem_insert a {b}⟩
    let b' : Ioo x y := ⟨b, hoo ▸ mem_insert_of_mem a rfl⟩
    have hab' : a' ≠ b' := fun h => hab (congrArg Subtype.val h)
    refine Set.encard_eq_two.2 ⟨{a'}, {b'}, Finset.singleton_injective.ne hab', ?_⟩
    ext σ
    rw [PreAbstractSimplicialComplex.mem_incidentFacets_iff]
    constructor
    · rintro ⟨-, -, hc⟩
      obtain ⟨c, rfl⟩ := Finset.card_eq_one.1 hc
      rcases (hoo ▸ c.2 : c.1 ∈ ({a, b} : Set P)) with h | h
      · exact .inl (congrArg _ (Subtype.ext h))
      · exact .inr (congrArg _ (Subtype.ext h))
    · rintro (rfl | rfl)
      · exact ⟨(orderComplex _).singleton_mem _, Finset.empty_subset _, Finset.card_singleton _⟩
      · exact ⟨(orderComplex _).singleton_mem _, Finset.empty_subset _, Finset.card_singleton _⟩
  · have h6 := (AbstractSimplicialComplex.isClosedWeakPseudomanifold_def _ _).1
      (hP.isClosedWeakPseudomanifold_orderComplex_Ioo x y)
    rw [hd] at h6
    exact h.isCombinatorialSphere_of_isClosedWeakPseudomanifold hpos h6

/-- **Thin posets with a constructible order complex are face posets.** Let `P` be a finite graded
poset with least element `⊥` in which every interval of rank two has four elements, and suppose that
the order complex of `P ∖ {⊥}` is constructible of dimension `d`. Then this order complex has the
structure of a regular CW complex whose face poset is `P ∖ {⊥}`, and it is homotopy equivalent to a
wedge of finitely many spheres of dimension `d`. This is Theorem 12.6 (i) of A. Björner,
*Topological methods* (1995). -/
theorem exists_regular_sphereWedge_of_isThinPoset [OrderBot P] [Finite P]
    (hP : Order.IsThinPoset P) {d : ℕ}
    (h : IsConstructible (orderComplex (Ioi (⊥ : P))).toPreAbstractSimplicialComplex (d + 1)) :
    (∃ m, Nonempty ((orderComplex (Ioi (⊥ : P))).Realization ≃ₕ TopCat.sphereBouquet m d)) ∧
    ∃ _ : CWComplex (univ : Set (orderComplex (Ioi (⊥ : P))).Realization),
      CW.IsRegularCW (univ : Set (orderComplex (Ioi (⊥ : P))).Realization) ∧
      RelCWComplex.Finite (univ : Set (orderComplex (Ioi (⊥ : P))).Realization) ∧
      Nonempty (Ioi (⊥ : P) ≃o CW.FacePoset (orderComplex (Ioi (⊥ : P))).Realization) := by
  classical
  have := Fintype.ofFinite (Ioi (⊥ : P))
  have hs : HasSphericalLowerIntervals (Ioi (⊥ : P)) := fun q => by
    obtain ⟨m, hm⟩ := isConstructible_Iio h q
    obtain ⟨e⟩ := nonempty_homeomorph_sphere_Ioo hP
      (isConstructible_orderComplex_of_orderIso (lowerIsoIoo q) hm)
    exact ⟨m, ⟨(Nerve.orderComplexHomeomorphOfOrderIso (lowerIsoIoo q)).trans e⟩⟩
  obtain ⟨C, h1, h2, φ, -⟩ := exists_isRegularCW hs
  obtain ⟨-, ⟨e⟩⟩ := h.nonempty_homotopyEquiv_sphereBouquet
  exact ⟨⟨_, ⟨(Nerve.realizationHomeomorph _).toHomotopyEquiv.trans e⟩⟩, C, h1, h2, ⟨φ⟩⟩

/-- **Thin bounded posets with a constructible proper part are face posets of spheres.** Let `P` be
a finite graded poset with least and greatest element in which every interval of rank two has four
elements, and suppose that the order complex of the open interval from `⊥` to `⊤` is constructible
of dimension `d`. Then this order complex is homeomorphic to the sphere of dimension `d`, and it has
the structure of a regular CW complex whose face poset is the open interval. This is Theorem 12.6
(ii) of A. Björner, *Topological methods* (1995); see
`TopComb.CellPosets.exists_regular_sphere_of_isThinPoset` for the shellable case. -/
theorem exists_regular_sphere_of_isThinPoset [BoundedOrder P] [Finite P]
    (hP : Order.IsThinPoset P) {d : ℕ}
    (h : IsConstructible (orderComplex (Ioo (⊥ : P) ⊤)).toPreAbstractSimplicialComplex (d + 1)) :
    Nonempty ((orderComplex (Ioo (⊥ : P) ⊤)).Realization ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ∧
    ∃ _ : CWComplex (univ : Set (orderComplex (Ioo (⊥ : P) ⊤)).Realization),
      CW.IsRegularCW (univ : Set (orderComplex (Ioo (⊥ : P) ⊤)).Realization) ∧
      RelCWComplex.Finite (univ : Set (orderComplex (Ioo (⊥ : P) ⊤)).Realization) ∧
      Nonempty (Ioo (⊥ : P) ⊤ ≃o CW.FacePoset (orderComplex (Ioo (⊥ : P) ⊤)).Realization) := by
  classical
  have := Fintype.ofFinite (Ioo (⊥ : P) ⊤)
  have hs : HasSphericalLowerIntervals (Ioo (⊥ : P) ⊤) := fun q => by
    obtain ⟨m, hm⟩ := isConstructible_Iio h q
    obtain ⟨e⟩ := nonempty_homeomorph_sphere_Ioo hP
      (isConstructible_orderComplex_of_orderIso (lowerProperIso q) hm)
    exact ⟨m, ⟨(Nerve.orderComplexHomeomorphOfOrderIso (lowerProperIso q)).trans e⟩⟩
  obtain ⟨C, h1, h2, φ, -⟩ := exists_isRegularCW hs
  exact ⟨nonempty_homeomorph_sphere_Ioo hP h, C, h1, h2, ⟨φ⟩⟩

end Thin

end TopComb.ConstructibleComplexes
