module

public import TopComb.Evasive.TwoRowComplexes
public import TopComb.Polytope.Pebbles
public import TopComb.Polytopes.SimpleForms
public import TopComb.Polytopes.TransportationPolytopes

/-!
# Simplicial polytopes that are not weakly vertex-decomposable

The boundary complex of a simplicial polytope that is polar to a transportation polytope with two
rows, `p + q + 1` columns of sum `2`, and row sums `2q + 1` and `2p + 1`, is the complex
`twoRowComplex` of the sets of entries that vanish simultaneously at some point. For `p, q ≥ 2` it
is not weakly vertex-decomposable. For `p = q = m` and for `p = m`, `q = m - 1` these are the
examples of J. A. De Loera and S. Klee in the dimensions `2m` and `2m - 1`.

* `TopComb.Polytopes.exists_boundaryComplex_eq_map_twoRowComplex`: the boundary complex.
* `TopComb.Polytopes.polar_transportationPolytope_two`: the theorem for all `p, q ≥ 2`.
* `TopComb.Polytopes.polar_transportationPolytope_even`,
  `TopComb.Polytopes.polar_transportationPolytope_odd`: Theorems 3.1 and 3.2 of arXiv:1203.1676.
* `TopComb.Polytopes.exists_isSimplicial_not_isWeaklyVertexDecomposable`: examples in every
  dimension `d ≥ 4`.

A polytope is polar to a transportation polytope `P` if its face lattice is isomorphic to the
opposite of the face lattice of `P` (`IsCombinatoriallyPolar`); such a polytope exists in the space
`ℝ^d` with `d = dim P`, and all of them have the same boundary complex up to a relabeling.

## References

* J. A. De Loera, S. Klee, *Not all simplicial polytopes are weakly vertex-decomposable*,
  arXiv:1203.1676.
-/

@[expose] public section

open Set Convex OrderDual TopComb.Polytope

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Δ : Set E}
  {p q : ℕ}

open Classical in
/-- **The boundary complex of a polar polytope**: the vertices of a polytope `Δ` that is polar to
the transportation polytope correspond to the entries `X i j`, and a set of vertices lies in a
proper face of `Δ` if and only if the entries vanish at a common point. -/
theorem exists_boundaryComplex_eq_map_twoRowComplex (hp : 1 ≤ p) (hq : 1 ≤ q) (hΔ : IsPolytope Δ)
    (h : IsCombinatoriallyPolar
      (transportationPolytope (oddRowSums p q) fun _ : Fin (p + q + 1) => 2) Δ) :
    ∃ v : Fin 2 × Fin (p + q + 1) → E, Function.Injective v ∧ range v = Δ.extremePoints ℝ ∧
      boundaryComplex Δ = (twoRowComplex (p + q + 1) ![p, q]).map v := by
  set P := transportationPolytope (oddRowSums p q) fun _ : Fin (p + q + 1) => (2 : ℝ) with hPdef
  have hP : IsPolytope P := isPolytope_transportationPolytope _ _
  have hdP : affineDim P = p + q := affineDim_transportationPolytope_two p q
  obtain ⟨hinj, hfac⟩ := facets_transportationPolytope_two hp hq
  obtain ⟨e⟩ := h
  -- the facet of an entry, as an element of the face lattice
  have hF : ∀ s : Fin 2 × Fin (p + q + 1), IsFacet P {X ∈ P | X s.1 s.2 = 0} := fun s => by
    have : {X ∈ P | X s.1 s.2 = 0} ∈ {H | IsFacet P H} := hfac ▸ mem_range_self s
    exact this
  let F : Fin 2 × Fin (p + q + 1) → FaceLattice P := fun s => ⟨_, (hF s).1⟩
  have hFmem : ∀ s X, X ∈ (F s).1 ↔ X ∈ P ∧ X s.1 s.2 = 0 := fun s X => Iff.rfl
  have hatom : ∀ s, ∃ v ∈ Δ.extremePoints ℝ, (ofDual (e (F s))).1 = {v} := fun s => by
    refine (isAtom_iff hΔ).1 ?_
    rw [← isCoatom_dual_iff_isAtom, toDual_ofDual, e.isCoatom_iff]
    exact (hF s).isCoatom hP
  choose v hv hev using hatom
  have hvinj : Function.Injective v := fun s t hst => by
    have h1 : ofDual (e (F s)) = ofDual (e (F t)) := Subtype.ext (by rw [hev, hev, hst])
    exact hinj (congrArg Subtype.val (e.injective (ofDual.injective h1)))
  -- a face `G` of `Δ` contains the vertex of `s` if and only if the face of `P` lies in the facet
  have hle : ∀ (G : FaceLattice P) s, v s ∈ (ofDual (e G)).1 ↔ G ≤ F s := fun G s => by
    rw [← e.le_iff_le, ← ofDual_le_ofDual]
    change _ ↔ (ofDual (e (F s))).1 ⊆ (ofDual (e G)).1
    rw [hev, singleton_subset_iff]
  have hrange : range v = Δ.extremePoints ℝ := by
    refine Subset.antisymm (range_subset_iff.2 hv) fun w hw => ?_
    let W : FaceLattice Δ := ⟨{w}, (isFace_singleton_iff hΔ).2 hw⟩
    have h1 : IsCoatom (e.symm (toDual W)) := by
      rw [e.symm.isCoatom_iff, isCoatom_dual_iff_isAtom]
      exact (isAtom_iff hΔ).2 ⟨w, hw, rfl⟩
    have h2 : (e.symm (toDual W)).1 ∈ {H | IsFacet P H} :=
      (isCoatom_iff_isFacet hP (by omega)).1 h1
    rw [hfac] at h2
    obtain ⟨s, hs⟩ := h2
    refine ⟨s, ?_⟩
    have h3 : v s ∈ (ofDual (e (e.symm (toDual W)))).1 :=
      (hle _ s).2 (show (e.symm (toDual W)).1 ⊆ _ from hs.ge)
    rw [e.apply_symm_apply] at h3
    exact h3
  refine ⟨v, hvinj, hrange, SetLike.ext fun τ => ?_⟩
  rw [mem_boundaryComplex, PreAbstractSimplicialComplex.mem_map_iff]
  constructor
  · rintro ⟨hne, hτ, G, hG, hGΔ, hτG⟩
    rw [← hrange, ← image_univ] at hτ
    obtain ⟨S, -, rfl⟩ := Finset.subset_set_image_iff.1 hτ
    refine ⟨S, ⟨Finset.image_nonempty.1 hne, ?_⟩, rfl⟩
    refine (exists_mem_transportationPolytope_two_iff S).1 ?_
    let G' : FaceLattice Δ := ⟨G, hG⟩
    have h1 : e.symm (toDual G') ≠ ⊥ := fun h => by
      rw [map_eq_bot_iff e.symm] at h
      exact hGΔ (congrArg (fun K => (ofDual K).1) h)
    obtain ⟨X, hX⟩ := FaceLattice.ne_bot_iff.1 h1
    have h2 : ∀ s ∈ S, X ∈ (F s).1 := fun s hs => by
      refine (hle (e.symm (toDual G')) s).1 ?_ hX
      rw [e.apply_symm_apply]
      exact hτG (Finset.mem_coe.2 (Finset.mem_image_of_mem v hs))
    obtain ⟨s, hs⟩ := Finset.image_nonempty.1 hne
    exact ⟨X, (h2 s hs).1, fun s hs => (h2 s hs).2⟩
  · rintro ⟨S, ⟨hne, hS⟩, rfl⟩
    obtain ⟨X, hX, hXS⟩ := (exists_mem_transportationPolytope_two_iff S).2 hS
    let G : FaceLattice P := ⟨minimalFace P X, isFace_minimalFace hP hX⟩
    refine ⟨hne.image v, ?_, (ofDual (e G)).1, (ofDual (e G)).2, fun h => ?_, ?_⟩
    · rw [← hrange, Finset.coe_image]
      exact image_subset_range _ _
    · have h1 : e G = ⊥ := ofDual.injective (Subtype.ext h)
      rw [map_eq_bot_iff e] at h1
      exact (FaceLattice.ne_bot_iff.2 ⟨X, mem_minimalFace P X⟩) h1
    · rw [Finset.coe_image, image_subset_iff]
      intro s hs
      exact (hle G s).2 (minimalFace_subset (F s).2 ⟨hX, hXS s hs⟩)

/-- **Polars of transportation polytopes that are not weakly vertex-decomposable**: for `p, q ≥ 2`
let `Δ` be a polytope that is polar to the transportation polytope with the row sums `2q + 1` and
`2p + 1` and with `p + q + 1` columns of sum `2`. Then `Δ` is a simplicial polytope of dimension
`p + q`, and its boundary complex is not weakly vertex-decomposable. -/
theorem polar_transportationPolytope_two (hp : 2 ≤ p) (hq : 2 ≤ q) (hΔ : IsPolytope Δ)
    (h : IsCombinatoriallyPolar
      (transportationPolytope (oddRowSums p q) fun _ : Fin (p + q + 1) => 2) Δ) :
    affineDim Δ = p + q ∧ IsSimplicial Δ ∧ ¬ IsWeaklyVertexDecomposable (boundaryComplex Δ) := by
  classical
  have hd : affineDim Δ = p + q := by
    rw [← h.affineDim_eq (isPolytope_transportationPolytope _ _) hΔ,
      affineDim_transportationPolytope_two]
  obtain ⟨v, hv, hrange, hK⟩ :=
    exists_boundaryComplex_eq_map_twoRowComplex (by omega) (by omega) hΔ h
  refine ⟨hd, ((isSimplicial_tfae hΔ).out 1 4).2 fun H hH => ?_, ?_⟩
  · have hHp := hΔ.of_isFace hH.1
    have hlt := affineDim_lt_ncard_extremePoints hHp hH.2.1
    refine le_antisymm ?_ ?_
    · have hfin := hHp.extremePoints_finite
      have hne : (H.extremePoints ℝ).Nonempty := nonempty_of_ncard_ne_zero (by omega)
      have h1 : hfin.toFinset ∈ boundaryComplex Δ := by
        refine ⟨hfin.toFinset_nonempty.2 hne, ?_, H, hH.1, hH.2.2.1, ?_⟩
        · rw [hfin.coe_toFinset, hH.1.extremePoints_eq]
          exact inter_subset_left
        · rw [hfin.coe_toFinset]
          exact extremePoints_subset
      rw [hK] at h1
      obtain ⟨S, hS, hS'⟩ := PreAbstractSimplicialComplex.mem_map_iff.1 h1
      rw [ncard_eq_toFinset_card _ hfin, ← hS', Finset.card_image_of_injective _ hv, hd]
      exact card_le_of_mem_twoRowComplex hS
    · have h2 := hH.2.2.2
      omega
  · rw [hK, isWeaklyVertexDecomposable_map_iff hv]
    exact not_isWeaklyVertexDecomposable_twoRowComplex
      (fun i => by fin_cases i <;> assumption) rfl

/-- **Even dimensions** (J. A. De Loera and S. Klee, *Not all simplicial polytopes are weakly
vertex-decomposable*, arXiv:1203.1676, Theorem 3.1): a polytope `Δ` that is polar to the
`2 × (2m + 1)` transportation polytope with the margins `(2m + 1, 2m + 1)` and `(2, …, 2)` is a
simplicial polytope of dimension `2m`, and it is not weakly vertex-decomposable. The paper assumes
`m ≥ 3`; the proof works for `m = 2` as well. -/
theorem polar_transportationPolytope_even {m : ℕ} (hm : 2 ≤ m) (hΔ : IsPolytope Δ)
    (h : IsCombinatoriallyPolar (transportationPolytope ![2 * (m : ℝ) + 1, 2 * (m : ℝ) + 1]
      fun _ : Fin (2 * m + 1) => 2) Δ) :
    affineDim Δ = 2 * m ∧ IsSimplicial Δ ∧ ¬ IsWeaklyVertexDecomposable (boundaryComplex Δ) := by
  have hn : 2 * m = m + m := two_mul m
  rw [hn] at h ⊢
  exact polar_transportationPolytope_two hm hm hΔ h

/-- **Odd dimensions** (J. A. De Loera and S. Klee, *Not all simplicial polytopes are weakly
vertex-decomposable*, arXiv:1203.1676, Theorem 3.2): for `m ≥ 3`, a polytope `Δ` that is polar to
the `2 × 2m` transportation polytope with the margins `(2m - 1, 2m + 1)` and `(2, …, 2)` is a
simplicial polytope of dimension `2m - 1`, and it is not weakly vertex-decomposable. -/
theorem polar_transportationPolytope_odd {m : ℕ} (hm : 3 ≤ m) (hΔ : IsPolytope Δ)
    (h : IsCombinatoriallyPolar (transportationPolytope ![2 * (m : ℝ) - 1, 2 * (m : ℝ) + 1]
      fun _ : Fin (2 * m) => 2) Δ) :
    affineDim Δ = 2 * m - 1 ∧ IsSimplicial Δ ∧
      ¬ IsWeaklyVertexDecomposable (boundaryComplex Δ) := by
  obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
  have hn : 2 * (q + 1) = q + 1 + q + 1 := by ring
  have ha : (![2 * ((q + 1 : ℕ) : ℝ) - 1, 2 * ((q + 1 : ℕ) : ℝ) + 1] : Fin 2 → ℝ) =
      oddRowSums (q + 1) q := by
    rw [oddRowSums]
    congr 1
    push_cast
    ring
  rw [ha, hn] at h
  rw [hn]
  exact polar_transportationPolytope_two (by omega) (by omega) hΔ h

/-- The polytope `Δ` of `polar_transportationPolytope_two` exists in `ℝ^(p + q)`. -/
theorem exists_polar_transportationPolytope_two (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ∃ Δ : Set (EuclideanSpace ℝ (Fin (p + q))), IsPolytope Δ ∧ affineDim Δ = p + q ∧
      IsCombinatoriallyPolar
        (transportationPolytope (oddRowSums p q) fun _ : Fin (p + q + 1) => 2) Δ ∧
      IsSimplicial Δ ∧ ¬ IsWeaklyVertexDecomposable (boundaryComplex Δ) := by
  have hdim := affineDim_transportationPolytope_two p q
  have hne : (transportationPolytope (oddRowSums p q) fun _ : Fin (p + q + 1) => 2).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    rw [h, affineDim_empty] at hdim
    omega
  have hex := exists_isCombinatoriallyPolar (isPolytope_transportationPolytope _ _) hne
  rw [hdim] at hex
  obtain ⟨Δ, hΔ, -, hd, h⟩ := hex
  exact ⟨Δ, hΔ, hd, h, (polar_transportationPolytope_two hp hq hΔ h).2⟩

/-- **Simplicial polytopes that are not weakly vertex-decomposable** exist in every dimension
`d ≥ 4` (J. A. De Loera and S. Klee, arXiv:1203.1676, for `d ≥ 5`). -/
theorem exists_isSimplicial_not_isWeaklyVertexDecomposable {d : ℕ} (hd : 4 ≤ d) :
    ∃ Δ : Set (EuclideanSpace ℝ (Fin d)), IsPolytope Δ ∧ affineDim Δ = d ∧ IsSimplicial Δ ∧
      ¬ IsWeaklyVertexDecomposable (boundaryComplex Δ) := by
  obtain ⟨p, q, hp, hq, rfl⟩ : ∃ p q, 2 ≤ p ∧ 2 ≤ q ∧ d = p + q :=
    ⟨d - d / 2, d / 2, by omega, by omega, by omega⟩
  obtain ⟨Δ, hΔ, hd, -, h⟩ := exists_polar_transportationPolytope_two hp hq
  exact ⟨Δ, hΔ, hd, h⟩

end TopComb.Polytopes
