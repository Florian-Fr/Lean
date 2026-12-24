module

public import TopComb.Homotopy.EuclideanRetract
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Neighborhood
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section

/-!
# Borsuk's homotopy extension theorem for compact polyhedra

Let `L` be a simplicial complex on a finite vertex type, so that its realization `|L|` is a
compact polyhedron, let `X` be a binormal space (`X` and `X × [0, 1]` are normal; for instance
`X` paracompact Hausdorff), and let `A ⊆ X` be closed. If two maps `φ₀ φ₁ : A → |L|` are
homotopic and `φ₁` extends to `X`, then `φ₀` extends to `X`, and the homotopy extends to a
homotopy between the extensions (`TopComb.HomotopyExtension.exists_homotopy_extension`,
`TopComb.HomotopyExtension.exists_extension_of_homotopic`).

The proof is the standard one for absolute neighborhood retracts.

* Compact polyhedra are Euclidean neighborhood retracts
  (`TopComb.IsEuclideanNeighborhoodRetract.realization`). `|L|` lies in the realization `Δ` of the
  full simplex on the vertices, the subcomplex `⊤`, as the closed set of points whose support is a
  face of `L`. `Δ` is a retract of the coordinate space `V → ℝ` (`toSimplex`, built from the
  coordinatewise positive part and a normalization), and the open simplicial neighborhood of `|L|`
  in `Δ` retracts onto `|L|` (`AbstractSimplicialComplex.openSimplicialNeighborhoodRetraction`).
* Let `Y` be a Euclidean neighborhood retract: `e : Y → ℝ^N` is an embedding and `r : U → Y`, with
  `U ⊇ e(Y)` open, satisfies `r ∘ e = id`. The map given by the homotopy on `A × [0, 1]` and by the
  extension of `φ₁` on `X × {1}`, composed with `e`, extends to `Ψ : X × [0, 1] → ℝ^N` by Tietze's
  theorem. The preimage of `U` contains a tube `W × [0, 1]` around `A × [0, 1]`; an Urysohn function
  `u` with `u = 1` on `A` and `u = 0` off `W` reparametrizes `Ψ` to
  `(t, x) ↦ Ψ(x, 1 - u(x) (1 - t))`, which takes values in `U`. Composed with `r` it is the homotopy
  sought
  (`exists_homotopy_extension_of_isEuclideanNeighborhoodRetract_of_normalSpace`).

Further forms for Euclidean neighborhood retracts are in
`TopComb.Homotopy.EuclideanRetractExtension`.

This is the step "a map homotopic to one that extends also extends" in the proof of Bredon,
*Introduction to Compact Transformation Groups*, Lemma II.9.1 (p. 104; the step is on p. 105),
where it is quoted from Borsuk's theorem for maps into absolute neighborhood retracts on binormal
spaces (E. H. Spanier, *Algebraic Topology*, p. 57).
-/

noncomputable section

open Set Topology unitInterval AbstractSimplicialComplex

namespace TopComb

namespace HomotopyExtension

/-! ### The full simplex as a retract of the coordinate space -/

section Simplex

variable {V : Type*} [Fintype V]

/-- **The coordinate retraction onto the standard simplex.** The coordinatewise positive part of
`y : V → ℝ`, raised uniformly when its sum is below `1`, and divided by the resulting sum. -/
def simplexRetract (y : V → ℝ) : V → ℝ := fun v =>
  (max (y v) 0 + max 0 (1 - ∑ w, max (y w) 0) / Fintype.card V) / max (∑ w, max (y w) 0) 1

/-- **Continuity of the simplex retraction.** -/
theorem continuous_simplexRetract : Continuous (simplexRetract (V := V)) := by
  refine continuous_pi fun v => Continuous.div (by fun_prop) (by fun_prop) fun y => ?_
  exact (lt_of_lt_of_le one_pos (le_max_right _ _)).ne'

/-- **The simplex retraction is nonnegative.** Every coordinate of `simplexRetract y` is
nonnegative. -/
theorem simplexRetract_nonneg (y : V → ℝ) (v : V) : 0 ≤ simplexRetract y v := by
  unfold simplexRetract
  refine div_nonneg (add_nonneg (le_max_right _ _) (div_nonneg (le_max_left _ _) ?_)) ?_
  · exact Nat.cast_nonneg _
  · exact le_trans zero_le_one (le_max_right _ _)

/-- **The simplex retraction lands in the simplex.** For nonempty `V`, the coordinates of
`simplexRetract y` sum to `1`. -/
theorem sum_simplexRetract [Nonempty V] (y : V → ℝ) : ∑ v, simplexRetract y v = 1 := by
  unfold simplexRetract
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hpos : (0 : ℝ) < max (∑ w, max (y w) 0) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_div_cancel₀ _ hcard, div_eq_one_iff_eq hpos.ne']
  rcases le_total (∑ w, max (y w) 0) 1 with h | h
  · rw [max_eq_right h, max_eq_right (by linarith)]
    ring
  · rw [max_eq_left h, max_eq_left (by linarith)]
    ring

/-- **The simplex retraction fixes the simplex.** A point with nonnegative coordinates summing to
`1` is fixed by `simplexRetract`. -/
theorem simplexRetract_eq_self {y : V → ℝ} (hy : ∀ v, 0 ≤ y v) (hs : ∑ v, y v = 1) :
    simplexRetract y = y := by
  have hpos : ∀ v, max (y v) 0 = y v := fun v => max_eq_left (hy v)
  funext v
  simp only [simplexRetract, hpos, hs, sub_self, max_self, zero_div, add_zero, div_one]

variable (V) in
/-- **The full simplex on `V`.** The realization of the complex `⊤` whose faces are all nonempty
finite sets of vertices. -/
abbrev FullSimplex := (⊤ : AbstractSimplicialComplex V).Realization

/-- **Points of the full simplex.** A finitely supported function with nonnegative values summing
to `1` is a point of the realization of `⊤`. -/
theorem mem_space_top_of_simplex {x : V →₀ ℝ} (hx : ∀ v, 0 ≤ x v) (hs : ∑ v, x v = 1) :
    x ∈ (standardGeometricComplex (⊤ : AbstractSimplicialComplex V)).space := by
  classical
  have hne : x.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    rintro rfl
    simp at hs
  refine mem_realization_iff.2 ⟨x.support, hne, ?_⟩
  rw [Finset.coe_image, mem_standardSimplex_iff]
  refine ⟨hx, ?_, subset_rfl⟩
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact hs

/-- **The retraction of `V → ℝ` onto the full simplex**, for nonempty finite `V`. -/
def toSimplex [Nonempty V] : C(V → ℝ, FullSimplex V) where
  toFun y := ⟨Finsupp.equivFunOnFinite.symm (simplexRetract y), mem_space_top_of_simplex
    (fun v => simplexRetract_nonneg y v) (sum_simplexRetract y)⟩
  continuous_toFun := by
    rw [((⊤ : AbstractSimplicialComplex V).isClosedEmbedding_realization_coe
      (Set.toFinite _)).isEmbedding.continuous_iff]
    refine (continuous_simplexRetract (V := V)).congr fun y => ?_
    funext v
    rfl

/-- **`toSimplex` is a retraction.** It fixes the coordinates of every point of the full simplex.
-/
theorem toSimplex_coe [Nonempty V] (p : FullSimplex V) : toSimplex (fun v => p.1 v) = p := by
  have hs : ∑ v, p.1 v = 1 := by
    rw [← Realization.sum_eq_one _ p, Finsupp.sum_fintype _ _ (fun _ => rfl)]
  apply Subtype.ext
  apply Finsupp.ext fun v => ?_
  change simplexRetract (fun v => p.1 v) v = p.1 v
  rw [simplexRetract_eq_self (fun v => Realization.nonneg _ p v) hs]

end Simplex

end HomotopyExtension

/-! ### Compact polyhedra as Euclidean neighborhood retracts -/

namespace IsEuclideanNeighborhoodRetract

variable {P : Type*} [TopologicalSpace P]

/-- **Neighborhood retracts in finite-dimensional real normed spaces.** If `P` embeds in a
finite-dimensional real normed space `E` by `e`, and a map `r : E → P`, continuous on an open
`U ⊇ e(P)`, satisfies `r ∘ e = id`, then `P` is a Euclidean neighborhood retract. -/
theorem of_isEmbedding {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {e : P → E} {U : Set E} {r : E → P} (he : IsEmbedding e)
    (hU : IsOpen U) (heU : range e ⊆ U) (hr : ContinuousOn r U) (hre : ∀ p, r (e p) = p) :
    IsEuclideanNeighborhoodRetract P := by
  let T := (toEuclidean : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))).toHomeomorph
  refine ⟨_, T ∘ e, T.symm ⁻¹' U, r ∘ T.symm, T.isEmbedding.comp he,
    hU.preimage T.symm.continuous, ?_, hr.comp T.symm.continuous.continuousOn
      (mapsTo_preimage _ _), fun p => ?_⟩
  · rintro _ ⟨p, rfl⟩
    change T.symm (T (e p)) ∈ U
    rw [Homeomorph.symm_apply_apply]
    exact heU (mem_range_self p)
  · change r (T.symm (T (e p))) = p
    rw [Homeomorph.symm_apply_apply, hre]

/-- **Compact polyhedra are Euclidean neighborhood retracts.** The realization of a simplicial
complex on a finite nonempty vertex type is a Euclidean neighborhood retract. -/
theorem realization {V : Type*} [Finite V] [Nonempty V] (L : AbstractSimplicialComplex V) :
    IsEuclideanNeighborhoodRetract L.Realization := by
  classical
  let := Fintype.ofFinite V
  let T : AbstractSimplicialComplex V := ⊤
  have hLT : L ≤ T := le_top
  let i : L.Realization → T.Realization := realizationMap hLT
  let S : Set T.Realization := {y | y.1.support ∈ L.toPreAbstractSimplicialComplex}
  have hrange : range i = S := by
    ext y
    exact mem_range_realizationMap hLT y
  have hiS : ∀ p, i p ∈ S := fun p => hrange ▸ mem_range_self p
  let j : S ≃ₜ L.Realization :=
    ((isClosedEmbedding_realizationMap hLT).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr hrange)).symm
  have hj : ∀ p, j ⟨i p, hiS p⟩ = p := fun p => by
    rw [Homeomorph.symm_apply_eq]
    rfl
  let Nb := T.openSimplicialNeighborhood L.toPreAbstractSimplicialComplex
  have hSN : S ⊆ Nb := T.setOf_support_mem_subset_openSimplicialNeighborhood _
  let ρ := T.openSimplicialNeighborhoodRetraction L.toPreAbstractSimplicialComplex
  have hρ : ∀ y (hy : y ∈ S), ρ ⟨y, hSN hy⟩ = ⟨y, hy⟩ := fun y hy =>
    T.openSimplicialNeighborhoodRetraction_inclusion _ ⟨y, hy⟩
  let s : C(V → ℝ, T.Realization) := HomotopyExtension.toSimplex
  have hs : ∀ p : L.Realization, s (fun v => p.1 v) = i p := fun p => by
    have := HomotopyExtension.toSimplex_coe (i p)
    rwa [realizationMap_val] at this
  let r : (V → ℝ) → L.Realization := fun y =>
    if h : s y ∈ Nb then j (ρ ⟨s y, h⟩) else L.vertex (Classical.arbitrary V)
  refine of_isEmbedding (E := V → ℝ) (e := fun p => (p.1 : V → ℝ)) (U := s ⁻¹' Nb) (r := r)
    (L.isClosedEmbedding_realization_coe (Set.toFinite _)).isEmbedding
    ((T.isOpen_openSimplicialNeighborhood _).preimage s.continuous) ?_ ?_ fun p => ?_
  · rintro _ ⟨p, rfl⟩
    change s (fun v => p.1 v) ∈ Nb
    rw [hs]
    exact hSN (hiS p)
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (s ⁻¹' Nb).domRestrict r = fun y : s ⁻¹' Nb => j (ρ ⟨s y, y.2⟩) :=
      funext fun y => dite_eq_left y.2
    rw [this]
    fun_prop
  · have h : s (fun v => p.1 v) ∈ Nb := by
      rw [hs]
      exact hSN (hiS p)
    change (if h : s (fun v => p.1 v) ∈ Nb then j (ρ ⟨s _, h⟩) else _) = p
    rw [dite_eq_left h]
    have hρ' : (⟨s (fun v => p.1 v), h⟩ : Nb) = ⟨i p, hSN (hiS p)⟩ := Subtype.ext (hs p)
    rw [hρ', hρ _ (hiS p), hj]

end IsEuclideanNeighborhoodRetract

namespace HomotopyExtension

/-! ### Borsuk's homotopy extension theorem -/

variable {V : Type*} [Finite V] {X : Type*} [TopologicalSpace X] {A : Set X}

/-- **A cutoff in a tube around `A × [0, 1]`.** Let `X` be normal, `A ⊆ X` closed,
`Ψ : X × [0, 1] → Z` a map and `U ⊆ Z` open with `Ψ(a, t) ∈ U` for `a ∈ A` and `Ψ(x, 1) ∈ U` for
every `x`. Then there is a map `τ : X × [0, 1] → [0, 1]` with `τ(a, t) = t` for `a ∈ A`,
`τ(x, 1) = 1` and `Ψ(x, τ(x, t)) ∈ U` for all `x` and `t`: the preimage of `U` contains a tube
`W × [0, 1]` around `A × [0, 1]`, and `τ(x, t) = 1 − u(x)(1 − t)` for an Urysohn function `u`
that is `1` on `A` and `0` off `W`. -/
theorem exists_tube_cutoff [NormalSpace X] {Z : Type*} [TopologicalSpace Z] (hA : IsClosed A)
    (Ψ : C(X × I, Z)) {U : Set Z} (hU : IsOpen U) (hΨA : ∀ a ∈ A, ∀ t, Ψ (a, t) ∈ U)
    (hΨ₁ : ∀ x, Ψ (x, 1) ∈ U) :
    ∃ τ : C(X × I, I), (∀ a ∈ A, ∀ t, τ (a, t) = t) ∧ (∀ x, τ (x, 1) = 1) ∧
      ∀ x t, Ψ (x, τ (x, t)) ∈ U := by
  let W := {x : X | ∀ t : I, (x, t) ∈ Ψ ⁻¹' U}
  have hW : IsClosed Wᶜ := by
    have : Wᶜ = Prod.fst '' (Ψ ⁻¹' U)ᶜ := by
      ext x
      constructor
      · intro hx
        obtain ⟨t, ht⟩ := not_forall.1 hx
        exact ⟨(x, t), ht, rfl⟩
      · rintro ⟨⟨y, t⟩, ht, rfl⟩ hx
        exact ht (hx t)
    rw [this]
    exact isClosedMap_fst_of_compactSpace _ (hU.preimage Ψ.continuous).isClosed_compl
  have hAW : A ⊆ W := fun a ha t => hΨA a ha t
  obtain ⟨u, hu₀, hu₁, hu⟩ :=
    exists_continuous_zero_one_of_isClosed hW hA (disjoint_compl_left_iff_subset.2 hAW)
  have hmem : ∀ p : X × I, 1 - u p.1 * (1 - p.2) ∈ I := fun p => by
    have h1 := hu p.1
    have h2 := p.2.2
    constructor
    · nlinarith [h1.1, h1.2, h2.1, h2.2]
    · nlinarith [h1.1, h1.2, h2.1, h2.2]
  let τ : C(X × I, I) := ⟨fun p => ⟨1 - u p.1 * (1 - p.2), hmem p⟩, by fun_prop⟩
  refine ⟨τ, fun a ha t => ?_, fun x => ?_, fun x t => ?_⟩
  · apply Subtype.ext
    change 1 - u a * (1 - (t : ℝ)) = t
    rw [hu₁ ha]
    simp
  · apply Subtype.ext
    change 1 - u x * (1 - ((1 : I) : ℝ)) = 1
    simp
  · by_cases hx : x ∈ W
    · exact hx _
    · have : τ (x, t) = 1 := by
        apply Subtype.ext
        change 1 - u x * (1 - (t : ℝ)) = 1
        rw [hu₀ hx]
        simp
      rw [this]
      exact hΨ₁ x

section EuclideanRetract

variable {X : Type*} [TopologicalSpace X] {A : Set X} {Y : Type*} [TopologicalSpace Y]

/-- **Borsuk's homotopy extension theorem for Euclidean neighborhood retracts**, for binormal
spaces. Let `Y` be a Euclidean neighborhood retract, `X` a space such that `X` and `X × [0, 1]`
are normal, and `A ⊆ X` closed. A homotopy `H` between maps `φ₀ φ₁ : A → Y` such that `φ₁`
extends to a map `F₁ : X → Y` extends to a homotopy between a map `F₀ : X → Y` and `F₁`; in
particular `F₀` extends `φ₀`. -/
theorem exists_homotopy_extension_of_isEuclideanNeighborhoodRetract_of_normalSpace [NormalSpace X]
    [NormalSpace (X × I)] (hY : IsEuclideanNeighborhoodRetract Y) (hA : IsClosed A)
    {φ₀ φ₁ : C(A, Y)} (H : φ₀.Homotopy φ₁) (F₁ : C(X, Y)) (hF₁ : ∀ a : A, F₁ a = φ₁ a) :
    ∃ (F₀ : C(X, Y)) (G : F₀.Homotopy F₁), ∀ (t : I) (a : A), G (t, (a : X)) = H (t, a) := by
  classical
  obtain ⟨N, e, U, r, he, hU, heU, hr, hre⟩ := hY
  have hec := he.continuous
  -- The map on `A × I ∪ X × {1}` and its extension `Ψ` to `X × I`.
  have hZ₁ : IsClosed (A ×ˢ (univ : Set I)) := hA.prod isClosed_univ
  have hZ₂ : IsClosed ((univ : Set X) ×ˢ ({1} : Set I)) := isClosed_univ.prod isClosed_singleton
  let g : X × I → EuclideanSpace ℝ (Fin N) := fun p =>
    if hp : p.1 ∈ A then e (H (p.2, ⟨p.1, hp⟩)) else e (F₁ p.1)
  have hg₁ : ContinuousOn g (A ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (A ×ˢ (univ : Set I)).domRestrict g = fun p => e (H (p.1.2, ⟨p.1.1, p.2.1⟩)) := by
      funext p
      exact dite_eq_left p.2.1
    rw [this]
    fun_prop
  have hg₂ : ContinuousOn g (univ ×ˢ {1}) := by
    refine (show Continuous fun p : X × I => e (F₁ p.1) by fun_prop).continuousOn.congr ?_
    rintro ⟨x, t⟩ ⟨-, ht⟩
    rw [mem_singleton_iff] at ht
    subst ht
    by_cases hx : x ∈ A
    · simp only [g, dite_eq_left hx, ContinuousMap.Homotopy.apply_one, ← hF₁]
    · simp only [g, dite_eq_right hx]
  have hg := hg₁.union_of_isClosed hg₂ hZ₁ hZ₂
  obtain ⟨Ψ, hΨ⟩ := ContinuousMap.exists_restrict_eq (hZ₁.union hZ₂) ⟨_, hg.domRestrict⟩
  have hΨZ : ∀ p ∈ A ×ˢ (univ : Set I) ∪ univ ×ˢ {1}, Ψ p = g p := fun p hp =>
    DFunLike.congr_fun hΨ ⟨p, hp⟩
  have hΨA : ∀ (a : A) (t : I), Ψ ((a : X), t) = e (H (t, a)) := by
    intro a t
    rw [hΨZ _ (Or.inl ⟨a.2, mem_univ _⟩)]
    exact dite_eq_left a.2
  have hΨ₁ : ∀ x, Ψ (x, 1) = e (F₁ x) := by
    intro x
    rw [hΨZ _ (Or.inr ⟨mem_univ _, mem_singleton _⟩)]
    by_cases hx : x ∈ A
    · simp only [g, dite_eq_left hx, ContinuousMap.Homotopy.apply_one, ← hF₁]
    · exact dite_eq_right hx
  -- A tube `W × I` around `A × I` inside `Ψ⁻¹(U)`, and an Urysohn function.
  obtain ⟨τ, hτA, hτ₁, hτU⟩ := HomotopyExtension.exists_tube_cutoff hA Ψ hU
    (fun a ha t => by rw [hΨA ⟨a, ha⟩ t]; exact heU (mem_range_self _))
    (fun x => by rw [hΨ₁]; exact heU (mem_range_self _))
  have hΘ : ∀ p : I × X, Ψ (p.2, τ (p.2, p.1)) ∈ U := fun p => hτU p.2 p.1
  -- The homotopy.
  let K : C(I × X, Y) := ⟨fun p => r (Ψ (p.2, τ (p.2, p.1))),
    hr.comp_continuous (by fun_prop) hΘ⟩
  have hK : ∀ p : I × X, ∀ q : Y, Ψ (p.2, τ (p.2, p.1)) = e q → K p = q := by
    intro p q hq
    change r (Ψ (p.2, τ (p.2, p.1))) = q
    rw [hq, hre]
  have hK₁ : ∀ x, K (1, x) = F₁ x := fun x => hK _ _ (by
    change Ψ (x, τ (x, 1)) = _
    rw [hτ₁, hΨ₁])
  refine ⟨K.comp ⟨fun x => (0, x), by fun_prop⟩,
    { toContinuousMap := K, map_zero_left := fun _ => rfl, map_one_left := hK₁ }, ?_⟩
  intro t a
  refine hK _ _ ?_
  change Ψ ((a : X), τ (a, t)) = _
  rw [hτA _ a.2, hΨA]

end EuclideanRetract

/-- **Borsuk's homotopy extension theorem for compact polyhedra**, for binormal spaces. Let `L` be
a simplicial complex on a finite vertex type, `X` a space such that `X` and `X × [0, 1]` are
normal, and `A ⊆ X` closed. A homotopy `H` between maps `φ₀ φ₁ : A → |L|` such that `φ₁`
extends to a map `F₁ : X → |L|` extends to a homotopy between a map `F₀ : X → |L|` and `F₁`; in
particular `F₀` extends `φ₀`. -/
theorem exists_homotopy_extension_of_normalSpace [NormalSpace X] [NormalSpace (X × I)]
    (L : AbstractSimplicialComplex V) (hA : IsClosed A) {φ₀ φ₁ : C(A, L.Realization)}
    (H : φ₀.Homotopy φ₁) (F₁ : C(X, L.Realization)) (hF₁ : ∀ a : A, F₁ a = φ₁ a) :
    ∃ (F₀ : C(X, L.Realization)) (G : F₀.Homotopy F₁),
      ∀ (t : I) (a : A), G (t, (a : X)) = H (t, a) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have : IsEmpty X := ⟨fun x => by
      obtain ⟨v, -⟩ := L.isRelLowerSet_faces.prop_of_mem (support_mem L (F₁ x))
      exact isEmptyElim v⟩
    exact ⟨F₁, ContinuousMap.Homotopy.refl F₁, fun _ a => isEmptyElim (a : X)⟩
  exact exists_homotopy_extension_of_isEuclideanNeighborhoodRetract_of_normalSpace (.realization L)
    hA H F₁ hF₁

/-- **Borsuk's homotopy extension theorem for compact polyhedra.** Let `L` be a simplicial complex
on a finite vertex type, `X` paracompact Hausdorff and `A ⊆ X` closed. A homotopy `H` between
maps `φ₀ φ₁ : A → |L|` such that `φ₁` extends to `F₁ : X → |L|` extends to a homotopy between
a map `F₀ : X → |L|` and `F₁`. -/
theorem exists_homotopy_extension [ParacompactSpace X] [T2Space X]
    (L : AbstractSimplicialComplex V) (hA : IsClosed A) {φ₀ φ₁ : C(A, L.Realization)}
    (H : φ₀.Homotopy φ₁) (F₁ : C(X, L.Realization)) (hF₁ : ∀ a : A, F₁ a = φ₁ a) :
    ∃ (F₀ : C(X, L.Realization)) (G : F₀.Homotopy F₁),
      ∀ (t : I) (a : A), G (t, (a : X)) = H (t, a) :=
  exists_homotopy_extension_of_normalSpace L hA H F₁ hF₁

/-- **A map homotopic to one that extends also extends** (Borsuk), for maps into a compact
polyhedron `|L|` on a closed subset `A` of a paracompact Hausdorff space `X`. This is the step
quoted in the proof of Bredon, *Introduction to Compact Transformation Groups*, Lemma II.9.1
(p. 104). -/
theorem exists_extension_of_homotopic [ParacompactSpace X] [T2Space X]
    (L : AbstractSimplicialComplex V) (hA : IsClosed A) {φ₀ φ₁ : C(A, L.Realization)}
    (hφ : φ₀.Homotopic φ₁) (h₁ : ∃ F₁ : C(X, L.Realization), ∀ a : A, F₁ a = φ₁ a) :
    ∃ F₀ : C(X, L.Realization), ∀ a : A, F₀ a = φ₀ a := by
  obtain ⟨F₁, hF₁⟩ := h₁
  obtain ⟨F₀, G, hG⟩ := exists_homotopy_extension L hA hφ.some F₁ hF₁
  refine ⟨F₀, fun a => ?_⟩
  rw [← G.apply_zero, hG, ContinuousMap.Homotopy.apply_zero]

/-- **Borsuk's extension property for spaces homeomorphic to compact polyhedra.** If `Y` is
homeomorphic to the realization of a simplicial complex on a finite vertex type, `X` is
paracompact Hausdorff and `A ⊆ X` is closed, a map `A → Y` homotopic to a map that extends to
`X` also extends to `X`. -/
theorem exists_extension_of_homotopic_of_homeomorph [ParacompactSpace X] [T2Space X]
    {Y : Type*} [TopologicalSpace Y] (L : AbstractSimplicialComplex V) (e : L.Realization ≃ₜ Y)
    (hA : IsClosed A) {φ₀ φ₁ : C(A, Y)} (hφ : φ₀.Homotopic φ₁)
    (h₁ : ∃ F₁ : C(X, Y), ∀ a : A, F₁ a = φ₁ a) :
    ∃ F₀ : C(X, Y), ∀ a : A, F₀ a = φ₀ a := by
  obtain ⟨F₁, hF₁⟩ := h₁
  let E : C(Y, L.Realization) := e.symm
  obtain ⟨F₀, hF₀⟩ := exists_extension_of_homotopic L hA
    (ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl E) hφ) ⟨E.comp F₁, fun a => by
      simp only [ContinuousMap.comp_apply, hF₁]⟩
  refine ⟨(e : C(L.Realization, Y)).comp F₀, fun a => ?_⟩
  simp only [ContinuousMap.comp_apply, hF₀, ContinuousMap.coe_ofClass, E,
    Homeomorph.apply_symm_apply]

end HomotopyExtension

end TopComb
