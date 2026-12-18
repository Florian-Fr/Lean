module

public import TopComb.Homotopy.EuclideanRetract
public import TopComb.Homotopy.BorsukExtension
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

/-!
# Borsuk's homotopy extension theorem for Euclidean neighborhood retracts

`TopComb.IsEuclideanNeighborhoodRetract` asks for an embedding `e : P → ℝ^N`, an open `U ⊇ e(P)`
and a map `r : U → P` with `r ∘ e = id`. This file proves:

* basic properties: Euclidean neighborhood retracts are nonempty, the property is invariant under
  homeomorphisms, any finite-dimensional real normed space may replace `ℝ^N`
  (`TopComb.IsEuclideanNeighborhoodRetract.of_isEmbedding`), and for compact `P` the open set may
  be taken to be a metric thickening of `e(P)`
  (`TopComb.IsEuclideanNeighborhoodRetract.exists_thickening`);
* compact polyhedra are Euclidean neighborhood retracts
  (`TopComb.IsEuclideanNeighborhoodRetract.realization`): the barycentric coordinates embed `|L|`
  in `V → ℝ`, the coordinate space retracts onto the full simplex
  (`TopComb.HomotopyExtension.toSimplex`), and the open simplicial neighborhood of `|L|` in the
  full simplex retracts onto `|L|`
  (`AbstractSimplicialComplex.openSimplicialNeighborhoodRetraction`);
* Borsuk's homotopy extension theorem for maps into a Euclidean neighborhood retract `Y` on a
  closed subset of a binormal space `X` (`X` and `X × [0, 1]` normal; for instance `X`
  paracompact Hausdorff): a homotopy on `A` whose end extends to `X` extends to a homotopy on `X`
  (`TopComb.HomotopyExtension.exists_homotopy_extension_of_isEuclideanNeighborhoodRetract`), so a
  map homotopic to one that extends also extends
  (`TopComb.HomotopyExtension.exists_extension_of_homotopic_of_isEuclideanNeighborhoodRetract`).

The proof of Borsuk's theorem is the one for absolute neighborhood retracts. The map `e ∘ H` on
`A × [0, 1]`, together with `e ∘ F₁` on `X × {1}`, extends to `Ψ : X × [0, 1] → ℝ^N` by Tietze's
theorem. The preimage of `U` contains a tube `W × [0, 1]` around `A × [0, 1]`; an Urysohn function
`u` with `u = 1` on `A` and `u = 0` off `W` reparametrizes `Ψ` to
`(t, x) ↦ Ψ(x, 1 - u(x) (1 - t))`, which takes values in `U`, and `r` brings it back to `Y`.

This is the step "a map homotopic to one that extends also extends" in the proof of Bredon,
*Introduction to Compact Transformation Groups*, Lemma II.9.1 (p. 104; the step is on p. 105),
where it is quoted from Borsuk's theorem for maps into absolute neighborhood retracts on binormal
spaces (E. H. Spanier, *Algebraic Topology*, p. 57).
-/

noncomputable section

open Set Topology unitInterval AbstractSimplicialComplex Metric

namespace TopComb

namespace IsEuclideanNeighborhoodRetract

variable {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]

/-- **Euclidean neighborhood retracts are nonempty.** -/
theorem nonempty (hP : IsEuclideanNeighborhoodRetract P) : Nonempty P := by
  obtain ⟨N, e, U, r, -⟩ := hP
  exact ⟨r 0⟩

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

/-- **Invariance under homeomorphisms.** A space homeomorphic to a Euclidean neighborhood retract
is a Euclidean neighborhood retract. -/
theorem of_homeomorph (hP : IsEuclideanNeighborhoodRetract P) (h : P ≃ₜ Q) :
    IsEuclideanNeighborhoodRetract Q := by
  obtain ⟨N, e, U, r, he, hU, heU, hr, hre⟩ := hP
  refine ⟨N, e ∘ h.symm, U, h ∘ r, he.comp h.symm.isEmbedding, hU, ?_,
    h.continuous.comp_continuousOn hr, fun q => ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact heU (mem_range_self _)
  · change h (r (e (h.symm q))) = q
    rw [hre, Homeomorph.apply_symm_apply]

/-- **Invariance under homeomorphisms**, as an equivalence. -/
theorem homeomorph_iff (h : P ≃ₜ Q) :
    IsEuclideanNeighborhoodRetract P ↔ IsEuclideanNeighborhoodRetract Q :=
  ⟨fun hP => hP.of_homeomorph h, fun hQ => hQ.of_homeomorph h.symm⟩

/-- **Thickenings of compact Euclidean neighborhood retracts.** If `P` is compact and a Euclidean
neighborhood retract, there are an embedding `e : P → ℝ^N`, a number `ε > 0` and a map
`r : ℝ^N → P`, continuous on the `ε`-thickening of `e(P)`, with `r ∘ e = id`. -/
theorem exists_thickening [CompactSpace P] (hP : IsEuclideanNeighborhoodRetract P) :
    ∃ (N : ℕ) (e : P → EuclideanSpace ℝ (Fin N)) (r : EuclideanSpace ℝ (Fin N) → P) (ε : ℝ),
      IsEmbedding e ∧ 0 < ε ∧ ContinuousOn r (thickening ε (range e)) ∧ ∀ p, r (e p) = p := by
  obtain ⟨N, e, U, r, he, hU, heU, hr, hre⟩ := hP
  obtain ⟨ε, hε, hεU⟩ := (isCompact_range he.continuous).exists_thickening_subset_open hU heU
  exact ⟨N, e, r, ε, he, hε, hr.mono hεU, hre⟩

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

/-- **Spaces homeomorphic to compact polyhedra are Euclidean neighborhood retracts.** A nonempty
space homeomorphic to the realization of a simplicial complex on a finite vertex type is a
Euclidean neighborhood retract. -/
theorem of_homeomorph_realization {V : Type*} [Finite V] (L : AbstractSimplicialComplex V)
    (e : L.Realization ≃ₜ P) [Nonempty P] : IsEuclideanNeighborhoodRetract P := by
  have : Nonempty V := by
    obtain ⟨p⟩ := ‹Nonempty P›
    obtain ⟨v, -⟩ := L.isRelLowerSet_faces.prop_of_mem (support_mem L (e.symm p))
    exact ⟨v⟩
  exact (realization L).of_homeomorph e

end IsEuclideanNeighborhoodRetract

namespace HomotopyExtension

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

/-- **Borsuk's homotopy extension theorem for Euclidean neighborhood retracts.** Let `Y` be a
Euclidean neighborhood retract, `X` paracompact Hausdorff and `A ⊆ X` closed. A homotopy `H`
between maps `φ₀ φ₁ : A → Y` such that `φ₁` extends to `F₁ : X → Y` extends to a homotopy
between a map `F₀ : X → Y` and `F₁`. -/
theorem exists_homotopy_extension_of_isEuclideanNeighborhoodRetract [ParacompactSpace X]
    [T2Space X] (hY : IsEuclideanNeighborhoodRetract Y) (hA : IsClosed A) {φ₀ φ₁ : C(A, Y)}
    (H : φ₀.Homotopy φ₁) (F₁ : C(X, Y)) (hF₁ : ∀ a : A, F₁ a = φ₁ a) :
    ∃ (F₀ : C(X, Y)) (G : F₀.Homotopy F₁), ∀ (t : I) (a : A), G (t, (a : X)) = H (t, a) :=
  exists_homotopy_extension_of_isEuclideanNeighborhoodRetract_of_normalSpace hY hA H F₁ hF₁

/-- **A map homotopic to one that extends also extends** (Borsuk), for maps into a Euclidean
neighborhood retract `Y` on a closed subset `A` of a paracompact Hausdorff space `X`. This is the
step quoted in the proof of Bredon, *Introduction to Compact Transformation Groups*, Lemma II.9.1
(p. 104). -/
theorem exists_extension_of_homotopic_of_isEuclideanNeighborhoodRetract [ParacompactSpace X]
    [T2Space X] (hY : IsEuclideanNeighborhoodRetract Y) (hA : IsClosed A) {φ₀ φ₁ : C(A, Y)}
    (hφ : φ₀.Homotopic φ₁) (h₁ : ∃ F₁ : C(X, Y), ∀ a : A, F₁ a = φ₁ a) :
    ∃ F₀ : C(X, Y), ∀ a : A, F₀ a = φ₀ a := by
  obtain ⟨F₁, hF₁⟩ := h₁
  obtain ⟨F₀, G, hG⟩ :=
    exists_homotopy_extension_of_isEuclideanNeighborhoodRetract hY hA hφ.some F₁ hF₁
  refine ⟨F₀, fun a => ?_⟩
  rw [← G.apply_zero, hG, ContinuousMap.Homotopy.apply_zero]

end HomotopyExtension

end TopComb
