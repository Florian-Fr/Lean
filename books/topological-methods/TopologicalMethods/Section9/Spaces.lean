module

public import TauCeti.Topology.WedgeSum
public import TopComb.Index.PFoldDeletedJoin
public import TopComb.SimplicialTopology.ConesAndSuspensions
public import TopologicalMethods.Section9.SimplicialComplexes

/-!
# Section 9: quotient spaces, cones, suspensions, wedges and joins

A. Björner, *Topological methods*, items 9.4 and 9.5, pp. 1844–1845.
-/

@[expose] public section

open AbstractSimplicialComplex TauCeti Topology
open TopComb TopComb.SimplicialTopology

namespace TopologicalMethods

local notation "I" => unitInterval

/-! ### Quotients of topological spaces -/

/-- **9.4** (p. 1844), the cone `cone(T) = T × [0, 1] / (T × {1})`: the map from `T × [0, 1]` is a
quotient map, and it identifies the points of `T × {1}` and no other points. -/
theorem item_9_4_cone (T : Type*) [TopologicalSpace T] :
    let q : T × I → TopologicalCone T := SubspaceQuotient.mk _
    IsQuotientMap q ∧ ∀ a b, q a = q b ↔ a = b ∨ (a.2 = 1 ∧ b.2 = 1) :=
  ⟨SubspaceQuotient.isQuotientMap_mk _, fun _ _ => SubspaceQuotient.mk_eq_mk_iff⟩

/-- **9.4** (p. 1844), the suspension `susp(T) = T × [0, 1] / (T × {0}, T × {1})`: the map from
`T × [0, 1]` is a quotient map, and it identifies the points of `T × {0}` with each other and the
points of `T × {1}` with each other. -/
theorem item_9_4_suspension (T : Type*) [TopologicalSpace T] :
    IsQuotientMap (UnreducedSuspension.mk T) ∧ ∀ a b : T × I,
      UnreducedSuspension.mk T a = UnreducedSuspension.mk T b ↔
        a = b ∨ (a.2 = 0 ∧ b.2 = 0) ∨ (a.2 = 1 ∧ b.2 = 1) := by
  refine ⟨UnreducedSuspension.isQuotientMap_mk, fun ⟨x, s⟩ ⟨y, t⟩ => ?_⟩
  rw [UnreducedSuspension.mk_eq_mk_iff, Prod.mk.injEq]
  by_cases h0 : s = 0
  · subst h0; simp; tauto
  by_cases h1 : s = 1
  · subst h1; simp; tauto
  tauto

/-- **9.4** (p. 1844): for `d ≥ 1` the ball `B^d` modulo its boundary sphere is homeomorphic to the
sphere `S^d`. -/
theorem item_9_4_ball (d : ℕ) (hd : 1 ≤ d) :
    Nonempty (SubspaceQuotient {x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 |
      (x : EuclideanSpace ℝ (Fin d)) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  have h : {x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 |
      (x : EuclideanSpace ℝ (Fin d)) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} =
        ballBoundary d := by
    ext x
    exact mem_sphere_zero_iff_norm
  rw [h]
  exact ⟨ballQuotientHomeomorph (by omega)⟩

/-- **9.4** (p. 1845), the wedge of a nonempty family of pointed spaces: the map from the disjoint
union is a quotient map, and it identifies the base points and no other points. -/
theorem item_9_4_wedge {J : Type*} [Nonempty J] {T : J → Type*} [∀ j, TopologicalSpace (T j)]
    (x : ∀ j, T j) :
    let q : (Σ j, T j) → WedgeSum x := fun a => WedgeSum.incl x a.1 a.2
    IsQuotientMap q ∧ ∀ a b, q a = q b ↔ a = b ∨ (a.2 = x a.1 ∧ b.2 = x b.1) := by
  intro q
  have hq : Continuous q := continuous_sigma fun j => (WedgeSum.incl x j).continuous
  refine ⟨isQuotientMap_iff_isClosed.2 ⟨fun w => ?_, fun s => ⟨fun h => h.preimage hq, fun h =>
    WedgeSum.isClosed_iff.2 fun j => h.preimage continuous_sigmaMk⟩⟩, fun a b =>
      WedgeSum.incl_eq_incl_iff.trans or_comm⟩
  induction w using WedgeSum.ind with
  | base =>
    obtain ⟨j⟩ := ‹Nonempty J›
    exact ⟨⟨j, x j⟩, WedgeSum.incl_apply_self j⟩
  | incl j y => exact ⟨⟨j, y⟩, rfl⟩

/-- **9.4** (p. 1845), the join `T₁ * T₂` as a quotient of `T₁ × T₂ × [0, 1]`: the points
`(t, x, 0)` with the same `t` are identified, and the points `(y, s, 1)` with the same `s`. In
`QuotientJoin T₁ T₂` the parameter has the opposite direction, so that the class of `(y, x, u)` is
`QuotientJoin.mk (y, x, 1 - u)`. -/
theorem item_9_4_join (T₁ T₂ : Type*) [TopologicalSpace T₁] [TopologicalSpace T₂] :
    let q : T₁ × T₂ × I → QuotientJoin T₁ T₂ := fun p =>
      QuotientJoin.mk (p.1, p.2.1, unitInterval.symm p.2.2)
    IsQuotientMap q ∧ ∀ (y y' : T₁) (x x' : T₂) (u u' : I), q (y, x, u) = q (y', x', u') ↔
      (y, x, u) = (y', x', u') ∨ (u = 0 ∧ u' = 0 ∧ y = y') ∨ (u = 1 ∧ u' = 1 ∧ x = x') := by
  intro q
  let e : T₁ × T₂ × I ≃ₜ T₁ × T₂ × I :=
    (Homeomorph.refl T₁).prodCongr ((Homeomorph.refl T₂).prodCongr unitInterval.symmHomeomorph)
  refine ⟨QuotientJoin.isQuotientMap_mk.comp e.isQuotientMap, fun y y' x x' u u' => ?_⟩
  rw [QuotientJoin.mk_eq_mk_iff]
  simp only [Prod.mk.injEq, unitInterval.symm_eq_zero, unitInterval.symm_eq_one,
    unitInterval.symm_inj]
  tauto

/-! ### Joins of simplicial complexes -/

section Complexes

variable {V W : Type*} (K : AbstractSimplicialComplex V) (L : AbstractSimplicialComplex W)

/-- **9.5** (p. 1845), the join of two complexes on the disjoint union of their vertex sets: its
faces are the faces of `Δ₁`, the faces of `Δ₂` and the unions `σ ∪ τ` with `σ ∈ Δ₁` and
`τ ∈ Δ₂`. -/
theorem item_9_5_join (ρ : Finset (V ⊕ W)) :
    ρ ∈ K.join L ↔ (∃ σ ∈ K, ρ = σ.disjSum ∅) ∨ (∃ τ ∈ L, ρ = Finset.disjSum ∅ τ) ∨
      ∃ σ ∈ K, ∃ τ ∈ L, ρ = σ.disjSum τ := by
  have hK {σ : Finset V} (h : σ ∈ K) : σ.Nonempty := (K.isRelLowerSet_faces h).1
  have hL {σ : Finset W} (h : σ ∈ L) : σ.Nonempty := (L.isRelLowerSet_faces h).1
  rw [mem_join_iff]
  constructor
  · rintro ⟨hne, h1, h2⟩
    have h := (Finset.toLeft_disjSum_toRight (u := ρ)).symm
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · rw [h, h1, h2] at hne
      simp at hne
    · exact .inr (.inl ⟨_, h2, by rw [← h1]; exact h⟩)
    · exact .inl ⟨_, h1, by rw [← h2]; exact h⟩
    · exact .inr (.inr ⟨_, h1, _, h2, h⟩)
  · rintro (⟨σ, hσ, rfl⟩ | ⟨τ, hτ, rfl⟩ | ⟨σ, hσ, τ, hτ, rfl⟩)
    · obtain ⟨v, hv⟩ := hK hσ
      exact ⟨⟨.inl v, by simpa using hv⟩, .inr (by rwa [Finset.toLeft_disjSum]),
        .inl Finset.toRight_disjSum⟩
    · obtain ⟨v, hv⟩ := hL hτ
      exact ⟨⟨.inr v, by simpa using hv⟩, .inl Finset.toLeft_disjSum,
        .inr (by rwa [Finset.toRight_disjSum])⟩
    · obtain ⟨v, hv⟩ := hK hσ
      exact ⟨⟨.inl v, by simpa using hv⟩, .inr (by simpa using hσ), .inr (by simpa using hτ)⟩

/-- A complex in which every vertex lies in finitely many faces has a locally compact space. The
statements on joins and products assume that one of the two spaces is locally compact. -/
theorem section_9_locally_finite (h : ∀ v, {σ ∈ K.faces | v ∈ σ}.Finite) :
    LocallyCompactSpace K.Realization :=
  locallyCompactSpace_realization_of_finite_faces K h

variable [Nonempty V]

/-- **(9.5)** (p. 1845): `‖Δ₁ * Δ₂‖` is homeomorphic to `‖Δ₁‖ * ‖Δ₂‖`. The complexes are nonempty,
and one of the two spaces is locally compact, for instance because one of the complexes is locally
finite. -/
theorem formula_9_5 [Nonempty W]
    (h : LocallyCompactSpace K.Realization ∨ LocallyCompactSpace L.Realization) :
    Nonempty ((K.join L).Realization ≃ₜ QuotientJoin K.Realization L.Realization) := by
  rcases h with h | h
  · exact ⟨(joinRealizationHomeomorph K L).symm⟩
  · exact ⟨(joinRealizationHomeomorphRight K L).symm⟩

/-- **9.5** (p. 1845), cones: the cone over `Δ` is the join with the complex `Γ₁` with one vertex,
and its space is homeomorphic to the cone over `‖Δ‖`. -/
theorem item_9_5_cone :
    Nonempty ((K.join (⊥ : AbstractSimplicialComplex Unit)).Realization ≃ₜ
      TopologicalCone K.Realization) :=
  ⟨coneRealizationHomeomorph K⟩

/-- **9.5** (p. 1845), suspensions: the suspension of `Δ` is the join with the complex `Γ₂` with two
vertices and no edge, and its space is homeomorphic to the suspension of `‖Δ‖`. -/
theorem item_9_5_suspension :
    Nonempty ((K.join (⊥ : AbstractSimplicialComplex (Fin 2))).Realization ≃ₜ
      UnreducedSuspension K.Realization) :=
  ⟨suspensionRealizationHomeomorph K⟩

variable [Nonempty W] in
/-- **9.5** (p. 1845), the geometric realization of the join: let the finite complexes `Δ₁` and `Δ₂`
be realized by geometric complexes `Γ₁` and `Γ₂` in the same space `E` such that the spaces of `Γ₁`
and `Γ₂` are disjoint and an interior point of a segment `[x₁, x₂]` with `x₁ ∈ ‖Γ₁‖` and
`x₂ ∈ ‖Γ₂‖` lies on no other segment of this kind. Then the union of these segments, with the
topology of a subspace of `E`, is homeomorphic to `‖Δ₁ * Δ₂‖`. -/
theorem item_9_5_segments [Finite V] [Finite W] [DecidableEq V] [DecidableEq W] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
    {Γ₁ Γ₂ : Geometry.SimplicialComplex ℝ E} {f : V → E} {g : W → E} (hf : Function.Injective f)
    (h₁ : Γ₁.faces = {s | ∃ σ ∈ K, σ.image f = s}) (hg : Function.Injective g)
    (h₂ : Γ₂.faces = {s | ∃ σ ∈ L, σ.image g = s}) (hdisj : Disjoint Γ₁.space Γ₂.space)
    (hseg : ∀ x₁ ∈ Γ₁.space, ∀ x₂ ∈ Γ₂.space, ∀ y₁ ∈ Γ₁.space, ∀ y₂ ∈ Γ₂.space,
      (x₁, x₂) ≠ (y₁, y₂) → Disjoint (openSegment ℝ x₁ x₂) (segment ℝ y₁ y₂)) :
    Nonempty ((K.join L).Realization ≃ₜ
      {p : E | ∃ x₁ ∈ Γ₁.space, ∃ x₂ ∈ Γ₂.space, p ∈ segment ℝ x₁ x₂}) := by
  obtain ⟨e₁, -⟩ := item_9_1_space hf h₁
  obtain ⟨e₂, -⟩ := item_9_1_space hg h₂
  have := e₁.compactSpace
  have := e₂.compactSpace
  let F : Γ₁.space × Γ₂.space × I → E := fun p =>
    (p.2.2 : ℝ) • (p.1 : E) + (1 - (p.2.2 : ℝ)) • (p.2.1 : E)
  have hF : Continuous F := by fun_prop
  have hmem (p : Γ₁.space × Γ₂.space × I) : F p ∈ segment ℝ (p.1 : E) (p.2.1 : E) :=
    ⟨p.2.2, 1 - p.2.2, p.2.2.2.1, sub_nonneg.2 p.2.2.2.2, by ring, rfl⟩
  have key (p q : Γ₁.space × Γ₂.space × I) (h : F p = F q) (h0 : p.2.2 ≠ 0) (h1 : p.2.2 ≠ 1) :
      p = q := by
    have hpq : ((p.1 : E), (p.2.1 : E)) = ((q.1 : E), (q.2.1 : E)) := by
      by_contra hne
      have hlt0 : (0 : ℝ) < p.2.2 := lt_of_le_of_ne p.2.2.2.1 fun h => h0 (Subtype.ext h.symm)
      have hlt1 : (p.2.2 : ℝ) < 1 := lt_of_le_of_ne p.2.2.2.2 fun h => h1 (Subtype.ext h)
      exact Set.disjoint_left.1 (hseg _ p.1.2 _ p.2.1.2 _ q.1.2 _ q.2.1.2 hne)
        ⟨p.2.2, 1 - p.2.2, hlt0, sub_pos.2 hlt1, by ring, rfl⟩
        (show F p ∈ _ from h ▸ hmem q)
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, t⟩ := p
    obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩, t'⟩ := q
    simp only [Prod.mk.injEq] at hpq
    obtain ⟨rfl, rfl⟩ := hpq
    have hab : a - b ≠ 0 := sub_ne_zero.2 fun hab => Set.disjoint_left.1 hdisj ha (hab ▸ hb)
    have h2 : ((t : ℝ) - t') • (a - b) = 0 := by
      have h3 : (t : ℝ) • a + (1 - (t : ℝ)) • b = (t' : ℝ) • a + (1 - (t' : ℝ)) • b := h
      have h4 := sub_eq_zero.2 h3
      rw [← h4]
      module
    have h5 := (smul_eq_zero.1 h2).resolve_right hab
    have : t = t' := Subtype.ext (sub_eq_zero.1 h5)
    rw [this]
  have hiff (p q : Γ₁.space × Γ₂.space × I) :
      F p = F q ↔ QuotientJoin.mk p = QuotientJoin.mk q := by
    rw [QuotientJoin.mk_eq_mk_iff]
    constructor
    · intro h
      by_cases hp : p.2.2 ≠ 0 ∧ p.2.2 ≠ 1
      · exact .inl (key p q h hp.1 hp.2)
      by_cases hq : q.2.2 ≠ 0 ∧ q.2.2 ≠ 1
      · exact .inl (key q p h.symm hq.1 hq.2).symm
      have hp' : p.2.2 = 0 ∨ p.2.2 = 1 := by tauto
      have hq' : q.2.2 = 0 ∨ q.2.2 = 1 := by tauto
      rcases hp' with hp' | hp' <;> rcases hq' with hq' | hq' <;>
        simp only [F, hp', hq', Set.Icc.coe_zero, Set.Icc.coe_one, zero_smul, one_smul, sub_zero,
          sub_self, zero_add, add_zero] at h
      · exact .inr (.inl ⟨hp', hq', Subtype.ext h⟩)
      · exact (Set.disjoint_left.1 hdisj q.1.2 (h ▸ p.2.1.2)).elim
      · exact (Set.disjoint_left.1 hdisj p.1.2 (h ▸ q.2.1.2)).elim
      · exact .inr (.inr ⟨hp', hq', Subtype.ext h⟩)
    · rintro (rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · rfl
      · simp [F, h1, h2, h3]
      · simp [F, h1, h2, h3]
  obtain ⟨e⟩ := nonempty_joinHomeomorph_range hF hiff
  have hr : Set.range F = {p : E | ∃ x₁ ∈ Γ₁.space, ∃ x₂ ∈ Γ₂.space, p ∈ segment ℝ x₁ x₂} := by
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨_, p.1.2, _, p.2.1.2, hmem p⟩
    · rintro ⟨x₁, hx₁, x₂, hx₂, a, b, ha, hb, hab, rfl⟩
      exact ⟨(⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩, ⟨a, ha, by linarith⟩), by
        simp only [F, show 1 - a = b by linarith]⟩
  have : CompactSpace K.Realization := e₁.symm.compactSpace
  obtain ⟨e₃⟩ := formula_9_5 K L (.inl inferInstance)
  rw [← hr]
  exact ⟨e₃.trans ((QuotientJoin.congr e₁ e₂).trans e)⟩

omit [Nonempty V] in
/-- **9.5** (p. 1845): two finite complexes have geometric realizations in a common space `ℝ^d` that
satisfy the conditions of `item_9_5_segments`. -/
theorem item_9_5_segments_exist [Finite V] [Finite W] [DecidableEq V] [DecidableEq W] :
    ∃ (d : ℕ) (Γ₁ Γ₂ : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d)))
      (f : V → EuclideanSpace ℝ (Fin d)) (g : W → EuclideanSpace ℝ (Fin d)),
      Function.Injective f ∧ Γ₁.faces = {s | ∃ σ ∈ K, σ.image f = s} ∧
      Function.Injective g ∧ Γ₂.faces = {s | ∃ σ ∈ L, σ.image g = s} ∧
      Disjoint Γ₁.space Γ₂.space ∧
      ∀ x₁ ∈ Γ₁.space, ∀ x₂ ∈ Γ₂.space, ∀ y₁ ∈ Γ₁.space, ∀ y₂ ∈ Γ₂.space,
        (x₁, x₂) ≠ (y₁, y₂) → Disjoint (openSegment ℝ x₁ x₂) (segment ℝ y₁ y₂) := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  obtain ⟨Γ, F, hF, hΓ⟩ := item_9_1_realization (K.join L) (Fintype.card (V ⊕ W))
    fun σ _ => σ.card_le_univ.trans (Nat.le_succ _)
  obtain ⟨e, he⟩ := item_9_1_space hF hΓ
  let E := EuclideanSpace ℝ (Fin (2 * Fintype.card (V ⊕ W) + 1))
  let f : V → E := F ∘ Sum.inl
  let g : W → E := F ∘ Sum.inr
  have hf : Function.Injective f := hF.comp Sum.inl_injective
  have hg : Function.Injective g := hF.comp Sum.inr_injective
  have hK (σ : Finset V) (h : σ ∈ K) : σ.image f ∈ Γ.faces := by
    rw [hΓ]
    exact ⟨σ.disjSum ∅, (item_9_5_join K L _).2 (.inl ⟨σ, h, rfl⟩), by
      rw [Finset.disjSum_empty, Finset.map_eq_image, Finset.image_image]; rfl⟩
  have hL (σ : Finset W) (h : σ ∈ L) : σ.image g ∈ Γ.faces := by
    rw [hΓ]
    exact ⟨Finset.disjSum ∅ σ, (item_9_5_join K L _).2 (.inr (.inl ⟨σ, h, rfl⟩)), by
      rw [Finset.empty_disjSum, Finset.map_eq_image, Finset.image_image]; rfl⟩
  let Γ₁ : Geometry.SimplicialComplex ℝ E :=
    { faces := {s | ∃ σ ∈ K, σ.image f = s}
      isRelLowerSet_faces := by
        rintro _ ⟨σ, hσ, rfl⟩
        refine ⟨(K.isRelLowerSet_faces hσ).1.image _, fun s hs hne => ?_⟩
        obtain ⟨τ, hτ, rfl⟩ := Finset.subset_image_iff.1 hs
        exact ⟨τ, (K.isRelLowerSet_faces hσ).2 hτ (Finset.image_nonempty.1 hne), rfl⟩
      indep := by
        rintro _ ⟨σ, hσ, rfl⟩
        exact Γ.indep (hK σ hσ)
      inter_subset_convexHull := by
        rintro _ _ ⟨σ, hσ, rfl⟩ ⟨τ, hτ, rfl⟩
        exact Γ.inter_subset_convexHull (hK σ hσ) (hK τ hτ) }
  let Γ₂ : Geometry.SimplicialComplex ℝ E :=
    { faces := {s | ∃ σ ∈ L, σ.image g = s}
      isRelLowerSet_faces := by
        rintro _ ⟨σ, hσ, rfl⟩
        refine ⟨(L.isRelLowerSet_faces hσ).1.image _, fun s hs hne => ?_⟩
        obtain ⟨τ, hτ, rfl⟩ := Finset.subset_image_iff.1 hs
        exact ⟨τ, (L.isRelLowerSet_faces hσ).2 hτ (Finset.image_nonempty.1 hne), rfl⟩
      indep := by
        rintro _ ⟨σ, hσ, rfl⟩
        exact Γ.indep (hL σ hσ)
      inter_subset_convexHull := by
        rintro _ _ ⟨σ, hσ, rfl⟩ ⟨τ, hτ, rfl⟩
        exact Γ.inter_subset_convexHull (hL σ hσ) (hL τ hτ) }
  obtain ⟨e₁, he₁⟩ := item_9_1_space (K := K) (Γ := Γ₁) hf rfl
  obtain ⟨e₂, he₂⟩ := item_9_1_space (K := L) (Γ := Γ₂) hg rfl
  have key (a : K.Realization) (b : L.Realization) (t : I) :
      (e (joinPoint (a, b, t)) : E) =
        (t : ℝ) • (e₁ a : E) + (1 - (t : ℝ)) • (e₂ b : E) := by
    rw [he, he₁, he₂, Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp),
      Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type, Finset.smul_sum, Finset.smul_sum]
    simp only [joinPoint_inl, joinPoint_inr, mul_smul]
    rfl
  have hinj {a a' : K.Realization} {b b' : L.Realization} {t t' : I}
      (h : (t : ℝ) • (e₁ a : E) + (1 - (t : ℝ)) • (e₂ b : E) =
        (t' : ℝ) • (e₁ a' : E) + (1 - (t' : ℝ)) • (e₂ b' : E)) :
      t = t' ∧ (t ≠ 0 → a = a') ∧ (t ≠ 1 → b = b') := by
    rw [← key, ← key] at h
    exact QuotientJoin.eq_of_mk_eq (joinPoint_eq_iff.1 (e.injective (Subtype.ext h)))
  refine ⟨_, Γ₁, Γ₂, f, g, hf, rfl, hg, rfl, Set.disjoint_left.2 fun x hx hx' => ?_,
    fun x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ hne => Set.disjoint_left.2 ?_⟩
  · obtain ⟨a, ha⟩ := e₁.surjective ⟨x, hx⟩
    obtain ⟨b, hb⟩ := e₂.surjective ⟨x, hx'⟩
    have := (hinj (a := a) (a' := a) (b := b) (b' := b) (t := 1) (t' := 0) (by simp [ha, hb])).1
    exact one_ne_zero this
  · obtain ⟨a, ha⟩ := e₁.surjective ⟨x₁, hx₁⟩
    obtain ⟨b, hb⟩ := e₂.surjective ⟨x₂, hx₂⟩
    obtain ⟨a', ha'⟩ := e₁.surjective ⟨y₁, hy₁⟩
    obtain ⟨b', hb'⟩ := e₂.surjective ⟨y₂, hy₂⟩
    rintro p ⟨s, s', hs, hs', hss, rfl⟩ ⟨r, r', hr, hr', hrr, h⟩
    have h1 := hinj (a := a) (a' := a') (b := b) (b' := b')
      (t := ⟨s, hs.le, by linarith⟩) (t' := ⟨r, hr, by linarith⟩) (by
        simp only [ha, hb, ha', hb', show 1 - s = s' by linarith, show 1 - r = r' by linarith]
        exact h.symm)
    have h2 : a = a' := h1.2.1 fun h => hs.ne' (congrArg Subtype.val h)
    have h3 : b = b' := h1.2.2 fun h => by
      have h4 : s = 1 := congrArg Subtype.val h
      linarith
    subst h2 h3
    exact hne (Prod.ext (congrArg Subtype.val (ha.symm.trans ha'))
      (congrArg Subtype.val (hb.symm.trans hb')))

end Complexes

/-- **9.5** (p. 1845), the `p`-fold deleted join of `Δ`: its faces are the nonempty disjoint unions
`σ₁ ⊔ ⋯ ⊔ σ_p` of sets `σ_i` in the `i`-th copy of `Δ`, each of them empty or a face, that are
pairwise disjoint as subsets of the vertex set of `Δ`. -/
theorem item_9_5_deleted_join {V : Type*} (K : AbstractSimplicialComplex V) (p : ℕ)
    (ρ : Finset (Σ _ : V, Fin p)) :
    ρ ∈ PFoldDeletedJoin.deletedJoinTwo (Fin p) K ↔
      ρ.Nonempty ∧ ∃ σ : Fin p → Finset V, (∀ v i, ⟨v, i⟩ ∈ ρ ↔ v ∈ σ i) ∧
        (∀ i, σ i = ∅ ∨ σ i ∈ K) ∧ ∀ i j, i ≠ j → Disjoint (σ i) (σ j) := by
  rw [PFoldDeletedJoin.mem_deletedJoinTwo]
  refine and_congr_right fun _ => ⟨fun h => ⟨PFoldDeletedJoin.slice ρ, fun v i => by simp,
    fun i => (Finset.eq_empty_or_nonempty _).imp id (h.2 i), fun i j hij => ?_⟩, ?_⟩
  · rw [Finset.disjoint_left]
    intro v hi hj
    have := h.1 (PFoldDeletedJoin.mem_slice.1 hi) (PFoldDeletedJoin.mem_slice.1 hj) rfl
    exact hij (by simpa using this)
  · rintro ⟨σ, hσ, h1, h2⟩
    have hs (i : Fin p) : PFoldDeletedJoin.slice ρ i = σ i := by
      ext v
      rw [PFoldDeletedJoin.mem_slice, hσ]
    refine ⟨?_, fun i hi => ?_⟩
    · rintro ⟨v, i⟩ hv ⟨w, j⟩ hw h
      obtain rfl : v = w := h
      by_contra hne
      have hij : i ≠ j := fun hij => hne (by rw [hij])
      exact Finset.disjoint_left.1 (h2 i j hij) ((hσ v i).1 hv) ((hσ v j).1 hw)
    · rw [hs] at hi ⊢
      exact (h1 i).resolve_left hi.ne_empty

end TopologicalMethods
