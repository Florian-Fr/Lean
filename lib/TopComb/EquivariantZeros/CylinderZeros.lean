module

public import TopComb.EquivariantZeros.TubeZeros
import TopComb.Index.EquivHopf.ManifoldBall

/-!
# Equivariant homotopies with finitely many zeros of product form

Let a finite group `G` act on a compact space `M` with linear tubes, let `V` be an orthogonal
representation of `G`, and let `Φ` and `Ψ` be equivariant maps from `M` to the unit sphere of `V`.
Suppose that `dim M^K ≤ dim S(V)^K` for the isotropy groups `K` of the points outside a closed
invariant set `A` on which `Φ` and `Ψ` are equivariantly homotopic. There is an equivariant map
`F : M × [0, 1] → V` with values in the unit ball which extends `Φ`, `Ψ` and the homotopy, has only
finitely many zeros, and has product form at each of them, with prescribed normal models. The
dimensions of `M^K` and `S(V)^K` are equal for the isotropy groups `K` of the zeros.

This is Lemma 3.8 of Kushkuley and Balanov, *Geometric Methods in Degree Theory for Equivariant
Maps* (pp. 62–63), under the stated condition on the dimensions. The map is constructed over the
points with large isotropy groups first. Each step can begin with an arbitrary map with these
properties over a closed invariant set, see
`TopComb.EquivariantZeros.exists_extension_of_productFormOn`; this is the condition (vi) of the
lemma.

* `TopComb.EquivariantZeros.exists_settled_extension`: the induction over the isotropy groups;
* `TopComb.EquivariantZeros.HasProductZeros`: the properties of the zeros;
* `TopComb.EquivariantZeros.exists_extension_of_productFormOn`: the extension of a map with
  finitely many zeros of product form from a closed invariant set;
* `TopComb.EquivariantZeros.exists_extension_of_homotopy`: the extension of a homotopy between maps
  to the unit sphere.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module Filter MulAction TopComb.OrbitDegree
open scoped unitInterval

namespace TopComb.EquivariantZeros

variable {G : Type*} [Group G] {M V : Type} [TopologicalSpace M] [MulAction G M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)} [Finite G] [T2Space M] [CompactSpace M] [ContinuousConstSMul G M]
  {P : ∀ a : M, NormalDatum ρ a → Prop}

/-- **Extension over all isotropy groups.** Let `F` be an equivariant map which is settled at the
points of a closed set `Q ⊇ A × [0, 1]`, let `dim M^K ≤ dim S(V)^K` for the isotropy groups
of the points outside `A`, and let there be normal models with the condition `P` on the orbits
outside `A` for which the dimensions are equal. There is an equivariant map which agrees with `F`
near `Q` and is settled at all points. -/
theorem exists_settled_extension (hM : IsLocallyLinear G M) {A : Set M}
    (hd : ∀ x ∉ A, DimLE ρ x)
    (hP : ∀ x ∉ A, DimEq ρ x → ∃ (y : M) (N : NormalDatum ρ y), y ∈ orbit G x ∧ P y N)
    {F : C(M × I, V)} (hF : ∀ (g : G) x s, F (g • x, s) = ρ g (F (x, s))) {Q : Set (M × I)}
    (hQ : IsClosed Q) (hAQ : ∀ x ∈ A, ∀ s, (x, s) ∈ Q) (hS : ∀ p ∈ Q, Settled P F p) :
    ∃ F' : C(M × I, V), (∀ (g : G) x s, F' (g • x, s) = ρ g (F' (x, s))) ∧
      (∀ p ∈ Q, F' =ᶠ[𝓝 p] F) ∧ ∀ p, Settled P F' p := by
  classical
  let X (j : ℕ) : Set M := {x | j ≤ Nat.card (stabilizer G x)}
  have hX (j) : IsClosed (X j) := isClosed_le_card_stabilizer j
  have hXi (j) (g : G) (x) (hx : x ∈ X j) : g • x ∈ X j := by
    change j ≤ Nat.card (stabilizer G (g • x))
    rwa [card_stabilizer_smul]
  let R (j : ℕ) : Prop := ∃ F' : C(M × I, V), (∀ (g : G) x s, F' (g • x, s) = ρ g (F' (x, s))) ∧
    (∀ p ∈ Q, F' =ᶠ[𝓝 p] F) ∧ ∀ p : M × I, p ∈ Q ∨ p.1 ∈ X j → Settled P F' p
  have step (j : ℕ) (hj : R (j + 1)) : R j := by
    obtain ⟨F₁, hF₁, hQ₁, hS₁⟩ := hj
    -- a closed invariant neighbourhood of the points already treated
    have hO₁ : IsOpen {p | Settled P F₁ p} :=
      isOpen_iff_mem_nhds.2 fun p hp => Settled.eventually hp
    obtain ⟨O, hO, hQO, hOS⟩ := normal_exists_closure_subset
      (hQ.union ((hX (j + 1)).preimage continuous_fst)) hO₁ (fun p hp => hS₁ p hp)
    let W : Set (M × I) := ⋃ g : G, (fun p : M × I => (g • p.1, p.2)) ⁻¹' closure O
    have hW : IsClosed W := isClosed_iUnion_of_finite fun g =>
      isClosed_closure.preimage (by fun_prop)
    have hOW : O ⊆ W := fun p hp => mem_iUnion.2 ⟨1, by
      rw [mem_preimage, one_smul]; exact subset_closure hp⟩
    have hWi (g : G) (x : M) (s : I) (h : (x, s) ∈ W) : (g • x, s) ∈ W := by
      obtain ⟨g', hg'⟩ := mem_iUnion.1 h
      refine mem_iUnion.2 ⟨g' * g⁻¹, ?_⟩
      rwa [mem_preimage, mul_smul, inv_smul_smul]
    have hWS (p) (hp : p ∈ W) : Settled P F₁ p := by
      obtain ⟨g, hg⟩ := mem_iUnion.1 hp
      have := (hOS hg : Settled P F₁ (g • p.1, p.2)).smul hF₁ g⁻¹
      rwa [inv_smul_smul] at this
    -- the change near one orbit
    have hloc (a : M) (ha : a ∈ X j ∧ a ∉ A) : ∃ U B : Set M, U ∈ 𝓝 a ∧ IsClosed B ∧
        (∀ g : G, ∀ x ∈ B, g • x ∈ B) ∧ (a ∉ X (j + 1) → X j ∩ U ⊆ B) ∧
        ∀ (F₂ : C(M × I, V)) (Q' : Set (M × I)), (∀ (g : G) x s, F₂ (g • x, s) = ρ g (F₂ (x, s))) →
          IsClosed Q' → (∀ (g : G) x s, (x, s) ∈ Q' → (g • x, s) ∈ Q') →
          (∀ x ∈ A, ∀ s, (x, s) ∈ Q') → (∀ p ∈ Q', Settled P F₂ p) →
          ∃ F' : C(M × I, V), (∀ (g : G) x s, F' (g • x, s) = ρ g (F' (x, s))) ∧
            (∀ p ∈ Q', F' =ᶠ[𝓝 p] F₂) ∧ ∀ p : M × I, p.1 ∈ B → Settled P F' p := by
      obtain ⟨T, _, _, _, τ, hτ⟩ := hM a
      refine ⟨τ.e '' ball 0 1, ⋃ g : G, (fun u : τ.fix => g • τ.e u) '' closedBall 0 1, ?_, ?_, ?_,
        ?_, ?_⟩
      · have h := τ.isOpenEmbedding.image_mem_nhds.mpr (ball_mem_nhds (0 : T) one_pos)
        rwa [τ.apply_zero] at h
      · exact isClosed_iUnion_of_finite fun g =>
          ((isCompact_closedBall _ _).image (by fun_prop)).isClosed
      · intro g x hx
        obtain ⟨g', u, hu, rfl⟩ := mem_iUnion.1 hx
        exact mem_iUnion.2 ⟨g * g', u, hu, mul_smul _ _ _⟩
      · rintro ha' x ⟨hx, t, ht, rfl⟩
        have h1 : t ∈ τ.fix := mem_fix_of_card_le hτ
          ((Nat.le_of_lt_succ (not_le.1 ha')).trans hx)
        exact mem_iUnion.2 ⟨1, ⟨t, h1⟩, mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 ht).le,
          one_smul _ _⟩
      · intro F₂ Q' hF₂ hQ' hQ'i hAQ' hS₂
        obtain ⟨F', hF', h1, h2⟩ :=
          exists_settled_ball hP hτ (hd a ha.2 T _ _ inferInstance τ) hF₂ hQ' hQ'i
          hAQ' hS₂ one_pos
        refine ⟨F', hF', h1, fun p hp => ?_⟩
        obtain ⟨g, u, hu, h⟩ := mem_iUnion.1 hp
        have := h2 g u p.2 (mem_closedBall_zero_iff.1 hu)
        rwa [show g • τ.e u = p.1 from h] at this
    choose! U B hU hB hBi hUB hchange using hloc
    let C : Set M := Prod.fst '' ((Prod.fst ⁻¹' X j) \ O : Set (M × I))
    have hC : IsCompact C :=
      (((hX j).preimage continuous_fst).sdiff hO).isCompact.image continuous_fst
    have hC' (a) (ha : a ∈ C) : (a ∈ X j ∧ a ∉ A) ∧ a ∉ X (j + 1) := by
      obtain ⟨⟨a, s⟩, ⟨h1, h2⟩, rfl⟩ := ha
      exact ⟨⟨h1, fun h => h2 (hQO (Or.inl (hAQ a h s)))⟩, fun h => h2 (hQO (Or.inr h))⟩
    obtain ⟨t, ht, htC⟩ := hC.elim_nhds_subcover U fun a ha => hU a (hC' a ha).1
    have hsum (t : Finset M) (ht : ∀ a ∈ t, a ∈ C) :
        ∃ F' : C(M × I, V), (∀ (g : G) x s, F' (g • x, s) = ρ g (F' (x, s))) ∧
          (∀ p ∈ W, F' =ᶠ[𝓝 p] F₁) ∧
          ∀ p : M × I, p ∈ W ∨ p.1 ∈ ⋃ a ∈ t, B a → Settled P F' p := by
      induction t using Finset.induction_on with
      | empty =>
        refine ⟨F₁, hF₁, fun _ _ => .rfl, fun p hp => hWS p (hp.resolve_right fun h => ?_)⟩
        simp at h
      | insert a t hat ih =>
        obtain ⟨F₂, hF₂, hW₂, hS₂⟩ := ih fun b hb => ht b (Finset.mem_insert_of_mem hb)
        have ht' (b) (hb : b ∈ t) := (hC' b (ht b (Finset.mem_insert_of_mem hb))).1
        obtain ⟨F₃, hF₃, hQ₃, hS₃⟩ := hchange a (hC' a (ht a (Finset.mem_insert_self a t))).1 F₂
          (W ∪ Prod.fst ⁻¹' ⋃ b ∈ t, B b) hF₂
          (hW.union ((t.finite_toSet.isClosed_biUnion fun b hb => hB b (ht' b hb)).preimage
            continuous_fst))
          (fun g x s h => h.imp (hWi g x s) fun h => by
            obtain ⟨b, hb, hx⟩ := mem_iUnion₂.1 h
            exact mem_iUnion₂.2 ⟨b, hb, hBi b (ht' b hb) g x hx⟩)
          (fun x hx s => Or.inl (hOW (hQO (Or.inl (hAQ x hx s))))) fun p hp => hS₂ p hp
        refine ⟨F₃, hF₃, fun p hp => (hQ₃ p (Or.inl hp)).trans (hW₂ p hp), fun p hp => ?_⟩
        rw [Finset.set_biUnion_insert] at hp
        rcases hp with hp | hp | hp
        · exact (hS₂ p (Or.inl hp)).congr hF₂ hF₃ (hQ₃ p (Or.inl hp))
        · exact hS₃ p hp
        · exact (hS₂ p (Or.inr hp)).congr hF₂ hF₃ (hQ₃ p (Or.inr hp))
    obtain ⟨F', hF', hW', hS'⟩ := hsum t ht
    refine ⟨F', hF', fun p hp => (hW' p (hOW (hQO (Or.inl hp)))).trans (hQ₁ p hp), fun p hp => ?_⟩
    by_cases hpO : p ∈ O
    · exact hS' p (Or.inl (hOW hpO))
    · have hpX : p.1 ∈ X j := hp.resolve_left fun h => hpO (hQO (Or.inl h))
      obtain ⟨b, hb, hpb⟩ := mem_iUnion₂.1 (htC ⟨p, ⟨hpX, hpO⟩, rfl⟩)
      have hb' := hC' b (ht b hb)
      exact hS' p (Or.inr (mem_iUnion₂.2 ⟨b, hb, hUB b hb'.1 hb'.2 ⟨hpX, hpb⟩⟩))
  have hall : ∀ k : ℕ, R (Nat.card G + 1 - k) := by
    intro k
    induction k with
    | zero =>
      refine ⟨F, hF, fun _ _ => .rfl, fun p hp => hS p (hp.resolve_right fun h => ?_)⟩
      have h1 : Nat.card G + 1 ≤ Nat.card (stabilizer G p.1) := h
      have h2 := Subgroup.card_le_card_group (stabilizer G p.1)
      omega
    | succ k ih =>
      by_cases hk : k < Nat.card G + 1
      · refine step _ ?_
        rwa [show Nat.card G + 1 - (k + 1) + 1 = Nat.card G + 1 - k by omega]
      · rwa [show Nat.card G + 1 - (k + 1) = Nat.card G + 1 - k by omega]
  obtain ⟨F', hF', hQ', hS'⟩ := hall (Nat.card G + 1)
  refine ⟨F', hF', hQ', fun p => hS' p (Or.inr ?_)⟩
  change Nat.card G + 1 - (Nat.card G + 1) ≤ _
  omega

omit [FiniteDimensional ℝ V] [Finite G] [T2Space M] [ContinuousConstSMul G M] in
/-- A map which is settled at all points has only finitely many zeros. -/
theorem finite_zeros_of_settled {F : C(M × I, V)} (hS : ∀ p, Settled P F p) :
    {p | F p = 0}.Finite := by
  refine (isClosed_singleton.preimage F.continuous).isCompact.finite
    (isDiscrete_iff_nhdsNE.2 fun p hp => ?_)
  rw [← disjoint_iff, Filter.disjoint_principal_right]
  filter_upwards [(hS p hp).1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with q h1 h2 h3
  exact h2 (h1 h3)

/-- The map `v ↦ v / max (1, ‖v‖)` applied to the values of a map. -/
def clamp (F : C(M × I, V)) : C(M × I, V) :=
  ⟨fun p => (max 1 ‖F p‖)⁻¹ • F p, by
    have h : Continuous fun p => (max 1 ‖F p‖)⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun p => (lt_max_of_lt_left one_pos).ne'
    exact h.smul F.continuous⟩

omit [MulAction G M] [FiniteDimensional ℝ V] [Finite G] [T2Space M] [CompactSpace M]
  [ContinuousConstSMul G M] [Group G] in
theorem clamp_eq_of_norm_le {F : C(M × I, V)} {p : M × I} (h : ‖F p‖ ≤ 1) : clamp F p = F p := by
  change (max 1 ‖F p‖)⁻¹ • F p = F p
  rw [max_eq_left h, inv_one, one_smul]

omit [MulAction G M] [FiniteDimensional ℝ V] [Finite G] [T2Space M] [CompactSpace M]
  [ContinuousConstSMul G M] [Group G] in
theorem norm_clamp_le (F : C(M × I, V)) (p : M × I) : ‖clamp F p‖ ≤ 1 := by
  change ‖(max 1 ‖F p‖)⁻¹ • F p‖ ≤ 1
  have h : 0 < max 1 ‖F p‖ := lt_max_of_lt_left one_pos
  rw [norm_smul, norm_inv, Real.norm_of_nonneg h.le, inv_mul_le_one₀ h]
  exact le_max_right _ _

omit [FiniteDimensional ℝ V] [Finite G] [T2Space M] [CompactSpace M] in
theorem Settled.clamp {F : C(M × I, V)} (hF : ∀ (g : G) x s, F (g • x, s) = ρ g (F (x, s)))
    {p : M × I} (h : Settled P F p) : Settled P (clamp F) p := by
  by_cases h0 : F p = 0
  · refine h.congr hF (fun g x s => ?_) ?_
    · change (max 1 ‖F (g • x, s)‖)⁻¹ • F (g • x, s) = ρ g ((max 1 ‖F (x, s)‖)⁻¹ • F (x, s))
      rw [hF, LinearIsometryEquiv.norm_map, map_smul]
    · have h1 : ‖F p‖ < 1 := by rw [h0, norm_zero]; exact one_pos
      filter_upwards [F.continuous.norm.continuousAt.eventually_lt continuousAt_const h1] with q hq
      exact clamp_eq_of_norm_le hq.le
  · exact settled_of_ne_zero (smul_ne_zero (inv_ne_zero (lt_max_of_lt_left one_pos).ne') h0)

/-- **The zeros of an equivariant map on the cylinder.** The map `F` is equivariant with values in
the unit ball, it has only finitely many zeros, all of them outside `A × [0, 1]` and the ends, and
it has product form at each orbit of zeros, for a normal model with the condition `P`. -/
structure HasProductZeros (P : ∀ a : M, NormalDatum ρ a → Prop) (A : Set M) (F : C(M × I, V)) :
    Prop where
  equivariant : ∀ (g : G) x s, F (g • x, s) = ρ g (F (x, s))
  norm_le : ∀ p, ‖F p‖ ≤ 1
  finite : {p | F p = 0}.Finite
  ne_zero : ∀ x ∈ A, ∀ s, F (x, s) ≠ 0
  ne_zero_left : ∀ x, F (x, 0) ≠ 0
  ne_zero_right : ∀ x, F (x, 1) ≠ 0
  exists_productForm : ∀ x s, F (x, s) = 0 →
    ∃ (y : M) (N : NormalDatum ρ y), y ∈ orbit G x ∧ P y N ∧ N.ProductForm F s

/-- **Extension from a closed invariant set.** Let `dim M^K ≤ dim S(V)^K` for the isotropy groups of
the points outside `A`, with normal models with the condition `P` where the dimensions are equal.
Let `F₀` be an equivariant map, and let `N ⊇ A` be a closed invariant set such that `F₀` has only
finitely many zeros over `N`, none of them over `A` or at the ends, and product form over `N` at
each of them, where `N` contains a neighbourhood in the fixed directions. There is a map with the
properties of `HasProductZeros` which agrees with `F₀` over `N` and at the ends. -/
theorem exists_extension_of_productFormOn (hM : IsLocallyLinear G M) {A N : Set M}
    (hd : ∀ x ∉ A, DimLE ρ x)
    (hP : ∀ x ∉ A, DimEq ρ x → ∃ (y : M) (D : NormalDatum ρ y), y ∈ orbit G x ∧ P y D)
    (hN : IsClosed N) (hNi : ∀ g : G, ∀ x ∈ N, g • x ∈ N) (hAN : A ⊆ N) {F₀ : C(M × I, V)}
    (hF₀ : ∀ (g : G) x s, F₀ (g • x, s) = ρ g (F₀ (x, s))) (h0 : ∀ x, ‖F₀ (x, 0)‖ = 1)
    (h1 : ∀ x, ‖F₀ (x, 1)‖ = 1) (hb : ∀ x ∈ N, ∀ s, ‖F₀ (x, s)‖ ≤ 1)
    (hA : ∀ x ∈ A, ∀ s, F₀ (x, s) ≠ 0) (hfin : {p | p.1 ∈ N ∧ F₀ p = 0}.Finite)
    (hform : ∀ x ∈ N, ∀ s, F₀ (x, s) = 0 → ∃ (y : M) (D : NormalDatum ρ y), y ∈ orbit G x ∧ P y D ∧
      (∀ᶠ u : D.tube.fix in 𝓝 0, D.tube.e u ∈ N) ∧ D.ProductFormOn N F₀ s) :
    ∃ F : C(M × I, V), HasProductZeros P A F ∧ (∀ x, F (x, 0) = F₀ (x, 0)) ∧
      (∀ x, F (x, 1) = F₀ (x, 1)) ∧ ∀ x ∈ N, ∀ s, F (x, s) = F₀ (x, s) := by
  classical
  let E : Set (M × I) := {p | p.2 = 0 ∨ p.2 = 1}
  have hE : IsClosed E := (isClosed_singleton.preimage continuous_snd).union
    (isClosed_singleton.preimage continuous_snd)
  have hE0 (p) (hp : p ∈ E) : F₀ p ≠ 0 := by
    obtain ⟨x, s⟩ := p
    intro h
    rcases hp with rfl | rfl
    · simpa [h] using h0 x
    · simpa [h] using h1 x
  -- product form at the zeros over `N`
  have key (Z : Finset (M × I)) (hZ : (Z : Set (M × I)) ⊆ {p | p.1 ∈ N ∧ F₀ p = 0}) :
      ∃ F : C(M × I, V), (∀ (g : G) x s, F (g • x, s) = ρ g (F (x, s))) ∧
        (∀ p ∈ E, F =ᶠ[𝓝 p] F₀) ∧ (∀ x ∈ N, ∀ s, F (x, s) = F₀ (x, s)) ∧
          ∀ p ∈ Z, Settled P F p := by
    induction Z using Finset.induction_on with
    | empty => exact ⟨F₀, hF₀, fun _ _ => .rfl, fun _ _ _ => rfl, by simp⟩
    | insert z Z hz ih =>
      obtain ⟨F₁, hF₁, hE₁, hN₁, hS₁⟩ := ih fun p hp => hZ (Finset.mem_insert_of_mem hp)
      obtain ⟨x₀, s₀⟩ := z
      obtain ⟨hx₀, hz0⟩ := hZ (Finset.mem_insert_self _ _)
      let Q : Set (M × I) := E ∪ ⋃ g : G, (fun p : M × I => (g • p.1, p.2)) '' (Z : Set (M × I))
      have hQ : IsClosed Q := hE.union (isClosed_iUnion_of_finite fun g =>
        (Z.finite_toSet.image _).isClosed)
      have hQi (g : G) (x : M) (s : I) (h : (x, s) ∈ Q) : (g • x, s) ∈ Q := by
        refine h.imp id fun h => ?_
        obtain ⟨g', p, hp, h⟩ := mem_iUnion.1 h
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
        exact mem_iUnion.2 ⟨g * g', p, hp, Prod.ext (mul_smul _ _ _) rfl⟩
      by_cases hz' : (x₀, s₀) ∈ Q
      · refine ⟨F₁, hF₁, hE₁, hN₁, fun p hp => ?_⟩
        rcases Finset.mem_insert.1 hp with rfl | hp
        · obtain ⟨g, p, hp, h⟩ := mem_iUnion.1 (hz'.resolve_left fun h => hE0 _ h hz0)
          exact h ▸ (hS₁ p hp).smul hF₁ g
        · exact hS₁ p hp
      obtain ⟨_, D, ⟨g₀, rfl⟩, hPD, hDN, hD⟩ := hform x₀ hx₀ s₀ hz0
      change NormalDatum ρ (g₀ • x₀) at D
      have hproj : ∀ᶠ p : D.T × I in 𝓝 (0, s₀), D.tube.e (D.tube.proj p.1) ∈ N := by
        have hc : Continuous fun p : D.T × I => D.tube.proj p.1 := by fun_prop
        have h2 := hc.tendsto (0, s₀)
        rw [map_zero] at h2
        exact h2.eventually hDN
      have hiso : ∀ᶠ p : D.tube.fix × I in 𝓝 (0, s₀),
          F₁ (D.tube.e p.1, p.2) = 0 → p = (0, s₀) := by
        have h2 : ∀ᶠ q : M × I in 𝓝 (g₀ • x₀, s₀), ∀ z ∈ {p | p.1 ∈ N ∧ F₀ p = 0},
            z ≠ (g₀ • x₀, s₀) → q ≠ z := by
          refine (eventually_all_finite hfin).2 fun z _ => ?_
          by_cases h : z = (g₀ • x₀, s₀)
          · exact Eventually.of_forall fun _ h' => (h' h).elim
          · filter_upwards [isOpen_ne.mem_nhds (Ne.symm h)] with q hq _
            exact hq
        have hc : Continuous fun p : D.tube.fix × I => (D.tube.e p.1, p.2) := by fun_prop
        have h3 := hc.tendsto (0, s₀)
        rw [ZeroMemClass.coe_zero, D.tube.apply_zero] at h3
        have h4 := (continuous_fst.tendsto ((0 : D.tube.fix), s₀)).eventually hDN
        filter_upwards [h3.eventually h2, h4] with ⟨u, s⟩ h5 h6 h7
        by_contra h
        refine h5 (D.tube.e u, s) ⟨h6, by rw [← hN₁ _ h6]; exact h7⟩ (fun h8 => h ?_) rfl
        obtain ⟨h9, rfl⟩ := Prod.ext_iff.1 h8
        refine Prod.ext (Subtype.ext (D.tube.isOpenEmbedding.injective ?_)) rfl
        rw [ZeroMemClass.coe_zero, D.tube.apply_zero]
        exact h9
      obtain ⟨F₂, hF₂, hQ₂, hne₂, hS₂⟩ := exists_productForm hF₁ hQ hQi D hPD
        (fun h => hz' (by simpa using hQi g₀⁻¹ _ _ h)) hiso (hD.and hproj)
      refine ⟨F₂, hF₂, fun p hp => (hQ₂ p (Or.inl hp)).trans (hE₁ p hp), fun x hx s => ?_,
        fun p hp => ?_⟩
      · rw [← hN₁ x hx]
        by_contra h
        obtain ⟨g, t, ⟨h2, h3⟩, rfl, h4⟩ := hne₂ x s h
        have h5 : D.tube.e t ∈ N := by simpa using hNi g⁻¹ _ hx
        refine h4 ?_
        rw [hN₁ _ h5, hN₁ _ h3]
        exact h2 h5
      · rcases Finset.mem_insert.1 hp with rfl | hp
        · have := hS₂.smul hF₂ g₀⁻¹
          rwa [inv_smul_smul] at this
        · exact (hS₁ p hp).congr hF₁ hF₂
            (hQ₂ p (Or.inr (mem_iUnion.2 ⟨1, p, hp, Prod.ext (one_smul _ _) rfl⟩)))
  obtain ⟨F₁, hF₁, hE₁, hN₁, hS₁⟩ := key hfin.toFinset (by simp)
  -- the induction over the isotropy groups
  obtain ⟨F₂, hF₂, hQ₂, hS₂⟩ := exists_settled_extension hM hd hP hF₁
    (Q := E ∪ Prod.fst ⁻¹' N) (hE.union (hN.preimage continuous_fst))
    (fun x hx s => Or.inr (hAN hx)) fun p hp => by
      by_cases hz : F₁ p = 0
      · rcases hp with hp | hp
        · exact (hE0 p hp ((hE₁ p hp).eq_of_nhds ▸ hz)).elim
        · exact hS₁ p (hfin.mem_toFinset.2 ⟨hp, by rw [← hz]; exact (hN₁ p.1 hp p.2).symm⟩)
      · exact settled_of_ne_zero hz
  have hE₂ (p) (hp : p ∈ E) : F₂ p = F₀ p :=
    (hQ₂ p (Or.inl hp)).eq_of_nhds.trans (hE₁ p hp).eq_of_nhds
  have hN₂ (x) (hx : x ∈ N) (s) : F₂ (x, s) = F₀ (x, s) :=
    (hQ₂ (x, s) (Or.inr hx)).eq_of_nhds.trans (hN₁ x hx s)
  have hS (p) : Settled P (clamp F₂) p := (hS₂ p).clamp hF₂
  have h0' (x) : clamp F₂ (x, 0) = F₀ (x, 0) := by
    rw [← hE₂ (x, 0) (Or.inl rfl)]
    exact clamp_eq_of_norm_le (by rw [hE₂ (x, 0) (Or.inl rfl)]; exact (h0 x).le)
  have h1' (x) : clamp F₂ (x, 1) = F₀ (x, 1) := by
    rw [← hE₂ (x, 1) (Or.inr rfl)]
    exact clamp_eq_of_norm_le (by rw [hE₂ (x, 1) (Or.inr rfl)]; exact (h1 x).le)
  have hN' (x) (hx : x ∈ N) (s) : clamp F₂ (x, s) = F₀ (x, s) := by
    rw [← hN₂ x hx s]
    exact clamp_eq_of_norm_le (by rw [hN₂ x hx s]; exact hb x hx s)
  refine ⟨clamp F₂,
    ⟨fun g x s => ?_, norm_clamp_le F₂, finite_zeros_of_settled hS, fun x hx s => ?_,
    fun x => ?_, fun x => ?_, fun x s h => (hS (x, s) h).2⟩, h0', h1', hN'⟩
  · change (max 1 ‖F₂ (g • x, s)‖)⁻¹ • F₂ (g • x, s) = ρ g ((max 1 ‖F₂ (x, s)‖)⁻¹ • F₂ (x, s))
    rw [hF₂, LinearIsometryEquiv.norm_map, map_smul]
  · rw [hN' x (hAN hx) s]
    exact hA x hx s
  · rw [h0']
    exact hE0 _ (Or.inl rfl)
  · rw [h1']
    exact hE0 _ (Or.inr rfl)

/-- **Extension of a map on a closed set and at the ends.** An equivariant map `H` on `N × [0, 1]`
with values in `V`, where `N` is a closed invariant set, and two equivariant maps to the unit sphere
which agree with `H` at the ends have a common equivariant extension to `M × [0, 1]`. -/
theorem exists_equivariant_extension_ends {Φ Ψ : C(M, sphere (0 : V) 1)} (hΦ : IsEquiv ρ Φ)
    (hΨ : IsEquiv ρ Ψ) {N : Set M} (hN : IsClosed N) (hNi : ∀ g : G, ∀ x ∈ N, g • x ∈ N)
    (H : C(N × I, V)) (hH : ∀ (g : G) (x : N) s, H (⟨g • x, hNi g x x.2⟩, s) = ρ g (H (x, s)))
    (h0 : ∀ x : N, H (x, 0) = Φ x) (h1 : ∀ x : N, H (x, 1) = Ψ x) :
    ∃ F : C(M × I, V), (∀ (g : G) x s, F (g • x, s) = ρ g (F (x, s))) ∧ (∀ x, F (x, 0) = Φ x) ∧
      (∀ x, F (x, 1) = Ψ x) ∧ ∀ (x : N) s, F (x, s) = H (x, s) := by
  let act : G →* Equiv.Perm (M × I) :=
    { toFun := fun g => (MulAction.toPerm g).prodCongr (Equiv.refl I)
      map_one' := Equiv.ext fun p => Prod.ext (one_smul G p.1) rfl
      map_mul' := fun g h => Equiv.ext fun p => Prod.ext (mul_smul g h p.1) rfl }
  let ρ' : G →* (V ≃L[ℝ] V) :=
    { toFun := fun g => (ρ g).toContinuousLinearEquiv
      map_one' := by ext v; rw [map_one]; rfl
      map_mul' := fun g h => by ext v; rw [map_mul]; rfl }
  let K : Set (M × I) := Prod.fst ⁻¹' N
  obtain ⟨S, hS, hSN⟩ := EquivHopf.exists_equivariant_vector_extension act
    (fun g => by change Continuous fun p : M × I => (g • p.1, p.2); fun_prop) ρ' (K := K)
    (hN.preimage continuous_fst) (fun g p hp => hNi g p.1 hp)
    (⟨fun p => H (⟨p.1.1, p.2⟩, p.1.2), by fun_prop⟩ : C(K, V)) fun g p => hH g ⟨p.1.1, p.2⟩ p.1.2
  have hSN' (x : N) (s : I) : S (x, s) = H (x, s) := hSN ⟨(x, s), x.2⟩
  have hS' (g : G) (x : M) (s : I) : S (g • x, s) = ρ g (S (x, s)) := hS g (x, s)
  refine ⟨⟨fun p => S p + (1 - (p.2 : ℝ)) • ((Φ p.1 : V) - S (p.1, 0)) +
    (p.2 : ℝ) • ((Ψ p.1 : V) - S (p.1, 1)), by fun_prop⟩, fun g x s => ?_, fun x => ?_, fun x => ?_,
    fun x s => ?_⟩
  · change S (g • x, s) + (1 - (s : ℝ)) • ((Φ (g • x) : V) - S (g • x, 0)) +
      (s : ℝ) • ((Ψ (g • x) : V) - S (g • x, 1)) = ρ g (S (x, s) + (1 - (s : ℝ)) •
        ((Φ x : V) - S (x, 0)) + (s : ℝ) • ((Ψ x : V) - S (x, 1)))
    rw [hS', hS', hS', hΦ, hΨ]
    simp only [map_add, map_sub, map_smul]
  · simp
  · simp
  · change S (x, s) + (1 - (s : ℝ)) • ((Φ x : V) - S (x, 0)) + (s : ℝ) • ((Ψ x : V) - S (x, 1)) = _
    rw [hSN', hSN', hSN', h0, h1, sub_self, sub_self, smul_zero, smul_zero, add_zero, add_zero]

/-- **Extension of an equivariant homotopy.** Let `Φ` and `Ψ` be equivariant maps from `M` to the
unit sphere of `V`, and let `h` be an equivariant homotopy between their restrictions to a closed
invariant set `A`. Suppose that `dim M^K ≤ dim S(V)^K` for the isotropy groups `K` of the points
outside `A`, and let there be normal models with the condition `P` where the dimensions are equal.
There is an equivariant map `F` from `M × [0, 1]` to the unit ball which extends `Φ`, `Ψ` and `h`
and has only finitely many zeros, with product form at each of them. -/
theorem exists_extension_of_homotopy (hM : IsLocallyLinear G M) {A : Set M} (hA : IsClosed A)
    (hAi : ∀ g : G, ∀ x ∈ A, g • x ∈ A) (hd : ∀ x ∉ A, DimLE ρ x)
    (hP : ∀ x ∉ A, DimEq ρ x → ∃ (y : M) (D : NormalDatum ρ y), y ∈ orbit G x ∧ P y D)
    {Φ Ψ : C(M, sphere (0 : V) 1)} (hΦ : IsEquiv ρ Φ) (hΨ : IsEquiv ρ Ψ)
    (h : C(A × I, sphere (0 : V) 1))
    (hh : ∀ (g : G) (x : A) s, (h (⟨g • x, hAi g x x.2⟩, s) : V) = ρ g (h (x, s)))
    (h0 : ∀ x : A, h (x, 0) = Φ x) (h1 : ∀ x : A, h (x, 1) = Ψ x) :
    ∃ F : C(M × I, V), HasProductZeros P A F ∧ (∀ x, F (x, 0) = Φ x) ∧ (∀ x, F (x, 1) = Ψ x) ∧
      ∀ (x : A) s, F (x, s) = h (x, s) := by
  obtain ⟨F₀, hF₀, h2, h3, h4⟩ := exists_equivariant_extension_ends hΦ hΨ hA hAi
    ⟨fun p => (h p : V), by fun_prop⟩ hh (fun x => congrArg Subtype.val (h0 x))
    fun x => congrArg Subtype.val (h1 x)
  have h5 (x) (hx : x ∈ A) (s) : ‖F₀ (x, s)‖ = 1 := by
    rw [h4 ⟨x, hx⟩ s]
    exact mem_sphere_zero_iff_norm.1 (h (⟨x, hx⟩, s)).2
  have h6 (x) (hx : x ∈ A) (s) : F₀ (x, s) ≠ 0 := fun h' => by simpa [h'] using h5 x hx s
  obtain ⟨F, hF, h7, h8, h9⟩ := exists_extension_of_productFormOn hM hd hP hA hAi subset_rfl hF₀
    (fun x => by rw [h2]; exact mem_sphere_zero_iff_norm.1 (Φ x).2)
    (fun x => by rw [h3]; exact mem_sphere_zero_iff_norm.1 (Ψ x).2)
    (fun x hx s => (h5 x hx s).le) h6
    (finite_empty.subset fun p hp => h6 p.1 hp.1 p.2 hp.2)
    fun x hx s h' => (h6 x hx s h').elim
  exact ⟨F, hF, fun x => (h7 x).trans (h2 x), fun x => (h8 x).trans (h3 x),
    fun x s => (h9 x x.2 s).trans (h4 x s)⟩

end TopComb.EquivariantZeros
