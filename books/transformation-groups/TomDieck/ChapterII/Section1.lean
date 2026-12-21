module

public import TopComb.GCW.AttachCells
public import TopComb.GCW.CellAttachmentHausdorff
public import TopComb.GCW.CellAttachmentHomotopy
public import TopComb.GCW.Discrete
public import TopComb.GCW.InducedPushout
public import TopComb.GCW.Quotient
public import TopComb.GCW.Topology
public import TopComb.GCW.Weyl

/-!
# Chapter II, Section 1: equivariant CW complexes

T. tom Dieck, *Transformation Groups*, Section II.1 (pp. 95–104), in the book's form, from the
library `TopComb.GCW` (whose `Basic` module describes the encoding of relative `G`-complexes).

* Attaching spaces and `G`-cofibrations: (1.1), (1.2).
* Attaching equivariant cells: (1.3) (with the correspondence between `G`-maps `G/H × Dⁿ → X` and
  maps `Dⁿ → X^H`), (1.4) (= Exercise 1.17.7), (1.5).
* Relative `G`-complexes: (1.6), subcomplexes (1.7)–(1.9), attaching cells (1.10), quotients
  (1.11) (and Exercise 1.17.1), points with isotropy in a closed family (1.12).
* Induced complexes `G ×_H Y` (1.13) and Exercise 1.17.6; fixed point sets as `WH`-complexes
  (1.14) and Exercise 1.17.5.
* Discrete groups: (1.15), (1.16).

The group is a topological group; where the book's standing hypothesis "locally compact Hausdorff"
is used (adjunction spaces with a continuous action), it is assumed. A relative `G`-complex `(X, A)`
of the book is `TopComb.RelGCWComplex G univ A`; its `n`-skeleton `X_n` is `K.skeleton n`. Disks
are cubes `[-1, 1]ⁿ` (`TopComb.CubeDisk`), characteristic maps of cells `G/H × Dⁿ` are given by
their adjoints `Dⁿ → X^H`, and homotopies are parametrized as `I × X`.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval TopComb
open scoped ContDiff

namespace TomDieck

universe u v

/-! ### Attaching spaces -/

section Attaching

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Proposition II(1.1).** For a closed subspace `A ⊆ X` and a map `f : A → Y`, the map
`J : Y → Y ∪_f X` is a closed embedding, and `(F, f) : (X, A) → (Y ∪_f X, Y)` is a relative
homeomorphism: `F` maps `X ∖ A` homeomorphically onto the open complement of `J(Y)`, and
`Y ∪_f X` carries the final topology for `F` and `J`. -/
theorem proposition_II_1_1 {A : Set X} (hA : IsClosed A) (f : C(A, Y)) :
    IsClosedEmbedding (AdjunctionSpace.inr : Y → AdjunctionSpace A f) ∧
      IsOpenEmbedding (fun x : (Aᶜ : Set X) ↦ (AdjunctionSpace.inl (x : X) : AdjunctionSpace A f)) ∧
      (AdjunctionSpace.inl : X → AdjunctionSpace A f) '' Aᶜ = (range AdjunctionSpace.inr)ᶜ ∧
      ∀ S : Set (AdjunctionSpace A f),
        IsClosed S ↔ IsClosed (AdjunctionSpace.inl ⁻¹' S) ∧ IsClosed (AdjunctionSpace.inr ⁻¹' S) :=
  ⟨AdjunctionSpace.isClosedEmbedding_inr hA f.continuous,
    AdjunctionSpace.isOpenEmbedding_inl_compl hA, AdjunctionSpace.image_inl_compl,
    fun _ ↦ AdjunctionSpace.isClosed_iff⟩

/-- **Proposition II(1.2).** If `A ⊆ X` is a `G`-cofibration, then `J(Y) ⊆ Y ∪_f X` is a
`G`-cofibration. -/
theorem proposition_II_1_2 {G : Type v} [Group G] [TopologicalSpace G] [MulAction G X]
    [MulAction G Y] {A : Set X} (f : C(A, Y)) (h : AdjunctionSpace.IsEquivariantGluing G A f)
    (hcof : IsGCofibration G A) :
    letI := AdjunctionSpace.mulAction h
    IsGCofibration G (range (AdjunctionSpace.inr : Y → AdjunctionSpace A f)) :=
  AdjunctionSpace.IsGCofibration.range_inr hcof f.continuous h

end Attaching

/-! ### Attaching equivariant cells -/

section Cells

/-- **Display II(1.3).** For a locally compact group `G`, a `G`-space `A`, closed subgroups `H_j`
and attaching maps `G/H_j × S^{n-1} → A` (given by their adjoints `S^{n-1} → A^{H_j}`), the pushout
of `G`-spaces attaching the cells `G/H_j × Dⁿ` exists and `i : A → X` is a closed embedding: `X`
is obtained from `i(A)` by attaching the cells, with the given attaching maps. -/
theorem display_II_1_3 {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] {A : Type u} [TopologicalSpace A] [MulAction G A] [ContinuousSMul G A]
    {ι : Type u} (H : ι → Subgroup G) (hH : ∀ j, IsClosed (H j : Set G)) (n : ℕ)
    (ψ : ι → C(Metric.sphere (0 : Fin n → ℝ) 1, A)) (hψ : ∀ j, ∀ h ∈ H j, ∀ s, h • ψ j s = ψ j s) :
    ∃ (Z : Type u) (_ : TopologicalSpace Z) (_ : MulAction G Z) (_ : ContinuousSMul G Z)
      (i : C(A, Z)), (∀ (g : G) a, i (g • a) = g • i a) ∧ IsClosedEmbedding i ∧
      ∃ (c : GCellAttachment.{u, u, u} G (range i) univ n) (e : ι ≃ c.ι),
        ∀ j, c.isotropy (e j) = H j ∧ ∀ s : Metric.sphere (0 : Fin n → ℝ) 1,
          c.charMap (e j) ⟨s, Metric.sphere_subset_closedBall s.2⟩ = i (ψ j s) :=
  exists_gCellAttachment_adjunction H n hH ψ hψ

/-- **Display II(1.3), p. 97.** `G`-maps `ψ : G/H × Z → X` correspond bijectively to maps
`ψ' : Z → X^H`, by `ψ (gH, z) = g • ψ' z`. -/
theorem display_II_1_3_adjoint {G : Type v} {X : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    (H : Subgroup G) (Z : Type*) [TopologicalSpace Z] :
    ∃ e : {Φ : C((G ⧸ H) × Z, X) // ∀ (g : G) (q : G ⧸ H) (z : Z), Φ (g • q, z) = g • Φ (q, z)} ≃
        {φ : C(Z, X) // ∀ h ∈ H, ∀ z, h • φ z = φ z},
      (∀ Φ z, (e Φ).1 z = Φ.1 (((1 : G) : G ⧸ H), z)) ∧
        ∀ φ (g : G) z, (e.symm φ).1 ((g : G ⧸ H), z) = g • φ.1 z :=
  ⟨orbitProdEquiv H Z, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

variable {G : Type v} {X : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- **Display II(1.4)** (Exercise II.1.17.7). If `X` is obtained from a Hausdorff space `A` by
attaching equivariant cells (closed isotropy groups), then `X` is Hausdorff. -/
theorem display_II_1_4 {A : Set X} {n : ℕ} (c : GCellAttachment G A univ n) (hA : IsClosed A)
    [T2Space A] : T2Space X :=
  have := c.t2Space hA
  (Homeomorph.Set.univ X).symm.isEmbedding.t2Space

/-- **Exercise II.1.17.7**: the proof of (1.4). -/
theorem exercise_II_1_17_7 {A : Set X} {n : ℕ} (c : GCellAttachment G A univ n)
    (hA : IsClosed A) [T2Space A] : T2Space X :=
  display_II_1_4 c hA

omit [IsTopologicalGroup G] in
/-- **Proposition II(1.5).** Let `X` be obtained from `A` by attaching `n`-cells, `f : X → Y` a
`G`-map, and for each cell `j` let `k_j` be a homotopy of `f ∘ φ_j` relative to the boundary,
with values in `Y^{H_j}` (the adjoint of a `G`-homotopy of `G/H_j × Dⁿ`). There is a unique
`G`-homotopy of `f` relative to `A` given on the cells by `(t, g • φ_j x) ↦ g • k_j (t, x)`. -/
theorem proposition_II_1_5 {A : Set X} {n : ℕ} (c : GCellAttachment G A univ n)
    (hA : IsClosed A) {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    (f : C(X, Y)) (hf : ∀ (g : G) x, f (g • x) = g • f x) (k : c.ι → C(I × CubeDisk n, Y))
    (hkfix : ∀ j, ∀ h ∈ c.isotropy j, ∀ p, h • k j p = k j p)
    (hk0 : ∀ j x, k j (0, x) = f (c.charMap j x))
    (hkrel : ∀ j t (x : CubeDisk n), ‖(x : Fin n → ℝ)‖ = 1 → k j (t, x) = f (c.charMap j x)) :
    ∃! F : C(I × X, Y), (∀ (g : G) t x, F (t, g • x) = g • F (t, x)) ∧ (∀ x, F (0, x) = f x) ∧
      (∀ t, ∀ a ∈ A, F (t, a) = f a) ∧
        ∀ j t (g : G) x, F (t, g • c.charMap j x) = g • k j (t, x) := by
  obtain ⟨F, hFc, hFG, hF0, hFA, hFcell⟩ := c.exists_homotopy_rel hA f f.continuous.continuousOn
    (fun g b _ ↦ hf g b) k hkfix hk0 hkrel
  have hcont : Continuous F := by
    rw [← continuousOn_univ, ← univ_prod_univ]
    exact hFc
  refine ⟨⟨F, hcont⟩, ⟨fun g t x ↦ hFG g t x trivial, fun x ↦ hF0 x trivial, hFA, hFcell⟩,
    fun F' ⟨_, _, hF'A, hF'cell⟩ ↦ ContinuousMap.ext fun p ↦ ?_⟩
  exact c.eqOn_of_extend (F := F') (F' := F) (fun t x hx ↦ (hF'A t x hx).trans (hFA t x hx).symm)
    (fun j t g x ↦ (hF'cell j t g x).trans (hFcell j t g x).symm) ⟨trivial, trivial⟩

end Cells

/-! ### Relative `G`-complexes -/

section Complexes

variable {G : Type v} {X : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] {A : Set X}

/-- **Proposition II(1.6)(i).** A relative `G`-complex `(X, A)` with Hausdorff `A` is Hausdorff. -/
theorem proposition_II_1_6_i [IsTopologicalGroup G] [ContinuousSMul G X]
    (K : RelGCWComplex G (univ : Set X) A) [T2Space A] : T2Space X :=
  have := K.t2Space
  (Homeomorph.Set.univ X).symm.isEmbedding.t2Space

/-- **Proposition II(1.6)(ii).** The skeleta `X_n` are closed. -/
theorem proposition_II_1_6_ii (K : RelGCWComplex G (univ : Set X) A) (n : ℕ) :
    IsClosed (K.skeleton n) :=
  K.isClosed_skeletonLT (n + 1)

/-- **Proposition II(1.6)(iii).** `C ⊆ X` is closed if and only if `C ∩ E` is closed in `E` for each
closed cell `E` and `C ∩ A` is closed in `A`. -/
theorem proposition_II_1_6_iii [ContinuousSMul G X] (K : RelGCWComplex G (univ : Set X) A)
    (S : Set X) :
    IsClosed S ↔ (∀ n (j : K.cell n), IsClosed ((↑) ⁻¹' S : Set (K.closedCell n j))) ∧
      IsClosed ((↑) ⁻¹' S : Set A) := by
  rw [K.isClosed_iff_closedCell (subset_univ S), and_comm,
    K.isClosed_base.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed,
    Subtype.image_preimage_coe, inter_comm]

/-- **Proposition II(1.6)(iv).** A compact subset of `X` is contained in the union of `A` with
finitely many (open) cells. -/
theorem proposition_II_1_6_iv [IsTopologicalGroup G] [ContinuousSMul G X]
    (K : RelGCWComplex G (univ : Set X) A) {S : Set X} (hS : IsCompact S) :
    ∃ J : Finset (Σ n, K.cell n), S ⊆ A ∪ ⋃ i ∈ J, K.openCell i.1 i.2 :=
  K.exists_finset_of_isCompact hS (subset_univ S)

variable [ContinuousSMul G X]

/-- **Proposition II(1.7).** A `G`-subcomplex `(E, E₀)` of `(X, A)` is a relative `G`-complex
with filtration `E ∩ X_n`, and `E` is closed in `X`. -/
theorem proposition_II_1_7 (K : RelGCWComplex G (univ : Set X) A) {E E₀ : Set X}
    (hE : K.IsSubcomplex E E₀) :
    (∃ L : RelGCWComplex G E E₀, ∀ n, L.skeleton n = E ∩ K.skeleton n) ∧ IsClosed E :=
  ⟨⟨hE.toRelGCWComplex, fun _ ↦ rfl⟩, hE.isClosed⟩

/-- **Example II(1.8).** `(X, X_n)` and `(X_n, A)` are relative `G`-complexes, and `(X_n, A)` is a
subcomplex of `(X, A)`. -/
theorem example_II_1_8 (K : RelGCWComplex G (univ : Set X) A) (n : ℕ) :
    (∃ L : RelGCWComplex G (univ : Set X) (K.skeleton n),
      ∀ m, L.skeleton m = K.skeleton (max m n)) ∧
    (∃ L : RelGCWComplex G (K.skeleton n) A, ∀ m, L.skeleton m = K.skeleton (min m n)) ∧
    K.IsSubcomplex (K.skeleton n) A := by
  refine ⟨⟨K.relSkeletonLT (n + 1), fun m ↦ ?_⟩,
    ⟨(K.isSubcomplex_skeletonLT (n + 1)).toRelGCWComplex, fun m ↦ ?_⟩,
    K.isSubcomplex_skeletonLT (n + 1)⟩
  · simp only [RelGCWComplex.skeleton, RelGCWComplex.relSkeletonLT_skeletonLT, Nat.succ_max_succ]
  · simp only [RelGCWComplex.skeleton, RelGCWComplex.IsSubcomplex.toRelGCWComplex_skeletonLT]
    rcases le_total m n with h | h
    · rw [min_eq_left h, inter_eq_right.2 (K.skeletonLT_mono (by omega))]
    · rw [min_eq_right h, inter_eq_left.2 (K.skeletonLT_mono (by omega))]

omit [ContinuousSMul G X] in
/-- **Example II(1.9).** The intersection of a (nonempty) family of subcomplexes is a subcomplex;
so is the union if the union of the bases is closed. -/
theorem example_II_1_9 (K : RelGCWComplex G (univ : Set X) A) {ι : Type*} [Nonempty ι]
    {E E₀ : ι → Set X} (h : ∀ i, K.IsSubcomplex (E i) (E₀ i)) :
    K.IsSubcomplex (⋂ i, E i) (⋂ i, E₀ i) ∧
      (IsClosed (⋃ i, E₀ i) → K.IsSubcomplex (⋃ i, E i) (⋃ i, E₀ i)) := by
  refine ⟨?_, RelGCWComplex.IsSubcomplex.iUnion h⟩
  have h' := RelGCWComplex.IsSubcomplex.iInter h
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  rwa [univ_inter, inter_eq_right.2 (iInter_subset_of_subset i₀ (h i₀).base_subset_base)] at h'

/-- **Proposition II(1.10).** If `X` is obtained from a `G`-complex `A` by attaching `n`-cells
along maps into `A_{n-1}`, then `X` is a `G`-complex with skeleta `X_q = A_q` for `q < n` and
`X_q = A_q ∪ (X ∖ A)` (the union with the new cells) for `q ≥ n`. -/
theorem proposition_II_1_10 (K : GCWComplex G A) {n : ℕ} (c : GCellAttachment G A univ n)
    (hc : ∀ j (x : CubeDisk n), ‖(x : Fin n → ℝ)‖ = 1 → c.charMap j x ∈ K.skeletonLT n) :
    ∃ L : GCWComplex G (univ : Set X), (∀ q < n, L.skeleton q = K.skeleton q) ∧
      ∀ q, n ≤ q → L.skeleton q = K.skeleton q ∪ (univ \ A) := by
  refine ⟨K.attachCells c hc, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · exact RelGCWComplex.attachCellsSkeletonLT_of_le K (by omega)
  · exact RelGCWComplex.attachCellsSkeletonLT_of_lt K (by omega)

/-- **Proposition II(1.11).** For a `G`-complex `X` and a subcomplex `A`, the quotient `X/A` (a
`G`-space for locally compact `G`) is a `G`-complex with `n`-skeleton `X_n/A_n`, the image of `X_n`
with the base point. -/
theorem proposition_II_1_11 [LocallyCompactSpace G] (K : GCWComplex G (univ : Set X))
    (hA : K.IsSubcomplex A ∅) :
    ContinuousSMul G (Collapse hA.toSubMulAction) ∧
      ∃ L : GCWComplex G (univ : Set (Collapse hA.toSubMulAction)),
        ∀ n, L.skeleton n = Collapse.mk _ '' K.skeleton n ∪ {Collapse.pt _} :=
  ⟨inferInstance, (RelGCWComplex.quotient hA).ofPoint (Collapse.smul_pt (E := _)),
    fun _ ↦ by simp [RelGCWComplex.skeleton, RelGCWComplex.quotientSkeletonLT]⟩

/-- **Exercise II.1.17.1.** For a relative `G`-complex `(X, A)`, `X/A` is a `G`-complex with
`n`-skeleton `X_n/A`. -/
theorem exercise_II_1_17_1 [LocallyCompactSpace G] (K : RelGCWComplex G (univ : Set X) A) :
    ContinuousSMul G (Collapse K.isSubcomplex_base.toSubMulAction) ∧
      ∃ L : GCWComplex G (univ : Set (Collapse K.isSubcomplex_base.toSubMulAction)),
        ∀ n, L.skeleton n = Collapse.mk _ '' K.skeleton n ∪ {Collapse.pt _} :=
  ⟨inferInstance, (RelGCWComplex.quotient K.isSubcomplex_base).ofPoint (Collapse.smul_pt (E := _)),
    fun _ ↦ by simp [RelGCWComplex.skeleton, RelGCWComplex.quotientSkeletonLT]⟩

omit [ContinuousSMul G X] in
/-- **Proposition II(1.12).** Let `𝔉` be a closed family of subgroups (closed under conjugation
and under passing to larger subgroups). If `A(𝔉)` is closed, then `(X(𝔉), A(𝔉))` is a subcomplex
of `(X, A)`. -/
theorem proposition_II_1_12 (K : RelGCWComplex G (univ : Set X) A) {𝔉 : Set (Subgroup G)}
    (hconj : ∀ H ∈ 𝔉, ∀ g : G, H.map (MulAut.conj g).toMonoidHom ∈ 𝔉)
    (hsup : ∀ H ∈ 𝔉, ∀ H' : Subgroup G, H ≤ H' → H' ∈ 𝔉)
    (hA : IsClosed (A ∩ RelGCWComplex.isotropyIn 𝔉)) :
    K.IsSubcomplex (RelGCWComplex.isotropyIn 𝔉) (A ∩ RelGCWComplex.isotropyIn 𝔉) := by
  simpa using K.isSubcomplex_isotropyIn hconj hsup hA

end Complexes

/-! ### Induced complexes and fixed point sets -/

section Induced

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] {H : Subgroup G} {Y : Type u} [MulAction H Y] [TopologicalSpace Y]
  [ContinuousSMul H Y]

/-- **Proposition II(1.13).** For a closed subgroup `H` of a locally compact group `G` and an
`H`-complex `Y`, the space `X = G ×_H Y` is a `G`-complex with `n`-skeleton `G ×_H Y_n`. If `E` is
an (open, closed) `n`-cell of type `H/K` of `Y`, then `G ×_H E` is an (open, closed) `n`-cell of
type `G/K` of `X`. -/
theorem proposition_II_1_13 (hH : IsClosed (H : Set G)) (K : GCWComplex H (univ : Set Y)) :
    ∃ L : GCWComplex G (univ : Set (TwistedProduct H Y)),
      (∀ n, L.skeleton n = TwistedProduct.induced H (K.skeleton n)) ∧
      ∀ n, ∃ c : GCellAttachment.{max u v, v, u} G (L.skeletonLT n) (L.skeletonLT (n + 1)) n,
        ∃ e : K.cell n ≃ c.ι, ∀ j, c.isotropy (e j) = (K.isotropy n j).map H.subtype ∧
          c.openCell (e j) = TwistedProduct.induced H (K.openCell n j) ∧
          c.closedCell (e j) = TwistedProduct.induced H (K.closedCell n j) :=
  ⟨(K.induce hH).copy TwistedProduct.induced_univ.symm TwistedProduct.induced_empty.symm,
    fun _ ↦ rfl, fun n ↦ ⟨(K.cells n).induce hH (K.isClosed_skeletonLT n), Equiv.refl _,
      fun j ↦ ⟨rfl, (K.cells n).induce_openCell hH _ j, (K.cells n).induce_closedCell hH _ j⟩⟩⟩

/-- **Exercise II.1.17.6.** For a closed subgroup `H` of a locally compact group `G`, induction
`Y ↦ G ×_H Y` carries the pushout of `H`-spaces attaching `X` to `Y` along `f : A → Y` to the
pushout of `G`-spaces attaching `G ×_H X` to `G ×_H Y` along `G ×_H f`: there is a
`G`-homeomorphism `G ×_H (Y ∪_f X) ≅ (G ×_H Y) ∪_{G ×_H f} (G ×_H X)` compatible with the maps from
`G ×_H X` and `G ×_H Y`. -/
theorem exercise_II_1_17_6 (hH : IsClosed (H : Set G)) {X : Type u} [MulAction H X]
    [TopologicalSpace X] [ContinuousSMul H X] {A : Set X} {f : A → Y}
    (h : AdjunctionSpace.IsEquivariantGluing H A f) :
    letI := AdjunctionSpace.mulAction h
    letI := AdjunctionSpace.mulAction (TwistedProduct.isEquivariantGluing_induced h)
    ∃ Φ : TwistedProduct H (AdjunctionSpace A f) ≃ₜ
        AdjunctionSpace (TwistedProduct.induced H A) (TwistedProduct.inducedGluing (f := f)),
      (∀ g x, Φ (TwistedProduct.mk g (AdjunctionSpace.inl x)) =
        AdjunctionSpace.inl (TwistedProduct.mk g x)) ∧
      (∀ g y, Φ (TwistedProduct.mk g (AdjunctionSpace.inr y)) =
        AdjunctionSpace.inr (TwistedProduct.mk g y)) ∧
      ∀ (g : G) z, Φ (g • z) = g • Φ z :=
  TwistedProduct.exists_adjunctionHomeomorph h hH

end Induced

/-- **Exercise II.1.17.5.** For a group `H` acting on `X` and `Y`, a closed invariant `A ⊆ X` and
an equivariant map `f : A → Y`, `(Y ∪_f X)^H` is obtained from `Y^H` by attaching `X^H` via
`f^H : A^H → Y^H` (when the fixed point sets are closed): the canonical map is a homeomorphism
`Y^H ∪_{f^H} X^H ≅ (Y ∪_f X)^H`. -/
theorem exercise_II_1_17_5 {H : Type v} [Group H] {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [MulAction H X] [MulAction H Y] {A : Set X} {f : A → Y}
    (h : AdjunctionSpace.IsEquivariantGluing H A f) (hA : IsClosed A) (hf : Continuous f)
    (hX : IsClosed (MulAction.fixedPoints H X)) (hY : IsClosed (MulAction.fixedPoints H Y)) :
    letI := AdjunctionSpace.mulAction h
    ∃ e : AdjunctionSpace (AdjunctionSpace.fixedBase H A) (AdjunctionSpace.fixedGluing h) ≃ₜ
        MulAction.fixedPoints H (AdjunctionSpace A f),
      (∀ x, (e (AdjunctionSpace.inl x) : AdjunctionSpace A f) = AdjunctionSpace.inl (x : X)) ∧
      ∀ y, (e (AdjunctionSpace.inr y) : AdjunctionSpace A f) = AdjunctionSpace.inr (y : Y) := by
  let := AdjunctionSpace.mulAction h
  let e := (AdjunctionSpace.isClosedEmbedding_fixedMap h hA hf hX hY).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (AdjunctionSpace.range_fixedMap h))
  exact ⟨e, fun _ ↦ rfl, fun _ ↦ rfl⟩

section FixedPoints

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] (J : ModelWithCorners ℝ E M)
  {G : Type v} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup J ∞ G]
  [CompactSpace G] {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

include J in
/-- **Proposition II(1.14).** Let `G` be a compact Lie group, `H` a closed subgroup and `X` a
`G`-complex. Then `X^H` is a `WH`-complex (`WH = NH/H`, acting on `X^H`) with `n`-skeleton
`X_n^H`. -/
theorem proposition_II_1_14 (K : GCWComplex G (univ : Set X)) {H : Subgroup G}
    (hH : IsClosed (H : Set G)) :
    ∃ L : GCWComplex (NormalizerQuotient H) (univ : Set (MulAction.fixedPoints H X)),
      ∀ n, L.skeleton n = (↑) ⁻¹' K.skeleton n := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup J ∞
  have : T2Space (∅ : Set X) := ⟨fun x ↦ x.2.elim⟩
  have : T2Space X := proposition_II_1_6_i K
  refine ⟨((K.fixedPointsOfLieGroup J hH).toWeyl H inter_subset_right
    (isClosed_fixedPoints_of_subgroup H)).copy (by simp) (by simp), fun n ↦ ?_⟩
  ext y
  simp only [RelGCWComplex.skeleton, RelGCWComplex.copy_skeletonLT,
    RelGCWComplex.toWeyl_skeletonLT, RelGCWComplex.fixedPointsOfLieGroup_skeletonLT,
    mem_preimage, mem_inter_iff, and_iff_left_iff_imp]
  exact fun _ ↦ y.2

end FixedPoints

/-! ### Discrete groups -/

section Discrete

variable {G : Type v} {X : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- **Proposition II(1.15).** A CW complex with a cellular action of a discrete group `G` is a
`G`-complex with the same skeleta. -/
theorem proposition_II_1_15 [T2Space X] {C : Set X} [Topology.CWComplex C]
    (h : IsCellularAction G C) :
    ∃ K : GCWComplex G C, ∀ n : ℕ, K.skeleton n = (Topology.RelCWComplex.skeleton C n : Set X) :=
  ⟨h.toGCWComplex, fun n ↦ by simp [RelGCWComplex.skeleton]⟩

/-- **Proposition II(1.16).** For a discrete group `G` and a subgroup `H`, a (relative)
`G`-complex is an `H`-complex with the same skeleta. -/
theorem proposition_II_1_16 {C D : Set X} (K : RelGCWComplex G C D) (H : Subgroup G) :
    ∃ L : RelGCWComplex H C D, ∀ n, L.skeleton n = K.skeleton n :=
  ⟨K.restrict H, fun _ ↦ rfl⟩

end Discrete

end TomDieck
