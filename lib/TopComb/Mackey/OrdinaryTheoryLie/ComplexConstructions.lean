module

public import TopComb.HomotopyRepresentations.TorusJoins.AttachmentChains
public import TopComb.GCW.RelSubcomplex
public import TopComb.Mackey.OrdinaryTheoryLie.ComplexPairs

/-!
# Constructions with relative `G`-complexes

Relative `G`-complexes of finite dimension, with finitely many cells unless a condition `a` holds
(`GTopPair.IsComplexPair a`):

* the suspension `(I × X, ∂I × X ∪ I × A)` of such a pair `(X, A)` (`IsComplexPair.suspend`);
* the pairs `(X, X_{<n})` and `(X_{<n+1}, X_{<n})` of skeleta (`isComplexPair_over`,
  `isComplexPair_layer`), and `(Dⁿ, S^{n-1}) × ⨿_j G/K_j` (`isComplexPair_diskPair`);
* `IsComplexPair.of_iso`: invariance under isomorphisms of pairs;
* `RelGCWComplex.unionBase`: a relative complex `(C, D)` in `X` and a closed `G`-subspace `E` with
  `E ∩ C ⊆ D` give the relative complex `(E ∪ C, E ∪ D)`;
* `GTopPair.collar P`: the pair `(1 × X ∪ I × A, 1 × X ∪ 0 × A)`. It is a complex pair if `A` is a
  `G`-complex and closed in `X` (`IsComplexPair.collar`), for an arbitrary `G`-space `X`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Function Topology unitInterval

namespace TopComb

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G]

open GTopPair

namespace RelGCWComplex

variable {X : Type u} [TopologicalSpace X] [MulAction G X] {C D : Set X} {a : Prop}
  {K : RelGCWComplex.{u, u} G C D}

/-- `B` is obtained from `A` by attaching `n`-cells, finitely many unless `a` holds. -/
def AttachesOr (a : Prop) (A B : Set X) (n : ℕ) : Prop :=
  ∃ c : GCellAttachment.{u, u, u} G A B n, a ∨ Finite c.ι

/-- The finiteness conditions can be verified on any description of the skeleta by cells. -/
theorem IsFiniteOr.of_attachments {N : ℕ} (hN : K.skeletonLT N = C)
    (h : ∀ n, AttachesOr (G := G) a (K.skeletonLT n) (K.skeletonLT (n + 1)) n) :
    K.IsFiniteOr a where
  exists_dim := ⟨N, hN⟩
  finite_cells := by
    by_cases ha : a
    · exact .inl ha
    · exact .inr (finite_cells_of hN fun n =>
        let ⟨c, hc⟩ := h n
        ⟨c, hc.resolve_left ha⟩)

theorem IsFiniteOr.cylinder [ContinuousSMul G X] (hK : K.IsFiniteOr a) :
    K.cylinder.IsFiniteOr a := by
  obtain ⟨N, hN⟩ := hK.exists_dim
  refine .of_attachments (N := N + 1) ?_ fun n => ?_
  · change cylBase (C := C) (D := D) ∪ {p : GCyl X | p.2 ∈ K.skeletonLT N} = _
    rw [hN]
    exact union_eq_right.2 fun p hp => hp.elim (·.2) (K.base_subset ·)
  · cases n with
    | zero =>
      change AttachesOr a (cylBase (C := C) (D := D)) (K.cylSkeletonLT 1) 0
      rw [cylSkeletonLT_one]
      exact ⟨GCellAttachment.empty.{u, u, u} G _ (fun g _ hp => K.smul_mem_cylBase g hp) 0,
        .inr (inferInstanceAs (Finite PEmpty))⟩
    | succ m => exact ⟨K.cylCells m, hK.finite_cell m⟩

theorem IsFiniteOr.relSkeletonLT (hK : K.IsFiniteOr a) (n : ℕ) :
    (K.relSkeletonLT n).IsFiniteOr a := by
  obtain ⟨N, hN⟩ := hK.skeletonLT_eq
  refine .of_attachments (N := N) (hN _ (le_max_left _ _)) fun m => ?_
  change AttachesOr a (K.skeletonLT (max m n)) (K.skeletonLT (max (m + 1) n)) m
  rcases lt_or_ge m n with h | h
  · rw [max_eq_right h.le, max_eq_right (Nat.succ_le_of_lt h)]
    exact ⟨GCellAttachment.empty.{u, u, u} G _ (fun g _ hx => K.smul_mem_skeletonLT g hx) m,
      .inr (inferInstanceAs (Finite PEmpty))⟩
  · rw [max_eq_left h, max_eq_left (h.trans (Nat.le_succ m))]
    exact ⟨K.cells m, hK.finite_cell m⟩

theorem IsFiniteOr.image {Y : Type u} [TopologicalSpace Y] [MulAction G Y] {i : X → Y}
    (hi : IsClosedEmbedding i) (hiG : ∀ (g : G) x, i (g • x) = g • i x) (hK : K.IsFiniteOr a) :
    (K.image hi hiG).IsFiniteOr a := by
  obtain ⟨N, hN⟩ := hK.exists_dim
  exact .of_attachments (N := N) (congrArg (i '' ·) hN) fun m =>
    ⟨(K.cells m).image hi hiG, hK.finite_cell m⟩

theorem IsFiniteOr.toSubtype {S : SubMulAction G X} {K : RelGCWComplex.{u, u} G (S : Set X) D}
    (hK : K.IsFiniteOr a) : K.toSubtype.IsFiniteOr a := by
  obtain ⟨N, hN⟩ := hK.exists_dim
  exact .of_attachments (N := N) (eq_univ_of_forall fun x => hN.ge x.2) fun m =>
    ⟨(K.cells m).toSubtype S (K.skeletonLT_subset (m + 1)) K.isClosed, hK.finite_cell m⟩

theorem IsFiniteOr.copy {C' D' : Set X} (hC : C' = C) (hD : D' = D) (hK : K.IsFiniteOr a) :
    (K.copy hC hD).IsFiniteOr a := by
  subst hC hD
  exact hK

/-! ### Union with a closed subspace -/

section UnionBase

variable [ContinuousSMul G X] (K) (E : Set X) (hEc : IsClosed E)
  (hEG : ∀ (g : G), ∀ x ∈ E, g • x ∈ E) (hE : E ∩ C ⊆ D)

omit [ContinuousSMul G X] in
include hE in
theorem not_nonempty_openCell_inter (n : ℕ) (j : K.cell n) : ¬(K.openCell n j ∩ E).Nonempty :=
  fun ⟨_, hx, hxE⟩ => disjoint_left.1 (K.disjoint_openCell_base n j) hx
    (hE ⟨hxE, K.openCell_subset n j hx⟩)

/-- For a relative complex `(C, D)` in `X` and a closed `G`-subspace `E` with `E ∩ C ⊆ D`, the
relative complex `(E ∪ C, E ∪ D)` with the same cells. -/
def unionBase : RelGCWComplex.{u, u} G (E ∪ C) (E ∪ D) where
  skeletonLT n := E ∪ K.skeletonLT n
  skeletonLT_zero := by rw [K.skeletonLT_zero]
  isGCellAttachment n := ((K.cells n).relUnion (K.isClosed_skeletonLT n) E hEc hEG
    fun j hj => absurd hj (K.not_nonempty_openCell_inter E hE n j)).isGCellAttachment
  isClosed_base := hEc.union K.isClosed_base
  iUnion_skeletonLT := by rw [← union_iUnion, K.iUnion_skeletonLT]
  isClosed_of_inter S hS hSn := by
    have h1 : IsClosed (S ∩ C) := K.isClosed_of_inter _ inter_subset_right fun n => by
      have : S ∩ C ∩ K.skeletonLT n = (S ∩ (E ∪ K.skeletonLT n)) ∩ K.skeletonLT n := by
        rw [inter_assoc, inter_eq_right.2 (K.skeletonLT_subset n), inter_assoc,
          inter_eq_right.2 subset_union_right]
      rw [this]
      exact (hSn n).inter (K.isClosed_skeletonLT n)
    have h2 : S = (S ∩ (E ∪ K.skeletonLT 0)) ∩ E ∪ S ∩ C := by
      rw [inter_assoc, inter_eq_right.2 (subset_union_left : E ⊆ E ∪ K.skeletonLT 0),
        ← inter_union_distrib_left, inter_eq_left.2 hS]
    rw [h2]
    exact ((hSn 0).inter hEc).union h1

theorem IsFiniteOr.unionBase {K : RelGCWComplex.{u, u} G C D} (hK : K.IsFiniteOr a) :
    (K.unionBase E hEc hEG hE).IsFiniteOr a := by
  obtain ⟨N, hN⟩ := hK.exists_dim
  exact .of_attachments (N := N) (congrArg (E ∪ ·) hN) fun m =>
    ⟨(K.cells m).relUnion (K.isClosed_skeletonLT m) E hEc hEG
      fun j hj => absurd hj (K.not_nonempty_openCell_inter E hE m j),
      (hK.finite_cell m).imp_right fun (_ : Finite (K.cell m)) =>
        Subtype.finite (p := fun j : K.cell m => ¬(K.openCell m j ∩ E).Nonempty)⟩

end UnionBase

end RelGCWComplex

/-! ### Pairs of complexes -/

namespace GTopPair

variable {a : Prop} {P : GTopPair G}

/-- The homeomorphism underlying an isomorphism of pairs. -/
def isoHomeomorph {Q : GTopPair G} (e : P ≅ Q) : P.carrier ≃ₜ Q.carrier where
  toFun := e.hom.toMap
  invFun := e.inv.toMap
  left_inv x := congrArg (fun f : P ⟶ P => f.toMap x) e.hom_inv_id
  right_inv x := congrArg (fun f : Q ⟶ Q => f.toMap x) e.inv_hom_id
  continuous_toFun := e.hom.toMap.continuous
  continuous_invFun := e.inv.toMap.continuous

theorem image_isoHomeomorph_sub {Q : GTopPair G} (e : P ≅ Q) :
    isoHomeomorph e '' (P.sub : Set P.carrier) = Q.sub := by
  refine Subset.antisymm ?_ fun y hy =>
    ⟨e.inv.toMap y, e.inv.mapsTo y hy, (isoHomeomorph e).apply_symm_apply y⟩
  rintro _ ⟨x, hx, rfl⟩
  exact e.hom.mapsTo x hx

/-- Being a complex pair is invariant under isomorphisms of pairs. -/
theorem IsComplexPair.of_iso {Q : GTopPair G} (e : P ≅ Q) (hP : P.IsComplexPair a) :
    Q.IsComplexPair a := by
  obtain ⟨K, hK⟩ := hP
  let i := isoHomeomorph e
  have hiG : ∀ (g : G) x, i (g • x) = g • i x := e.hom.toMap.map_smul
  refine ⟨(K.image i.isClosedEmbedding hiG).copy ?_ (image_isoHomeomorph_sub e).symm,
    (hK.image i.isClosedEmbedding hiG).copy _ _⟩
  rw [image_univ, i.surjective.range_eq]

/-- The suspension `(I × X, ∂I × X ∪ I × A)` of a relative `G`-complex. -/
theorem IsComplexPair.suspend (hP : P.IsComplexPair a) : (suspend P).IsComplexPair a := by
  obtain ⟨K, hK⟩ := hP
  refine ⟨K.cylinder.copy (eq_univ_of_forall fun _ => trivial).symm ?_, hK.cylinder.copy _ _⟩
  ext p
  exact or_congr (and_iff_left trivial).symm Iff.rfl

theorem isComplexPair_over
    {K : RelGCWComplex.{u, u} G (univ : Set P.carrier) (P.sub : Set P.carrier)}
    (hK : K.IsFiniteOr a) (n : ℕ) : (K.over n).IsComplexPair a :=
  ⟨K.relSkeletonLT n, hK.relSkeletonLT n⟩

theorem isComplexPair_layer
    {K : RelGCWComplex.{u, u} G (univ : Set P.carrier) (P.sub : Set P.carrier)}
    (hK : K.IsFiniteOr a) (n : ℕ) : (K.layer n).IsComplexPair a :=
  ⟨(K.layerCells n).toComplex (K.isClosed_layer_sub n),
    (K.layerCells n).isFiniteOr_toComplex _ (hK.finite_cell n)⟩

theorem isComplexPair_diskPair [IsTopologicalGroup G] {J : Type u} (hJ : a ∨ Finite J)
    (K : J → OrbitCat G) (n : ℕ) : (diskPair n (OrbitSum K) : GTopPair G).IsComplexPair a :=
  ⟨(GCellAttachment.ofOrbits K n).toComplex (GCellAttachment.isClosed_diskPair_sub n _),
    (GCellAttachment.ofOrbits K n).isFiniteOr_toComplex _ hJ⟩

/-! ### The collar pair -/

variable (P)

/-- The `G`-subspace `1 × X ∪ 0 × A` of `I × X`. -/
def collarSub : SubMulAction G (GCyl P.carrier) where
  carrier := {p | p.1 = 1 ∨ p.1 = 0 ∧ p.2 ∈ P.sub}
  smul_mem' g _ hp := hp.imp id fun h => ⟨h.1, P.sub.smul_mem g h.2⟩

/-- **The collar pair** `(1 × X ∪ I × A, 1 × X ∪ 0 × A)`. -/
abbrev collar : GTopPair G := within P.upperSub P.collarSub

variable {P}

/-- If `A` is a `G`-complex and closed in the `G`-space `X`, the pair
`(1 × X ∪ I × A, 1 × X ∪ 0 × A)` is a relative `G`-complex. -/
theorem IsComplexPair.collar (hA : IsClosed (P.sub : Set P.carrier))
    (hL : (ofSpace P.sub : GTopPair G).IsComplexPair a) : P.collar.IsComplexPair a := by
  obtain ⟨L, hL⟩ := hL
  let L₁ := L.image hA.isClosedEmbedding_subtypeVal fun _ _ => rfl
  have hC : (Subtype.val '' (univ : Set P.sub) : Set P.carrier) = P.sub := by
    rw [image_univ, Subtype.range_coe]
  have hD : (Subtype.val '' ((⊥ : SubMulAction G P.sub) : Set P.sub) : Set P.carrier) = ∅ :=
    image_empty _
  let L₂ : RelGCWComplex.{u, u} G (P.sub : Set P.carrier) ∅ := L₁.copy hC.symm hD.symm
  have hL₂ : L₂.IsFiniteOr a := (hL.image hA.isClosedEmbedding_subtypeVal fun _ _ => rfl).copy _ _
  let E : Set (GCyl P.carrier) := {p | p.1 = 1}
  have hE : IsClosed E := isClosed_singleton.preimage continuous_fst
  have hEG : ∀ (g : G), ∀ x ∈ E, g • x ∈ E := fun _ _ hx => hx
  have hEC : E ∩ {p : GCyl P.carrier | p.2 ∈ (P.sub : Set P.carrier)} ⊆
      RelGCWComplex.cylBase (C := (P.sub : Set P.carrier)) (D := ∅) :=
    fun p hp => .inl ⟨.inr hp.1, hp.2⟩
  let L₃ := L₂.cylinder.unionBase E hE hEG hEC
  have hD₃ : (P.collarSub : Set (GCyl P.carrier)) =
      E ∪ RelGCWComplex.cylBase (C := (P.sub : Set P.carrier)) (D := ∅) := by
    ext p
    constructor
    · rintro (h | h)
      · exact .inl h
      · exact .inr (.inl ⟨.inl h.1, h.2⟩)
    · rintro (h | ⟨h | h, h'⟩ | h)
      · exact .inl h
      · exact .inr ⟨h, h'⟩
      · exact .inl h
      · exact h.elim
  let L₄ : RelGCWComplex.{u, u} G (P.upperSub : Set (GCyl P.carrier)) P.collarSub :=
    L₃.copy rfl hD₃
  have hL₄ : L₄.IsFiniteOr a := (hL₂.cylinder.unionBase E hE hEG hEC).copy _ _
  exact ⟨L₄.toSubtype, hL₄.toSubtype⟩

end GTopPair

end TopComb
