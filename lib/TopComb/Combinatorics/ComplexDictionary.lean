module

public import TopComb.CohenMacaulay.Join
public import TopComb.Expansion.Overlap
public import TopComb.FaceRing.Overview
public import TopComb.FaceRing.PartitionComplex
public import TopComb.GraphComplexes.AlexanderDuality
public import TopComb.Leray.AlexanderDual
public import TopComb.Leray.Join
public import TopComb.LocalHomology.Examples
public import TopComb.Nerve.MappingCylinder
public import TopComb.Nerve.Wedge
public import TopComb.PLMfd.Realization
public import TopComb.Shelling.RelativeShelling
public import TopComb.Smith.Acyclic
public import TopComb.Unknot.SubdivPure

/-!
# A dictionary for simplicial complexes

Several constructions on simplicial complexes occur in the library in more than one form: for
families of finite sets that contain the empty face, for precomplexes, and for complexes of a
special type of vertices. This module compares the forms.

* Induced subcomplexes: `TopComb.FaceRing.restrictFaces_eq_induced`,
  `TopComb.Nerve.augFaces_fullSub`, `TopComb.chainComplex_eq_fullSub`.
* Links: `TopComb.FaceRing.linkFaces_empty`, `TopComb.FaceRing.linkFaces_of_subset`,
  `TopComb.MonomialIdeals.augFaces_link_eq` (in `TopComb.MonomialIdeals.EagonReiner`).
* Faces with the empty face: `TopComb.Expansion.faceSet_eq_augFaces`,
  `TopComb.SetChain.cxFaces_eq_augFaces`.
* Joins: `TopComb.mem_leray_join_iff`, `TopComb.leray_join_eq_image`.
* Alexander duals: `TopComb.SetChain.dualFaces_eq_dualOn`,
  `TopComb.SetChain.dualFaces_eq_alexanderDual`.
* Shellings: `TopComb.Nerve.exists_hasShelling_iff`.
* Pure complexes: `TopComb.Stage.isPure_iff_isPure`.
* Vanishing of the reduced homology: `TopComb.Smith.isAcyclic_iff_acyc`.
* The complex of two disjoint edges: `TopComb.LocalHomology.twoEdges_eq`,
  `TopComb.FaceRing.disjointEdges_eq`.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti TauCeti.PreAbstractSimplicialComplex

namespace TopComb

/-! ### Induced subcomplexes -/

section Induced

variable {ι : Type*}

/-- The faces of `K` in a set `W` of vertices, with the empty face, are the subcomplex of
`augFaces K` induced on `W`. -/
theorem FaceRing.restrictFaces_eq_induced (K : PreAbstractSimplicialComplex ι) (W : Finset ι) :
    restrictFaces K W = Leray.induced (augFaces K) W := rfl

/-- The faces of the full subcomplex on a finite set `W`, with the empty face, are the subcomplex
of `augFaces K` induced on `W`. -/
theorem Nerve.augFaces_fullSub (K : PreAbstractSimplicialComplex ι) (W : Finset ι) :
    augFaces (fullSub K W) = Leray.induced (augFaces K) W := by
  ext s
  constructor
  · rintro (rfl | h)
    · exact ⟨empty_mem_augFaces, empty_subset W⟩
    · exact ⟨.inr h.1, coe_subset.1 h.2⟩
  · rintro ⟨rfl | h, hs⟩
    · exact empty_mem_augFaces
    · exact .inr ⟨h, coe_subset.2 hs⟩

/-- The complex of the finite chains in a subset `S` of a poset is the full subcomplex of the order
complex on `S`. -/
theorem chainComplex_eq_fullSub {P : Type*} [PartialOrder P] (S : Set P) :
    chainComplex S =
      Nerve.fullSub (AbstractSimplicialComplex.orderComplex P).toPreAbstractSimplicialComplex S := by
  refine SetLike.ext fun σ => ⟨fun h => ?_, fun h => ?_⟩
  · exact ⟨AbstractSimplicialComplex.mem_orderComplex_iff.2 ⟨h.1, h.2.1⟩, h.2.2⟩
  · have h1 := AbstractSimplicialComplex.mem_orderComplex_iff.1 h.1
    exact ⟨h1.1, h1.2, h.2⟩

end Induced

/-! ### Links

For a face `σ` of `K` the set `Leray.link (augFaces K) σ` is `augFaces (link K σ)`; see
`TopComb.mem_augFaces_link`. -/

section Links

variable {ι : Type*} [LinearOrder ι] {K : PreAbstractSimplicialComplex ι} {σ : Finset ι}

variable (K) in
/-- If `T ⊆ σ`, the set of the faces `ρ` of the link of `σ` for which `T ∪ ρ ∪ σ` is a face is the
link of `σ`. -/
theorem FaceRing.linkFaces_of_subset {T : Finset ι} (hT : T ⊆ σ) :
    linkFaces K σ T = Leray.link (augFaces K) σ := by
  ext ρ
  change _ ∧ T ∪ (ρ ∪ σ) ∈ _ ↔ _ ∧ _
  rw [union_eq_right.2 (hT.trans subset_union_right)]

variable (K σ) in
theorem FaceRing.linkFaces_empty : linkFaces K σ ∅ = Leray.link (augFaces K) σ :=
  linkFaces_of_subset K (empty_subset σ)

end Links

/-! ### Faces with the empty face -/

/-- The faces of a complex `K : Cx N`, with the empty face, are those of its precomplex. -/
theorem Expansion.faceSet_eq_augFaces {N : ℕ} (K : Cx N) : faceSet K = augFaces (Cx.toPre K) := rfl

/-- The faces of an abstract simplicial complex, with the empty face, are those of its
precomplex. -/
theorem SetChain.cxFaces_eq_augFaces {α : Type} (K : AbstractSimplicialComplex α) :
    cxFaces K = augFaces K.toPreAbstractSimplicialComplex := rfl

/-! ### Joins -/

section Join

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- The faces of the join of two complexes, for families of finite sets on the lexicographic sum of
the vertices and for precomplexes on the disjoint sum. -/
theorem mem_leray_join_iff (K : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β)
    {u : Finset (α ⊕ β)} :
    u.map toLex.toEmbedding ∈ Leray.join (augFaces K) (augFaces L) ↔ u ∈ augFaces (K.join L) := by
  have h1 : Leray.leftPart (u.map toLex.toEmbedding) = u.toLeft := by
    ext a
    simp [Leray.inlLex]
  have h2 : Leray.rightPart (u.map toLex.toEmbedding) = u.toRight := by
    ext a
    simp [Leray.inrLex]
  rw [Leray.mem_join, h1, h2, ← disjSum_mem_augFaces_join, toLeft_disjSum_toRight]

theorem leray_join_eq_image (K : PreAbstractSimplicialComplex α)
    (L : PreAbstractSimplicialComplex β) :
    Leray.join (augFaces K) (augFaces L) =
      Finset.map toLex.toEmbedding '' augFaces (K.join L) := by
  ext u
  have hu : (u.map ofLex.toEmbedding).map toLex.toEmbedding = u := by
    rw [Finset.map_map]
    exact map_refl
  constructor
  · intro h
    exact ⟨_, (mem_leray_join_iff K L).1 (hu.symm ▸ h), hu⟩
  · rintro ⟨v, hv, rfl⟩
    exact (mem_leray_join_iff K L).2 hv

end Join

/-! ### Alexander duals -/

section Dual

variable {α : Type*} [Fintype α] [LinearOrder α]

theorem SetChain.dualFaces_eq_alexanderDual (S : Set (Finset α)) :
    dualFaces S = Bier.alexanderDual S := rfl

theorem SetChain.dualFaces_eq_dualOn (S : Set (Finset α)) : dualFaces S = Leray.dualOn univ S :=
  (Leray.dualOn_univ S).symm

end Dual

/-! ### Shellings and pure complexes -/

/-- A complex has a shelling of dimension `d` with some number of spanning facets, in the sense of
`TopComb.Nerve.HasShelling`, if and only if it is nonempty and shellable of dimension `d`. -/
theorem Nerve.exists_hasShelling_iff {ι : Type*} {K : PreAbstractSimplicialComplex ι} {d : ℕ} :
    (∃ β, HasShelling K d β) ↔ K.IsShellable d ∧ K ≠ ⊥ := by
  classical
  constructor
  · rintro ⟨-, M, F, hM, hF, -, rfl⟩
    refine ⟨isShellable_iff.2 ⟨M, F, hF, rfl⟩, fun h => ?_⟩
    have h1 : F ⟨0, hM⟩ ∈ ofFacets F :=
      mem_ofFacets_iff.2 ⟨card_pos.1 (by rw [(isShellingOrder_iff_finset.1 hF).1]; omega), _, Subset.rfl⟩
    rw [h] at h1
    exact h1.elim
  · rintro ⟨hK, h⟩
    obtain ⟨M, F, hF, rfl⟩ := isShellable_iff.1 hK
    refine ⟨_, M, F, Nat.pos_of_ne_zero ?_, hF, rfl, rfl⟩
    rintro rfl
    refine h (SetLike.ext fun σ => ⟨fun hσ => ?_, fun hσ => (notMem_bot hσ).elim⟩)
    exact (mem_ofFacets_iff.1 hσ).2.choose.elim0

/-- A geometric complex is pure with top simplices of `d + 1` vertices if and only if the
underlying precomplex is pure of dimension `d`. -/
theorem Stage.isPure_iff_isPure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Geometry.SimplicialComplex ℝ E} {d : ℕ} :
    IsPure K (d + 1) ↔ K.toPreAbstractSimplicialComplex.IsPure d := by
  rw [isPure_iff]
  exact forall₂_congr fun σ _ => exists_congr fun τ => and_congr_right fun _ => and_comm

/-! ### Two disjoint edges -/

theorem LocalHomology.twoEdges_eq : twoEdges = disjointTwoEdges :=
  SetLike.ext fun _ => mem_twoEdges.trans mem_disjointTwoEdges.symm

theorem FaceRing.disjointEdges_eq : disjointEdges = disjointTwoEdges :=
  SetLike.ext fun _ => mem_disjointEdges.trans mem_disjointTwoEdges.symm

/-! ### Vanishing of the reduced homology -/

namespace Smith

open Finsupp SetChain CategoryTheory

variable {ι R : Type} [LinearOrder ι] [CommRing R] {K : AbstractSimplicialComplex ι}

variable (K R) in
/-- The relative chains of `(K, ∅)` as chains of finite sets. -/
private noncomputable def relToSet (n : ℕ) :
    RelChain K (⊥ : PreAbstractSimplicialComplex ι) R n →ₗ[R] Finset ι →₀ R :=
  toSet K R n ∘ₗ (RelChain.botLinearEquiv R n).toLinearMap

omit [LinearOrder ι] in
private theorem relToSet_injective (n : ℕ) : Function.Injective (relToSet R K n) :=
  (toSet_injective R n).comp (RelChain.botLinearEquiv R n).injective

omit [LinearOrder ι] in
private theorem supp_iff_exists_relToSet {n : ℕ} {z : Finset ι →₀ R} :
    SetChain.supp R (cxFaces K) (n + 1) z ↔ ∃ x, relToSet R K n x = z := by
  rw [SetChain.supp, ← range_toSet, LinearMap.mem_range]
  exact ⟨fun ⟨x, hx⟩ => ⟨(RelChain.botLinearEquiv R n).symm x, by simp [relToSet, hx]⟩,
    fun ⟨x, hx⟩ => ⟨_, hx⟩⟩

private theorem relToSet_boundary (n : ℕ)
    (y : RelChain K (⊥ : PreAbstractSimplicialComplex ι) R (n + 1)) :
    relToSet R K n (RelChain.boundary R n y) = bd R (relToSet R K (n + 1) y) := by
  change toSet K R n (RelChain.incl R n _) = bd R (toSet K R (n + 1) (RelChain.incl R (n + 1) y))
  rw [← toSet_boundary]
  exact congrArg _ (LinearMap.congr_fun (RelChain.incl_comp_boundary_bot R n) y)

private theorem bd_relToSet_zero (x : RelChain K (⊥ : PreAbstractSimplicialComplex ι) R 0) :
    bd R (relToSet R K 0 x) = single ∅ (relAugmentation K ⊥ R x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, single_add]
  | single c r =>
    obtain ⟨v, hv⟩ := card_eq_one.1 c.cell.2
    have h : relToSet R K 0 (single c r) = single {v} r := by
      change toSet K R 0 (RelChain.incl R 0 (single c r)) = _
      rw [RelChain.incl_single, toSet_single, hv]
    rw [h, bd_single, relAugmentation_single, bdFace, sum_singleton, erase_singleton]
    simp [sgn, pos, filter_singleton]

/-- **Acyclic complexes.** The reduced homology of `K` over `R` vanishes, in the sense of the
relative chain complexes of `TopComb.Smith`, if and only if the cycles of finite sets bound for all
numbers of vertices. The case of no vertices says that `K` is nonempty or `R` is trivial. -/
theorem isAcyclic_iff_acyc : IsAcyclic K R ↔ ∀ n, Acyc R (cxFaces K) n := by
  have h0 : Acyc R (cxFaces K) 0 ↔ Function.Surjective (relAugmentation K ⊥ R) := by
    constructor
    · intro h r
      obtain ⟨y, hy, hyz⟩ := h (single ∅ r)
        (single_mem_supported R _ ⟨.inl rfl, card_empty⟩) (by simp [bd_single, bdFace])
      obtain ⟨x, rfl⟩ := supp_iff_exists_relToSet.1 hy
      rw [bd_relToSet_zero] at hyz
      exact ⟨x, single_injective _ hyz⟩
    · intro h z hz _
      obtain ⟨x, hx⟩ := h (z ∅)
      refine ⟨_, supp_iff_exists_relToSet.2 ⟨x, rfl⟩, ?_⟩
      rw [bd_relToSet_zero, hx]
      refine Finsupp.ext fun s => ?_
      by_cases hs : s = ∅
      · rw [hs, single_eq_same]
      · rw [single_eq_of_ne hs]
        by_contra hne
        exact hs (card_eq_zero.1 ((supp_iff R).1 hz s (Ne.symm hne)).2)
  have h1 : Acyc R (cxFaces K) 1 ↔ ∀ x : RelChain K ⊥ R 0, relAugmentation K ⊥ R x = 0 →
      ∃ y, RelChain.boundary R 0 y = x := by
    constructor
    · intro h x hx
      obtain ⟨y, hy, hyz⟩ := h (relToSet R K 0 x) (supp_iff_exists_relToSet.2 ⟨x, rfl⟩)
        (by rw [bd_relToSet_zero, hx, single_zero])
      obtain ⟨y, rfl⟩ := supp_iff_exists_relToSet.1 hy
      exact ⟨y, relToSet_injective 0 (by rw [relToSet_boundary, hyz])⟩
    · intro h z hz hbz
      obtain ⟨x, rfl⟩ := supp_iff_exists_relToSet.1 hz
      rw [bd_relToSet_zero, single_eq_zero] at hbz
      obtain ⟨y, rfl⟩ := h x hbz
      exact ⟨_, supp_iff_exists_relToSet.2 ⟨y, rfl⟩, (relToSet_boundary 0 y).symm⟩
  have h2 : ∀ i, Subsingleton ((relChainComplex K ⊥ R).homology (i + 1)) ↔
      Acyc R (cxFaces K) (i + 2) := fun i => by
    rw [← ModuleCat.isZero_iff_subsingleton]
    exact ((HomologicalComplex.homologyMapIso (relChainComplexBotIso K R) (i + 1)).isZero_iff).trans
      (isZero_homology_iff_hZero R i)
  rw [IsAcyclic, IsReducedAcyclic, ← h0, ← h1]
  constructor
  · rintro ⟨h, h', h''⟩ (_ | _ | i)
    exacts [h'', h', (h2 i).1 (h i)]
  · exact fun h => ⟨fun i => (h2 i).2 (h _), h 1, h 0⟩

end Smith

end TopComb
