module

public import TopComb.Cech.FullRel
public import TopComb.Cech.Trace

/-!
# The Čech cohomology of a closed subspace and the exact sequence of a pair

Bredon, *Introduction to Compact Transformation Groups*, p. 139. For a subset `S` of a space `X`,
the exact sequence of the pair `(X, S)` of `Cech.exact_pair₁`, … has as its third terms the groups
`Ȟⁿ_X(S) = lim→ Hⁿ(K(𝒰|S))`, the colimit over the open coverings `𝒰` of `X` of the cohomology of
the subcomplexes `K(𝒰|S)` of the nerves. For a closed subspace `S` of a Hausdorff space these are
the Čech groups `Ȟⁿ(S)` of the subspace, and the map `Ȟⁿ(X) → Ȟⁿ_X(S)` of the sequence is the
map of the inclusion `S → X` (`Cech.cohomologyToIn_comp_cohomologyInIsoOfClosed_hom`). This gives
**the exact sequence of a closed pair**

`⋯ → Ȟⁿ(X, S) → Ȟⁿ(X) → Ȟⁿ(S) → Ȟⁿ⁺¹(X, S) → Ȟⁿ⁺¹(X) → ⋯`

(`Cech.exact_closedPair₁`, `Cech.exact_closedPair₂`, `Cech.exact_closedPair₃`), starting with
the injective map `Ȟ⁰(X, S) → Ȟ⁰(X)` (`Cech.injective_cohomologyMapOfSubset_zero`), for every
coefficient module.

**Proof.** For an open covering `𝒰` of `X`, let `K_S(𝒰)` be the nerve of the family
`(V ∩ S)` indexed by the members `V` of `𝒰` meeting `S` (`Cech.GCovering.meetNerve`). The
inclusion `K_S(𝒰) → K(𝒰)` is a bijection of `K_S(𝒰)` onto `K(𝒰|S)` on the cells, so it induces
an isomorphism of the chains (`Cech.GCovering.isIso_meetInclusionChainMap`). The vertex maps
`V ↦ V ∩ S` and the projection from the trace `𝒰 ∩ S` (`Cech.GCovering.traceProjection`) are
simplicial maps between `K_S(𝒰)` and the nerve of the trace; one composite is the identity and
the other is contiguous to the identity, so the projection from the trace induces isomorphisms
`Hⁿ(K(𝒰|S)) ≅ Hⁿ(K(𝒰 ∩ S))` (`Cech.GCovering.isIso_traceTripleCohomologyMap`), natural in `𝒰`.
The traces of the coverings of `X` are cofinal among the coverings of the closed subspace `S`
(`Cech.final_traceFunctor`), so the colimit is `Ȟⁿ(S)`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Limits AbstractSimplicialComplex PreAbstractSimplicialComplex

namespace TopComb.Cech

universe u v

namespace GCovering

section Meet

variable {X : Type u} [TopologicalSpace X] (𝒰 : Covering X) (S : Set X)

/-- The vertices of the nerve of `𝒰` meeting `S`. -/
abbrev MeetVertex : Type u :=
  {V : 𝒰.Vertex // (V.val ∩ S).Nonempty}

/-- Equality of vertices meeting `S` is decided through their linear order, as in the chain
complexes of simplicial complexes. -/
instance (priority := high) instDecidableEqMeetVertex : DecidableEq (𝒰.MeetVertex S) :=
  fun a b => LinearOrder.toDecidableEq a b

/-- **The nerve `K_S(𝒰)` of the indexed trace** `(V ∩ S)`, `V` running over the members of `𝒰`
meeting `S`. Unlike the nerve of the trace `𝒰 ∩ S`, two members with the same trace are
distinct vertices. -/
def meetNerve : AbstractSimplicialComplex (𝒰.MeetVertex S) :=
  AbstractSimplicialComplex.nerve (fun V : 𝒰.MeetVertex S => V.1.val ∩ S) fun V => V.2

variable {𝒰 S}

theorem mem_meetNerve {t : Finset (𝒰.MeetVertex S)} :
    t ∈ 𝒰.meetNerve S ↔ t.Nonempty ∧ (⋂ V ∈ t, V.1.val ∩ S).Nonempty :=
  AbstractSimplicialComplex.mem_nerve_iff

variable (𝒰 S)

/-- The inclusion `K_S(𝒰) → K(𝒰)`. -/
def meetInclusion : SimplicialMap (𝒰.meetNerve S).toPreAbstractSimplicialComplex
    𝒰.nerve.toPreAbstractSimplicialComplex :=
  ⟨Subtype.val, fun t ht => by
    obtain ⟨hne, x, hx⟩ := mem_meetNerve.1 ht
    refine mem_nerve.2 ⟨hne.image _, x, mem_iInter₂.2 fun V hV => ?_⟩
    obtain ⟨W, hW, rfl⟩ := Finset.mem_image.1 hV
    exact (mem_iInter₂.1 hx W hW).1⟩

theorem meetInclusion_mem_nerveRel {t : Finset (𝒰.MeetVertex S)} (ht : t ∈ 𝒰.meetNerve S) :
    t.image (𝒰.meetInclusion S) ∈ 𝒰.subnerve .rel S := by
  obtain ⟨hne, x, hx⟩ := mem_meetNerve.1 ht
  refine ⟨hne.image _, x, mem_iInter₂.2 fun V hV => ?_, ?_⟩
  · obtain ⟨W, hW, rfl⟩ := Finset.mem_image.1 hV
    exact (mem_iInter₂.1 hx W hW).1
  · obtain ⟨W, hW⟩ := hne
    exact (mem_iInter₂.1 hx W hW).2

variable {𝒰 S} in
/-- The projection from the trace lands in the vertices meeting `S`. -/
theorem traceProjection_meets (W : (𝒰.trace S).Vertex) :
    ((𝒰.traceProjection S W).val ∩ S).Nonempty := by
  obtain ⟨y, hy⟩ := W.nonempty
  rw [← preimage_traceProjection 𝒰 W] at hy
  exact ⟨y.1, hy, y.2⟩

/-- The projection from the nerve of the trace `𝒰 ∩ S` to `K_S(𝒰)`. -/
def traceToMeet : SimplicialMap (𝒰.trace S).nerve.toPreAbstractSimplicialComplex
    (𝒰.meetNerve S).toPreAbstractSimplicialComplex :=
  ⟨fun W => ⟨𝒰.traceProjection S W, traceProjection_meets W⟩, fun t ht => by
    obtain ⟨hne, y, hy⟩ := mem_nerve.1 ht
    refine mem_meetNerve.2 ⟨hne.image _, y.1, mem_iInter₂.2 fun V hV => ?_⟩
    obtain ⟨W, hW, rfl⟩ := Finset.mem_image.1 hV
    have h := mem_iInter₂.1 hy W hW
    rw [← preimage_traceProjection 𝒰 W] at h
    exact ⟨h, y.2⟩⟩

/-- The trace of a vertex meeting `S`, as a vertex of the trace `𝒰 ∩ S`. -/
def meetTrace (V : 𝒰.MeetVertex S) : (𝒰.trace S).Vertex :=
  ⟨Subtype.val ⁻¹' V.1.val, mem_trace_sets.2 ⟨⟨V.1.val, V.1.mem, rfl⟩,
    let ⟨x, hx, hxS⟩ := V.2; ⟨⟨x, hxS⟩, hx⟩⟩, let ⟨x, hx, hxS⟩ := V.2; ⟨⟨x, hxS⟩, hx⟩⟩

/-- The map `V ↦ V ∩ S` from `K_S(𝒰)` to the nerve of the trace. -/
def meetToTrace : SimplicialMap (𝒰.meetNerve S).toPreAbstractSimplicialComplex
    (𝒰.trace S).nerve.toPreAbstractSimplicialComplex :=
  ⟨𝒰.meetTrace S, fun t ht => by
    obtain ⟨hne, x, hx⟩ := mem_meetNerve.1 ht
    obtain ⟨V₀, hV₀⟩ := hne
    refine mem_nerve.2 ⟨⟨_, Finset.mem_image_of_mem _ hV₀⟩, ⟨x, (mem_iInter₂.1 hx V₀ hV₀).2⟩,
      mem_iInter₂.2 fun W hW => ?_⟩
    obtain ⟨V, hV, rfl⟩ := Finset.mem_image.1 hW
    exact (mem_iInter₂.1 hx V hV).1⟩

theorem meetTrace_traceToMeet (W : (𝒰.trace S).Vertex) :
    𝒰.meetTrace S (𝒰.traceToMeet S W) = W :=
  Vertex.ext (preimage_traceProjection 𝒰 W)

/-- `V ↦ V ∩ S` followed by the projection from the trace is contiguous to the identity of
`K_S(𝒰)`: the two vertices have the same trace. -/
theorem union_image_traceToMeet_mem {t : Finset (𝒰.MeetVertex S)} (ht : t ∈ 𝒰.meetNerve S) :
    t.image ((𝒰.traceToMeet S).comp (𝒰.meetToTrace S)) ∪
      t.image (SimplicialMap.id (𝒰.meetNerve S).toPreAbstractSimplicialComplex) ∈
        𝒰.meetNerve S := by
  obtain ⟨hne, x, hx⟩ := mem_meetNerve.1 ht
  refine mem_meetNerve.2 ⟨(hne.image _).mono Finset.subset_union_left, x,
    mem_iInter₂.2 fun V hV => ?_⟩
  rcases Finset.mem_union.1 hV with hV | hV
  · obtain ⟨W, hW, rfl⟩ := Finset.mem_image.1 hV
    have hxW := mem_iInter₂.1 hx W hW
    have h : (⟨x, hxW.2⟩ : S) ∈ Subtype.val ⁻¹' (𝒰.traceProjection S (𝒰.meetTrace S W)).val := by
      rw [preimage_traceProjection 𝒰]
      exact hxW.1
    rw [SimplicialMap.comp_apply]
    exact ⟨h, hxW.2⟩
  · obtain ⟨W, hW, rfl⟩ := Finset.mem_image.1 hV
    rw [SimplicialMap.id_apply]
    exact mem_iInter₂.1 hx W hW

end Meet

section Chains

variable {X : Type u} [TopologicalSpace X] (𝒰 : Covering X) (S : Set X) (R : Type v) [CommRing R]

omit [TopologicalSpace X] in
/-- No face in the empty pre-complex. -/
theorem notMem_bot {ι : Type*} {s : Finset ι} : s ∉ (⊥ : PreAbstractSimplicialComplex ι) :=
  fun h => h.elim

/-- No face of `K(𝒰|∅)`. -/
theorem notMem_subnerve_empty {G : Type*} [Group G] [MulAction G X] {𝒱 : GCovering G X}
    {s : Finset 𝒱.Vertex} : s ∉ 𝒱.subnerve .rel ∅ := fun h => by
  obtain ⟨-, x, -, hx⟩ := h
  exact hx

/-- The chain map `C(K_S(𝒰)) → C(K(𝒰|S))` of the inclusion. -/
def meetInclusionChainMap :
    Smith.tripleChainComplex (𝒰.meetNerve S) R
        (bot_le : ⊥ ≤ (𝒰.meetNerve S).toPreAbstractSimplicialComplex) ⟶
      Smith.tripleChainComplex 𝒰.nerve R (𝒰.subnerve_mono (k := .rel) (empty_subset S)) :=
  Smith.tripleChainMap R (f := 𝒰.meetInclusion S) (fun _ hs => (notMem_bot hs).elim)
    (fun _ hs => 𝒰.meetInclusion_mem_nerveRel S hs) _ _

variable {𝒰 S}

/-- The cell of `K(𝒰)` of a cell of `K_S(𝒰)`. -/
def meetCell {n : ℕ} (c : Smith.RelCell (𝒰.meetNerve S) ⊥ n) :
    Smith.RelCell 𝒰.nerve (𝒰.subnerve .rel ∅) n :=
  ⟨c.cell.map (𝒰.meetInclusion S) (fun _ _ _ _ h => Subtype.val_injective h),
    notMem_subnerve_empty⟩

theorem meetCell_vertices {n : ℕ} (c : Smith.RelCell (𝒰.meetNerve S) ⊥ n) :
    (meetCell c).cell.1.1 = c.cell.1.1.map (Function.Embedding.subtype _) := by
  have h₁ := RealizationCell.map_face c.cell (𝒰.meetInclusion S)
    (fun _ _ _ _ h => Subtype.val_injective h)
  have h₂ := TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply
    (𝒰.meetInclusion S) c.cell.1
  rw [Finset.map_eq_image]
  exact (congrArg Subtype.val h₁).trans h₂

theorem meetCell_injective {n : ℕ} :
    Function.Injective (meetCell (𝒰 := 𝒰) (S := S) (n := n)) := by
  intro c d h
  refine Smith.RelCell.ext (RealizationCell.ext ?_)
  have h' := congrArg (fun e : Smith.RelCell 𝒰.nerve (𝒰.subnerve .rel ∅) n => e.cell.1.1) h
  simp only [meetCell_vertices] at h'
  exact Finset.map_injective _ h'

/-- Every cell of `K(𝒰|S)` is the cell of a cell of `K_S(𝒰)`. -/
theorem exists_meetCell {n : ℕ} (d : Smith.RelCell 𝒰.nerve (𝒰.subnerve .rel ∅) n)
    (hd : d.cell.1.1 ∈ 𝒰.subnerve .rel S) :
    ∃ c : Smith.RelCell (𝒰.meetNerve S) ⊥ n, meetCell c = d := by
  classical
  obtain ⟨hne, x, hx, hxS⟩ := hd
  have hmeet : ∀ V ∈ d.cell.1.1, (V.val ∩ S).Nonempty := fun V hV =>
    ⟨x, mem_iInter₂.1 hx V hV, hxS⟩
  let t : Finset (𝒰.MeetVertex S) := d.cell.1.1.subtype _
  have ht : t.map (Function.Embedding.subtype _) = d.cell.1.1 := Finset.subtype_map_of_mem hmeet
  have htK : t ∈ 𝒰.meetNerve S := by
    refine mem_meetNerve.2 ⟨?_, x, mem_iInter₂.2 fun V hV => ⟨?_, hxS⟩⟩
    · rw [← Finset.map_nonempty (f := Function.Embedding.subtype _), ht]
      exact hne
    · exact mem_iInter₂.1 hx V.1 (Finset.mem_subtype.1 hV)
  have hcard : t.card = n + 1 := by
    rw [← Finset.card_map (Function.Embedding.subtype _), ht]
    exact d.cell.2
  refine ⟨⟨⟨⟨t, htK⟩, hcard⟩, notMem_bot⟩, Smith.RelCell.ext (RealizationCell.ext ?_)⟩
  rw [meetCell_vertices]
  convert ht

variable (𝒰 S)

/-- The chain map of the inclusion is the map of chains induced by the map of cells. -/
theorem relChainMap_meetInclusion (n : ℕ) :
    Smith.RelChain.map R (𝒰.meetInclusion S)
        (L := ⊥) (L' := 𝒰.subnerve .rel ∅) (fun _ hs => (notMem_bot hs).elim) n =
      Finsupp.lmapDomain R R meetCell := by
  refine Finsupp.lhom_ext fun c r => ?_
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Smith.RelChain.map,
    LinearMap.comp_apply, LinearMap.comp_apply, Smith.RelChain.incl_single,
    TauCeti.OrderedSimplicialChain.map_single_of_strictMonoOn _ _
      ((Subtype.strictMono_coe _).strictMonoOn _),
    Smith.RelChain.proj_single_of_notMem notMem_subnerve_empty]
  rfl

/-- **The chains of `K_S(𝒰)` are the chains of `K(𝒰|S)`.** -/
theorem isIso_meetInclusionChainMap : IsIso (𝒰.meetInclusionChainMap S R) := by
  have : ∀ n, IsIso ((𝒰.meetInclusionChainMap S R).f n) := fun n => by
    rw [ConcreteCategory.isIso_iff_bijective, meetInclusionChainMap, Smith.tripleChainMap_f]
    change Function.Bijective fun x => (⟨_, _⟩ : Smith.tripleChains _ _ n)
    refine ⟨fun x y h => Subtype.ext ?_, fun y => ?_⟩
    · have h' := congrArg Subtype.val h
      simp only [relChainMap_meetInclusion] at h'
      exact Finsupp.mapDomain_injective meetCell_injective h'
    · have hy : (y.1.support : Set (Smith.RelCell 𝒰.nerve (𝒰.subnerve .rel ∅) n)) ⊆
          range (meetCell (S := S)) := fun d hd =>
        exists_meetCell d ((Finsupp.mem_supported R y.1).1 y.2 hd)
      refine ⟨⟨Finsupp.comapDomain meetCell y.1 meetCell_injective.injOn,
        (Finsupp.mem_supported R _).2 fun c _ => c.cell.1.2⟩, Subtype.ext ?_⟩
      change Smith.RelChain.map R _ (fun _ hs => (notMem_bot hs).elim) n _ = _
      rw [relChainMap_meetInclusion, Finsupp.lmapDomain_apply, Submodule.subtype_apply]
      exact Finsupp.mapDomain_comapDomain _ meetCell_injective _ hy
  exact HomologicalComplex.Hom.isIso_of_components _

theorem traceToMeet_image_mem_bot {s : Finset (𝒰.trace S).Vertex}
    (hs : s ∈ (𝒰.trace S).subnerve .rel ∅) :
    s.image (𝒰.traceToMeet S) ∈ (⊥ : PreAbstractSimplicialComplex (𝒰.MeetVertex S)) :=
  absurd hs notMem_subnerve_empty

theorem traceToMeet_image_mem {s : Finset (𝒰.trace S).Vertex}
    (hs : s ∈ (𝒰.trace S).subnerve .rel univ) :
    s.image (𝒰.traceToMeet S) ∈ (𝒰.meetNerve S).toPreAbstractSimplicialComplex :=
  (𝒰.traceToMeet S).map_face (mem_nerve.2 ⟨(mem_nerveRel.1 hs).1,
    (mem_nerveRel.1 hs).2.mono inter_subset_left⟩)

/-- The chain map `C(K(𝒰 ∩ S)) → C(K_S(𝒰))` of the projection from the trace. -/
def traceToMeetChainMap :
    Smith.tripleChainComplex (𝒰.trace S).nerve R
        ((𝒰.trace S).subnerve_mono (k := .rel) (empty_subset univ)) ⟶
      Smith.tripleChainComplex (𝒰.meetNerve S) R
        (bot_le : ⊥ ≤ (𝒰.meetNerve S).toPreAbstractSimplicialComplex) :=
  Smith.tripleChainMap R (f := 𝒰.traceToMeet S) (L := (𝒰.trace S).subnerve .rel ∅)
    (L' := (𝒰.trace S).subnerve .rel univ) (L₂ := ⊥)
    (L₂' := (𝒰.meetNerve S).toPreAbstractSimplicialComplex)
    (fun _ hs => 𝒰.traceToMeet_image_mem_bot S hs) (fun _ hs => 𝒰.traceToMeet_image_mem S hs)
    ((𝒰.trace S).subnerve_mono (k := .rel) (empty_subset univ)) bot_le

/-- The chain map `C(K_S(𝒰)) → C(K(𝒰 ∩ S))` of `V ↦ V ∩ S`. -/
def meetToTraceChainMap :
    Smith.tripleChainComplex (𝒰.meetNerve S) R
        (bot_le : ⊥ ≤ (𝒰.meetNerve S).toPreAbstractSimplicialComplex) ⟶
      Smith.tripleChainComplex (𝒰.trace S).nerve R
        ((𝒰.trace S).subnerve_mono (k := .rel) (empty_subset univ)) :=
  Smith.tripleChainMap R (f := 𝒰.meetToTrace S) (L := ⊥)
    (L' := (𝒰.meetNerve S).toPreAbstractSimplicialComplex) (L₂ := (𝒰.trace S).subnerve .rel ∅)
    (L₂' := (𝒰.trace S).subnerve .rel univ) (fun _ hs => (notMem_bot hs).elim)
    (fun _ hs => (𝒰.trace S).mem_subnerve_univ .rel ((𝒰.meetToTrace S).map_face hs)) _ _

end Chains

section Iso

variable {X : Type u} [TopologicalSpace X] (𝒰 : Covering X) (S : Set X) {R : Type v}
  [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **The map `Hⁿ(K(𝒰|S)) → Hⁿ(K(𝒰 ∩ S))`** of the projection from the trace (along the
inclusion `S → X`). -/
abbrev traceTripleCohomologyMap :
    𝒰.tripleCohomology .rel (empty_subset S) M n ⟶
      (𝒰.trace S).tripleCohomology .rel (empty_subset univ) M n :=
  (isProjectionAlong_traceProjection 𝒰 S).tripleCohomologyMap .rel (empty_subset univ)
    (empty_subset S) (fun x _ => x.2) (empty_subset _) M n

/-- The map of the projection from the trace factors through the chains of `K_S(𝒰)`. -/
theorem traceTripleCohomologyMap_eq :
    𝒰.traceTripleCohomologyMap S M n =
      Smith.cohomologyMap (𝒰.meetInclusionChainMap S R) M n ≫
        Smith.cohomologyMap (𝒰.traceToMeetChainMap S R) M n := by
  rw [← Smith.cohomologyMap_comp, traceToMeetChainMap, meetInclusionChainMap,
    Smith.tripleChainMap_comp_eq R _ _ _ (𝒰.traceToMeet S) _ _ (𝒰.meetInclusion S) _ _
      (isProjectionAlong_traceProjection 𝒰 S).simplicialMap
      (fun _ hs => (isProjectionAlong_traceProjection 𝒰 S).image_mem_subnerve
        (empty_subset _) hs)
      (fun _ hs => (isProjectionAlong_traceProjection 𝒰 S).image_mem_subnerve
        (fun x _ => x.2) hs) fun _ => rfl]
  rfl

/-- An isomorphism of chain complexes induces isomorphisms in cohomology. -/
theorem isIso_cohomologyMap_of_isIso {C D : ChainComplex (ModuleCat.{max u v} R) ℕ} (φ : C ⟶ D)
    [IsIso φ] : IsIso (Smith.cohomologyMap φ M n) :=
  ⟨⟨Smith.cohomologyMap (inv φ) M n, by
    rw [← Smith.cohomologyMap_comp, IsIso.inv_hom_id, Smith.cohomologyMap_id], by
    rw [← Smith.cohomologyMap_comp, IsIso.hom_inv_id, Smith.cohomologyMap_id]⟩⟩

/-- `Hⁿ(K_S(𝒰)) ≅ Hⁿ(K(𝒰 ∩ S))`: `V ↦ V ∩ S` and the projection from the trace are inverse up
to contiguity. -/
theorem isIso_cohomologyMap_traceToMeetChainMap :
    IsIso (Smith.cohomologyMap (𝒰.traceToMeetChainMap S R) M n) := by
  refine ⟨⟨Smith.cohomologyMap (𝒰.meetToTraceChainMap S R) M n, ?_, ?_⟩⟩
  · rw [← Smith.cohomologyMap_comp, meetToTraceChainMap, traceToMeetChainMap,
      Smith.tripleChainMap_comp_eq R _ _ _ (𝒰.meetToTrace S) _ _ (𝒰.traceToMeet S) _ _
        ((𝒰.traceToMeet S).comp (𝒰.meetToTrace S)) (fun _ hs => (notMem_bot hs).elim)
        (fun _ hs => ((𝒰.traceToMeet S).comp (𝒰.meetToTrace S)).map_face hs)
        fun v => (SimplicialMap.comp_apply _ _ v).symm]
    refine (Smith.tripleCohomologyMap_eq_of_areContiguous
      (f := SimplicialMap.id (𝒰.meetNerve S).toPreAbstractSimplicialComplex)
      (g := (𝒰.traceToMeet S).comp (𝒰.meetToTrace S)) _ _ (fun _ hs => (notMem_bot hs).elim)
      (fun _ hs => by rw [Finset.union_comm]; exact 𝒰.union_image_traceToMeet_mem S hs)
      (fun _ hs => by rw [Finset.union_comm]; exact 𝒰.union_image_traceToMeet_mem S hs)
      M n).trans ?_
    rw [Smith.tripleChainMap_id R _ _ (fun v => SimplicialMap.id_apply v),
      Smith.cohomologyMap_id]
  · rw [← Smith.cohomologyMap_comp, meetToTraceChainMap, traceToMeetChainMap,
      Smith.tripleChainMap_comp_eq R _ _ _ (𝒰.traceToMeet S) _ _ (𝒰.meetToTrace S) _ _
        (SimplicialMap.id (𝒰.trace S).nerve.toPreAbstractSimplicialComplex)
        (fun _ hs => by rwa [SimplicialMap.coe_id, Finset.image_id])
        (fun _ hs => by rwa [SimplicialMap.coe_id, Finset.image_id])
        fun v => (𝒰.meetTrace_traceToMeet S v).trans (SimplicialMap.id_apply v).symm,
      Smith.tripleChainMap_id R _ _ (fun v => SimplicialMap.id_apply v), Smith.cohomologyMap_id]

/-- **`Hⁿ(K(𝒰|S)) ≅ Hⁿ(K(𝒰 ∩ S))`**: the projection from the trace induces isomorphisms. -/
theorem isIso_traceTripleCohomologyMap : IsIso (𝒰.traceTripleCohomologyMap S M n) := by
  rw [traceTripleCohomologyMap_eq]
  have := isIso_meetInclusionChainMap 𝒰 S R
  have := isIso_cohomologyMap_of_isIso M n (𝒰.meetInclusionChainMap S R)
  have := isIso_cohomologyMap_traceToMeetChainMap 𝒰 S M n
  infer_instance

end Iso

end GCovering

open GCovering

section Comparison

variable {X : Type u} [TopologicalSpace X] (S : Set X) {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **The comparison of `Hⁿ(K(𝒰|S))` with the cohomology of the nerve of the trace**, natural in
the open covering `𝒰` of `X`. -/
def traceComparison :
    cohomologyInDiagram PUnit.{1} X .rel (empty_subset S) M n ⟶
      traceFunctor PUnit.{1} X S ⋙
        cohomologyInDiagram PUnit.{1} ↥S .rel (empty_subset (univ : Set S)) M n where
  app 𝒰 := 𝒰.traceTripleCohomologyMap S M n
  naturality 𝒰 𝒱 h := by
    have hr := (leOfHom h).isProjection_projection
    have hq := (trace_mono (G := PUnit.{1}) S (leOfHom h)).isProjection_projection
    have tp𝒰 := isProjectionAlong_traceProjection 𝒰 S
    have tp𝒱 := isProjectionAlong_traceProjection 𝒱 S
    have e₁ := IsProjectionAlong.tripleCohomologyMap_comp (k := .rel) hr tp𝒱
      (empty_subset univ) (empty_subset S) (empty_subset S) (fun x _ => x.2) (empty_subset _)
      subset_rfl subset_rfl (fun x _ => x.2) (empty_subset _) M n
    have e₂ := IsProjectionAlong.tripleCohomologyMap_comp (k := .rel) tp𝒰 hq
      (empty_subset univ) (empty_subset univ) (empty_subset S) subset_rfl subset_rfl
      (fun x _ => x.2) (empty_subset _) (fun x _ => x.2) (empty_subset _) M n
    have c₁ := IsProjectionAlong.comp hr tp𝒱
    have c₂ := IsProjectionAlong.comp tp𝒰 hq
    have e₃ := IsProjectionAlong.tripleCohomologyMap_eq (k := .rel) (f := Subtype.val) c₁ c₂
      (empty_subset univ) (empty_subset S) (fun x _ => x.2) (empty_subset _) M n
    exact e₁.symm.trans (e₃.trans e₂)

/-- **The restriction `Ȟⁿ(X; M) → Ȟⁿ(S; M)`** to a subspace: the map of the inclusion. -/
abbrev cohomologyRestriction : cohomology PUnit.{1} X ∅ M n ⟶ cohomology PUnit.{1} ↥S ∅ M n :=
  cohomologyMap (G := PUnit.{1}) .rel M n (continuous_subtype_val (p := (· ∈ S)))
    (fun _ _ => rfl) (empty_subset _)

variable [T2Space X]

/-- **The Čech groups `Ȟⁿ_X(S)` of a closed subspace are those of the subspace**: the inclusion
`S → X` induces an isomorphism `Ȟⁿ_X(S) → Ȟⁿ_S(S)`. -/
theorem isIso_cohomologyInMap_subtypeVal (hS : IsClosed S) :
    IsIso (cohomologyInMap (G := PUnit.{1}) .rel M n continuous_subtype_val (fun _ _ => rfl)
      (empty_subset (univ : Set S)) (empty_subset S) (fun x _ => x.2) (empty_subset _)) := by
  have := final_traceFunctor PUnit.{1} X S hS
  have : ∀ 𝒰, IsIso ((traceComparison S M n).app 𝒰) := fun 𝒰 =>
    𝒰.isIso_traceTripleCohomologyMap S M n
  have key : cohomologyInMap (G := PUnit.{1}) .rel M n continuous_subtype_val (fun _ _ => rfl)
      (empty_subset (univ : Set S)) (empty_subset S) (fun x _ => x.2) (empty_subset _) =
      colimMap (traceComparison S M n) ≫ (Functor.Final.colimitIso (traceFunctor PUnit.{1} X S)
        (cohomologyInDiagram PUnit.{1} ↥S .rel (empty_subset (univ : Set S)) M n)).hom := by
    refine colimit.hom_ext fun 𝒰 => ?_
    erw [ι_colimMap_assoc, Functor.Final.ι_colimitIso_hom]
    exact toCohomologyIn_comp_cohomologyInMap _ _ (isProjectionAlong_traceProjection 𝒰 S) _ _
  have : IsIso (traceComparison S M n) := NatIso.isIso_of_isIso_app _
  rw [key]
  refine @IsIso.comp_isIso _ _ _ _ _ _ _ ?_ (Iso.isIso_hom _)
  have he : colimMap (traceComparison S M n) =
      (HasColimit.isoOfNatIso (asIso (traceComparison S M n))).hom := by
    refine colimit.hom_ext fun 𝒰 => ?_
    rw [ι_colimMap, HasColimit.ι_isoOfNatIso_hom]
    rfl
  rw [he]
  exact Iso.isIso_hom _

/-- **`Ȟⁿ_X(S) ≅ Ȟⁿ(S)`** for a closed subspace `S` of a Hausdorff space `X`. -/
def cohomologyInIsoOfClosed (hS : IsClosed S) :
    cohomologyIn PUnit.{1} X (empty_subset S) M n ≅ cohomology PUnit.{1} ↥S ∅ M n :=
  haveI := isIso_cohomologyInMap_subtypeVal S M n hS
  haveI := isIso_cohomologyToIn_univ PUnit.{1} .rel M n (∅ : Set S)
  asIso (cohomologyInMap (G := PUnit.{1}) .rel M n continuous_subtype_val (fun _ _ => rfl)
      (empty_subset (univ : Set S)) (empty_subset S) (fun x _ => x.2) (empty_subset _)) ≪≫
    (asIso (cohomologyToIn PUnit.{1} .rel (subset_univ (∅ : Set S)) M n)).symm

/-- **The map `Ȟⁿ(X) → Ȟⁿ_X(S)` of the sequence of the pair is the map of the inclusion**
`S → X`, through `Ȟⁿ_X(S) ≅ Ȟⁿ(S)`. -/
@[reassoc]
theorem cohomologyToIn_comp_cohomologyInIsoOfClosed_hom (hS : IsClosed S) :
    cohomologyToIn PUnit.{1} .rel (empty_subset S) M n ≫ (cohomologyInIsoOfClosed S M n hS).hom =
      cohomologyRestriction S M n := by
  have := isIso_cohomologyToIn_univ PUnit.{1} .rel M n (∅ : Set S)
  rw [cohomologyInIsoOfClosed, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv,
    ← Category.assoc, ← (cohomologyMap_comp_cohomologyToIn (k := .rel) (M := M) (n := n)
      continuous_subtype_val (fun _ _ => rfl) (hBA := empty_subset (univ : Set S))
      (hBA' := empty_subset S) (fun x _ => x.2) (empty_subset _)), Category.assoc,
    IsIso.hom_inv_id, Category.comp_id]

/-- **The connecting map `δ : Ȟⁿ(S) → Ȟⁿ⁺¹(X, S)`** of a closed pair. -/
def closedConnecting (hS : IsClosed S) :
    cohomology PUnit.{1} ↥S ∅ M n ⟶ cohomology PUnit.{1} X S M (n + 1) :=
  (cohomologyInIsoOfClosed S M n hS).inv ≫
    cohomologyInConnecting PUnit.{1} .rel (empty_subset S) M n

/-- **The exact sequence of a closed pair, exactness at `Ȟⁿ(X)`**: `Ȟⁿ(X, S) → Ȟⁿ(X) → Ȟⁿ(S)`
is exact, for a closed subspace `S` of a Hausdorff space `X`. -/
theorem exact_closedPair₁ (hS : IsClosed S) :
    Function.Exact (cohomologyMapOfSubset PUnit.{1} .rel (empty_subset S) M n).hom
      (cohomologyRestriction S M n).hom := by
  rw [← cohomologyToIn_comp_cohomologyInIsoOfClosed_hom S M n hS]
  intro y
  rw [← exact_pair₁ PUnit.{1} .rel S M n y, ModuleCat.hom_comp, LinearMap.comp_apply]
  refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
  have h' := congrArg (cohomologyInIsoOfClosed S M n hS).inv.hom h
  rwa [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.hom_inv_id, map_zero] at h'

/-- **The exact sequence of a closed pair, exactness at `Ȟⁿ(S)`**: `Ȟⁿ(X) → Ȟⁿ(S) → Ȟⁿ⁺¹(X, S)`
is exact. -/
theorem exact_closedPair₂ (hS : IsClosed S) :
    Function.Exact (cohomologyRestriction S M n).hom (closedConnecting S M n hS).hom := by
  rw [← cohomologyToIn_comp_cohomologyInIsoOfClosed_hom S M n hS]
  intro z
  rw [closedConnecting, ModuleCat.hom_comp, LinearMap.comp_apply,
    exact_pair₂ PUnit.{1} .rel S M n, ModuleCat.hom_comp]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    rw [LinearMap.comp_apply, hx, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      Iso.inv_hom_id, ModuleCat.hom_id, LinearMap.id_apply]
  · rintro ⟨x, rfl⟩
    refine ⟨x, ?_⟩
    rw [LinearMap.comp_apply, ← LinearMap.comp_apply (cohomologyInIsoOfClosed S M n hS).inv.hom,
      ← ModuleCat.hom_comp, Iso.hom_inv_id, ModuleCat.hom_id, LinearMap.id_apply]

/-- **The exact sequence of a closed pair, exactness at `Ȟⁿ⁺¹(X, S)`**: `Ȟⁿ(S) → Ȟⁿ⁺¹(X, S) →
Ȟⁿ⁺¹(X)` is exact. -/
theorem exact_closedPair₃ (hS : IsClosed S) :
    Function.Exact (closedConnecting S M n hS).hom
      (cohomologyMapOfSubset PUnit.{1} .rel (empty_subset S) M (n + 1)).hom := by
  intro y
  rw [exact_pair₃ PUnit.{1} .rel S M n y, closedConnecting, ModuleCat.hom_comp]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨(cohomologyInIsoOfClosed S M n hS).hom.hom x, ?_⟩
    rw [LinearMap.comp_apply, ← LinearMap.comp_apply (cohomologyInIsoOfClosed S M n hS).inv.hom,
      ← ModuleCat.hom_comp, Iso.hom_inv_id, ModuleCat.hom_id, LinearMap.id_apply]
  · rintro ⟨x, rfl⟩
    exact ⟨_, rfl⟩

end Comparison

section Zero

variable {G : Type*} [Group G] {X : Type u} [MulAction G X] [TopologicalSpace X] {R : Type v}
  [CommRing R]

/-- On the nerves, `H⁰(K, L') → H⁰(K, L)` is injective for `L ≤ L'`: no cochains of negative
degree. -/
theorem _root_.TopComb.Smith.mono_cohomologyMap_tripleProjection_zero {ι : Type u}
    [LinearOrder ι] {K : AbstractSimplicialComplex ι} {L L' : PreAbstractSimplicialComplex ι}
    (hLL' : L ≤ L') (A : ModuleCat.{max u v} R) :
    Mono (Smith.cohomologyMap (Smith.tripleProjection (K := K) R hLL') A 0) := by
  have hS := Smith.tripleCochainShortExact (K := K) (R := R) (A := A) hLL'
  have : Mono (Smith.cochainMap (Smith.tripleProjection (K := K) R hLL') A) := hS.mono_f
  exact HomologicalComplex.mono_homologyMap_of_mono_of_not_rel _ 0
    fun i hi => Nat.succ_ne_zero i hi

/-- **`Ȟ⁰(X, A) → Ȟ⁰(X, B)` is injective** for `B ⊆ A`: the exact sequence of the triple
`(X, A, B)` starts with `0 → Ȟ⁰(X, A)`. -/
theorem injective_cohomologyMapOfSubset_zero (k : NerveKind) {A B : Set X} (hBA : B ⊆ A)
    (M : ModuleCat.{max u v} R) :
    Function.Injective (cohomologyMapOfSubset G k hBA M 0).hom := by
  have hex := exact_colimMap (0 : cohomologyDiagram G X k A M 0 ⟶ cohomologyDiagram G X k A M 0)
    (cohomologyDiagramMapOfSubset G k hBA M 0) fun 𝒰 => by
      have hm := Smith.mono_cohomologyMap_tripleProjection_zero (K := 𝒰.nerve)
        (𝒰.subnerve_mono (k := k) hBA) M
      have hinj := (ModuleCat.mono_iff_injective _).1 hm
      intro y
      refine ⟨fun hy => ⟨0, ?_⟩, ?_⟩
      · rw [map_zero]
        exact (hinj (hy.trans (map_zero _).symm)).symm
      · rintro ⟨x, rfl⟩
        rw [NatTrans.app_zero, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]
  have h0 : colimMap (0 : cohomologyDiagram G X k A M 0 ⟶ cohomologyDiagram G X k A M 0) = 0 :=
    colimit.hom_ext fun 𝒰 => by
      rw [ι_colimMap, NatTrans.app_zero, zero_comp, comp_zero]
  rw [h0] at hex
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  obtain ⟨x, rfl⟩ := (hex y).1 hy
  rw [ModuleCat.hom_zero, LinearMap.zero_apply]
  rfl

end Zero

end TopComb.Cech
