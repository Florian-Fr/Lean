module

public import TopComb.Cech.ClosedSubspace

@[expose] public section

/-!
# The Čech cohomology of a closed pair of subspaces

For subsets `B ⊆ S` of a space `X`, the Čech group `Ȟⁿ_X(S, B) = lim→ Hⁿ(K(𝒰|S), K(𝒰|B))`
(`Cech.cohomologyIn`, Bredon, *Introduction to Compact Transformation Groups*, p. 139) is computed
from the open coverings `𝒰` of `X`. For a closed subspace `S` of a Hausdorff space it is the Čech
cohomology `Ȟⁿ(S, B)` of the pair `(S, B)` of the subspace: the inclusion `S → X` induces an
isomorphism `Ȟⁿ_X(S, B) → Ȟⁿ_S(S, B) ≅ Ȟⁿ(S, B)` (`Cech.isIso_cohomologyInMap_subtypeVal_pair`,
`Cech.cohomologyInIsoOfClosedPair`). For `B = ∅` this is `Cech.cohomologyInIsoOfClosed`.

**Proof.** As for `B = ∅` (`TopComb.Cech.ClosedSubspace`), with the subcomplexes of the faces
meeting `B` carried along: the nerve `K_S(𝒰)` of the indexed trace has the subcomplex
`K_S(𝒰|B)` of the faces whose intersection meets `B` (`Cech.GCovering.meetRel`); the inclusion
`K_S(𝒰) → K(𝒰)` is a bijection of the cells of `(K_S(𝒰), K_S(𝒰|B))` onto the cells of
`(K(𝒰|S), K(𝒰|B))` (`Cech.GCovering.isIso_meetInclusionRelChainMap`), and the maps between
`K_S(𝒰)` and the nerve of the trace respect the subcomplexes and the contiguity.
-/

noncomputable section

open Set CategoryTheory Limits AbstractSimplicialComplex PreAbstractSimplicialComplex

namespace TopComb.Cech

universe u v

namespace GCovering

section MeetRel

variable {X : Type u} [TopologicalSpace X] (𝒰 : Covering X) (S B : Set X)

/-- **The subcomplex `K_S(𝒰|B)` of `K_S(𝒰)`**: the faces whose intersection meets `B`. -/
def meetRel : PreAbstractSimplicialComplex (𝒰.MeetVertex S) where
  faces := {t | t.Nonempty ∧ ((⋂ V ∈ t, V.1.val) ∩ B).Nonempty}
  isRelLowerSet_faces := fun {_} ⟨ht, x, hx, hxB⟩ =>
    ⟨ht, fun _ hts ht' =>
      ⟨ht', x, mem_iInter₂.mpr fun V hV => mem_iInter₂.mp hx V (hts hV), hxB⟩⟩

variable {𝒰 S B}

theorem mem_meetRel {t : Finset (𝒰.MeetVertex S)} :
    t ∈ 𝒰.meetRel S B ↔ t.Nonempty ∧ ((⋂ V ∈ t, V.1.val) ∩ B).Nonempty :=
  Iff.rfl

variable (𝒰) in
/-- `K_S(𝒰|B) ⊆ K_S(𝒰)` for `B ⊆ S`. -/
theorem meetRel_le (hBS : B ⊆ S) :
    𝒰.meetRel S B ≤ (𝒰.meetNerve S).toPreAbstractSimplicialComplex := fun _ ⟨ht, x, hx, hxB⟩ =>
  mem_meetNerve.2 ⟨ht, x, mem_iInter₂.2 fun V hV => ⟨mem_iInter₂.1 hx V hV, hBS hxB⟩⟩

/-- The inclusion maps `K_S(𝒰|B)` into `K(𝒰|B)`. -/
theorem meetInclusion_mem_rel {t : Finset (𝒰.MeetVertex S)} (ht : t ∈ 𝒰.meetRel S B) :
    t.image (𝒰.meetInclusion S) ∈ 𝒰.subnerve .rel B := by
  obtain ⟨hne, x, hx, hxB⟩ := ht
  refine ⟨hne.image _, x, mem_iInter₂.2 fun V hV => ?_, hxB⟩
  obtain ⟨W, hW, rfl⟩ := Finset.mem_image.1 hV
  exact mem_iInter₂.1 hx W hW

/-- The projection from the trace maps `K(𝒰 ∩ S|B)` into `K_S(𝒰|B)`. -/
theorem traceToMeet_mem_rel {s : Finset (𝒰.trace S).Vertex}
    (hs : s ∈ (𝒰.trace S).subnerve .rel (Subtype.val ⁻¹' B)) :
    s.image (𝒰.traceToMeet S) ∈ 𝒰.meetRel S B := by
  obtain ⟨hne, y, hy, hyB⟩ := hs
  refine ⟨hne.image _, y.1, mem_iInter₂.2 fun V hV => ?_, hyB⟩
  obtain ⟨W, hW, rfl⟩ := Finset.mem_image.1 hV
  have h := mem_iInter₂.1 hy W hW
  rw [← preimage_traceProjection 𝒰 W] at h
  exact h

/-- `V ↦ V ∩ S` maps `K_S(𝒰|B)` into `K(𝒰 ∩ S|B)` for `B ⊆ S`. -/
theorem meetToTrace_mem_rel (hBS : B ⊆ S) {t : Finset (𝒰.MeetVertex S)}
    (ht : t ∈ 𝒰.meetRel S B) :
    t.image (𝒰.meetToTrace S) ∈ (𝒰.trace S).subnerve .rel (Subtype.val ⁻¹' B) := by
  obtain ⟨hne, x, hx, hxB⟩ := ht
  refine ⟨hne.image _, ⟨x, hBS hxB⟩, mem_iInter₂.2 fun W hW => ?_, hxB⟩
  obtain ⟨V, hV, rfl⟩ := Finset.mem_image.1 hW
  exact mem_iInter₂.1 hx V hV

/-- `V ↦ V ∩ S` followed by the projection from the trace is contiguous to the identity on
`K_S(𝒰|B)`. -/
theorem union_image_traceToMeet_mem_rel (hBS : B ⊆ S) {t : Finset (𝒰.MeetVertex S)}
    (ht : t ∈ 𝒰.meetRel S B) :
    t.image ((𝒰.traceToMeet S).comp (𝒰.meetToTrace S)) ∪
      t.image (SimplicialMap.id (𝒰.meetNerve S).toPreAbstractSimplicialComplex) ∈
        𝒰.meetRel S B := by
  obtain ⟨hne, x, hx, hxB⟩ := ht
  refine ⟨(hne.image _).mono Finset.subset_union_left, x, mem_iInter₂.2 fun V hV => ?_, hxB⟩
  rcases Finset.mem_union.1 hV with hV | hV
  · obtain ⟨W, hW, rfl⟩ := Finset.mem_image.1 hV
    have h : (⟨x, hBS hxB⟩ : S) ∈
        Subtype.val ⁻¹' (𝒰.traceProjection S (𝒰.meetTrace S W)).val := by
      rw [preimage_traceProjection 𝒰]
      exact mem_iInter₂.1 hx W hW
    rw [SimplicialMap.comp_apply]
    exact h
  · obtain ⟨W, hW, rfl⟩ := Finset.mem_image.1 hV
    rw [SimplicialMap.id_apply]
    exact mem_iInter₂.1 hx W hW

end MeetRel

section Chains

variable {X : Type u} [TopologicalSpace X] (𝒰 : Covering X) {S B : Set X} (hBS : B ⊆ S)
  (R : Type v) [CommRing R]

/-- The chain map `C(K_S(𝒰), K_S(𝒰|B)) → C(K(𝒰|S), K(𝒰|B))` of the inclusion. -/
def meetInclusionRelChainMap :
    Smith.tripleChainComplex (𝒰.meetNerve S) R (𝒰.meetRel_le hBS) ⟶
      Smith.tripleChainComplex 𝒰.nerve R (𝒰.subnerve_mono (k := .rel) hBS) :=
  Smith.tripleChainMap R (f := 𝒰.meetInclusion S) (fun _ hs => meetInclusion_mem_rel hs)
    (fun _ hs => 𝒰.meetInclusion_mem_nerveRel S hs) _ _

variable {𝒰}

/-- A cell of `K_S(𝒰)` outside `K_S(𝒰|B)` is, in `K(𝒰)`, outside `K(𝒰|B)`. -/
theorem image_meetInclusion_notMem {t : Finset (𝒰.MeetVertex S)} (ht : t.Nonempty)
    (htB : t ∉ 𝒰.meetRel S B) : t.image (𝒰.meetInclusion S) ∉ 𝒰.subnerve .rel B := by
  rintro ⟨-, x, hx, hxB⟩
  refine htB ⟨ht, x, mem_iInter₂.2 fun V hV => ?_, hxB⟩
  exact mem_iInter₂.1 hx _ (Finset.mem_image_of_mem _ hV)

/-- The cell of `(K(𝒰), K(𝒰|B))` of a cell of `(K_S(𝒰), K_S(𝒰|B))`. -/
def meetRelCell {n : ℕ} (c : Smith.RelCell (𝒰.meetNerve S) (𝒰.meetRel S B) n) :
    Smith.RelCell 𝒰.nerve (𝒰.subnerve .rel B) n :=
  ⟨c.cell.map (𝒰.meetInclusion S) (fun _ _ _ _ h => Subtype.val_injective h), by
    have h₁ := RealizationCell.map_face c.cell (𝒰.meetInclusion S)
      (fun _ _ _ _ h => Subtype.val_injective h)
    have h₂ := TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply
      (𝒰.meetInclusion S) c.cell.1
    rw [congrArg Subtype.val h₁, h₂]
    exact image_meetInclusion_notMem (c.cell.1.2.1) c.notMem⟩

theorem meetRelCell_vertices {n : ℕ} (c : Smith.RelCell (𝒰.meetNerve S) (𝒰.meetRel S B) n) :
    (meetRelCell c).cell.1.1 = c.cell.1.1.map (Function.Embedding.subtype _) := by
  have h₁ := RealizationCell.map_face c.cell (𝒰.meetInclusion S)
    (fun _ _ _ _ h => Subtype.val_injective h)
  have h₂ := TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply
    (𝒰.meetInclusion S) c.cell.1
  rw [Finset.map_eq_image]
  exact (congrArg Subtype.val h₁).trans h₂

theorem meetRelCell_injective {n : ℕ} :
    Function.Injective (meetRelCell (𝒰 := 𝒰) (S := S) (B := B) (n := n)) := by
  intro c d h
  refine Smith.RelCell.ext (RealizationCell.ext ?_)
  have h' := congrArg (fun e : Smith.RelCell 𝒰.nerve (𝒰.subnerve .rel B) n => e.cell.1.1) h
  simp only [meetRelCell_vertices] at h'
  exact Finset.map_injective _ h'

/-- Every cell of `(K(𝒰|S), K(𝒰|B))` is the cell of a cell of `(K_S(𝒰), K_S(𝒰|B))`. -/
theorem exists_meetRelCell {n : ℕ} (d : Smith.RelCell 𝒰.nerve (𝒰.subnerve .rel B) n)
    (hd : d.cell.1.1 ∈ 𝒰.subnerve .rel S) :
    ∃ c : Smith.RelCell (𝒰.meetNerve S) (𝒰.meetRel S B) n, meetRelCell c = d := by
  classical
  obtain ⟨hne, x, hx, hxS⟩ := hd
  have hmeet : ∀ V ∈ d.cell.1.1, (V.val ∩ S).Nonempty := fun V hV =>
    ⟨x, mem_iInter₂.1 hx V hV, hxS⟩
  let t : Finset (𝒰.MeetVertex S) := d.cell.1.1.subtype _
  have ht : t.map (Function.Embedding.subtype _) = d.cell.1.1 := Finset.subtype_map_of_mem hmeet
  have hne' : t.Nonempty := by
    rw [← Finset.map_nonempty (f := Function.Embedding.subtype _), ht]
    exact hne
  have htK : t ∈ 𝒰.meetNerve S := by
    refine mem_meetNerve.2 ⟨hne', x, mem_iInter₂.2 fun V hV => ⟨?_, hxS⟩⟩
    exact mem_iInter₂.1 hx V.1 (Finset.mem_subtype.1 hV)
  have hcard : t.card = n + 1 := by
    rw [← Finset.card_map (Function.Embedding.subtype _), ht]
    exact d.cell.2
  have htB : t ∉ 𝒰.meetRel S B := by
    rintro ⟨-, y, hy, hyB⟩
    refine d.notMem ⟨hne, y, mem_iInter₂.2 fun V hV => ?_, hyB⟩
    have hV' : (⟨V, hmeet V hV⟩ : 𝒰.MeetVertex S) ∈ t := Finset.mem_subtype.2 hV
    exact mem_iInter₂.1 hy _ hV'
  refine ⟨⟨⟨⟨t, htK⟩, hcard⟩, htB⟩, Smith.RelCell.ext (RealizationCell.ext ?_)⟩
  rw [meetRelCell_vertices]
  convert ht

variable (𝒰)

/-- The chain map of the inclusion is the map of chains induced by the map of cells. -/
theorem relChainMap_meetInclusion_rel (n : ℕ) :
    Smith.RelChain.map R (𝒰.meetInclusion S) (L := 𝒰.meetRel S B) (L' := 𝒰.subnerve .rel B)
        (fun _ hs => meetInclusion_mem_rel hs) n =
      Finsupp.lmapDomain R R meetRelCell := by
  refine Finsupp.lhom_ext fun c r => ?_
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Smith.RelChain.map,
    LinearMap.comp_apply, LinearMap.comp_apply, Smith.RelChain.incl_single,
    TauCeti.OrderedSimplicialChain.map_single_of_strictMonoOn _ _
      ((Subtype.strictMono_coe _).strictMonoOn _)]
  exact Smith.RelChain.proj_single_of_notMem (c := (meetRelCell c).cell) (meetRelCell c).notMem r

/-- **The chains of `(K_S(𝒰), K_S(𝒰|B))` are the chains of `(K(𝒰|S), K(𝒰|B))`.** -/
theorem isIso_meetInclusionRelChainMap : IsIso (𝒰.meetInclusionRelChainMap hBS R) := by
  have : ∀ n, IsIso ((𝒰.meetInclusionRelChainMap hBS R).f n) := fun n => by
    rw [ConcreteCategory.isIso_iff_bijective, meetInclusionRelChainMap, Smith.tripleChainMap_f]
    change Function.Bijective fun x => (⟨_, _⟩ : Smith.tripleChains _ _ n)
    refine ⟨fun x y h => Subtype.ext ?_, fun y => ?_⟩
    · have h' := congrArg Subtype.val h
      simp only [relChainMap_meetInclusion_rel] at h'
      exact Finsupp.mapDomain_injective meetRelCell_injective h'
    · have hy : (y.1.support : Set (Smith.RelCell 𝒰.nerve (𝒰.subnerve .rel B) n)) ⊆
          range (meetRelCell (S := S)) := fun d hd =>
        exists_meetRelCell d ((Finsupp.mem_supported R y.1).1 y.2 hd)
      refine ⟨⟨Finsupp.comapDomain meetRelCell y.1 meetRelCell_injective.injOn,
        (Finsupp.mem_supported R _).2 fun c _ => c.cell.1.2⟩, Subtype.ext ?_⟩
      change Smith.RelChain.map R _ (fun _ hs => meetInclusion_mem_rel hs) n _ = _
      rw [relChainMap_meetInclusion_rel, Finsupp.lmapDomain_apply, Submodule.subtype_apply]
      exact Finsupp.mapDomain_comapDomain _ meetRelCell_injective _ hy
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The chain map `C(K(𝒰 ∩ S), K(𝒰 ∩ S|B)) → C(K_S(𝒰), K_S(𝒰|B))` of the projection from the
trace. -/
def traceToMeetRelChainMap :
    Smith.tripleChainComplex (𝒰.trace S).nerve R
        ((𝒰.trace S).subnerve_mono (k := .rel) (subset_univ (Subtype.val ⁻¹' B))) ⟶
      Smith.tripleChainComplex (𝒰.meetNerve S) R (𝒰.meetRel_le hBS) :=
  Smith.tripleChainMap R (f := 𝒰.traceToMeet S) (fun _ hs => traceToMeet_mem_rel hs)
    (fun _ hs => 𝒰.traceToMeet_image_mem S hs) _ _

/-- The chain map `C(K_S(𝒰), K_S(𝒰|B)) → C(K(𝒰 ∩ S), K(𝒰 ∩ S|B))` of `V ↦ V ∩ S`. -/
def meetToTraceRelChainMap :
    Smith.tripleChainComplex (𝒰.meetNerve S) R (𝒰.meetRel_le hBS) ⟶
      Smith.tripleChainComplex (𝒰.trace S).nerve R
        ((𝒰.trace S).subnerve_mono (k := .rel) (subset_univ (Subtype.val ⁻¹' B))) :=
  Smith.tripleChainMap R (f := 𝒰.meetToTrace S) (fun _ hs => meetToTrace_mem_rel hBS hs)
    (fun _ hs => (𝒰.trace S).mem_subnerve_univ .rel ((𝒰.meetToTrace S).map_face hs)) _ _

end Chains

section Iso

variable {X : Type u} [TopologicalSpace X] (𝒰 : Covering X) {S B : Set X} (hBS : B ⊆ S)
  {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **The map `Hⁿ(K(𝒰|S), K(𝒰|B)) → Hⁿ(K(𝒰 ∩ S), K(𝒰 ∩ S|B))`** of the projection from the
trace (along the inclusion `S → X`). -/
abbrev traceRelCohomologyMap :
    𝒰.tripleCohomology .rel hBS M n ⟶
      (𝒰.trace S).tripleCohomology .rel (subset_univ (Subtype.val ⁻¹' B)) M n :=
  (isProjectionAlong_traceProjection 𝒰 S).tripleCohomologyMap .rel
    (subset_univ (Subtype.val ⁻¹' B)) hBS (fun x _ => x.2) (fun _ hx => hx) M n

/-- The map of the projection from the trace factors through the chains of
`(K_S(𝒰), K_S(𝒰|B))`. -/
theorem traceRelCohomologyMap_eq :
    𝒰.traceRelCohomologyMap hBS M n =
      Smith.cohomologyMap (𝒰.meetInclusionRelChainMap hBS R) M n ≫
        Smith.cohomologyMap (𝒰.traceToMeetRelChainMap hBS R) M n := by
  rw [← Smith.cohomologyMap_comp, traceToMeetRelChainMap, meetInclusionRelChainMap,
    Smith.tripleChainMap_comp_eq R _ _ _ (𝒰.traceToMeet S) _ _ (𝒰.meetInclusion S) _ _
      (isProjectionAlong_traceProjection 𝒰 S).simplicialMap
      (fun _ hs => (isProjectionAlong_traceProjection 𝒰 S).image_mem_subnerve
        (fun _ hx => hx) hs)
      (fun _ hs => (isProjectionAlong_traceProjection 𝒰 S).image_mem_subnerve
        (fun x _ => x.2) hs) fun _ => rfl]
  rfl

/-- `Hⁿ(K_S(𝒰), K_S(𝒰|B)) ≅ Hⁿ(K(𝒰 ∩ S), K(𝒰 ∩ S|B))`: `V ↦ V ∩ S` and the projection from the
trace are inverse up to contiguity. -/
theorem isIso_cohomologyMap_traceToMeetRelChainMap :
    IsIso (Smith.cohomologyMap (𝒰.traceToMeetRelChainMap hBS R) M n) := by
  refine ⟨⟨Smith.cohomologyMap (𝒰.meetToTraceRelChainMap hBS R) M n, ?_, ?_⟩⟩
  · rw [← Smith.cohomologyMap_comp, meetToTraceRelChainMap, traceToMeetRelChainMap,
      Smith.tripleChainMap_comp_eq R _ _ _ (𝒰.meetToTrace S) _ _ (𝒰.traceToMeet S) _ _
        ((𝒰.traceToMeet S).comp (𝒰.meetToTrace S))
        (fun _ hs => by
          rw [SimplicialMap.coe_comp, ← Finset.image_image]
          exact traceToMeet_mem_rel (meetToTrace_mem_rel hBS hs))
        (fun _ hs => ((𝒰.traceToMeet S).comp (𝒰.meetToTrace S)).map_face hs)
        fun v => (SimplicialMap.comp_apply _ _ v).symm]
    refine (Smith.tripleCohomologyMap_eq_of_areContiguous
      (f := SimplicialMap.id (𝒰.meetNerve S).toPreAbstractSimplicialComplex)
      (g := (𝒰.traceToMeet S).comp (𝒰.meetToTrace S)) _ _
      (fun _ hs => by rw [Finset.union_comm]; exact union_image_traceToMeet_mem_rel hBS hs)
      (fun _ hs => by rw [Finset.union_comm]; exact 𝒰.union_image_traceToMeet_mem S hs)
      (fun _ hs => by rw [Finset.union_comm]; exact 𝒰.union_image_traceToMeet_mem S hs)
      M n).trans ?_
    rw [Smith.tripleChainMap_id R _ _ (fun v => SimplicialMap.id_apply v),
      Smith.cohomologyMap_id]
  · rw [← Smith.cohomologyMap_comp, meetToTraceRelChainMap, traceToMeetRelChainMap,
      Smith.tripleChainMap_comp_eq R _ _ _ (𝒰.traceToMeet S) _ _ (𝒰.meetToTrace S) _ _
        (SimplicialMap.id (𝒰.trace S).nerve.toPreAbstractSimplicialComplex)
        (fun _ hs => by rwa [SimplicialMap.coe_id, Finset.image_id])
        (fun _ hs => by rwa [SimplicialMap.coe_id, Finset.image_id])
        fun v => (𝒰.meetTrace_traceToMeet S v).trans (SimplicialMap.id_apply v).symm,
      Smith.tripleChainMap_id R _ _ (fun v => SimplicialMap.id_apply v), Smith.cohomologyMap_id]

/-- **`Hⁿ(K(𝒰|S), K(𝒰|B)) ≅ Hⁿ(K(𝒰 ∩ S), K(𝒰 ∩ S|B))`**: the projection from the trace induces
isomorphisms. -/
theorem isIso_traceRelCohomologyMap : IsIso (𝒰.traceRelCohomologyMap hBS M n) := by
  rw [traceRelCohomologyMap_eq]
  have := isIso_meetInclusionRelChainMap 𝒰 hBS R
  have := isIso_cohomologyMap_of_isIso M n (𝒰.meetInclusionRelChainMap hBS R)
  have := isIso_cohomologyMap_traceToMeetRelChainMap 𝒰 hBS M n
  infer_instance

end Iso

end GCovering

open GCovering

section Comparison

variable {X : Type u} [TopologicalSpace X] {S B : Set X} (hBS : B ⊆ S) {R : Type v}
  [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **The comparison of `Hⁿ(K(𝒰|S), K(𝒰|B))` with the cohomology of the nerve of the trace**,
natural in the open covering `𝒰` of `X`. -/
def traceRelComparison :
    cohomologyInDiagram PUnit.{1} X .rel hBS M n ⟶
      traceFunctor PUnit.{1} X S ⋙
        cohomologyInDiagram PUnit.{1} ↥S .rel (subset_univ (Subtype.val ⁻¹' B)) M n where
  app 𝒰 := 𝒰.traceRelCohomologyMap hBS M n
  naturality 𝒰 𝒱 h := by
    have hr := (leOfHom h).isProjection_projection
    have hq := (trace_mono (G := PUnit.{1}) S (leOfHom h)).isProjection_projection
    have tp𝒰 := isProjectionAlong_traceProjection 𝒰 S
    have tp𝒱 := isProjectionAlong_traceProjection 𝒱 S
    have e₁ := IsProjectionAlong.tripleCohomologyMap_comp (k := .rel) hr tp𝒱
      (subset_univ _) hBS hBS (fun x _ => x.2) (fun _ hx => hx)
      subset_rfl subset_rfl (fun x _ => x.2) (fun _ hx => hx) M n
    have e₂ := IsProjectionAlong.tripleCohomologyMap_comp (k := .rel) tp𝒰 hq
      (subset_univ _) (subset_univ _) hBS subset_rfl subset_rfl
      (fun x _ => x.2) (fun _ hx => hx) (fun x _ => x.2) (fun _ hx => hx) M n
    have c₁ := IsProjectionAlong.comp hr tp𝒱
    have c₂ := IsProjectionAlong.comp tp𝒰 hq
    have e₃ := IsProjectionAlong.tripleCohomologyMap_eq (k := .rel) (f := Subtype.val) c₁ c₂
      (subset_univ _) hBS (fun x _ => x.2) (fun _ hx => hx) M n
    exact e₁.symm.trans (e₃.trans e₂)

variable [T2Space X]

/-- **The Čech groups `Ȟⁿ_X(S, B)` of a closed subspace are those of the subspace**: the inclusion
`S → X` induces an isomorphism `Ȟⁿ_X(S, B) → Ȟⁿ_S(S, B)`, for `B ⊆ S`. -/
theorem isIso_cohomologyInMap_subtypeVal_pair (hS : IsClosed S) :
    IsIso (cohomologyInMap (G := PUnit.{1}) .rel M n continuous_subtype_val (fun _ _ => rfl)
      (subset_univ (Subtype.val ⁻¹' B)) hBS (fun x _ => x.2) (fun _ hx => hx)) := by
  have := final_traceFunctor PUnit.{1} X S hS
  have : ∀ 𝒰, IsIso ((traceRelComparison hBS M n).app 𝒰) := fun 𝒰 =>
    𝒰.isIso_traceRelCohomologyMap hBS M n
  have key : cohomologyInMap (G := PUnit.{1}) .rel M n continuous_subtype_val (fun _ _ => rfl)
      (subset_univ (Subtype.val ⁻¹' B)) hBS (fun x _ => x.2) (fun _ hx => hx) =
      colimMap (traceRelComparison hBS M n) ≫ (Functor.Final.colimitIso
        (traceFunctor PUnit.{1} X S)
        (cohomologyInDiagram PUnit.{1} ↥S .rel (subset_univ (Subtype.val ⁻¹' B)) M n)).hom := by
    refine colimit.hom_ext fun 𝒰 => ?_
    erw [ι_colimMap_assoc, Functor.Final.ι_colimitIso_hom]
    exact toCohomologyIn_comp_cohomologyInMap _ _ (isProjectionAlong_traceProjection 𝒰 S) _ _
  have : IsIso (traceRelComparison hBS M n) := NatIso.isIso_of_isIso_app _
  rw [key]
  refine @IsIso.comp_isIso _ _ _ _ _ _ _ ?_ (Iso.isIso_hom _)
  have he : colimMap (traceRelComparison hBS M n) =
      (HasColimit.isoOfNatIso (asIso (traceRelComparison hBS M n))).hom := by
    refine colimit.hom_ext fun 𝒰 => ?_
    rw [ι_colimMap, HasColimit.ι_isoOfNatIso_hom]
    rfl
  rw [he]
  exact Iso.isIso_hom _

/-- **`Ȟⁿ_X(S, B) ≅ Ȟⁿ(S, B)`** for a closed subspace `S` of a Hausdorff space `X` and `B ⊆ S`,
through the inclusion `S → X`. -/
def cohomologyInIsoOfClosedPair (hS : IsClosed S) :
    cohomologyIn PUnit.{1} X hBS M n ≅ cohomology PUnit.{1} ↥S (Subtype.val ⁻¹' B) M n :=
  haveI := isIso_cohomologyInMap_subtypeVal_pair hBS M n hS
  haveI := isIso_cohomologyToIn_univ PUnit.{1} .rel M n (Subtype.val ⁻¹' B : Set S)
  asIso (cohomologyInMap (G := PUnit.{1}) .rel M n continuous_subtype_val (fun _ _ => rfl)
      (subset_univ (Subtype.val ⁻¹' B)) hBS (fun x _ => x.2) (fun _ hx => hx)) ≪≫
    (asIso (cohomologyToIn PUnit.{1} .rel (subset_univ (Subtype.val ⁻¹' B : Set S)) M n)).symm

/-- `Cech.cohomologyInIsoOfClosedPair` followed by `Ȟⁿ(S, B) ≅ Ȟⁿ_S(S, B)` is the map of the
inclusion. -/
@[reassoc]
theorem cohomologyInIsoOfClosedPair_hom_cohomologyToIn (hS : IsClosed S) :
    (cohomologyInIsoOfClosedPair hBS M n hS).hom ≫
        cohomologyToIn PUnit.{1} .rel (subset_univ (Subtype.val ⁻¹' B : Set S)) M n =
      cohomologyInMap (G := PUnit.{1}) .rel M n continuous_subtype_val (fun _ _ => rfl)
        (subset_univ (Subtype.val ⁻¹' B)) hBS (fun x _ => x.2) (fun _ hx => hx) := by
  have := isIso_cohomologyToIn_univ PUnit.{1} .rel M n (Subtype.val ⁻¹' B : Set S)
  rw [cohomologyInIsoOfClosedPair, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv,
    Category.assoc, IsIso.inv_hom_id, Category.comp_id]

end Comparison

end TopComb.Cech
