module

public import TopComb.Cech.Cohomology
public import TopComb.Cech.FixedPoints

@[expose] public section

/-!
# Traces of `G`-coverings on a subspace

Bredon, *Introduction to Compact Transformation Groups*, Section III.6, pp. 139–140. For a
`G`-space `X` and a subset `S ⊆ X`, the trace of a `G`-covering `𝒰` of `X` on `S` is the open
covering `𝒰 ∩ S = {U ∩ S}` of the subspace `S` (without the empty set), the pullback of the
underlying open covering along the inclusion `S → X`.

* `Cech.GCovering.trace 𝒰 S`: the trace, an open covering of `↥S`; refinements give
  refinements (`Cech.GCovering.trace_mono`), and `Cech.traceFunctor G X S` is the functor from
  `G`-coverings of `X` to open coverings of `S`.
* `Cech.GCovering.traceProjection`: the projection along the inclusion from the trace to `𝒰`.
* `Cech.GCovering.exists_trace_refines`: for a closed set `S` of a Hausdorff space and `G`
  finite, every open covering of `S` is refined by the trace of a `G`-covering of `X`: extend the
  members to open sets of `X`, add `X \ S`, and refine to a `G`-covering. Hence the trace
  functor is final (`Cech.final_traceFunctor`), and the Čech cohomology of the subspace `S` is
  the colimit over the `G`-coverings of `X` of the cohomology of the nerves of the traces
  (`Cech.traceCohomologyIso`).
-/

noncomputable section

open Set CategoryTheory Limits

namespace TopComb.Cech

universe u v

namespace GCovering

variable {G : Type*} {X : Type u} [Group G] [MulAction G X] [TopologicalSpace X]

/-- **The trace `𝒰 ∩ S` of a `G`-covering on a subspace** (Bredon, p. 140): the open covering of
`S` by the nonempty sets `U ∩ S`, `U ∈ 𝒰`, the pullback of the underlying open covering along the
inclusion. -/
def trace (𝒰 : GCovering G X) (S : Set X) : Covering ↥S :=
  𝒰.toCovering.comap Subtype.val continuous_subtype_val fun _ _ => rfl

variable {S : Set X}

/-- The members of the trace are the nonempty sets `U ∩ S`, as subsets of `S`. -/
theorem mem_trace_sets {𝒰 : GCovering G X} {W : Set ↥S} :
    W ∈ (𝒰.trace S).sets ↔ (∃ U ∈ 𝒰.sets, Subtype.val ⁻¹' U = W) ∧ W.Nonempty := by
  rw [trace, mem_comap_sets]
  refine and_congr_left fun hW => ⟨fun ⟨U, hU⟩ => ⟨U.val, U.mem, hU⟩, fun ⟨U, hU, hUW⟩ => ?_⟩
  obtain ⟨y, hy⟩ := hW
  rw [← hUW] at hy
  exact ⟨⟨U, hU, y.1, hy⟩, hUW⟩

/-- **Traces of refinements are refinements.** -/
theorem trace_mono (S : Set X) : Monotone fun 𝒰 : GCovering G X => 𝒰.trace S :=
  fun _ _ h => Refines.comap (toCovering_mono h)

/-- Every vertex of the trace is the trace of a vertex of `𝒰`. -/
theorem exists_vertex_of_trace {𝒰 : GCovering G X} (W : (𝒰.trace S).Vertex) :
    ∃ U : 𝒰.Vertex, Subtype.val ⁻¹' U.val = W.val := by
  obtain ⟨⟨U, hU, hUW⟩, -⟩ := mem_trace_sets.mp W.mem
  obtain ⟨y, hy⟩ := W.nonempty
  rw [← hUW] at hy
  exact ⟨⟨U, hU, y.1, hy⟩, hUW⟩

/-- **The projection from the trace to `𝒰`** along the inclusion `S → X`: a vertex `U ∩ S` goes
to a vertex `U` of `𝒰` with this trace. -/
def traceProjection (𝒰 : GCovering G X) (S : Set X) : (𝒰.trace S).Vertex → 𝒰.Vertex :=
  fun W => Classical.choose (exists_vertex_of_trace W)

/-- The trace of `traceProjection 𝒰 S W` is `W`. -/
theorem preimage_traceProjection (𝒰 : GCovering G X) (W : (𝒰.trace S).Vertex) :
    Subtype.val ⁻¹' (𝒰.traceProjection S W).val = W.val :=
  Classical.choose_spec (exists_vertex_of_trace W)

/-- `traceProjection 𝒰 S` is a projection along the inclusion `S → X`. -/
theorem isProjectionAlong_traceProjection (𝒰 : GCovering G X) (S : Set X) :
    IsProjectionAlong Subtype.val (𝒰.trace S) 𝒰 (𝒰.traceProjection S) :=
  fun W => (preimage_traceProjection 𝒰 W).ge

/-- **Every open covering of a closed subspace is refined by a trace** (Bredon, p. 140). Let `G`
be finite, `X` Hausdorff and `S` closed. For an open covering `𝒲` of `S`, write each member as
`O ∩ S` with `O` open in `X`; the sets `O` and `X \ S` cover `X`, and a `G`-covering refining
them (`Cech.GCovering.exists_refines_fixedMeets`) has a trace refining `𝒲`. -/
theorem exists_trace_refines [Finite G] [T2Space X] [ContinuousConstSMul G X]
    (hS : IsClosed S) (𝒲 : Covering ↥S) : ∃ 𝒰 : GCovering G X, (𝒰.trace S).Refines 𝒲 := by
  let 𝒪 : Set (Set X) := {O | IsOpen O ∧ Subtype.val ⁻¹' O ∈ 𝒲.sets} ∪ {Sᶜ}
  have hopen : ∀ O ∈ 𝒪, IsOpen O := by
    rintro O (⟨hO, -⟩ | rfl)
    exacts [hO, hS.isOpen_compl]
  have hcover : ⋃₀ 𝒪 = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ S
    · obtain ⟨W, hW, hxW⟩ := 𝒲.exists_mem ⟨x, hx⟩
      obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.mp (𝒲.isOpen W hW)
      exact mem_sUnion.mpr ⟨O, Or.inl ⟨hO, hW⟩, hxW⟩
    · exact mem_sUnion.mpr ⟨Sᶜ, Or.inr rfl, hx⟩
  obtain ⟨𝒰, h𝒰, -⟩ := exists_refines_fixedMeets (G := G) (ofSets 𝒪 hopen hcover) hS
  refine ⟨𝒰, fun W hW => ?_⟩
  obtain ⟨⟨U, hU, rfl⟩, hne⟩ := mem_trace_sets.mp hW
  obtain ⟨O, hO, hUO⟩ := h𝒰 U hU
  rcases hO with ⟨-, hO⟩ | rfl
  · exact ⟨_, hO, preimage_mono hUO⟩
  · obtain ⟨y, hy⟩ := hne
    exact absurd y.2 (hUO hy)

end GCovering

open GCovering

variable (G : Type*) (X : Type u) [Group G] [MulAction G X] [TopologicalSpace X] (S : Set X)

/-- **The trace functor** `𝒰 ↦ 𝒰 ∩ S` from the `G`-coverings of `X` to the open coverings of the
subspace `S`. -/
def traceFunctor : GCovering G X ⥤ Covering ↥S :=
  (trace_mono (G := G) S).functor

/-- The trace functor on objects. -/
@[simp]
theorem traceFunctor_obj (𝒰 : GCovering G X) : (traceFunctor G X S).obj 𝒰 = 𝒰.trace S :=
  rfl

/-- **The trace functor is final** for a closed subspace `S` of a Hausdorff space and `G` finite
(Bredon, p. 140): traces of `G`-coverings are cofinal among the open coverings of `S`. -/
theorem final_traceFunctor [Finite G] [T2Space X] [ContinuousConstSMul G X] (hS : IsClosed S) :
    (traceFunctor G X S).Final := by
  rw [traceFunctor, Monotone.final_functor_iff]
  exact exists_trace_refines hS

variable {G X S} {R : Type v} [CommRing R] (k : NerveKind) (B : Set ↥S)
  (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **The Čech cohomology of a closed subspace through traces** (Bredon, p. 140): for a closed
subspace `S` of a Hausdorff `G`-space, `G` finite, `Ȟⁿ(S, B; M)` is the colimit over the
`G`-coverings `𝒰` of `X` of the cohomology of the nerves of the traces `𝒰 ∩ S`. -/
def traceCohomologyIso [Finite G] [T2Space X] [ContinuousConstSMul G X] (hS : IsClosed S) :
    colimit (traceFunctor G X S ⋙ cohomologyDiagram PUnit.{1} ↥S k B M n) ≅
      cohomology PUnit.{1} ↥S B M n k :=
  haveI := final_traceFunctor G X S hS
  Functor.Final.colimitIso _ _

/-- The isomorphism `Cech.traceCohomologyIso` on the cohomology of the nerves of the traces. -/
@[reassoc (attr := simp)]
theorem ι_traceCohomologyIso_hom [Finite G] [T2Space X] [ContinuousConstSMul G X]
    (hS : IsClosed S) (𝒰 : GCovering G X) :
    colimit.ι (traceFunctor G X S ⋙ cohomologyDiagram PUnit.{1} ↥S k B M n) 𝒰 ≫
      (traceCohomologyIso k B M n hS).hom = toCohomology k B M n (𝒰.trace S) := by
  have := final_traceFunctor G X S hS
  exact Functor.Final.ι_colimitIso_hom _ _ _

end TopComb.Cech
