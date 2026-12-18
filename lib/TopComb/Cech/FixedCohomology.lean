module

public import TopComb.Cech.Trace
public import TopComb.Cech.StarFixed
public import TopComb.Cech.LimitLemma
public import TauCeti.Topology.Algebra.ConstMulAction

@[expose] public section

/-!
# The Čech cohomology of the fixed point set

Bredon, *Introduction to Compact Transformation Groups*, Theorem III.6.6 (p. 140). Let `G` be a
finite group acting on a paracompact Hausdorff space `X` and let `A ⊆ X` be closed. Then
`Ȟ*(X^G, A^G) ≅ lim→ H*(K(𝒰)^G, K(𝒰|A)^G)`, the limit over the `G`-coverings `𝒰` of `X`, and the
isomorphism is canonical.

* `Cech.GCovering.IsProjection.fixedCohomologyMap`: the map
  `Hⁿ(K(𝒰)^G, K(𝒰|A)^G; M) → Hⁿ(K(𝒱)^G, K(𝒱|A)^G; M)` of an equivariant refinement projection
  `𝒱 → 𝒰` (or with `K̄`), independent of the projection by contiguity.
* `Cech.fixedCohomologyDiagram G X k A M n`: the diagram `𝒰 ↦ Hⁿ(K(𝒰)^G, K(𝒰|A)^G; M)` over
  the `G`-coverings, in the form `Smith.relCohomology (Smith.fixedComplex G 𝒰.nerve)
  (Smith.preFixedComplex G (𝒰.subnerve k A))` of the sequence (3.9).
* `Cech.GCovering.IsProjectionAlong.fixedPointsCohomologyMap`: for an open covering `𝒲` of
  `X^G` and a projection `s` along the inclusion `X^G → X` from `𝒲` to a `G`-covering `𝒰`, the
  vertex map `s` lands in the fixed vertices and induces `s^* : Hⁿ(K(𝒰)^G, K(𝒰|A)^G; M) →
  Hⁿ(K(𝒲), K(𝒲|A^G); M)`, independent of `s`.
* `Cech.fixedPointsComparison G X A M n`: the natural map `θ = s^*` from the fixed diagram to
  the cohomology of the nerves of the traces `𝒰 ∩ X^G`, `s` the projection from the trace.
* `Cech.fixedPointsCohomologyIso`: Theorem III.6.6, the isomorphism
  `lim→ Hⁿ(K(𝒰)^G, K(𝒰|A)^G; M) ≅ Ȟⁿ(X^G, A^G; M)`; it is canonical:
  `Cech.ι_fixedPointsCohomologyIso_hom` says that on the cohomology of the nerve of `𝒰` it is
  `s^*` followed by the map of `𝒲`, for every covering `𝒲` of `X^G` with a projection `s` along
  the inclusion to `𝒰`.

The proof follows the method of Theorem III.6.7 (p. 140). For a star refinement `𝒱` of `𝒰`
whose invariant members meet `X^G`, and meet `A^G` when they meet `A`
(`Cech.GCovering.exists_isStarProjection_fixedMeets`), with equivariant star projection `π`,
the map `r(V) = π(V) ∩ X^G` on the fixed vertices of `𝒱` is simplicial from
`(K(𝒱)^G, K(𝒱|A)^G)` to the nerve of the trace `𝒰 ∩ X^G` (Lemma III.6.3 and
Proposition III.6.5), and `r^*` is an approximate inverse of `θ` in the sense of Lemma III.6.4.
The trace functor is final (`Cech.final_traceFunctor`), so the colimit over the traces is
`Ȟⁿ(X^G, A^G; M)`. Here `A^G = A ∩ X^G` is the subset `Subtype.val ⁻¹' A` of the subspace `X^G`,
whose Čech cohomology is the one of its open coverings (`G`-coverings for the trivial group);
invariance of `A` is not needed.
-/

noncomputable section

open Set Finset CategoryTheory Limits AbstractSimplicialComplex PreAbstractSimplicialComplex
  MulAction
open scoped Pointwise

namespace TopComb.Cech

universe u v

namespace GCovering

section Fixed

variable {G : Type*} {X : Type u} [Group G] [MulAction G X] [TopologicalSpace X]

/-- An equivariant vertex map sends fixed vertices to fixed vertices. -/
theorem mem_fixedPoints_of_equivariant {𝒱 𝒰 : GCovering G X} {p : 𝒱.Vertex → 𝒰.Vertex}
    (hpe : ∀ (g : G) V, p (g • V) = g • p V) :
    ∀ V ∈ fixedPoints G 𝒱.Vertex, p V ∈ fixedPoints G 𝒰.Vertex :=
  fun V hV g => by rw [← hpe, hV g]

/-- A nonempty set of fixed vertices whose members contain a common point is a face of
`K(𝒰)^G`. -/
theorem mem_fixedComplex_of_forall {𝒰 : GCovering G X} {t : Finset (fixedPoints G 𝒰.Vertex)}
    (ht : t.Nonempty) {y : X} (hy : ∀ U ∈ t, y ∈ U.1.val) : t ∈ Smith.fixedComplex G 𝒰.nerve := by
  refine (Smith.mem_fixedComplex_iff _ _).mpr ⟨ht.map, y, mem_iInter₂.mpr fun U hU => ?_⟩
  obtain ⟨U', hU', rfl⟩ := Finset.mem_map.mp hU
  exact hy U' hU'

/-- A nonempty set of fixed vertices whose members contain a common point of `A` is a face of
`K(𝒰|A)^G`. -/
theorem mem_preFixedComplex_of_forall {𝒰 : GCovering G X} {A : Set X}
    {t : Finset (fixedPoints G 𝒰.Vertex)} (ht : t.Nonempty) {y : X} (hyA : y ∈ A)
    (hy : ∀ U ∈ t, y ∈ U.1.val) : t ∈ Smith.preFixedComplex G (𝒰.subnerve .rel A) := by
  refine (PreAbstractSimplicialComplex.mem_restrict_iff_map _ _ t).mpr
    ⟨ht.map, y, mem_iInter₂.mpr fun U hU => ?_, hyA⟩
  obtain ⟨U', hU', rfl⟩ := Finset.mem_map.mp hU
  exact hy U' hU'

variable {𝒱 𝒰 : GCovering G X} {p q : 𝒱.Vertex → 𝒰.Vertex} {k : NerveKind} {A : Set X}
  {R : Type v} [CommRing R]

variable (k) in
/-- **The map of an equivariant refinement projection on the fixed complexes**:
`p^* : Hⁿ(K(𝒰)^G, K(𝒰|A)^G; M) → Hⁿ(K(𝒱)^G, K(𝒱|A)^G; M)` (or with `K̄`), induced by
`p` on the fixed vertices (Bredon, p. 140). -/
def IsProjection.fixedCohomologyMap (hp : IsProjection 𝒱 𝒰 p)
    (hpe : ∀ (g : G) V, p (g • V) = g • p V) (A : Set X) (M : ModuleCat.{max u v} R) (n : ℕ) :
    Smith.relCohomology (Smith.fixedComplex G 𝒰.nerve)
        (Smith.preFixedComplex G (𝒰.subnerve k A)) R M n ⟶
      Smith.relCohomology (Smith.fixedComplex G 𝒱.nerve)
        (Smith.preFixedComplex G (𝒱.subnerve k A)) R M n :=
  Smith.cohomologyMap (Smith.relChainComplexMap R
    (Smith.fixedSimplicialMap (f := IsProjectionAlong.simplicialMap (f := id) hp)
      (mem_fixedPoints_of_equivariant hpe))
    (Smith.fixedSimplicialMap_mapsTo
      (fun _ hs => IsProjectionAlong.image_mem_subnerve (f := id) hp subset_rfl hs) _)) M n

/-- **The map on the fixed complexes does not depend on the equivariant projection**: two
projections are contiguous, and so are the maps they induce on the fixed complexes. -/
theorem IsProjection.fixedCohomologyMap_eq (hp : IsProjection 𝒱 𝒰 p)
    (hpe : ∀ (g : G) V, p (g • V) = g • p V) (hq : IsProjection 𝒱 𝒰 q)
    (hqe : ∀ (g : G) V, q (g • V) = g • q V) (M : ModuleCat.{max u v} R) (n : ℕ) :
    hp.fixedCohomologyMap k hpe A M n = hq.fixedCohomologyMap k hqe A M n :=
  Smith.fixedCohomologyMap_eq_of_areContiguous
    (f := IsProjectionAlong.simplicialMap (f := id) hq)
    (g := IsProjectionAlong.simplicialMap (f := id) hp)
    (mem_fixedPoints_of_equivariant hqe) (mem_fixedPoints_of_equivariant hpe)
    (IsProjectionAlong.areContiguous (f := id) hq hp)
    (fun _ hs => IsProjectionAlong.union_image_mem_subnerve (f := id) hq hp subset_rfl hs) M n

/-- **Functoriality on the fixed complexes**: the map of a composite of equivariant projections
is the composite of the maps. -/
theorem IsProjection.fixedCohomologyMap_comp {𝒲 : GCovering G X} {r : 𝒰.Vertex → 𝒲.Vertex}
    (hr : IsProjection 𝒰 𝒲 r) (hre : ∀ (g : G) U, r (g • U) = g • r U)
    (hp : IsProjection 𝒱 𝒰 p) (hpe : ∀ (g : G) V, p (g • V) = g • p V)
    (M : ModuleCat.{max u v} R) (n : ℕ) :
    (hr.comp hp).fixedCohomologyMap k (comp_equivariant hre hpe) A M n =
      hr.fixedCohomologyMap k hre A M n ≫ hp.fixedCohomologyMap k hpe A M n :=
  (cohomologyMap_relChainComplexMap_comp _ _ _ _ _ _ (fun _ => rfl) M n).symm

/-- The identity projection induces the identity on the fixed complexes. -/
theorem IsProjection.fixedCohomologyMap_id (𝒱 : GCovering G X) (M : ModuleCat.{max u v} R)
    (n : ℕ) :
    (isProjection_id 𝒱).fixedCohomologyMap k (fun _ _ => rfl) A M n = 𝟙 _ := by
  rw [IsProjection.fixedCohomologyMap, Smith.relChainComplexMap_id R _ (fun _ => rfl)]
  exact Smith.cohomologyMap_id M n

end Fixed

end GCovering

open GCovering

section Diagram

variable (G : Type*) (X : Type u) [Group G] [MulAction G X] [TopologicalSpace X]
  (k : NerveKind) (A : Set X) {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **The diagram of the cohomology of the fixed complexes of the nerves** (Bredon, p. 140):
over the `G`-coverings of `X` ordered by refinement, `𝒰 ↦ Hⁿ(K(𝒰)^G, K(𝒰|A)^G; M)`
(`k = rel`; with `k = full`, `Hⁿ(K(𝒰)^G, K̄(𝒰|A)^G; M)`), with the maps of the chosen equivariant
refinement projections. -/
def fixedCohomologyDiagram : GCovering G X ⥤ ModuleCat.{max u v} R where
  obj 𝒰 := Smith.relCohomology (Smith.fixedComplex G 𝒰.nerve)
    (Smith.preFixedComplex G (𝒰.subnerve k A)) R M n
  map h := (leOfHom h).isProjection_projection.fixedCohomologyMap k
    (leOfHom h).projection_smul A M n
  map_id 𝒰 := by
    rw [IsProjection.fixedCohomologyMap_eq _ _ (isProjection_id 𝒰) (fun _ _ => rfl)]
    exact IsProjection.fixedCohomologyMap_id 𝒰 M n
  map_comp h₁ h₂ := by
    rw [IsProjection.fixedCohomologyMap_eq _ _ ((leOfHom h₁).isProjection_projection.comp
      (leOfHom h₂).isProjection_projection)
      (comp_equivariant (leOfHom h₁).projection_smul (leOfHom h₂).projection_smul)]
    exact IsProjection.fixedCohomologyMap_comp _ _ _ _ M n

variable {G X k A M n}

/-- **The maps of the fixed diagram are the maps of any equivariant refinement projection.** -/
theorem fixedCohomologyDiagram_map {𝒰 𝒱 : GCovering G X} (h : 𝒰 ⟶ 𝒱)
    {p : 𝒱.Vertex → 𝒰.Vertex} (hp : IsProjection 𝒱 𝒰 p)
    (hpe : ∀ (g : G) V, p (g • V) = g • p V) :
    (fixedCohomologyDiagram G X k A M n).map h = hp.fixedCohomologyMap k hpe A M n :=
  IsProjection.fixedCohomologyMap_eq _ (leOfHom h).projection_smul hp hpe M n

end Diagram

namespace GCovering

section Along

variable {G : Type*} {X : Type u} [Group G] [MulAction G X] [TopologicalSpace X]
  {𝒲 : Covering ↥(fixedPoints G X)} {𝒰 : GCovering G X} {p q : 𝒲.Vertex → 𝒰.Vertex}

/-- **A projection from a covering of `X^G` lands in the fixed vertices**: a member of `𝒰`
containing a fixed point is invariant (Bredon, p. 139). -/
theorem IsProjectionAlong.mem_fixedPoints (hp : IsProjectionAlong Subtype.val 𝒲 𝒰 p)
    (W : 𝒲.Vertex) : p W ∈ fixedPoints G 𝒰.Vertex := fun g => by
  obtain ⟨y, hy⟩ := W.nonempty
  exact Vertex.smul_eq_of_mem_fixedPoints (hp W hy) y.2 g

/-- The vertex map `𝒲 → K(𝒰)^G` of a projection along the inclusion `X^G → X`. -/
def IsProjectionAlong.toFixed (hp : IsProjectionAlong Subtype.val 𝒲 𝒰 p) (W : 𝒲.Vertex) :
    fixedPoints G 𝒰.Vertex :=
  ⟨p W, hp.mem_fixedPoints W⟩

/-- The fixed vertices `s(W)` are the vertices `s(W)` of `K(𝒰)`. -/
theorem IsProjectionAlong.map_image_toFixed [DecidableEq (fixedPoints G 𝒰.Vertex)]
    (hp : IsProjectionAlong Subtype.val 𝒲 𝒰 p) (s : Finset 𝒲.Vertex) :
    (s.image hp.toFixed).map (Function.Embedding.subtype _) = s.image p := by
  rw [Finset.map_eq_image, Finset.image_image]
  rfl

/-- The fixed vertices of `s(σ) ∪ s'(σ)` are the vertices of `s(σ) ∪ s'(σ)` in `K(𝒰)`. -/
theorem IsProjectionAlong.map_union_image_toFixed [DecidableEq (fixedPoints G 𝒰.Vertex)]
    (hp : IsProjectionAlong Subtype.val 𝒲 𝒰 p) (hq : IsProjectionAlong Subtype.val 𝒲 𝒰 q)
    (s : Finset 𝒲.Vertex) :
    (s.image hp.toFixed ∪ s.image hq.toFixed).map (Function.Embedding.subtype _) =
      s.image p ∪ s.image q := by
  rw [Finset.map_union, hp.map_image_toFixed, hq.map_image_toFixed]

/-- **The simplicial map `K(𝒲) → K(𝒰)^G`** of a projection along the inclusion `X^G → X`. -/
def IsProjectionAlong.fixedMap (hp : IsProjectionAlong Subtype.val 𝒲 𝒰 p) :
    letI : DecidableEq (fixedPoints G 𝒰.Vertex) := LinearOrder.toDecidableEq
    SimplicialMap 𝒲.nerve.toPreAbstractSimplicialComplex
      (Smith.fixedComplex G 𝒰.nerve).toPreAbstractSimplicialComplex :=
  letI : DecidableEq (fixedPoints G 𝒰.Vertex) := LinearOrder.toDecidableEq
  ⟨hp.toFixed, fun s hs => (Smith.mem_fixedComplex_iff _ _).mpr (by
    rw [hp.map_image_toFixed]
    exact hp.image_mem_nerve hs)⟩

@[simp]
theorem IsProjectionAlong.fixedMap_apply (hp : IsProjectionAlong Subtype.val 𝒲 𝒰 p)
    (W : 𝒲.Vertex) : hp.fixedMap W = ⟨p W, hp.mem_fixedPoints W⟩ :=
  rfl

/-- The simplicial map `K(𝒲) → K(𝒰)^G` sends `K(𝒲|A^G)` into `K(𝒰|A)^G`. -/
theorem IsProjectionAlong.fixedMap_mapsTo (hp : IsProjectionAlong Subtype.val 𝒲 𝒰 p)
    (A : Set X) :
    letI : DecidableEq (fixedPoints G 𝒰.Vertex) := LinearOrder.toDecidableEq
    ∀ ⦃s : Finset 𝒲.Vertex⦄, s ∈ 𝒲.subnerve .rel (Subtype.val ⁻¹' A) →
      s.image hp.fixedMap ∈ Smith.preFixedComplex G (𝒰.subnerve .rel A) := by
  let _ : DecidableEq (fixedPoints G 𝒰.Vertex) := LinearOrder.toDecidableEq
  intro s hs
  refine (PreAbstractSimplicialComplex.mem_restrict_iff_map _ _ _).mpr ?_
  rw [show s.image hp.fixedMap = s.image hp.toFixed from rfl, hp.map_image_toFixed]
  exact hp.image_mem_nerveRel hs

variable {R : Type v} [CommRing R]

/-- **The comparison map `s^*`** (Bredon, p. 140): for an open covering `𝒲` of `X^G` and a
projection `s` along the inclusion `X^G → X` to a `G`-covering `𝒰`, the map
`Hⁿ(K(𝒰)^G, K(𝒰|A)^G; M) → Hⁿ(K(𝒲), K(𝒲|A^G); M)` induced by `s`. -/
def IsProjectionAlong.fixedPointsCohomologyMap (hp : IsProjectionAlong Subtype.val 𝒲 𝒰 p)
    (A : Set X) (M : ModuleCat.{max u v} R) (n : ℕ) :
    Smith.relCohomology (Smith.fixedComplex G 𝒰.nerve)
        (Smith.preFixedComplex G (𝒰.subnerve .rel A)) R M n ⟶
      Smith.relCohomology 𝒲.nerve (𝒲.subnerve .rel (Subtype.val ⁻¹' A)) R M n :=
  Smith.cohomologyMap (Smith.relChainComplexMap R hp.fixedMap (hp.fixedMap_mapsTo A)) M n

/-- **The comparison map does not depend on the projection**: two projections along the
inclusion are contiguous on `(K(𝒲), K(𝒲|A^G)) → (K(𝒰)^G, K(𝒰|A)^G)`. -/
theorem IsProjectionAlong.fixedPointsCohomologyMap_eq (hp : IsProjectionAlong Subtype.val 𝒲 𝒰 p)
    (hq : IsProjectionAlong Subtype.val 𝒲 𝒰 q) (A : Set X) (M : ModuleCat.{max u v} R)
    (n : ℕ) : hp.fixedPointsCohomologyMap A M n = hq.fixedPointsCohomologyMap A M n := by
  let _ : DecidableEq (fixedPoints G 𝒰.Vertex) := LinearOrder.toDecidableEq
  refine Smith.cohomologyMap_eq_of_areContiguous (f := hq.fixedMap) (g := hp.fixedMap)
    (fun s hs => ?_) (fun s hs => ?_) M n
  · refine (PreAbstractSimplicialComplex.mem_restrict_iff_map _ _ _).mpr ?_
    rw [show s.image hq.fixedMap ∪ s.image hp.fixedMap =
      s.image hq.toFixed ∪ s.image hp.toFixed from rfl, hq.map_union_image_toFixed hp]
    exact hq.union_image_mem_nerveRel hp hs
  · refine (Smith.mem_fixedComplex_iff _ _).mpr ?_
    rw [show s.image hq.fixedMap ∪ s.image hp.fixedMap =
      s.image hq.toFixed ∪ s.image hp.toFixed from rfl, hq.map_union_image_toFixed hp]
    exact hq.union_image_mem_nerve hp hs

/-- The comparison map followed by the map of a refinement projection `𝒲' → 𝒲` of coverings
of `X^G` is the comparison map of the composite projection. -/
theorem IsProjectionAlong.fixedPointsCohomologyMap_comp_cohomologyMap
    {𝒲' : Covering ↥(fixedPoints G X)} {r : 𝒲'.Vertex → 𝒲.Vertex}
    (hp : IsProjectionAlong Subtype.val 𝒲 𝒰 p) (hr : IsProjection 𝒲' 𝒲 r) (A : Set X)
    (M : ModuleCat.{max u v} R) (n : ℕ) :
    hp.fixedPointsCohomologyMap A M n ≫ hr.cohomologyMap .rel (Subtype.val ⁻¹' A) M n =
      (hp.comp_isProjection hr).fixedPointsCohomologyMap A M n :=
  cohomologyMap_relChainComplexMap_comp _ _ _ _ _ _ (fun _ => rfl) M n

/-- The map of an equivariant refinement projection `𝒰' → 𝒰` on the fixed complexes, followed
by the comparison map of `𝒰'`, is the comparison map of the composite projection. -/
theorem IsProjection.fixedCohomologyMap_comp_fixedPointsCohomologyMap {𝒰' : GCovering G X}
    {π : 𝒰'.Vertex → 𝒰.Vertex} {p' : 𝒲.Vertex → 𝒰'.Vertex} (hπ : IsProjection 𝒰' 𝒰 π)
    (hπe : ∀ (g : G) V, π (g • V) = g • π V) (hp' : IsProjectionAlong Subtype.val 𝒲 𝒰' p')
    (A : Set X) (M : ModuleCat.{max u v} R) (n : ℕ) :
    hπ.fixedCohomologyMap .rel hπe A M n ≫ hp'.fixedPointsCohomologyMap A M n =
      (hπ.comp_isProjectionAlong hp').fixedPointsCohomologyMap A M n :=
  cohomologyMap_relChainComplexMap_comp _ _ _ _ _ _ (fun _ => rfl) M n

end Along

section Approx

variable {G : Type*} {X : Type u} [Group G] [MulAction G X] [TopologicalSpace X]
  {𝒱 𝒰 : GCovering G X} {π : 𝒱.Vertex → 𝒰.Vertex}

/-- A fixed vertex `V` of a `G`-covering whose invariant members meet `X^G` meets `X^G`, and so
does every member containing it. -/
theorem IsProjection.preimage_nonempty (hπ : IsProjection 𝒱 𝒰 π) (hX : 𝒱.FixedMeets univ)
    (V : fixedPoints G 𝒱.Vertex) :
    (Subtype.val ⁻¹' (π V.1).val : Set ↥(fixedPoints G X)).Nonempty := by
  obtain ⟨x, hxV, -, hxF⟩ := hX V.1.val V.1.mem (fun g => congrArg Vertex.val (V.2 g))
    (by rw [inter_univ]; exact V.1.nonempty)
  exact ⟨⟨x, hxF⟩, hπ V.1 hxV⟩

/-- **The vertex map `r(V) = π(V) ∩ X^G`** from the fixed vertices of `𝒱` to the trace
`𝒰 ∩ X^G`, for a projection `π` and a `G`-covering `𝒱` whose invariant members meet `X^G`. -/
def IsProjection.fixedToTrace (hπ : IsProjection 𝒱 𝒰 π) (hX : 𝒱.FixedMeets univ)
    (V : fixedPoints G 𝒱.Vertex) : (𝒰.trace (fixedPoints G X)).Vertex :=
  ⟨Subtype.val ⁻¹' (π V.1).val,
    mem_trace_sets.mpr ⟨⟨_, (π V.1).mem, rfl⟩, hπ.preimage_nonempty hX V⟩,
    hπ.preimage_nonempty hX V⟩

@[simp]
theorem IsProjection.fixedToTrace_val (hπ : IsProjection 𝒱 𝒰 π) (hX : 𝒱.FixedMeets univ)
    (V : fixedPoints G 𝒱.Vertex) :
    (hπ.fixedToTrace hX V).val = Subtype.val ⁻¹' (π V.1).val :=
  rfl

/-- **A star projection maps the faces of `K(𝒱)^G` to sets with a common point of `C`** when
their vertices meet `C` (Lemma III.6.3). -/
theorem IsStarProjection.exists_mem_of_map_mem_nerveFull (hπ : IsStarProjection 𝒱 𝒰 π)
    {C : Set X} {σ : Finset (fixedPoints G 𝒱.Vertex)}
    (hσ : σ.map (Function.Embedding.subtype _) ∈ 𝒱.nerveFull C) :
    σ.Nonempty ∧ ∃ y ∈ C, ∀ V ∈ σ, y ∈ (π V.1).val := by
  obtain ⟨hne, y, hy, hyC⟩ := hπ.image_mem_nerveRel hσ
  refine ⟨Finset.map_nonempty.mp (Finset.image_nonempty.mp hne), y, hyC, fun V hV => ?_⟩
  exact mem_iInter₂.mp hy (π V.1) (Finset.mem_image.mpr ⟨V.1, Finset.mem_map_of_mem _ hV, rfl⟩)

/-- Faces of `K(𝒱)^G` lie in `K̄(𝒱|X^G)` when every invariant member meets `X^G`. -/
theorem map_mem_nerveFull_of_mem_fixedComplex (hX : 𝒱.FixedMeets univ)
    {σ : Finset (fixedPoints G 𝒱.Vertex)} (hσ : σ ∈ Smith.fixedComplex G 𝒱.nerve) :
    σ.map (Function.Embedding.subtype _) ∈ 𝒱.nerveFull (fixedPoints G X) := by
  rw [← hX.fixedSubcomplex_nerve_eq]
  refine ⟨(Smith.mem_fixedComplex_iff _ _).mp hσ, fun V hV g => ?_⟩
  obtain ⟨W, -, rfl⟩ := Finset.mem_map.mp hV
  exact W.2 g

/-- Faces of `K(𝒱|A)^G` lie in `K̄(𝒱|A^G)` when every invariant member meeting `A` meets
`A^G`. -/
theorem map_mem_nerveFull_of_mem_preFixedComplex {A : Set X} (hA : 𝒱.FixedMeets A)
    {σ : Finset (fixedPoints G 𝒱.Vertex)}
    (hσ : σ ∈ Smith.preFixedComplex G (𝒱.subnerve .rel A)) :
    σ.map (Function.Embedding.subtype _) ∈ 𝒱.nerveFull (A ∩ fixedPoints G X) :=
  hA.fixedSubcomplex_nerveRel_le ((mem_preFixedComplex_iff _ σ).mp hσ)

/-- **The simplicial map `r : K(𝒱)^G → K(𝒰 ∩ X^G)`** of an equivariant star projection, for a
`G`-covering `𝒱` whose invariant members meet `X^G` (Bredon, p. 140). -/
def IsStarProjection.fixedToTraceMap (hπ : IsStarProjection 𝒱 𝒰 π) (hX : 𝒱.FixedMeets univ) :
    SimplicialMap (Smith.fixedComplex G 𝒱.nerve).toPreAbstractSimplicialComplex
      (𝒰.trace (fixedPoints G X)).nerve.toPreAbstractSimplicialComplex :=
  ⟨hπ.isProjection.fixedToTrace hX, fun σ hσ => by
    obtain ⟨hne, y, hyF, hy⟩ :=
      hπ.exists_mem_of_map_mem_nerveFull (map_mem_nerveFull_of_mem_fixedComplex hX hσ)
    refine ⟨hne.image _, ⟨y, hyF⟩, mem_iInter₂.mpr fun W hW => ?_⟩
    obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hW
    exact hy V hV⟩

@[simp]
theorem IsStarProjection.fixedToTraceMap_apply (hπ : IsStarProjection 𝒱 𝒰 π)
    (hX : 𝒱.FixedMeets univ) (V : fixedPoints G 𝒱.Vertex) :
    hπ.fixedToTraceMap hX V = hπ.isProjection.fixedToTrace hX V :=
  rfl

/-- The map `r` sends `K(𝒱|A)^G` into `K(𝒰 ∩ X^G | A^G)` when every invariant member of `𝒱`
meeting `A` meets `A^G`. -/
theorem IsStarProjection.fixedToTraceMap_mapsTo (hπ : IsStarProjection 𝒱 𝒰 π)
    (hX : 𝒱.FixedMeets univ) {A : Set X} (hA : 𝒱.FixedMeets A) :
    ∀ ⦃σ : Finset (fixedPoints G 𝒱.Vertex)⦄, σ ∈ Smith.preFixedComplex G (𝒱.subnerve .rel A) →
      σ.image (hπ.fixedToTraceMap hX) ∈
        (𝒰.trace (fixedPoints G X)).subnerve .rel (Subtype.val ⁻¹' A) := by
  intro σ hσ
  obtain ⟨hne, y, ⟨hyA, hyF⟩, hy⟩ :=
    hπ.exists_mem_of_map_mem_nerveFull (map_mem_nerveFull_of_mem_preFixedComplex hA hσ)
  refine ⟨hne.image _, ⟨y, hyF⟩, mem_iInter₂.mpr fun W hW => ?_, hyA⟩
  obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hW
  exact hy V hV

end Approx

end GCovering

section Comparison

variable (G : Type*) (X : Type u) [Group G] [MulAction G X] [TopologicalSpace X] (A : Set X)
  {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **The comparison `θ = s^*`** (Bredon, p. 140): the natural map from
`𝒰 ↦ Hⁿ(K(𝒰)^G, K(𝒰|A)^G; M)` to `𝒰 ↦ Hⁿ(K(𝒰 ∩ X^G), K(𝒰 ∩ X^G | A^G); M)`, induced by the
projections `s` from the traces `𝒰 ∩ X^G` to `𝒰`. -/
def fixedPointsComparison :
    fixedCohomologyDiagram G X .rel A M n ⟶ traceFunctor G X (fixedPoints G X) ⋙
      cohomologyDiagram PUnit.{1} ↥(fixedPoints G X) .rel (Subtype.val ⁻¹' A) M n where
  app 𝒰 := (𝒰.isProjectionAlong_traceProjection _).fixedPointsCohomologyMap A M n
  naturality {𝒰 𝒰'} h := by
    have hπ := (leOfHom h : 𝒰'.Refines 𝒰).isProjection_projection
    have hρ := (trace_mono (fixedPoints G X) (leOfHom h)).isProjection_projection
    have hs := 𝒰.isProjectionAlong_traceProjection (fixedPoints G X)
    have hs' := 𝒰'.isProjectionAlong_traceProjection (fixedPoints G X)
    change hπ.fixedCohomologyMap .rel (leOfHom h).projection_smul A M n ≫
        hs'.fixedPointsCohomologyMap A M n =
      hs.fixedPointsCohomologyMap A M n ≫ hρ.cohomologyMap .rel (Subtype.val ⁻¹' A) M n
    rw [IsProjection.fixedCohomologyMap_comp_fixedPointsCohomologyMap,
      IsProjectionAlong.fixedPointsCohomologyMap_comp_cohomologyMap]
    exact IsProjectionAlong.fixedPointsCohomologyMap_eq _ _ A M n

variable {G X A M n}

/-- The comparison `θ` at `𝒰` is the map of any projection from the trace `𝒰 ∩ X^G` along the
inclusion. -/
theorem fixedPointsComparison_app {𝒰 : GCovering G X}
    {p : (𝒰.trace (fixedPoints G X)).Vertex → 𝒰.Vertex}
    (hp : IsProjectionAlong Subtype.val (𝒰.trace (fixedPoints G X)) 𝒰 p) :
    (fixedPointsComparison G X A M n).app 𝒰 = hp.fixedPointsCohomologyMap A M n :=
  IsProjectionAlong.fixedPointsCohomologyMap_eq _ _ A M n

/-- **Approximate inverses of the comparison** (Bredon, proof of Theorem III.6.6, by the method
of Theorem III.6.7, p. 140): for every `G`-covering `𝒰` there are a refinement `𝒱` and a map
`r^* : Hⁿ(K(𝒰 ∩ X^G), K(𝒰 ∩ X^G | A^G); M) → Hⁿ(K(𝒱)^G, K(𝒱|A)^G; M)` such that both triangles
with `θ` and the refinement maps commute (Lemma III.6.4). -/
theorem exists_approx_fixedPointsComparison [Finite G] [ContinuousConstSMul G X]
    [ParacompactSpace X] [T2Space X] (hA : IsClosed A) (𝒰 : GCovering G X) :
    ∃ (𝒱 : GCovering G X) (h𝒱 : 𝒰 ≤ 𝒱)
      (k : (traceFunctor G X (fixedPoints G X) ⋙ cohomologyDiagram PUnit.{1}
        ↥(fixedPoints G X) .rel (Subtype.val ⁻¹' A) M n).obj 𝒰 ⟶
          (fixedCohomologyDiagram G X .rel A M n).obj 𝒱),
      (fixedPointsComparison G X A M n).app 𝒰 ≫ k =
          (fixedCohomologyDiagram G X .rel A M n).map (homOfLE h𝒱) ∧
        k ≫ (fixedPointsComparison G X A M n).app 𝒱 =
          (traceFunctor G X (fixedPoints G X) ⋙ cohomologyDiagram PUnit.{1}
            ↥(fixedPoints G X) .rel (Subtype.val ⁻¹' A) M n).map (homOfLE h𝒱) := by
  obtain ⟨𝒱, π, h𝒱, hstar, hπe, hA', hX⟩ := exists_isStarProjection_fixedMeets 𝒰 hA
  let r := hstar.fixedToTraceMap hX
  have hrA := hstar.fixedToTraceMap_mapsTo hX hA'
  have hs := 𝒰.isProjectionAlong_traceProjection (fixedPoints G X)
  have hs' := 𝒱.isProjectionAlong_traceProjection (fixedPoints G X)
  refine ⟨𝒱, h𝒱, Smith.cohomologyMap (Smith.relChainComplexMap R r hrA) M n, ?_, ?_⟩
  · -- `π` and `s ∘ r` are contiguous on the fixed complexes: the images of a face have a common
    -- point of `X^G`, of `A^G` for a face of `K(𝒱|A)^G`
    let _ : DecidableEq (fixedPoints G 𝒰.Vertex) := LinearOrder.toDecidableEq
    let f := Smith.fixedSimplicialMap
      (f := IsProjectionAlong.simplicialMap (f := id) hstar.isProjection)
      (mem_fixedPoints_of_equivariant hπe)
    have key : ∀ (C : Set X), C ⊆ fixedPoints G X → ∀ σ : Finset (fixedPoints G 𝒱.Vertex),
        σ.map (Function.Embedding.subtype _) ∈ 𝒱.nerveFull C →
        (σ.image f ∪ σ.image (hs.fixedMap.comp r)).Nonempty ∧
          ∃ y ∈ C, ∀ U ∈ σ.image f ∪ σ.image (hs.fixedMap.comp r), y ∈ U.1.val := by
      intro C hC σ hσ
      obtain ⟨hne, y, hyC, hy⟩ := hstar.exists_mem_of_map_mem_nerveFull hσ
      refine ⟨(hne.image _).mono Finset.subset_union_left, y, hyC, fun U hU => ?_⟩
      rcases Finset.mem_union.mp hU with hU | hU <;> obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hU
      · exact hy V hV
      · rw [SimplicialMap.comp_apply]
        exact hs (r V) (show (⟨y, hC hyC⟩ : fixedPoints G X) ∈ (r V).val from hy V hV)
    refine (cohomologyMap_relChainComplexMap_comp r hrA hs.fixedMap (hs.fixedMap_mapsTo A)
      (hs.fixedMap.comp r) (fun σ hσ => by
        rw [SimplicialMap.coe_comp, ← Finset.image_image]
        exact hs.fixedMap_mapsTo A (hrA hσ)) (fun _ => SimplicialMap.comp_apply _ _ _) M n).trans
      ((Smith.cohomologyMap_eq_of_areContiguous (f := f) (g := hs.fixedMap.comp r)
        (fun σ hσ => ?_) (fun σ hσ => ?_) M n).trans
        (fixedCohomologyDiagram_map _ hstar.isProjection hπe).symm)
    · obtain ⟨hne, y, ⟨hyA, -⟩, hy⟩ := key _ inter_subset_right σ
        (map_mem_nerveFull_of_mem_preFixedComplex hA' hσ)
      exact mem_preFixedComplex_of_forall hne hyA hy
    · obtain ⟨hne, y, -, hy⟩ := key _ subset_rfl σ (map_mem_nerveFull_of_mem_fixedComplex hX hσ)
      exact mem_fixedComplex_of_forall hne hy
  · -- `r ∘ s` is a refinement projection of the traces
    have hρ : IsProjectionAlong id (𝒱.trace (fixedPoints G X)) (𝒰.trace (fixedPoints G X))
        (fun W => hstar.isProjection.fixedToTrace hX (hs'.toFixed W)) :=
      fun W _ hy => hstar.isProjection _ (hs' W hy)
    exact (cohomologyMap_relChainComplexMap_comp hs'.fixedMap (hs'.fixedMap_mapsTo A) r hrA
      (IsProjectionAlong.simplicialMap (f := id) hρ)
      (fun _ hσ => IsProjectionAlong.image_mem_subnerve (f := id) hρ subset_rfl hσ)
      (fun _ => rfl) M n).trans
      (cohomologyDiagram_map (homOfLE (trace_mono (fixedPoints G X) h𝒱)) hρ).symm

/-- **The comparison `θ` is an isomorphism in the limit** (Bredon, Theorem III.6.6, p. 140, by
Lemma III.6.4). -/
theorem isIso_colimMap_fixedPointsComparison [Finite G] [ContinuousConstSMul G X]
    [ParacompactSpace X] [T2Space X] (hA : IsClosed A) :
    IsIso (colimMap (fixedPointsComparison G X A M n)) :=
  isIso_colimMap_of_approx _ fun 𝒰 => exists_approx_fixedPointsComparison hA 𝒰

/-- The comparison maps of two projections to `𝒰` agree in `Ȟⁿ(X^G, A^G; M)`. -/
theorem GCovering.IsProjectionAlong.fixedPointsCohomologyMap_comp_toCohomology_eq
    {𝒰 : GCovering G X} {𝒲 𝒲' : Covering ↥(fixedPoints G X)} {p : 𝒲.Vertex → 𝒰.Vertex}
    {p' : 𝒲'.Vertex → 𝒰.Vertex} (hp : IsProjectionAlong Subtype.val 𝒲 𝒰 p)
    (hp' : IsProjectionAlong Subtype.val 𝒲' 𝒰 p') :
    hp.fixedPointsCohomologyMap A M n ≫ toCohomology .rel (Subtype.val ⁻¹' A) M n 𝒲 =
      hp'.fixedPointsCohomologyMap A M n ≫ toCohomology .rel (Subtype.val ⁻¹' A) M n 𝒲' := by
  have h₁ := (inf_refines_left 𝒲 𝒲').isProjection_projection
  have h₂ := (inf_refines_right 𝒲 𝒲').isProjection_projection
  rw [← IsProjection.cohomologyMap_comp_toCohomology (inf_refines_left 𝒲 𝒲') h₁,
    ← IsProjection.cohomologyMap_comp_toCohomology (inf_refines_right 𝒲 𝒲') h₂,
    ← Category.assoc, ← Category.assoc, hp.fixedPointsCohomologyMap_comp_cohomologyMap,
    hp'.fixedPointsCohomologyMap_comp_cohomologyMap]
  congr 1
  exact IsProjectionAlong.fixedPointsCohomologyMap_eq _ _ A M n

variable (A M n) in
/-- **Theorem III.6.6** (Bredon, *Introduction to Compact Transformation Groups*, Theorem III.6.6,
p. 140): let `G` be a finite group acting on a paracompact Hausdorff space `X` and let `A ⊆ X`
be closed. Then `Ȟⁿ(X^G, A^G; M) ≅ lim→ Hⁿ(K(𝒰)^G, K(𝒰|A)^G; M)`, the limit over the
`G`-coverings `𝒰` of `X`; here `A^G = A ∩ X^G` as a subset of `X^G`. The isomorphism is canonical
(`Cech.ι_fixedPointsCohomologyIso_hom`). -/
def fixedPointsCohomologyIso [Finite G] [ContinuousConstSMul G X] [ParacompactSpace X]
    [T2Space X] (hA : IsClosed A) :
    colimit (fixedCohomologyDiagram G X .rel A M n) ≅
      cohomology PUnit.{1} ↥(fixedPoints G X) (Subtype.val ⁻¹' A) M n :=
  haveI := isIso_colimMap_fixedPointsComparison (G := G) (M := M) (n := n) hA
  asIso (colimMap (fixedPointsComparison G X A M n)) ≪≫
    traceCohomologyIso .rel _ M n TauCeti.isClosed_fixedPoints_of_continuousConstSMul

/-- **The isomorphism of Theorem III.6.6 is canonical** (Bredon, p. 140): on the cohomology of
the fixed complexes of the nerve of `𝒰` it is `s^* : Hⁿ(K(𝒰)^G, K(𝒰|A)^G; M) →
Hⁿ(K(𝒲), K(𝒲|A^G); M)` followed by the map to `Ȟⁿ(X^G, A^G; M)`, for every open covering `𝒲` of
`X^G` and every projection `s` from `𝒲` to `𝒰` along the inclusion (for instance the trace
`𝒰 ∩ X^G`, `Cech.GCovering.isProjectionAlong_traceProjection`). -/
@[reassoc]
theorem ι_fixedPointsCohomologyIso_hom [Finite G] [ContinuousConstSMul G X] [ParacompactSpace X]
    [T2Space X] (hA : IsClosed A) (𝒰 : GCovering G X) {𝒲 : Covering ↥(fixedPoints G X)}
    {p : 𝒲.Vertex → 𝒰.Vertex} (hp : IsProjectionAlong Subtype.val 𝒲 𝒰 p) :
    colimit.ι (fixedCohomologyDiagram G X .rel A M n) 𝒰 ≫ (fixedPointsCohomologyIso A M n hA).hom =
      hp.fixedPointsCohomologyMap A M n ≫ toCohomology .rel (Subtype.val ⁻¹' A) M n 𝒲 := by
  rw [fixedPointsCohomologyIso, Iso.trans_hom, asIso_hom, ι_colimMap_assoc,
    ι_traceCohomologyIso_hom]
  exact IsProjectionAlong.fixedPointsCohomologyMap_comp_toCohomology_eq _ hp

end Comparison

end TopComb.Cech
