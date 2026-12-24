module

public import TopComb.TransformationGroups.BundleExercises.GraphSubgroups

/-!
# Graph subgroups and numerable spaces under a change of groups

Let `θ : L → L'` be a continuous homomorphism and `𝔉`, `𝔉'` families of subgroups with
`θ(H) ∈ 𝔉'` for `H ∈ 𝔉`. A numerable `𝔉`-space has a `θ`-equivariant map to the classifying space
`E(𝔉')` (`IsFamilyNumerable.exists_semilinearMap`).

This is applied to `(Γ, G)`-bundles, that is, to `(Γ, α, G)`-bundles for trivial `α` (T. tom Dieck,
*Transformation Groups* (de Gruyter, 1987), (8.22)). The homomorphisms are
`TwistedBundle.extendStructure Γ ρ : G × Γ → G' × Γ` for a homomorphism `ρ : G → G'` of structure
groups and `TwistedBundle.extendActing G Λ : G × Λ → G × Γ` for a closed subgroup `Λ ≤ Γ`. Both
preserve the families of graph subgroups.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction SemidirectProduct Function

namespace TopComb

universe u v w

open TwistedBundle

/-! ### Equivariant maps along a homomorphism -/

section Semilinear

/-- A map of label spaces induces a map of the joins, with the same weights. -/
def MilnorJoin.mapLabels {L M : Type*} [TopologicalSpace L] [TopologicalSpace M] (f : C(L, M)) :
    C(MilnorJoin L, MilnorJoin M) where
  toFun x := { x with label := fun n h => f (x.label n h) }
  continuous_toFun := MilnorJoin.continuous MilnorJoin.continuous_weight fun n =>
    f.continuous.comp (MilnorJoin.continuous_label n)

variable {L : Type u} {L' : Type v} [Group L] [Group L'] [TopologicalSpace L] [TopologicalSpace L']

/-- **Change of the family.** If the continuous homomorphism `θ : L → L'` sends the subgroups of `𝔉`
to subgroups of `𝔉'`, then each `𝔉`-numerable space has a `θ`-equivariant map to `E(𝔉')`. -/
theorem IsFamilyNumerable.exists_semilinearMap {θ : L →* L'} (hθ : Continuous θ)
    {𝔉 : Set (Subgroup L)} {𝔉' : Set (Subgroup L')} (h𝔉 : ∀ H ∈ 𝔉, H.map θ ∈ 𝔉') {X : Type w}
    [TopologicalSpace X] [MulAction L X] (hX : IsFamilyNumerable 𝔉 X) :
    ∃ F : C(X, FamilyClassifyingSpace 𝔉'), ∀ (a : L) x, F (a • x) = θ a • F x := by
  let q (H : 𝔉) : L ⧸ H.1 → L' ⧸ (H.1.map θ) := Quotient.map' θ fun a b hab => by
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    rw [← map_inv, ← map_mul]
    exact Subgroup.mem_map_of_mem θ hab
  have hq (H : 𝔉) : Continuous (q H) := hθ.quotient_map' _
  let f : C(Σ H : 𝔉, L ⧸ H.1, Σ H : 𝔉', L' ⧸ H.1) :=
    ⟨fun z => ⟨⟨z.1.1.map θ, h𝔉 _ z.1.2⟩, q z.1 z.2⟩, continuous_sigma fun H =>
      Continuous.comp (g := Sigma.mk (β := fun H : 𝔉' => L' ⧸ H.1) ⟨H.1.map θ, h𝔉 _ H.2⟩)
        continuous_sigmaMk (hq H)⟩
  have hf (a : L) (z : Σ H : 𝔉, L ⧸ H.1) : f (a • z) = θ a • f z := by
    obtain ⟨H, z⟩ := z
    induction z using QuotientGroup.induction_on with | H b =>
    refine Sigma.ext rfl (heq_of_eq ?_)
    exact congrArg (QuotientGroup.mk (s := H.1.map θ)) (map_mul θ a b)
  refine ⟨(MilnorJoin.mapLabels f).comp hX.classifyingMap.toContinuousMap, fun a x => ?_⟩
  refine (congrArg (MilnorJoin.mapLabels f) (hX.classifyingMap.map_smul a x)).trans ?_
  exact MilnorJoin.ext (fun _ => rfl) fun _ _ _ => hf _ _

end Semilinear

variable {Γ G G' : Type*} [Group Γ] [Group G] [Group G'] [TopologicalSpace Γ]
  [TopologicalSpace G] [TopologicalSpace G']

/-! ### Direct products as semidirect products with trivial twist -/

namespace TwistedBundle

/-- The trivial homomorphism `Γ → Aut G` gives a continuous action of `Γ` on `G`. -/
theorem continuous_trivialTwist (Γ G : Type*) [Group Γ] [Group G] [TopologicalSpace Γ]
    [TopologicalSpace G] : Continuous fun z : Γ × G => (1 : Γ →* MulAut G) z.1 z.2 :=
  continuous_snd

/-- The homomorphism `G × Γ → G' × Γ` given by `ρ : G → G'`. -/
def extendStructure (Γ : Type*) [Group Γ] (ρ : G →* G') :
    G ⋊[(1 : Γ →* MulAut G)] Γ →* G' ⋊[(1 : Γ →* MulAut G')] Γ :=
  SemidirectProduct.map ρ (MonoidHom.id Γ) fun _ => rfl

/-- The homomorphism `G × Λ → G × Γ` given by a subgroup `Λ` of `Γ`. -/
def extendActing (G : Type*) [Group G] (Λ : Subgroup Γ) :
    G ⋊[(1 : Λ →* MulAut G)] Λ →* G ⋊[(1 : Γ →* MulAut G)] Γ :=
  SemidirectProduct.map (MonoidHom.id G) Λ.subtype fun _ => rfl

/-- The homomorphism `ρ × id : G × Γ → G' × Γ` is continuous if `ρ` is continuous. -/
theorem continuous_extendStructure {ρ : G →* G'} (hρ : Continuous ρ) :
    Continuous (extendStructure Γ ρ) :=
  continuous_mk (hρ.comp continuous_left) continuous_right

/-- The inclusion `G × Λ → G × Γ` is continuous. -/
theorem continuous_extendActing (Λ : Subgroup Γ) : Continuous (extendActing G Λ) :=
  continuous_mk continuous_left (continuous_subtype_val.comp continuous_right)

end TwistedBundle

namespace TwistedCocycle

/-- The composition of a crossed map `t : Λ → G` with a homomorphism `ρ : G → G'`. -/
def mapHom {Λ : Subgroup Γ} (t : TwistedCocycle (1 : Γ →* MulAut G) Λ) {ρ : G →* G'}
    (hρ : Continuous ρ) : TwistedCocycle (1 : Γ →* MulAut G') Λ where
  toFun a := ρ (t.toFun a)
  continuous := hρ.comp t.continuous
  cocycle a b := by
    rw [t.cocycle, map_mul]
    rfl

/-- The graph of `ρ ∘ t` is the image of the graph of `t` under `ρ × id`. -/
theorem graph_mapHom {Λ : Subgroup Γ} (t : TwistedCocycle (1 : Γ →* MulAut G) Λ) {ρ : G →* G'}
    (hρ : Continuous ρ) : (t.mapHom hρ).graph = t.graph.map (extendStructure Γ ρ) := by
  rw [graph, graph, MonoidHom.map_range]
  congr 1
  ext a
  · exact (map_inv ρ (t.toFun a)).symm
  · rfl

omit [TopologicalSpace Γ] in
/-- The elements of a subgroup of `Λ`, considered as a subgroup of `Γ`, lie in the subgroup. -/
theorem mk_mem_of_mem_map {Λ : Subgroup Γ} {Δ : Subgroup Λ} {a : Γ} (ha : a ∈ Δ.map Λ.subtype) :
    (⟨a, Subgroup.map_subtype_le Δ ha⟩ : Λ) ∈ Δ := by
  obtain ⟨b, hb, rfl⟩ := ha
  exact hb

/-- A crossed map on a subgroup of `Λ ≤ Γ` as a crossed map on a subgroup of `Γ`. -/
def ofSubgroup {Λ : Subgroup Γ} {Δ : Subgroup Λ} (t : TwistedCocycle (1 : Λ →* MulAut G) Δ) :
    TwistedCocycle (1 : Γ →* MulAut G) (Δ.map Λ.subtype) where
  toFun a := t.toFun ⟨⟨a.1, Subgroup.map_subtype_le Δ a.2⟩, mk_mem_of_mem_map a.2⟩
  continuous := t.continuous.comp ((continuous_subtype_val.subtype_mk _).subtype_mk _)
  cocycle a b := t.cocycle ⟨⟨a.1, Subgroup.map_subtype_le Δ a.2⟩, mk_mem_of_mem_map a.2⟩
    ⟨⟨b.1, Subgroup.map_subtype_le Δ b.2⟩, mk_mem_of_mem_map b.2⟩

/-- The graph of `t`, for a subgroup of `Λ`, as a subgroup of `G × Γ` is the image of its graph in
`G × Λ`. -/
theorem graph_ofSubgroup {Λ : Subgroup Γ} {Δ : Subgroup Λ}
    (t : TwistedCocycle (1 : Λ →* MulAut G) Δ) :
    t.ofSubgroup.graph = t.graph.map (extendActing G Λ) := by
  ext x
  constructor
  · rintro ⟨⟨_, a, ha, rfl⟩, rfl⟩
    exact ⟨t.graphHom ⟨a, ha⟩, ⟨⟨a, ha⟩, rfl⟩, SemidirectProduct.ext rfl rfl⟩
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨⟨a.1.1, a.1, a.2, rfl⟩, SemidirectProduct.ext rfl rfl⟩

end TwistedCocycle

namespace TwistedBundle

variable [CompactSpace Γ]

/-- A homomorphism of structure groups preserves graph subgroups. -/
theorem map_extendStructure_mem_graphFamily [T2Space G'] [IsTopologicalGroup G']
    (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
    {ρ : G →* G'} (hρ : Continuous ρ) {H : Subgroup (G ⋊[(1 : Γ →* MulAut G)] Γ)}
    (hH : H ∈ graphFamily 1) : H.map (extendStructure Γ ρ) ∈ graphFamily 1 := by
  obtain ⟨i, rfl⟩ := hH
  rw [← i.t.graph_mapHom hρ]
  exact graph_mem hΓ (continuous_trivialTwist _ _) i.closed _

/-- The inclusion of a closed subgroup of the acting group preserves graph subgroups. -/
theorem map_extendActing_mem_graphFamily [T2Space G] [IsTopologicalGroup G]
    (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
    {Λ : Subgroup Γ} (hΛ : IsClosed (Λ : Set Γ)) {H : Subgroup (G ⋊[(1 : Λ →* MulAut G)] Λ)}
    (hH : H ∈ graphFamily 1) : H.map (extendActing G Λ) ∈ graphFamily 1 := by
  obtain ⟨i, rfl⟩ := hH
  rw [← i.t.graph_ofSubgroup]
  have hc : IsClosed ((i.Λ.map Λ.subtype : Subgroup Γ) : Set Γ) :=
    hΛ.isClosedMap_subtype_val _ i.closed
  exact graph_mem hΓ (continuous_trivialTwist _ _) hc _

end TwistedBundle

end TopComb
