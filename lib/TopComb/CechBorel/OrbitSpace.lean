module

public import TopComb.CechBorel.FreeNerve
public import TopComb.CechBorel.GysinSequence
public import TopComb.Cech.OrbitCohomology
public import TopComb.Smith.CohomologyRank

@[expose] public section

/-!
# The orbit map in Čech–Borel cohomology

Let `G` be a finite group, `X` a paracompact Hausdorff `G`-space and `B` an invariant subset such
that `G` acts freely on `X − B`.

* `CechBorel.fromOrbits`: the map `Ȟⁿ(X/G, B/G; M) → Ȟⁿ_G(X, B; M)` of the projection
  `X ×_G EG → X/G`.
* `CechBorel.isIso_fromOrbits`: it is an isomorphism, for every coefficient module `M` (Bredon,
  *Introduction to Compact Transformation Groups*, Proposition VII.1.1, p. 371).
* `CechBorel.isIso_fromOrbits_fixedPoints`: the case `B = A ∪ X^G` for `G` of prime order.
* `CechBorel.exists_forall_subsingleton_of_free`: for a finitistic space `X` every class of
  `Ȟ_G^*(X, B; M)` is annihilated by the classes of `H^*(BG)` of high degree.

For a covering `𝒰` let `L(𝒰)` be the complex of the faces of the nerve that meet over `B` or have
all vertices fixed by one element `g ≠ 1`. The action is free on the tuples of the nerve outside
`L(𝒰)`, so `Hⁿ_G(K(𝒰), L(𝒰))` is the cohomology of the corresponding pair of Borel nerves, and for
a regular covering it is the cohomology of the pair of orbit complexes. Every covering has a
regular refinement with a projection that carries `L` into the part of the nerve over `B`: refine
by sets that meet `B` or are disjoint from their translates, and use a star projection. Hence the
two pairs give the same groups in the limit.
-/

noncomputable section

open CategoryTheory Finset AbstractSimplicialComplex TopComb.Smith TopComb.Cech
  TopComb.Cech.GCovering
open scoped Pointwise

namespace TopComb.CechBorel

universe u v

attribute [-instance] PUnit.instSMul_mathlib
attribute [local instance 2000] Prod.mulAction Cech.GCovering.instMulActionVertex

section Isotropy

variable {G : Type} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]

/-- **The covering by the members that meet `B` and the small free sets**: the members of `𝒱` that
meet `B` and the open subsets of members of `𝒱` that are disjoint from their translates. -/
def freeCovering [Finite G] [T2Space X] [ContinuousConstSMul G X] (𝒱 : GCovering G X) {B : Set X}
    (hB : ∀ g : G, g • B ⊆ B) (hfree : ∀ x ∉ B, ∀ g : G, g • x = x → g = 1) : GCovering G X where
  sets := {V | V ∈ 𝒱.sets ∧ (V ∩ B).Nonempty} ∪
    {S | (IsOpen S ∧ ∃ V ∈ 𝒱.sets, S ⊆ V) ∧ ∀ g : G, (S ∩ g • S).Nonempty → g = 1}
  isOpen := by
    rintro U (⟨hU, -⟩ | ⟨⟨hU, -⟩, -⟩)
    exacts [𝒱.isOpen U hU, hU]
  sUnion_eq := by
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨V, hV, hx⟩ := 𝒱.exists_mem x
    by_cases hxB : x ∈ B
    · exact ⟨V, Or.inl ⟨hV, x, hx, hxB⟩, hx⟩
    have h : ∀ g : G, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ (g = 1 ∨ Disjoint O (g • O)) := fun g => by
      by_cases hg : g = 1
      · exact ⟨Set.univ, isOpen_univ, trivial, Or.inl hg⟩
      · obtain ⟨O, O', hO, hO', hxO, hxO', hd⟩ := t2_separation fun h => hg (hfree x hxB g h)
        refine ⟨O' ∩ g⁻¹ • O, hO'.inter (hO.smul _), ⟨hxO', g • x, hxO, inv_smul_smul g x⟩,
          Or.inr (hd.symm.mono Set.inter_subset_left ?_)⟩
        rw [Set.smul_set_inter, smul_inv_smul]
        exact Set.inter_subset_right
    choose O hO hxO hd using h
    refine ⟨V ∩ ⋂ g, O g, Or.inr ⟨⟨(𝒱.isOpen V hV).inter (isOpen_iInter_of_finite hO), V, hV,
      Set.inter_subset_left⟩, fun g ⟨y, hy, hy'⟩ => ?_⟩, hx, Set.mem_iInter.2 hxO⟩
    refine (hd g).resolve_right fun hd => Set.disjoint_left.1 hd (Set.mem_iInter.1 hy.2 g) ?_
    exact Set.smul_set_mono (Set.inter_subset_right.trans (Set.iInter_subset _ g)) hy'
  smul_mem := by
    rintro g U (⟨hU, x, hx, hxB⟩ | ⟨⟨hU, V, hV, hUV⟩, h⟩)
    · exact Or.inl ⟨𝒱.smul_mem g U hU, g • x, Set.smul_mem_smul_set hx,
        hB g (Set.smul_mem_smul_set hxB)⟩
    · refine Or.inr ⟨⟨hU.smul g, g • V, 𝒱.smul_mem g V hV, Set.smul_set_mono hUV⟩, fun k hk => ?_⟩
      have h' := h (g⁻¹ * k * g) (by
        obtain ⟨_, ⟨y, hy, rfl⟩, hy'⟩ := hk
        refine ⟨y, hy, ?_⟩
        rw [mul_assoc, mul_smul, mul_smul, Set.mem_smul_set_iff_inv_smul_mem, inv_inv]
        exact hy')
      rwa [mul_assoc, inv_mul_eq_one, right_eq_mul] at h'
  eq_of_inter := by
    rintro g U (⟨hU, -⟩ | ⟨-, h⟩) hg
    · exact 𝒱.eq_of_inter g U hU hg
    · rw [h g hg, one_smul]

/-- **The faces with isotropy or over `B`**: the faces of the nerve whose vertices have a common
point in `B` or are all fixed by one element `g ≠ 1`. -/
def isotropyNerve (𝒰 : GCovering G X) (B : Set X) : PreAbstractSimplicialComplex 𝒰.Vertex where
  faces := {s | s ∈ 𝒰.nerve ∧ (s ∈ 𝒰.nerveRel B ∨ ∃ g : G, g ≠ 1 ∧ ∀ V ∈ s, g • V = V)}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1.1, fun _ hts ht =>
    ⟨𝒰.nerve.isRelLowerSet_faces.mem_of_le hs.1 hts ht, hs.2.imp
      (fun h => (𝒰.nerveRel B).isRelLowerSet_faces.mem_of_le h hts ht)
      fun ⟨g, hg, h⟩ => ⟨g, hg, fun V hV => h V (hts hV)⟩⟩⟩

theorem nerveRel_le_isotropyNerve (𝒰 : GCovering G X) (B : Set X) :
    𝒰.nerveRel B ≤ isotropyNerve 𝒰 B := fun _ hs => ⟨𝒰.nerveRel_le B hs, Or.inl hs⟩

theorem spans_nerve_smul (𝒰 : GCovering G X) (g : G) {n : ℕ} {w : Fin (n + 1) → 𝒰.Vertex}
    (h : Spans 𝒰.nerve.toPreAbstractSimplicialComplex w) :
    Spans 𝒰.nerve.toPreAbstractSimplicialComplex (g • w) :=
  let ⟨_, hs, hw⟩ := h
  ⟨_, IsSimplicialAction.smul_mem (K := 𝒰.nerve) g hs, fun i => mem_map_of_mem _ (hw i)⟩

theorem spans_isotropyNerve_smul (𝒰 : GCovering G X) {B : Set X} (hB : ∀ g : G, g • B ⊆ B) (g : G)
    {n : ℕ} {w : Fin (n + 1) → 𝒰.Vertex} (h : Spans (isotropyNerve 𝒰 B) w) :
    Spans (isotropyNerve 𝒰 B) (g • w) := by
  obtain ⟨s, ⟨hs, hs'⟩, hw⟩ := h
  refine ⟨_, ⟨IsSimplicialAction.smul_mem (K := 𝒰.nerve) g hs, hs'.imp (fun ⟨hne, x, hx, hxB⟩ => ?_)
    fun ⟨k, hk, h⟩ => ⟨g * k * g⁻¹, fun h => hk (conj_eq_one_iff.1 h), fun V hV => ?_⟩⟩,
      fun i => mem_map_of_mem _ (hw i)⟩
  · exact ⟨hne.map, g • x, smul_mem_iInter_map hx g, hB g (Set.smul_mem_smul_set hxB)⟩
  · obtain ⟨U, hU, rfl⟩ := mem_map.1 hV
    change (g * k * g⁻¹) • g • U = g • U
    rw [mul_smul, inv_smul_smul, mul_smul, h U hU]

/-- The action is free on the tuples of the nerve outside `L(𝒰)`. -/
theorem eq_one_of_not_spans_isotropyNerve (𝒰 : GCovering G X) (B : Set X) (g : G) {n : ℕ}
    {w : Fin (n + 1) → 𝒰.Vertex} (h : Spans 𝒰.nerve.toPreAbstractSimplicialComplex w)
    (hL : ¬ Spans (isotropyNerve 𝒰 B) w) (hg : g • w = w) : g = 1 := by
  classical
  by_contra h1
  refine hL ⟨univ.image w, ⟨spans_iff_image_mem.1 h, Or.inr ⟨g, h1, fun V hV => ?_⟩⟩,
    fun i => mem_image_of_mem _ (mem_univ i)⟩
  obtain ⟨i, -, rfl⟩ := mem_image.1 hV
  exact congrFun hg i

/-- **Regular refinements that carry the faces with isotropy to faces over `B`**, for an action
that is free outside `B`; of finite dimension if `X` is finitistic. -/
theorem exists_isBorelProjection_isotropyNerve [Finite G] [ContinuousConstSMul G X]
    [ParacompactSpace X] [T2Space X] {B : Set X} (hB : ∀ g : G, g • B ⊆ B)
    (hfree : ∀ x ∉ B, ∀ g : G, g • x = x → g = 1) (𝒰 : GCovering G X) :
    ∃ 𝒱 : GCovering G X, 𝒱.IsRegular ∧ 𝒱.Refines 𝒰 ∧ (Finitistic X → ∃ d, 𝒱.DimLE d) ∧
      ∃ r : 𝒱.Vertex → 𝒰.Vertex, IsBorelProjection (MonoidHom.id G) id 𝒱 𝒰 r ∧
        Carries r (isotropyNerve 𝒱 B) (𝒰.nerveRel B) := by
  classical
  obtain ⟨𝒱₀, p, -, -, ⟨h₀, -⟩, hp, hpe⟩ := exists_isStarRefinement 𝒰
  let 𝒱₁ := freeCovering 𝒱₀ hB hfree
  have h₁ : 𝒱₁.Refines 𝒱₀ := by
    rintro V (⟨hV, -⟩ | ⟨⟨-, U, hU, hVU⟩, -⟩)
    exacts [⟨V, hV, subset_rfl⟩, ⟨U, hU, hVU⟩]
  obtain ⟨𝒱, hreg, h₂, hdim⟩ : ∃ 𝒱 : GCovering G X, 𝒱.IsRegular ∧ 𝒱.Refines 𝒱₁ ∧
      (Finitistic X → ∃ d, 𝒱.DimLE d) := by
    by_cases hX : Finitistic X
    · obtain ⟨𝒱, hreg, -, h, hd⟩ := exists_regular_refinement_of_finitistic (G := G) hX
        𝒱₁.toCovering
      exact ⟨𝒱, hreg, h, fun _ => hd⟩
    · obtain ⟨𝒱, hreg, -, h, -⟩ := exists_regular_refinement (G := G) 𝒱₁.toCovering
      exact ⟨𝒱, hreg, h, fun h => absurd h hX⟩
  have hq₁ := isBorelProjection_projection h₁
  have hq₂ := isBorelProjection_projection h₂
  have hp' : IsBorelProjection (MonoidHom.id G) id 𝒱₀ 𝒰 p := ⟨hp.isProjection, hpe⟩
  refine ⟨𝒱, hreg, h₂.trans (h₁.trans h₀), hdim, _, hp'.comp (hq₁.comp hq₂), fun s hs => ?_⟩
  refine ⟨s.image _, ?_, fun w hw => mem_image_of_mem _ hw⟩
  rcases hs with ⟨⟨hne, x, hx⟩, ⟨-, y, hy, hyB⟩ | ⟨g, hg, hfix⟩⟩
  · refine ⟨hne.image _, y, Set.mem_iInter₂.2 fun U hU => ?_, hyB⟩
    obtain ⟨V, hV, rfl⟩ := mem_image.1 hU
    exact (hp'.comp (hq₁.comp hq₂)).isProjectionAlong V (Set.mem_iInter₂.1 hy V hV)
  · obtain ⟨V₀, hV₀⟩ := hne
    have hx' : ∀ V ∈ s, x ∈ (h₁.projection (h₂.projection V)).val := fun V hV =>
      (hq₁.comp hq₂).isProjectionAlong V (Set.mem_iInter₂.1 hx V hV)
    obtain ⟨b, hb, hbB⟩ : ((h₂.projection V₀).val ∩ B).Nonempty := by
      rcases (h₂.projection V₀).mem with ⟨-, h⟩ | ⟨-, h⟩
      · exact h
      · refine absurd (h g ?_) hg
        have e : (g • h₂.projection V₀).val = (h₂.projection V₀).val :=
          congrArg Vertex.val ((hq₂.map_smul g V₀).symm.trans
            (congrArg h₂.projection (hfix V₀ hV₀)))
        rw [Vertex.smul_val] at e
        rw [e, Set.inter_self]
        exact (h₂.projection V₀).nonempty
    refine ⟨Finset.Nonempty.image ⟨V₀, hV₀⟩ _, b, Set.mem_iInter₂.2 fun U hU => ?_, hbB⟩
    obtain ⟨V, hV, rfl⟩ := mem_image.1 hU
    exact hp (h₁.projection (h₂.projection V)) (h₁.projection (h₂.projection V₀))
      ⟨x, hx' V₀ hV₀, hx' V hV⟩ (hq₁.isProjectionAlong _ hb)

theorem IsBorelProjection.carries_nerveRel {H : Type} [Group H] {Y : Type u} [TopologicalSpace Y]
    [MulAction H Y] {α : G →* H} {f : X → Y} {𝒱 : GCovering G X} {𝒰 : GCovering H Y}
    {r : 𝒱.Vertex → 𝒰.Vertex} (hr : IsBorelProjection α f 𝒱 𝒰 r) {D : Set X} {D' : Set Y}
    (h : D ⊆ f ⁻¹' D') : Carries r (𝒱.nerveRel D) (𝒰.nerveRel D') := by
  classical
  exact fun s hs => ⟨s.image r, hr.isProjectionAlong.image_mem_subnerve (k := .rel) h hs,
    fun w hw => mem_image_of_mem _ hw⟩

/-- The Borel nerve is the cylinder of the nerve. -/
theorem cylinder_nerveRel (𝒰 : GCovering G X) (A : Set X) :
    cylinder G (𝒰.nerveRel A) = borelNerve 𝒰 A := by
  classical
  refine le_antisymm (fun _ ⟨hs, t, ⟨_, x, hx, hA⟩, h⟩ =>
    ⟨hs, x, hA, fun w hw => Set.mem_iInter₂.1 hx _ (h w hw)⟩) fun s ⟨hs, x, hA, h⟩ =>
      ⟨hs, s.image Prod.fst, ⟨hs.image _, x, Set.mem_iInter₂.2 fun V hV => ?_, hA⟩,
        fun w hw => mem_image_of_mem _ hw⟩
  obtain ⟨w, hw, rfl⟩ := mem_image.1 hV
  exact h w hw

theorem nerveRel_univ (𝒰 : GCovering G X) :
    𝒰.nerveRel Set.univ = 𝒰.nerve.toPreAbstractSimplicialComplex :=
  le_antisymm (𝒰.nerveRel_le _) fun _ ⟨hs, x, hx⟩ => ⟨hs, x, hx, trivial⟩

theorem cylinder_nerve (𝒰 : GCovering G X) :
    cylinder G 𝒰.nerve.toPreAbstractSimplicialComplex = borelNerve 𝒰 Set.univ := by
  rw [← cylinder_nerveRel, nerveRel_univ]

end Isotropy

section OrbitComplex

variable {G : Type} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X] {R : Type v}
  [CommRing R] {M : ModuleCat.{max u v} R}

theorem exists_spans_of_preQuotient {W : Type u} [MulAction G W]
    {L : PreAbstractSimplicialComplex W} {n : ℕ} {w : Fin (n + 1) → MulAction.orbitRel.Quotient G W}
    (h : Spans (preQuotient G L) w) :
    ∃ v, Spans L v ∧ Quotient.mk (MulAction.orbitRel G W) ∘ v = w := by
  obtain ⟨s, ⟨t, ht, hts⟩, hw⟩ := h
  choose v hv hvw using fun i => (hts.symm ▸ mem_coe.2 (hw i) : w i ∈ Quotient.mk _ '' (t : Set W))
  exact ⟨v, ⟨t, ht, hv⟩, funext hvw⟩

theorem carries_mk_preQuotient {W : Type u} [MulAction G W] (L : PreAbstractSimplicialComplex W) :
    Carries (Quotient.mk (MulAction.orbitRel G W)) L (preQuotient G L) := by
  classical
  exact fun s hs => ⟨s.image (Quotient.mk _), ⟨s, hs, (coe_image ..).symm⟩,
    fun w hw => mem_image_of_mem _ hw⟩

/-- **The cohomology of the orbit complexes** of a regular covering is the equivariant cohomology
of the nerve, for untwisted coefficients and every subcomplex. -/
theorem bijective_nerveOrbitMap {𝒰 : GCovering G X} (hreg : 𝒰.IsRegular)
    {L : PreAbstractSimplicialComplex 𝒰.Vertex}
    (hL : L ≤ 𝒰.nerve.toPreAbstractSimplicialComplex) (n : ℕ) :
    Function.Bijective (trivialMap M (1 : G →* PUnit.{1})
      (Quotient.mk (MulAction.orbitRel G 𝒰.Vertex)) (fun g _ => Quotient.sound ⟨g, rfl⟩)
      (carries_mk_preQuotient 𝒰.nerve.toPreAbstractSimplicialComplex)
      (carries_mk_preQuotient L) n) := by
  classical
  refine bijective_orbitMap _ _ _ _ hL exists_spans_of_preQuotient exists_spans_of_preQuotient
    (fun {_ v w} hv hw hvw => ?_) n
  have hw' := spans_iff_image_mem.1 hw
  choose f hf using fun i => (Quotient.exact (congrFun hvw i).symm :
    MulAction.orbitRel G 𝒰.Vertex (w i) (v i))
  have key : ∀ i j, v i = v j → w i = w j := fun i j hij =>
    (conditionA'_nerve (𝒰 := 𝒰)).eq_of_orbitRel hw' (mem_image_of_mem _ (mem_univ i))
      (mem_image_of_mem _ (mem_univ j)) (Quotient.exact ((congrFun hvw i).symm.trans
        ((congrArg _ hij).trans (congrFun hvw j))))
  let k : 𝒰.Vertex → (⊤ : Subgroup G) := fun V =>
    if h : ∃ i, v i = V then ⟨f h.choose, trivial⟩ else 1
  have hk : ∀ i, ((k (v i) : (⊤ : Subgroup G)) : G) • v i = w i := fun i => by
    have h : ∃ j, v j = v i := ⟨i, rfl⟩
    have e : k (v i) = ⟨f h.choose, trivial⟩ := dite_eq_left h
    rw [e, ← key _ _ h.choose_spec, ← hf h.choose, h.choose_spec]
  obtain ⟨g, hg⟩ := hreg.conditionB ⊤ (spans_iff_image_mem.1 hv) hw' k fun V hV => by
    obtain ⟨i, -, rfl⟩ := mem_image.1 hV
    rw [hk]
    exact mem_image_of_mem _ (mem_univ i)
  exact ⟨g, funext fun i => ((hg _ (mem_image_of_mem _ (mem_univ i))).trans (hk i)).symm⟩

variable [ContinuousConstSMul G X]

/-- The projection of a covering of `X` to the covering of `X/G` by the images of its members. -/
theorem isBorelProjection_orbitVertex (𝒰 : GCovering G X) :
    IsBorelProjection (1 : G →* PUnit.{1}) (Quotient.mk (MulAction.orbitRel G X)) 𝒰
      𝒰.orbitCovering (𝒰.orbitVertex ∘ Quotient.mk (MulAction.orbitRel G 𝒰.Vertex)) :=
  ⟨fun _ _ hx => ⟨_, hx, rfl⟩, fun g V => (congrArg 𝒰.orbitVertex
    (Quotient.sound ⟨g, rfl⟩ : Quotient.mk (MulAction.orbitRel G 𝒰.Vertex) (g • V) = _)).trans
      (Vertex.ext (punit_smul_set _ _).symm)⟩

/-- **The cohomology of the covering `{U/G}` of `X/G` and equivariant cochains**: for a regular
covering `𝒰` of `X`, the cohomology of the nerve of the covering of `X/G` by the images of the
members of `𝒰`, relative to `B/G`, is the equivariant cohomology of the nerve of `𝒰` relative to
its part over `B`. -/
theorem bijective_orbitCoveringMap {𝒰 : GCovering G X} (hreg : 𝒰.IsRegular) (B : Set X)
    (hK : Carries (fun V => (𝒰.orbitVertex (Quotient.mk _ V), 1))
      𝒰.nerve.toPreAbstractSimplicialComplex (borelNerve 𝒰.orbitCovering Set.univ))
    (hL : Carries (fun V => (𝒰.orbitVertex (Quotient.mk _ V), 1)) (𝒰.nerveRel B)
      (borelNerve 𝒰.orbitCovering (Quotient.mk (MulAction.orbitRel G X) '' B)))
    (hq : ∀ (g : G) V, ((𝒰.orbitVertex (Quotient.mk _ (g • V)), 1) :
      𝒰.orbitCovering.Vertex × PUnit.{1}) = (1 : G →* PUnit.{1}) g • (𝒰.orbitVertex
        (Quotient.mk (MulAction.orbitRel G 𝒰.Vertex) V), 1)) (n : ℕ) :
    Function.Bijective (trivialMap M (1 : G →* PUnit.{1}) _ hq hK hL n) := by
  classical
  let f : MulAction.orbitRel.Quotient G 𝒰.Vertex → 𝒰.orbitCovering.Vertex × PUnit.{1} :=
    fun o => (𝒰.orbitVertex o, 1)
  let σ : 𝒰.orbitCovering.Vertex × PUnit.{1} → MulAction.orbitRel.Quotient G 𝒰.Vertex :=
    fun w => 𝒰.orbitSection w.1
  have hf : ∀ D : Set X, Carries f (preQuotient G (𝒰.nerveRel D))
      (borelNerve 𝒰.orbitCovering (Quotient.mk (MulAction.orbitRel G X) '' D)) := fun D =>
    Contiguous.carries_left (f' := f) (contiguous_borelNerve fun t ht => by
      obtain ⟨-, x, hxD, hx⟩ := mem_preQuotient_nerveRel_iff.1 ht
      exact ⟨_, ⟨x, hxD, rfl⟩, fun o ho => ⟨hx o ho, hx o ho⟩⟩)
  have hσ : ∀ D : Set X, Carries σ (borelNerve 𝒰.orbitCovering
      (Quotient.mk (MulAction.orbitRel G X) '' D)) (preQuotient G (𝒰.nerveRel D)) := by
    rintro D t ⟨hne, _, ⟨x, hxD, rfl⟩, h⟩
    refine ⟨t.image σ, mem_preQuotient_nerveRel_iff.2 ⟨hne.image _, x, hxD, fun o ho => ?_⟩,
      fun w hw => mem_image_of_mem _ hw⟩
    obtain ⟨w, hw, rfl⟩ := mem_image.1 ho
    rw [orbitSet_orbitSection]
    exact h w hw
  have hcf : ∀ D : Set X, Contiguous (σ ∘ f) id (preQuotient G (𝒰.nerveRel D))
      (preQuotient G (𝒰.nerveRel D)) := fun D t ht => by
    obtain ⟨hne, x, hxD, hx⟩ := mem_preQuotient_nerveRel_iff.1 ht
    refine ⟨t.image (σ ∘ f) ∪ t, mem_preQuotient_nerveRel_iff.2 ⟨hne.mono subset_union_right, x,
      hxD, fun o ho => ?_⟩, fun o ho => ⟨mem_union_left _ (mem_image_of_mem _ ho),
        mem_union_right _ ho⟩⟩
    rcases mem_union.1 ho with ho | ho
    · obtain ⟨o', ho', rfl⟩ := mem_image.1 ho
      exact (orbitSet_orbitSection (𝒰.orbitVertex o')).symm ▸ hx o' ho'
    · exact hx o ho
  have hu' : (Quotient.mk (MulAction.orbitRel G X) '' Set.univ) = Set.univ :=
    Set.image_univ_of_surjective Quotient.mk_surjective
  have hfK := hf Set.univ
  have hσK := hσ Set.univ
  have hcK := hcf Set.univ
  rw [nerveRel_univ, hu'] at hfK hσK
  rw [nerveRel_univ] at hcK
  have e : f ∘ σ = id := funext fun w => Prod.ext (orbitVertex_orbitSection w.1) rfl
  have hfs : ∀ (c : PUnit.{1}) o, f (c • o) = MonoidHom.id PUnit.{1} c • f o := fun c o =>
    (congrArg f (smul_eq_of_subsingleton c o)).trans (smul_eq_of_subsingleton _ _).symm
  have hσs : ∀ (c : PUnit.{1}) w, σ (c • w) = MonoidHom.id PUnit.{1} c • σ w := fun c w =>
    (congrArg σ (smul_eq_of_subsingleton c w)).trans (smul_eq_of_subsingleton _ _).symm
  have hbf : Function.Bijective (trivialMap M (MonoidHom.id PUnit.{1}) f hfs hfK
      (hf B) n) := by
    refine Function.bijective_iff_has_inverse.2 ⟨trivialMap M (MonoidHom.id PUnit.{1}) σ
      hσs hσK (hσ B) n, fun y => ?_, fun y => ?_⟩
    · exact (trivialMap_comp (h := id) _ _ (fun _ _ => rfl) _ _ _ _ (Carries.id_of_le le_rfl)
        (Carries.id_of_le le_rfl) rfl e n y).trans
          (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (tupleCohomologyMap_id _ _ _ _ n)) y)
    · exact (trivialMap_trivialMap (h := id) _ _ (fun _ _ => rfl) _ _ _ _ (Carries.id_of_le le_rfl)
        (Carries.id_of_le le_rfl) rfl hcK (hcf B) n y).trans
          (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (tupleCohomologyMap_id _ _ _ _ n)) y)
  have h := (bijective_nerveOrbitMap (M := M) hreg (𝒰.nerveRel_le B) n).comp hbf
  refine (congrArg Function.Bijective (funext fun y => ?_)).mp h
  exact trivialMap_comp _ _ hq _ _ _ _ hK hL rfl rfl n y

end OrbitComplex

section OrbitMap

variable {G : Type} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X] {R : Type v}
  [CommRing R]

/-- **The orbit map** `Ȟⁿ(X/G, B/G; M) → Ȟⁿ_G(X, B; M)`, induced by the projection
`X ×_G EG → X/G` (Bredon, *Introduction to Compact Transformation Groups*, Section VII.1,
p. 371). -/
def fromOrbits (B : Set X) (M : ModuleCat.{max u v} R) (n : ℕ) :
    Cech.cohomology PUnit.{1} (MulAction.orbitRel.Quotient G X)
        (Quotient.mk (MulAction.orbitRel G X) '' B) M n ⟶
      cohomology (G := G) B (trivialCoeff G M) n :=
  (trivialGroupIso _ M n).inv ≫ cohomologyInMap (1 : G →* PUnit.{1})
    (f := Quotient.mk (MulAction.orbitRel G X)) continuous_quotient_mk'
    (fun g _ => Quotient.sound ⟨g, rfl⟩) (Set.subset_univ _) (Set.subset_preimage_image _ B)
    (CoeffHom.ofTrivial _ LinearMap.id) n

/-- **Projections to a covering of the orbit space** induce contiguous maps `V ↦ (p V, 1)` from the
nerve to the Borel nerve of the trivial group. -/
theorem contiguous_nerveRel {Y : Type u} [TopologicalSpace Y] {f : X → Y} {𝒱 : GCovering G X}
    {𝒲 : Covering Y} {p q : 𝒱.Vertex → 𝒲.Vertex}
    (hp : IsBorelProjection (1 : G →* PUnit.{1}) f 𝒱 𝒲 p)
    (hq : IsBorelProjection (1 : G →* PUnit.{1}) f 𝒱 𝒲 q) {D : Set X} {D' : Set Y}
    (h : D ⊆ f ⁻¹' D') : Contiguous (fun V => (p V, PUnit.unit)) (fun V => (q V, PUnit.unit))
      (𝒱.nerveRel D) (borelNerve 𝒲 D') :=
  contiguous_borelNerve fun _ ⟨_, x, hx, hxD⟩ => ⟨f x, h hxD, fun V hV =>
    ⟨hp.isProjectionAlong V (Set.mem_iInter₂.1 hx V hV),
      hq.isProjectionAlong V (Set.mem_iInter₂.1 hx V hV)⟩⟩

/-- **Classes over the Borel nerve relative to the faces with isotropy come from the nerve.** -/
theorem bijective_isotropyMap (𝒰 : GCovering G X) {B : Set X} (hB : ∀ g : G, g • B ⊆ B)
    (M : ModuleCat.{max u v} R) (n : ℕ) :
    Function.Bijective (cylinderMap 𝒰.nerve.toPreAbstractSimplicialComplex (isotropyNerve 𝒰 B)
      (trivialCoeff G M) n).hom :=
  bijective_cylinderMap (fun g _ _ => spans_nerve_smul 𝒰 g)
    (fun g _ _ => spans_isotropyNerve_smul 𝒰 hB g)
    (fun g _ _ => eq_one_of_not_spans_isotropyNerve 𝒰 B g) n _

variable [Finite G] [ContinuousConstSMul G X] [ParacompactSpace X] [T2Space X]

/-- **The orbit map is an isomorphism over free actions** (Bredon, *Introduction to Compact
Transformation Groups*, Proposition VII.1.1, p. 371, in relative form): let `G` be a finite group
and `X` a paracompact Hausdorff `G`-space such that `G` acts freely outside the invariant set `B`.
Then `Ȟⁿ(X/G, B/G; M) ≅ Ȟⁿ_G(X, B; M)` for every coefficient module `M`. -/
theorem isIso_fromOrbits (B : Set X) (hB : ∀ g : G, g • B ⊆ B)
    (hfree : ∀ x ∉ B, ∀ g : G, g • x = x → g = 1) (M : ModuleCat.{max u v} R) (n : ℕ) :
    IsIso (fromOrbits (G := G) B M n) := by
  let π : X → MulAction.orbitRel.Quotient G X := Quotient.mk (MulAction.orbitRel G X)
  have hπ : ∀ g x, π (g • x) = (1 : G →* PUnit.{1}) g • π x := fun g _ => Quotient.sound ⟨g, rfl⟩
  have hB' : B ⊆ π ⁻¹' (π '' B) := Set.subset_preimage_image _ B
  have hu : Set.univ ⊆ π ⁻¹' Set.univ := Set.subset_univ _
  let φ : CoeffHom (1 : G →* PUnit.{1}) (trivialCoeff PUnit.{1} M) (trivialCoeff G M) :=
    CoeffHom.ofTrivial _ LinearMap.id
  suffices h : Function.Bijective (cohomologyInMap (1 : G →* PUnit.{1}) (f := π)
      continuous_quotient_mk' hπ hu hB' φ n).hom by
    have := (ConcreteCategory.isIso_iff_bijective _).2 h
    exact IsIso.comp_isIso
  have hfst : ∀ (𝒱 : GCovering G X) (D : Set X),
      Carries (Prod.fst : 𝒱.Vertex × G → 𝒱.Vertex) (borelNerve 𝒱 D) (𝒱.nerveRel D) :=
    fun 𝒱 D => cylinder_nerveRel 𝒱 D ▸ carries_fst _
  have hcyl : ∀ {𝒱 𝒰 : GCovering G X} {r : 𝒱.Vertex → 𝒰.Vertex} {D : Set X}
      {L : PreAbstractSimplicialComplex 𝒱.Vertex}, Carries r L (𝒰.nerveRel D) →
        Carries (Prod.map r (MonoidHom.id G)) (cylinder G L) (borelNerve 𝒰 D) := by
    intro 𝒱 𝒰 r D L h
    rw [← cylinder_nerveRel]
    exact carries_cylinder h
  have hle : ∀ {W : Type u} {K L : PreAbstractSimplicialComplex W}, K ≤ L → Carries id K L :=
    Carries.id_of_le
  have hsm : ∀ {W : Type u} [MulAction G W] (g : G) (w : W), id (g • w) = MonoidHom.id G g • id w :=
    fun _ _ => rfl
  have hfs : ∀ (𝒱 : GCovering G X) (g : G) (w : 𝒱.Vertex × G),
      (g • w).1 = MonoidHom.id G g • w.1 := fun _ _ _ => rfl
  have hslice : ∀ {𝒱 : GCovering G X} {𝒲 : Covering (MulAction.orbitRel.Quotient G X)}
      {p : 𝒱.Vertex → 𝒲.Vertex}, IsBorelProjection (1 : G →* PUnit.{1}) π 𝒱 𝒲 p → ∀ (g : G) V,
        (p (g • V), PUnit.unit) = (1 : G →* PUnit.{1}) g • (p V, PUnit.unit) := fun hp g V =>
    Prod.ext (hp.map_smul g V) rfl
  have hK : ∀ (𝒱 : GCovering G X) {W : Type u} {L : PreAbstractSimplicialComplex W}
      {f : 𝒱.Vertex → W}, Carries f (𝒱.nerveRel Set.univ) L →
        Carries f 𝒱.nerve.toPreAbstractSimplicialComplex L := fun 𝒱 _ _ _ h => nerveRel_univ 𝒱 ▸ h
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun x => ?_⟩
  · obtain ⟨𝒲₀, z, rfl⟩ := exists_toCohomologyIn_eq x
    obtain ⟨p, hp⟩ := exists_isBorelProjection_comapAlong (α := (1 : G →* PUnit.{1}))
      continuous_quotient_mk' hπ 𝒲₀
    obtain ⟨𝒰, h𝒰, hy⟩ := exists_refines_nerveMap_eq_zero _
      ((cohomologyInMap_toCohomologyIn continuous_quotient_mk' hπ hp hu hB' φ n z).symm.trans hx)
    obtain ⟨𝒱, hreg, -, -, r, hr, hrL⟩ := exists_isBorelProjection_isotropyNerve hB hfree 𝒰
    have hs := hp.comp (isBorelProjection_projection h𝒰)
    have hq := isBorelProjection_orbitVertex 𝒱
    have ht : 𝒱.orbitCovering.Refines 𝒲₀ := by
      rintro _ ⟨o, rfl⟩
      induction o using Quotient.inductionOn with
      | h V => exact ⟨_, Vertex.mem _, Set.image_subset_iff.2 ((hs.comp hr).isProjectionAlong V)⟩
    have ht' := isBorelProjection_projection ht
    have hsr : IsBorelProjection (1 : G →* PUnit.{1}) π 𝒱 𝒲₀ _ := hs.comp hr
    have htq : IsBorelProjection (1 : G →* PUnit.{1}) π 𝒱 𝒲₀ _ := ht'.comp hq
    have hsK := hK 𝒱 (contiguous_nerveRel hsr hsr hu).carries_left
    have hsL := (contiguous_nerveRel hs hs hB').carries_left.comp hrL
    have hsB := (contiguous_nerveRel hsr hsr hB').carries_left
    have hrK := hK 𝒱 (hr.carries_nerveRel (D' := Set.univ) (Set.subset_univ _))
    have hz := (nerveMap_nerveMap_coeff hp (isBorelProjection_projection h𝒰) hs rfl rfl
      subset_rfl subset_rfl hu hB' hu hB' (CoeffHom.id _) φ φ rfl n z).symm.trans hy
    have h₁ : trivialMap M (1 : G →* PUnit.{1}) _ (hslice hsr) hsK hsL n z = 0 := by
      refine (bijective_isotropyMap 𝒱 hB M n).1 (Eq.trans ?_ (map_zero _).symm)
      have hc₁ := hsK.comp (carries_fst (G := G) _)
      have hc₂ := hsL.comp (carries_fst (G := G) _)
      have e₁ := trivialMap_comp (M := M) (hfs 𝒱) (hslice hsr)
        (fun g w => hslice hsr g w.1) (carries_fst _) (carries_fst _) hsK hsL hc₁ hc₂ rfl rfl n z
      have e₂ := trivialMap_comp (M := M) hr.map_borelVertex_smul hs.map_borelVertex_smul
        (fun g w => hslice hsr g w.1) (hcyl hrK) (hcyl hrL) (hs.carries hu) (hs.carries hB') hc₁ hc₂
        rfl rfl n z
      exact e₁.trans (e₂.symm.trans ((congrArg _ hz).trans (map_zero _)))
    have h₂ : (nerveMap ht' subset_rfl subset_rfl (CoeffHom.id (trivialCoeff _ M)) n).hom z =
        0 := by
      refine (bijective_orbitCoveringMap (M := M) hreg B
        (hK 𝒱 (contiguous_nerveRel hq hq hu).carries_left)
        (contiguous_nerveRel hq hq hB').carries_left (hslice hq) n).1
          (Eq.trans ?_ (map_zero _).symm)
      have e₁ := trivialMap_trivialMap (M := M) (hslice hq) ht'.map_borelVertex_smul (hslice hsr)
        (hK 𝒱 (contiguous_nerveRel hq hq hu).carries_left)
        (contiguous_nerveRel hq hq hB').carries_left (ht'.carries subset_rfl)
        (ht'.carries subset_rfl) hsK hsB rfl (nerveRel_univ 𝒱 ▸ contiguous_nerveRel htq hsr hu)
        (contiguous_nerveRel htq hsr hB') n z
      have e₂ := trivialMap_comp (M := M) hsm (hslice hsr) (hslice hsr) (hle le_rfl)
        (hle (nerveRel_le_isotropyNerve 𝒱 B)) hsK hsL hsK hsB rfl rfl n z
      exact e₁.trans (e₂.symm.trans ((congrArg _ h₁).trans (map_zero _)))
    exact (toCohomologyIn_nerveMap ht ht' n z).symm.trans ((congrArg _ h₂).trans (map_zero _))
  · obtain ⟨𝒰, y, rfl⟩ := exists_toCohomologyIn_eq x
    obtain ⟨𝒱, hreg, h𝒱, -, r, hr, hrL⟩ := exists_isBorelProjection_isotropyNerve hB hfree 𝒰
    have hBL := nerveRel_le_isotropyNerve 𝒱 B
    have hrK := hK 𝒱 (hr.carries_nerveRel (D' := Set.univ) (Set.subset_univ _))
    obtain ⟨d, hd⟩ := (bijective_isotropyMap 𝒱 hB M n).2
      (trivialMap M (MonoidHom.id G) (Prod.map r (MonoidHom.id G)) hr.map_borelVertex_smul
        (hcyl hrK) (hcyl hrL) n y)
    have hq := isBorelProjection_orbitVertex 𝒱
    have hqK := (contiguous_nerveRel hq hq hu).carries_left
    have hqL := (contiguous_nerveRel hq hq hB').carries_left
    obtain ⟨z, hz⟩ := (bijective_orbitCoveringMap (M := M) hreg B (hK 𝒱 hqK) hqL (hslice hq) n).2
      (trivialMap M (MonoidHom.id G) id hsm (hle le_rfl) (hle hBL) n d)
    refine ⟨(toCohomologyIn _ _ _ n _).hom z, (cohomologyInMap_toCohomologyIn
      continuous_quotient_mk' hπ hq hu hB' φ n z).trans ((congrArg _ ?_).trans
        (toCohomologyIn_nerveMap h𝒱 hr n y))⟩
    have hfK := nerveRel_univ 𝒱 ▸ hfst 𝒱 Set.univ
    have hfL := (hle hBL).comp (hfst 𝒱 B)
    have e₁ := trivialMap_comp (M := M) (hfs 𝒱) (hslice hq) hq.map_borelVertex_smul hfK
      (hfst 𝒱 B) (hK 𝒱 hqK) hqL (hq.carries hu) (hq.carries hB') rfl rfl n z
    have e₂ := trivialMap_comp (M := M) (hfs 𝒱) hsm (hfs 𝒱) hfK (hfst 𝒱 B)
      (hle le_rfl) (hle hBL) hfK hfL rfl rfl n d
    have e₃ := trivialMap_comp (M := M) hsm (hfs 𝒱) (hfs 𝒱)
      (hle (cylinder_nerve 𝒱).ge) (hle ((cylinder_nerveRel 𝒱 B).ge.trans (cylinder_mono hBL)))
      (carries_fst _) (carries_fst _) hfK hfL rfl rfl n d
    have e₄ := trivialMap_comp (M := M) hsm hr.map_borelVertex_smul hr.map_borelVertex_smul
      (hle (cylinder_nerve 𝒱).ge) (hle ((cylinder_nerveRel 𝒱 B).ge.trans (cylinder_mono hBL)))
      (hcyl hrK) (hcyl hrL) (hr.carries subset_rfl) (hr.carries subset_rfl) rfl rfl n y
    exact e₁.symm.trans ((congrArg _ hz).trans (e₂.trans (e₃.symm.trans
      ((congrArg _ hd).trans e₄))))

omit [Finite G] [TopologicalSpace X] [ContinuousConstSMul G X] [ParacompactSpace X] [T2Space X] in
/-- The union of an invariant set and the fixed set is invariant. -/
theorem smul_union_fixedPoints_subset {A : Set X} (hA : ∀ g : G, g • A ⊆ A) (g : G) :
    g • (A ∪ MulAction.fixedPoints G X) ⊆ A ∪ MulAction.fixedPoints G X := by
  rw [Set.smul_set_union]
  refine Set.union_subset_union (hA g) ?_
  rintro _ ⟨x, hx, rfl⟩
  change g • x ∈ _
  rw [hx g]
  exact hx

omit [Finite G] [TopologicalSpace X] [ContinuousConstSMul G X] [ParacompactSpace X] [T2Space X] in
/-- **A group of prime order acts freely outside the fixed set.** -/
theorem eq_one_of_notMem_fixedPoints {p : ℕ} [Fact p.Prime] (hG : Nat.card G = p) (A : Set X)
    (x : X) (hx : x ∉ A ∪ MulAction.fixedPoints G X) (g : G) (hg : g • x = x) : g = 1 := by
  by_contra h1
  refine hx (Or.inr fun k => ?_)
  have : Fact (Nat.card G).Prime := hG ▸ inferInstance
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 (mem_zpowers_of_prime_card rfl h1 : k ∈ _)
  exact zpow_mem (show g ∈ MulAction.stabilizer G x from hg) m

omit [Finite G] in
/-- **The orbit map relative to the fixed set** (Bredon, *Introduction to Compact Transformation
Groups*, Proposition VII.1.1, p. 371): for `G` of prime order and `A` invariant,
`Ȟⁿ(X/G, (A ∪ X^G)/G; M) ≅ Ȟⁿ_G(X, A ∪ X^G; M)`. -/
theorem isIso_fromOrbits_fixedPoints {p : ℕ} [Fact p.Prime] (hG : Nat.card G = p) (A : Set X)
    (hA : ∀ g : G, g • A ⊆ A) (M : ModuleCat.{max u v} R) (n : ℕ) :
    IsIso (fromOrbits (G := G) (A ∪ MulAction.fixedPoints G X) M n) :=
  have := finite_of_card hG
  isIso_fromOrbits _ (smul_union_fixedPoints_subset hA) (eq_one_of_notMem_fixedPoints hG A) M n

/-- **Classes of high degree of `H^*(BG)` annihilate a free part of finite dimension**: let `X` be
a finitistic paracompact Hausdorff `G`-space such that `G` acts freely outside the invariant set
`B`. For every class `x ∈ Ȟⁿ_G(X, B; M)` there is `N` with `a x = 0` for all `a ∈ Hʳ(BG; R)`,
`r ≥ N`. -/
theorem exists_forall_subsingleton_of_free (hX : Finitistic X) (B : Set X)
    (hB : ∀ g : G, g • B ⊆ B) (hfree : ∀ x ∉ B, ∀ g : G, g • x = x → g = 1)
    (M : ModuleCat.{max u v} R) (n : ℕ) (x : cohomology (G := G) B (trivialCoeff G M) n) :
    ∃ N, ∀ r ≥ N, ∀ s (h : r + n = s) (a : classifyingCohomology.{u} G R r),
      act Set.univ B (trivialCoeff G M) h a x = 0 := by
  classical
  obtain ⟨𝒰, y, rfl⟩ := exists_toCohomologyIn_eq x
  obtain ⟨𝒱, hreg, h𝒱, hdim, r, hr, hrL⟩ := exists_isBorelProjection_isotropyNerve hB hfree 𝒰
  obtain ⟨d, hd⟩ := hdim hX
  let L := isotropyNerve 𝒱 B
  refine ⟨d + 1, fun k hk s h a => ?_⟩
  have hsub : Subsingleton (tupleCohomology (borelNerve 𝒱 Set.univ) (cylinder G L)
      (trivialCoeff G M) s) := by
    rw [← cylinder_nerve]
    have he : VertexEquiv (𝒱.nerve.quotient G) (preQuotient G L)
        (preQuotient G 𝒱.nerve.toPreAbstractSimplicialComplex) (preQuotient G L) (Equiv.refl _) :=
      ⟨Iff.rfl, Iff.rfl⟩
    have hs : Subsingleton (relCohomology (𝒱.nerve.quotient G) (preQuotient G L) R M s) :=
      subsingleton_cohomology_of_subsingleton _ s (subsingleton_linearYonedaObj _ M s
        (subsingleton_relChain (N := d + 1) _ (fun t ⟨σ, hσ, hσt⟩ => by
          obtain rfl : σ.image (Quotient.mk _) = t := coe_injective ((coe_image ..).trans hσt)
          exact card_image_le.trans (hd σ hσ)) (by omega)))
    have hs' := (orderedTupleIso (G := PUnit.{1}) he M s).toLinearEquiv.toEquiv.subsingleton
    exact ((bijective_isotropyMap 𝒱 hB M s).comp (bijective_nerveOrbitMap (M := M) hreg
      (L := L) (fun _ h => h.1) s)).2.subsingleton
  obtain ⟨𝒬, a, rfl⟩ := exists_toCohomologyIn_eq a
  obtain ⟨p, hp⟩ := exists_isBorelProjection (α := MonoidHom.id G) (f := fun _ : X => PUnit.unit)
    (𝒱 := 𝒱) (𝒰 := 𝒬) (fun _ _ => rfl) fun V _ =>
      let ⟨U, hU, hx⟩ := 𝒬.exists_mem PUnit.unit
      ⟨U, hU, fun _ _ => hx⟩
  have hBL : borelNerve 𝒱 B ≤ cylinder G L :=
    (cylinder_nerveRel 𝒱 B).ge.trans (cylinder_mono (nerveRel_le_isotropyNerve 𝒱 B))
  have hrL' : Carries (Prod.map r (MonoidHom.id G)) (cylinder G L) (borelNerve 𝒰 B) := by
    rw [← cylinder_nerveRel]
    exact carries_cylinder hrL
  have hu : ∀ K : PreAbstractSimplicialComplex (𝒱.Vertex × G), Carries id K K := fun _ =>
    Carries.id_of_le le_rfl
  let y' := trivialMap M (MonoidHom.id G) (Prod.map r (MonoidHom.id G)) hr.map_borelVertex_smul
    (hr.carries subset_rfl) hrL' n y
  let a' := (nerveMap (A := Set.univ) (B := ∅) hp (Set.subset_univ _) (Set.empty_subset _)
    (CoeffHom.id (trivialCoeff G (fieldCoeff.{v, u} R))) k).hom a
  have hy : trivialMap M (MonoidHom.id G) id (fun _ _ => rfl) (hu _) (Carries.id_of_le hBL) n y' =
      (nerveMap hr subset_rfl subset_rfl (CoeffHom.id (trivialCoeff G M)) n).hom y :=
    trivialMap_comp _ _ _ _ _ _ _ _ _ rfl rfl n y
  have hL : CupSpans (borelNerve 𝒱 ∅) (cylinder G L) (cylinder G L) := Or.inr
  have e := tupleCohomologyCup_naturality (scalarPairing (trivialCoeff G M))
    (cupSpans_borelNerve 𝒱 (Set.subset_union_right : B ⊆ ∅ ∪ B)) (scalarPairing (trivialCoeff G M))
    hL (MonoidHom.id G) id (fun _ _ => rfl) (hu (borelNerve 𝒱 Set.univ)) (hu _)
    (Carries.id_of_le hBL) (Carries.id_of_le hBL) LinearMap.id (fun _ _ => rfl) LinearMap.id
    (fun _ _ => rfl) LinearMap.id (fun _ _ => rfl) (fun _ _ => rfl) h a' y'
  have ha := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (tupleCohomologyMap_id
    (ρ₁ := trivialCoeff G (fieldCoeff.{v, u} R)) (fun _ _ => rfl) (hu (borelNerve 𝒱 Set.univ))
    (hu (borelNerve 𝒱 ∅)) (fun _ _ => rfl) k)) a'
  have h0 : tupleCohomologyCup (scalarPairing (trivialCoeff G M)) hL h a' y' = 0 := hsub.elim _ _
  rw [act_apply]
  refine (congrArg₂ (fun a x => cup _ _ _ h a x) (cohomologyInMap_toCohomologyIn _ _ hp _ _ _ k a)
    (toCohomologyIn_nerveMap h𝒱 hr n y).symm).trans ((cup_toCohomologyIn _ _ h 𝒱 a' _).trans ?_)
  refine (congrArg _ ((congrArg₂ (fun a x => tupleCohomologyCup (scalarPairing (trivialCoeff G M))
    (cupSpans_borelNerve 𝒱 (Set.subset_union_right : B ⊆ ∅ ∪ B)) h a x) ha.symm hy.symm).trans
      (e.symm.trans ((congrArg _ h0).trans (map_zero _))))).trans (map_zero _)

end OrbitMap

end TopComb.CechBorel
