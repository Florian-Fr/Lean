module

public import KushkuleyBalanov.Chapter1.Section3
public import TopComb.TransformationGroups.CylinderData
public import TopComb.TransformationGroups.HomotopyDimension

/-!
# Chapter 3, §3.4. Adjoining a fixed set to a prescribed domain

Ingredients of Lemma 3.8 (pp. 62–70), which is not formalized as printed:
the gluing of a Weyl map over the translates of a fixed set, and an induction
over orbit types from assumed fixed-set extensions. The old closed
invariant domain A may include the cylinder ends and protected neighborhoods
of earlier zeros. Assume it already contains all points with isotropy strictly
larger than H. Then a Weyl-equivariant prescription on the fixed set determines
one extension over its saturation. On the new part, the orbits in every
invariant target trace correspond exactly to Weyl orbits on the fixed set.

For finite groups this step iterates by removing maximal remaining stabilizers.
The resulting cylinder extension theorem assumes relative Weyl maps with
finitely many new zeros (`HasFiniteTraceSteps`). Lean does not discharge this
hypothesis. It does not construct their local normal models, and conditions
(i)–(vi) of Lemma 3.8 are not stated.
-/

@[expose] public section

open Set MulAction TopComb Pointwise

namespace KushkuleyBalanov

variable {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]
  {A : Set X} {H K : Subgroup G}

/-- One enlargement of the prescribed domain in the orbit-type induction. -/
def stratumStage (A : Set X) (H : Subgroup G) : Set X :=
  A ∪ (univ : Set G) • (fixedSubMulAction H X : Set X)

/-- The enlarged domain is invariant. -/
theorem stratumStage_invariant (hi : ∀ g : G, ∀ x ∈ A, g • x ∈ A) (H : Subgroup G)
    (g : G) (x : X) (hx : x ∈ stratumStage A H) : g • x ∈ stratumStage A H := by
  rcases hx with h | ⟨a, _, z, hz, rfl⟩
  · exact Or.inl (hi g x h)
  · exact Or.inr ⟨g * a, mem_univ _, z, hz, mul_smul _ _ _⟩

/-- Off the prescribed set every point fixed by H has stabilizer exactly H. -/
theorem stabilizer_eq_of_outside_stage (hh : higherIsotropy X H ⊆ A)
    (x : fixedSubMulAction H X) (hx : (x : X) ∉ A) : stabilizer G (x : X) = H := by
  have he : H ≤ stabilizer G (x : X) := fun g hg => x.2 g hg
  exact (he.eq_of_not_lt fun h => hx (hh h)).symm

/-- A translate of a new fixed point can return to the fixed set only
through the normalizer, even if some old points also have free Weyl action. -/
theorem mem_normalizer_of_outside_stage (hi : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    (hh : higherIsotropy X H ⊆ A) {g : G} (x : fixedSubMulAction H X)
    (hx : (x : X) ∉ A) (hg : g • (x : X) ∈ fixedSubMulAction H X) :
    g ∈ Subgroup.normalizer (H : Set G) := by
  have hy : g • (x : X) ∉ A := fun h => hx (by simpa using hi g⁻¹ _ h)
  have he : stabilizer G (g • (x : X)) = H :=
    stabilizer_eq_of_outside_stage hh ⟨_, hg⟩ hy
  rw [Subgroup.mem_normalizer_iff]
  intro k
  conv_rhs => rw [← he, mem_stabilizer_smul_iff, stabilizer_eq_of_outside_stage hh x hx]
  simp [mul_assoc]

/-- Every newly assigned point has the type being adjoined. -/
theorem orbitTypeOf_stratumStage (hi : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    (hh : higherIsotropy X H ⊆ A) {x : X} (hx : x ∈ stratumStage A H) (ha : x ∉ A) :
    orbitTypeOf G x = OrbitType.mk H := by
  obtain ⟨g, _, y, hy, rfl⟩ := hx.resolve_left ha
  have hn : y ∉ A := fun h => ha (hi g y h)
  rw [orbitTypeOf_smul, orbitTypeOf, stabilizer_eq_of_outside_stage hh ⟨y, hy⟩ hn]

variable [TopologicalSpace X] [TopologicalSpace Y]

/-- The prescribed data agree with the extension everywhere on A and on
every translate of the fixed set, including the overlaps. -/
structure IsStratumExtension (f : C(A, Y))
    (u : C(fixedSubMulAction H X, fixedSubMulAction H Y))
    (F : C(stratumStage A H, Y)) : Prop where
  equivariant : ∀ (g : G) (x y : stratumStage A H), (y : X) = g • (x : X) → F y = g • F x
  old : ∀ (x : A) (y : stratumStage A H), (y : X) = x → F y = f x
  translate : ∀ (g : G) (x : fixedSubMulAction H X) (y : stratumStage A H),
    (y : X) = g • (x : X) → F y = g • (u x : Y)

variable {f : C(A, Y)} {u : C(fixedSubMulAction H X, fixedSubMulAction H Y)}
  {F : C(stratumStage A H, Y)}

/-- On the H-fixed set the extension restricts to the given Weyl map. -/
theorem IsStratumExtension.fixed (h : IsStratumExtension f u F)
    (x : fixedSubMulAction H X) (y : stratumStage A H) (hy : (y : X) = x) :
    F y = (u x : Y) := by
  simpa using h.translate 1 x y (hy.trans (one_smul G (x : X)).symm)

/-- The equations on the old domain and all translates determine the map. -/
theorem IsStratumExtension.unique (h : IsStratumExtension f u F)
    {F' : C(stratumStage A H, Y)} (h' : IsStratumExtension f u F') : F' = F := by
  refine ContinuousMap.ext fun y => ?_
  rcases y.2 with hy | ⟨g, _, x, hx, he⟩
  · exact (h'.old ⟨_, hy⟩ y rfl).trans (h.old ⟨_, hy⟩ y rfl).symm
  · exact (h'.translate g ⟨x, hx⟩ y he.symm).trans (h.translate g ⟨x, hx⟩ y he.symm).symm

section Glue

variable [Finite G] [T2Space X] [ContinuousConstSMul G X] [ContinuousConstSMul G Y]

/-- Finite actions preserve closedness when adjoining the saturation of a fixed set. -/
theorem isClosed_stratumStage (ha : IsClosed A) (H : Subgroup G) :
    IsClosed (stratumStage A H) := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : CompactSpace G := Finite.compactSpace
  have : ContinuousSMul G X :=
    ⟨continuous_prod_of_discrete_left.mpr fun g => continuous_const_smul g⟩
  exact ha.union (isClosed_univ_smul_of_compactSpace isClosed_fixedSubMulAction)

/-- **Gluing over translates**, an ingredient of Lemma 3.8. Agreement on the
old domain and Weyl equivariance suffice for a unique extension of a given
Weyl map over the translates of the fixed set. Constructing the Weyl map with
the conditions of Lemma 3.8 is not part of this statement. -/
theorem existsUnique_stratumExtension (ha : IsClosed A)
    (hi : ∀ g : G, ∀ x ∈ A, g • x ∈ A) (hh : higherIsotropy X H ⊆ A)
    (f : C(A, Y)) (hf : ∀ (g : G) (x y : A), (y : X) = g • (x : X) → f y = g • f x)
    (u : C(fixedSubMulAction H X, fixedSubMulAction H Y))
    (hu : ∀ (q : WeylGroup H) x, u (q • x) = q • u x)
    (he : ∀ (x : fixedSubMulAction H X) (y : A), (x : X) = y → (u x : Y) = f y) :
    ∃! F : C(stratumStage A H, Y), IsStratumExtension f u F := by
  classical
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : CompactSpace G := Finite.compactSpace
  have : ContinuousSMul G X :=
    ⟨continuous_prod_of_discrete_left.mpr fun g => continuous_const_smul g⟩
  have : ContinuousSMul G Y :=
    ⟨continuous_prod_of_discrete_left.mpr fun g => continuous_const_smul g⟩
  let D : Set X := fixedSubMulAction H X
  let S := (univ : Set G) • D
  let t : C(D, Y) := ⟨fun x => (u x : Y), continuous_subtype_val.comp u.continuous⟩
  have ht (g : G) (x : D) (hg : g • (x : X) ∈ D) : t ⟨_, hg⟩ = g • t x := by
    by_cases hx : (x : X) ∈ A
    · exact (he _ ⟨_, hi g _ hx⟩ rfl).trans ((hf g ⟨_, hx⟩ _ rfl).trans
        (congrArg (g • ·) (he x ⟨_, hx⟩ rfl).symm))
    let a : Subgroup.normalizer (H : Set G) := ⟨g, mem_normalizer_of_outside_stage hi hh x hx hg⟩
    exact congrArg Subtype.val (hu (a : WeylGroup H) x)
  have hc : IsClosed D := isClosed_fixedSubMulAction
  obtain ⟨T, ⟨hT, hD⟩, _⟩ := lemma_1_16 hc t ht
  have ht' (g : G) (x : fixedSubMulAction H X) (y : S) (hy : y.val = g • (x : X)) :
      T y = g • (u x : Y) := by
    let z : S := ⟨x, subset_saturation D x.2⟩
    exact (hT g z y hy).trans (congrArg (g • ·) (hD x z rfl))
  have hover (x : A) (y : S) (heq : x.val = y.val) : T y = f x := by
    obtain ⟨g, _, z, hz, hgz⟩ := y.2
    have hzA : z ∈ A := by
      have hx : g • z ∈ A := by
        rw [show g • z = (x : X) from hgz.trans heq.symm]
        exact x.2
      simpa using hi g⁻¹ _ hx
    exact (ht' g ⟨z, hz⟩ y hgz.symm).trans ((congrArg (g • ·) (he _ ⟨z, hzA⟩ rfl)).trans
      (hf g _ x (heq.trans hgz.symm)).symm)
  let W := stratumStage A H
  let L (y : W) := if h : (y : X) ∈ A then f ⟨y, h⟩ else T ⟨y, y.2.resolve_left h⟩
  have hA (y : W) (h : (y : X) ∈ A) : L y = f ⟨y, h⟩ := dite_eq_left h
  have hS (y : W) (h : (y : X) ∈ S) : L y = T ⟨y, h⟩ := by
    by_cases h' : (y : X) ∈ A
    · exact (hA y h').trans (hover _ _ rfl).symm
    exact dite_eq_right h'
  have hp {B : Set X} (v : C(B, Y)) (hv : ∀ y : W, ∀ h : (y : X) ∈ B, L y = v ⟨y, h⟩) :
      ContinuousOn L (Subtype.val ⁻¹' B) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (v.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
      fun y => y.2)).congr fun y => (hv _ y.2).symm
  have hL : Continuous L := by
    have h := (hp f hA).union_of_isClosed (hp T hS) (ha.preimage continuous_subtype_val)
      ((isClosed_univ_smul_of_compactSpace hc).preimage continuous_subtype_val)
    rw [← preimage_union] at h
    change ContinuousOn L (Subtype.val ⁻¹' W) at h
    rwa [Subtype.coe_preimage_self, continuousOn_univ] at h
  let F : C(W, Y) := ⟨L, hL⟩
  have h : IsStratumExtension f u F := by
    constructor
    · intro g x y hy
      rcases x.2 with hx | hx
      · have hv : (y : X) ∈ A := hy.symm ▸ hi g _ hx
        exact (hA y hv).trans ((hf g _ _ hy).trans (congrArg (g • ·) (hA x hx).symm))
      · have hv : (y : X) ∈ S := hy.symm ▸ (saturation G D).smul_mem g hx
        exact (hS y hv).trans ((hT g _ _ hy).trans (congrArg (g • ·) (hS x hx).symm))
    · intro x y hy
      exact (hA y (hy.symm ▸ x.2)).trans (congrArg f (Subtype.ext hy))
    · intro g x y hy
      exact (hS y ⟨g, mem_univ _, x, x.2, hy.symm⟩).trans (ht' g x _ hy)
  exact ⟨F, h, fun _ => h.unique⟩

end Glue

section Traces

/-- The trace of a target subset, viewed in the ambient source. -/
def partialMapTrace (f : C(A, Y)) (Z : Set Y) : Set X := Subtype.val '' (f ⁻¹' Z)

/-- The part of the trace contributed by the Weyl map outside the prescribed domain. -/
def newFixedTrace (A : Set X) (u : C(fixedSubMulAction H X, fixedSubMulAction H Y))
    (Z : Set Y) : Set (fixedSubMulAction H X) :=
  {x | (x : X) ∉ A ∧ (u x : Y) ∈ Z}

/-- On the old domain every trace is unchanged. -/
theorem IsStratumExtension.trace_inter_old (h : IsStratumExtension f u F) (Z : Set Y) :
    partialMapTrace F Z ∩ A = partialMapTrace f Z := by
  ext x
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hx⟩
    refine ⟨⟨_, hx⟩, ?_, rfl⟩
    rw [mem_preimage, ← h.old _ y rfl]
    exact hy
  · rintro ⟨a, ha, rfl⟩
    refine ⟨⟨⟨a, Or.inl a.2⟩, ?_, rfl⟩, a.2⟩
    rw [mem_preimage, h.old a _ rfl]
    exact ha

variable (hi : ∀ g : G, ∀ x ∈ A, g • x ∈ A) {Z : Set Y}
  (hz : ∀ g : G, ∀ y ∈ Z, g • y ∈ Z)

include hi hz in
/-- The new trace on the enlarged domain is precisely the saturation of the new
trace on the fixed set. This works for any invariant target set, including zero. -/
theorem IsStratumExtension.trace_sdiff_old (h : IsStratumExtension f u F) :
    partialMapTrace F Z \ A =
      (univ : Set G) • (Subtype.val '' newFixedTrace A u Z : Set X) := by
  ext x
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hn⟩
    obtain ⟨g, _, t, ht, hgy⟩ := y.2.resolve_left hn
    let z : fixedSubMulAction H X := ⟨t, ht⟩
    refine ⟨g, mem_univ _, t, ⟨z, ⟨?_, ?_⟩, rfl⟩, hgy⟩
    · exact fun ha => hn (hgy ▸ hi g t ha)
    · have hv := hz g⁻¹ (F y) hy
      rwa [h.translate g z y hgy.symm, inv_smul_smul] at hv
  · rintro ⟨g, _, _, ⟨z, hz', rfl⟩, rfl⟩
    let y : stratumStage A H := ⟨g • (z : X), Or.inr ⟨g, mem_univ _, z, z.2, rfl⟩⟩
    refine ⟨⟨y, ?_, rfl⟩, fun ha => hz'.1 (by simpa using hi g⁻¹ _ ha)⟩
    rw [mem_preimage, h.translate g z y rfl]
    exact hz g _ hz'.2

/-- A target with a fixed origin gives a disjoint decomposition of the full
zero set into old zeros and the translates of new fixed zeros. -/
theorem IsStratumExtension.zeroSet_eq [Zero Y] (h : IsStratumExtension f u F)
    (hA : ∀ g : G, ∀ x ∈ A, g • x ∈ A) (h0 : ∀ g : G, g • (0 : Y) = 0) :
    partialMapTrace F {0} = partialMapTrace f {0} ∪
      (univ : Set G) • (Subtype.val '' newFixedTrace A u {0} : Set X) := by
  have hz : ∀ g : G, ∀ y ∈ ({0} : Set Y), g • y ∈ ({0} : Set Y) := by
    rintro g _ rfl
    exact h0 g
  rw [← h.trace_inter_old, ← h.trace_sdiff_old hA hz, inter_union_sdiff]

/-- Inclusion of fixed points induces a map from Weyl orbits to ambient orbits. -/
def fixedOrbitInclusion (H : Subgroup G) (X : Type*) [MulAction G X] :
    orbitRel.Quotient (WeylGroup H) (fixedSubMulAction H X) → orbitRel.Quotient G X :=
  Quotient.map Subtype.val fun {x y} h => by
    obtain ⟨q, hq⟩ := orbitRel_apply.mp h
    induction q using QuotientGroup.induction_on with
    | H a => exact orbitRel_apply.mpr ⟨a.val, congrArg Subtype.val hq⟩

include hi hz in
/-- Each new G-orbit meeting an invariant target trace is counted exactly once
by the Weyl orbits in the fixed trace. Old orbits have been excluded on both sides. -/
theorem IsStratumExtension.bijOn_newTrace (h : IsStratumExtension f u F)
    (hh : higherIsotropy X H ⊆ A) :
    BijOn (fixedOrbitInclusion H X)
      (Quotient.mk (orbitRel (WeylGroup H) _) '' newFixedTrace A u Z)
      (Quotient.mk (orbitRel G X) '' (partialMapTrace F Z \ A)) := by
  rw [h.trace_sdiff_old hi hz]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, subset_saturation _ ⟨x, hx, rfl⟩, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he
    have he' : Quotient.mk (orbitRel G X) (x : X) = Quotient.mk (orbitRel G X) (y : X) := he
    obtain ⟨g, hg⟩ := orbitRel_apply.mp (Quotient.exact he')
    change g • (y : X) = (x : X) at hg
    have hm : g • (y : X) ∈ fixedSubMulAction H X := by rw [hg]; exact x.2
    let a : Subgroup.normalizer (H : Set G) := ⟨g, mem_normalizer_of_outside_stage hi hh y hy.1 hm⟩
    exact Quotient.sound (orbitRel_apply.mpr ⟨(a : WeylGroup H), Subtype.ext hg⟩)
  · rintro _ ⟨_, ⟨g, _, _, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    refine ⟨_, ⟨x, hx, rfl⟩, ?_⟩
    exact (Quotient.sound (s := orbitRel G X) (orbitRel_apply.mpr ⟨g, rfl⟩)).symm

include hi hz in
/-- In particular, finitely many new fixed points contribute a finite trace. -/
theorem IsStratumExtension.finite_newTrace [Finite G] (h : IsStratumExtension f u F)
    (ht : (newFixedTrace A u Z).Finite) : (partialMapTrace F Z \ A).Finite := by
  rw [h.trace_sdiff_old hi hz]
  exact finite_univ.smul (ht.image _)

include hi hz in
/-- Adjoining an orbit type adds exactly the number of new Weyl orbits to the
total trace orbit count. In particular this counts zeros when the origin is fixed. -/
theorem IsStratumExtension.ncard_orbits [Finite G] (h : IsStratumExtension f u F)
    (hh : higherIsotropy X H ⊆ A) (hf : (partialMapTrace f Z).Finite)
    (hu : (newFixedTrace A u Z).Finite) :
    (Quotient.mk (orbitRel G X) '' partialMapTrace F Z).ncard =
      (Quotient.mk (orbitRel G X) '' partialMapTrace f Z).ncard +
      (Quotient.mk (orbitRel (WeylGroup H) _) '' newFixedTrace A u Z).ncard := by
  have hd : Disjoint (Quotient.mk (orbitRel G X) '' partialMapTrace f Z)
      (Quotient.mk (orbitRel G X) '' (partialMapTrace F Z \ A)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨x, _, rfl⟩, rfl⟩ ⟨y, hy, he⟩
    obtain ⟨g, hg⟩ := orbitRel_apply.mp (Quotient.exact he)
    exact hy.2 (hg ▸ hi g _ x.2)
  have he : partialMapTrace F Z = partialMapTrace f Z ∪ (partialMapTrace F Z \ A) := by
    rw [← h.trace_inter_old, inter_union_sdiff]
  rw [he, image_union, ncard_union_eq hd (hf.image _) ((h.finite_newTrace hi hz hu).image _),
    (h.bijOn_newTrace hi hz hh).ncard_eq]

end Traces

section Consecutive

omit [TopologicalSpace X] in
/-- Two distinct types ready to be adjoined have no overlap outside the
prescribed set. No further compatibility of their Weyl maps is required. -/
theorem stratumStage_inter_eq (hi : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    (hh : higherIsotropy X H ⊆ A) (hk : higherIsotropy X K ⊆ A)
    (hne : OrbitType.mk H ≠ OrbitType.mk K) :
    stratumStage A H ∩ stratumStage A K = A := by
  refine Subset.antisymm (fun x hx => ?_) (fun x hx => ⟨Or.inl hx, Or.inl hx⟩)
  by_contra ha
  exact hne ((orbitTypeOf_stratumStage hi hh hx.1 ha).symm.trans
    (orbitTypeOf_stratumStage hi hk hx.2 ha))

variable {v : C(fixedSubMulAction K X, fixedSubMulAction K Y)}

/-- A second Weyl prescription agreeing with the original map automatically
extends the first stage when the two new orbit types are distinct. -/
theorem IsStratumExtension.existsUnique_next [Finite G] [T2Space X]
    [ContinuousConstSMul G X] [ContinuousConstSMul G Y] (h : IsStratumExtension f u F)
    (ha : IsClosed A) (hi : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    (hh : higherIsotropy X H ⊆ A) (hk : higherIsotropy X K ⊆ A)
    (hne : OrbitType.mk H ≠ OrbitType.mk K)
    (hv : ∀ (q : WeylGroup K) x, v (q • x) = q • v x)
    (he : ∀ (x : fixedSubMulAction K X) (y : A), (x : X) = y → (v x : Y) = f y) :
    ∃! L : C(stratumStage (stratumStage A H) K, Y), IsStratumExtension F v L := by
  refine existsUnique_stratumExtension (isClosed_stratumStage ha H) (stratumStage_invariant hi H)
    (hk.trans subset_union_left) F h.equivariant v hv ?_
  intro x y hxy
  have hy : (y : X) ∈ stratumStage A K := by
    rw [← hxy]
    exact Or.inr (subset_saturation _ x.2)
  have ha' := (stratumStage_inter_eq hi hh hk hne).subset ⟨y.2, hy⟩
  exact (he x ⟨y, ha'⟩ hxy).trans (h.old _ y rfl).symm

/-- Adjoining two compatible prescriptions in either order gives identical values. -/
theorem IsStratumExtension.comm {F' : C(stratumStage A K, Y)}
    {L : C(stratumStage (stratumStage A H) K, Y)}
    {L' : C(stratumStage (stratumStage A K) H, Y)}
    (h : IsStratumExtension f u F) (h' : IsStratumExtension f v F')
    (hl : IsStratumExtension F v L) (hl' : IsStratumExtension F' u L')
    (x : stratumStage (stratumStage A H) K) (y : stratumStage (stratumStage A K) H)
    (he : (x : X) = y) : L x = L' y := by
  rcases x.2 with hx | ⟨g, _, z, hz, hgz⟩
  · rw [hl.old ⟨x, hx⟩ x rfl]
    rcases hx with ha | ⟨g, _, z, hz, hgz⟩
    · rw [h.old ⟨x, ha⟩ _ rfl, hl'.old ⟨x, Or.inl ha⟩ y he.symm, h'.old ⟨x, ha⟩ _ rfl]
    · exact (h.translate g ⟨z, hz⟩ _ hgz.symm).trans
        (hl'.translate g ⟨z, hz⟩ y (hgz.trans he).symm).symm
  · rw [hl'.old ⟨x, Or.inr ⟨g, mem_univ _, z, hz, hgz⟩⟩ y he.symm]
    exact (hl.translate g ⟨z, hz⟩ x hgz.symm).trans (h'.translate g ⟨z, hz⟩ _ hgz.symm).symm

end Consecutive

section Induction

/-- Domains reached from the prescribed set by adjoining maximal remaining
types. Local extension hypotheses need only apply on these domains. -/
inductive StratumStageFrom (G : Type*) [Group G] [MulAction G X] (A : Set X) : Set X → Prop
  | initial : StratumStageFrom G A A
  | next {D : Set X} (H : Subgroup G) (hd : StratumStageFrom G A D)
      (hm : H ∈ stabilizer G '' Dᶜ) (hh : higherIsotropy X H ⊆ D) :
      StratumStageFrom G A (stratumStage D H)

/-- A relative Weyl map at a maximal remaining stabilizer must preserve
the invariant P of the partial map. Only maps satisfying P enter this
condition. The equations on the overlaps ensure that the prescribed
extension exists uniquely for continuous finite group actions. -/
def HasStratumSteps (G : Type*) [Group G] [MulAction G X] [MulAction G Y]
    (f : C(A, Y)) (P : ∀ D : Set X, C(D, Y) → Prop) : Prop :=
  ∀ (D : Set X), StratumStageFrom G A D → A ⊆ D → IsClosed D → (∀ g : G, ∀ x ∈ D, g • x ∈ D) →
  ∀ d : C(D, Y), (∀ (g : G) (x y : D), (y : X) = g • (x : X) → d y = g • d x) →
    (∀ (x : A) (y : D), (y : X) = x → d y = f x) → P D d →
  ∀ H : Subgroup G, H ∈ stabilizer G '' Dᶜ → higherIsotropy X H ⊆ D →
  ∃ u : C(fixedSubMulAction H X, fixedSubMulAction H Y),
    (∀ (q : WeylGroup H) x, u (q • x) = q • u x) ∧
    (∀ (x : fixedSubMulAction H X) (y : D), (x : X) = y → (u x : Y) = d y) ∧
    ∀ L : C(stratumStage D H, Y), IsStratumExtension d u L → P (stratumStage D H) L

/-- The input required at one step of the finite orbit-type induction. Given
an intermediate map with finitely many new points in the target trace, supply
a relative Weyl map on a maximal remaining stabilizer's fixed set. The initial
prescription may itself have an infinite trace. -/
def HasFiniteTraceSteps (G : Type*) [Group G] [MulAction G X] [MulAction G Y]
    (f : C(A, Y)) (Z : Set Y) : Prop :=
  ∀ (D : Set X), StratumStageFrom G A D → A ⊆ D → IsClosed D → (∀ g : G, ∀ x ∈ D, g • x ∈ D) →
  ∀ d : C(D, Y), (∀ (g : G) (x y : D), (y : X) = g • (x : X) → d y = g • d x) →
    (∀ (x : A) (y : D), (y : X) = x → d y = f x) → (partialMapTrace d Z \ A).Finite →
  ∀ H : Subgroup G, H ∈ stabilizer G '' Dᶜ → higherIsotropy X H ⊆ D →
  ∃ u : C(fixedSubMulAction H X, fixedSubMulAction H Y),
    (∀ (q : WeylGroup H) x, u (q • x) = q • u x) ∧
    (∀ (x : fixedSubMulAction H X) (y : D), (x : X) = y → (u x : Y) = d y) ∧
    (newFixedTrace D u Z).Finite

variable [Finite G] [T2Space X] [ContinuousConstSMul G X] [ContinuousConstSMul G Y]

/-- **Orbit-type induction with a stage invariant**, an ingredient of Lemma 3.8.
The step data are assumed (`HasStratumSteps`): given an initial prescription satisfying
P and relative Weyl maps preserving P at each stage, extend equivariantly over the entire
space while retaining P. The number of remaining stabilizers decreases at each step. -/
theorem exists_extension_of_stratumSteps (ha : IsClosed A)
    (hi : ∀ g : G, ∀ x ∈ A, g • x ∈ A) (f : C(A, Y))
    (hf : ∀ (g : G) (x y : A), (y : X) = g • (x : X) → f y = g • f x)
    {P : ∀ D : Set X, C(D, Y) → Prop} (hp : P A f) (hs : HasStratumSteps G f P) :
    ∃ F : C(X, Y), (∀ (g : G) x, F (g • x) = g • F x) ∧ (∀ x : A, F x = f x) ∧
      P univ (F.restrict univ) := by
  classical
  suffices ∀ (n : ℕ) (D : Set X), (stabilizer G '' Dᶜ).ncard ≤ n → A ⊆ D →
      StratumStageFrom G A D → IsClosed D → (∀ g : G, ∀ x ∈ D, g • x ∈ D) →
      ∀ d : C(D, Y), (∀ (g : G) (x y : D), (y : X) = g • (x : X) → d y = g • d x) →
        (∀ (x : A) (y : D), (y : X) = x → d y = f x) → P D d →
      ∃ F : C(X, Y), (∀ (g : G) x, F (g • x) = g • F x) ∧ (∀ x : A, F x = f x) ∧
        P univ (F.restrict univ) by
    exact this _ A le_rfl Subset.rfl .initial ha hi f hf
      (fun _ _ he => congrArg f (Subtype.ext he)) hp
  intro n
  induction n using Nat.strong_induction_on with | ind n ih =>
  intro D hn had hstage hd hdi d he hf' ht
  by_cases hne : Dᶜ.Nonempty
  · obtain ⟨H, hH, hm⟩ := (Set.toFinite (stabilizer G '' Dᶜ)).exists_maximal (hne.image _)
    have hh : higherIsotropy X H ⊆ D := by
      intro x hx
      change H < stabilizer G x at hx
      by_contra hx'
      exact hx.not_ge (hm ⟨x, hx', rfl⟩ hx.le)
    obtain ⟨u, hu, hu', ht'⟩ := hs D hstage had hd hdi d he hf' ht H hH hh
    obtain ⟨L, hl, _⟩ := existsUnique_stratumExtension hd hdi hh d he u hu hu'
    have hlt : stabilizer G '' (stratumStage D H)ᶜ ⊂ stabilizer G '' Dᶜ := by
      refine ⟨image_mono (compl_subset_compl.mpr subset_union_left), fun h => ?_⟩
      obtain ⟨x, hx, hxe⟩ := h hH
      refine hx (Or.inr (subset_saturation _ ?_))
      intro g hg
      exact mem_stabilizer_iff.mp (hxe.symm ▸ hg)
    exact ih _ (lt_of_lt_of_le (ncard_lt_ncard hlt) hn) (stratumStage D H) le_rfl
      (had.trans subset_union_left) (.next H hstage hH hh) (isClosed_stratumStage hd H)
      (stratumStage_invariant hdi H)
      L hl.equivariant (fun x y hy => (hl.old ⟨x, had x.2⟩ y hy).trans (hf' x _ rfl))
      (ht' L hl)
  · have hd' : D = univ := eq_univ_of_forall fun x =>
      Classical.byContradiction fun hx => hne ⟨x, hx⟩
    subst D
    let F : C(X, Y) :=
      ⟨fun x => d ⟨x, trivial⟩, d.continuous.comp (continuous_id.subtype_mk fun _ => trivial)⟩
    have heq : F.restrict univ = d := by ext x; rfl
    exact ⟨F, fun g x => he g ⟨x, trivial⟩ ⟨_, trivial⟩ rfl,
      fun x => hf' x ⟨x, trivial⟩ rfl, heq.symm ▸ ht⟩

/-- **Finite orbit-type induction from assumed fixed-set extensions**, an
ingredient of Lemma 3.8. The step data are assumed (`HasFiniteTraceSteps`):
a fixed-slice prescription with finitely many new points in the trace at every
maximal remaining type, for every admissible intermediate map. These yield one
global equivariant map. Outside the initial data only finitely many points hit the
invariant target subset. The proof terminates by removing stabilizers. -/
theorem exists_extension_of_finiteTraceSteps (ha : IsClosed A)
    (hi : ∀ g : G, ∀ x ∈ A, g • x ∈ A) (f : C(A, Y))
    (hf : ∀ (g : G) (x y : A), (y : X) = g • (x : X) → f y = g • f x)
    {Z : Set Y} (hz : ∀ g : G, ∀ y ∈ Z, g • y ∈ Z) (hs : HasFiniteTraceSteps G f Z) :
    ∃ F : C(X, Y), (∀ (g : G) x, F (g • x) = g • F x) ∧ (∀ x : A, F x = f x) ∧
      (F ⁻¹' Z \ A).Finite := by
  let P (D : Set X) (d : C(D, Y)) := (partialMapTrace d Z \ A).Finite
  have hp : P A f := finite_empty.subset fun _ ⟨⟨x, _, he⟩, h⟩ => (h (he ▸ x.2)).elim
  have hstep : HasStratumSteps G f P := by
    intro D hstage had hd hdi d he hf' ht H hH hh
    obtain ⟨u, hu, hu', ht'⟩ := hs D hstage had hd hdi d he hf' ht H hH hh
    refine ⟨u, hu, hu', fun L hl => ?_⟩
    refine (ht.union (hl.finite_newTrace hdi hz ht')).subset ?_
    rintro x ⟨hx, ha'⟩
    by_cases hx' : x ∈ D
    · exact Or.inl ⟨(hl.trace_inter_old Z).subset ⟨hx, hx'⟩, ha'⟩
    · exact Or.inr ⟨hx, hx'⟩
  obtain ⟨F, hF, hpres, hfin⟩ := exists_extension_of_stratumSteps ha hi f hf hp hstep
  exact ⟨F, hF, hpres, hfin.subset fun x hx => ⟨⟨⟨x, trivial⟩, hx.1, rfl⟩, hx.2⟩⟩

end Induction

section Cylinder

open unitInterval

attribute [local instance] homotopyAction

omit [TopologicalSpace X] in
/-- Adjoining a fixed cylinder with both ends prescribed is the same as
adjoining the fixed set in the base and then taking the prescribed cylinder. -/
theorem stratumStage_cylinderDataSet (A : Set X) (H : Subgroup G) :
    stratumStage (cylinderDataSet A) H = cylinderDataSet (stratumStage A H) := by
  ext ⟨x, t⟩
  constructor
  · rintro (h | ⟨g, _, ⟨y, s⟩, hy, he⟩)
    · exact h.imp Or.inl id
    · exact Or.inl (Or.inr ⟨g, mem_univ _, y, fun k hk => congrArg Prod.fst (hy k hk),
        congrArg Prod.fst he⟩)
  · rintro ((h | ⟨g, _, y, hy, he⟩) | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨g, mem_univ _, (y, t), fun k hk => Prod.ext (hy k hk) rfl,
        Prod.ext he rfl⟩
    · exact Or.inl (Or.inr h)

omit [TopologicalSpace X] in
/-- At every step started on prescribed cylinder data, the intermediate
domain still consists of both ends and a cylinder on an intermediate base. -/
theorem StratumStageFrom.cylinder {D : Set (X × I)}
    (h : StratumStageFrom G (cylinderDataSet A) D) :
    ∃ B : Set X, StratumStageFrom G A B ∧ D = cylinderDataSet B := by
  induction h with
  | initial => exact ⟨A, .initial, rfl⟩
  | next H _ hm hh ih =>
    obtain ⟨B, hb, rfl⟩ := ih
    refine ⟨stratumStage B H, .next H hb ?_ ?_, stratumStage_cylinderDataSet B H⟩
    · obtain ⟨p, hp, he⟩ := hm
      exact ⟨p.1, fun h' => hp (Or.inl h'), (stabilizer_homotopyAction G p).symm.trans he⟩
    · intro x hx
      let t : I := ⟨1 / 2, by constructor <;> norm_num⟩
      have ht : ¬(t = 0 ∨ t = 1) := by
        rintro (h | h) <;> have := congrArg Subtype.val h <;> norm_num [t] at this
      refine (hh (show (x, t) ∈ higherIsotropy (X × I) H from ?_)).resolve_right ht
      change H < stabilizer G (x, t)
      rw [stabilizer_homotopyAction]
      exact hx

variable [Finite G] [T2Space X] [ContinuousConstSMul G X] [ContinuousConstSMul G Y] [Zero Y]

/-- **Finite zeros on the cylinder from assumed relative Weyl maps**,
conditional on `HasFiniteTraceSteps`. This is not Lemma 3.8 as printed.
Start with nonzero equivariant data on both ends and a nonvanishing homotopy
on the prescribed subspace. The remaining input, assumed and not discharged,
is a fixed-slice extension with finitely many new zeros at each maximal type.
All zeros of the extension lie in the open cylinder off A. -/
theorem lemma_3_8_cylinder_of_finiteTraceSteps (ha : IsClosed A)
    (hi : ∀ g : G, ∀ x ∈ A, g • x ∈ A) (h0 : ∀ g : G, g • (0 : Y) = 0)
    (φ ψ : C(X, Y)) (hφ : ∀ (g : G) x, φ (g • x) = g • φ x)
    (hψ : ∀ (g : G) x, ψ (g • x) = g • ψ x)
    (hφ₀ : ∀ x, φ x ≠ 0) (hψ₀ : ∀ x, ψ x ≠ 0)
    (v : C(A × I, Y))
    (hv : ∀ (g : G) (a : A) t, v (⟨g • a.val, hi g a a.2⟩, t) = g • v (a, t))
    (hv₀ : ∀ a : A, v (a, 0) = φ a) (hv₁ : ∀ a : A, v (a, 1) = ψ a)
    (hvz : ∀ p, v p ≠ 0)
    (hs : ∀ f : C(cylinderDataSet A, Y),
      (∀ (g : G) (p : cylinderDataSet A),
        f ⟨(g • p.val.1, p.val.2), cylinderDataSet_invariant hi g p p.2⟩ = g • f p) →
      (∀ x : X, f ⟨(x, 0), Or.inr (Or.inl rfl)⟩ = φ x) →
      (∀ x : X, f ⟨(x, 1), Or.inr (Or.inr rfl)⟩ = ψ x) →
      (∀ (a : A) t, f ⟨(a.val, t), Or.inl a.2⟩ = v (a, t)) → HasFiniteTraceSteps G f {0}) :
    ∃ F : C(X × I, Y), (∀ (g : G) x t, F (g • x, t) = g • F (x, t)) ∧
      (∀ x, F (x, 0) = φ x) ∧ (∀ x, F (x, 1) = ψ x) ∧
      (∀ (a : A) t, F (a.val, t) = v (a, t)) ∧
      (F ⁻¹' {0}).Finite ∧ Disjoint (F ⁻¹' {0}) (cylinderDataSet A) := by
  have : ContinuousConstSMul G (X × I) :=
    ⟨fun g => ((continuous_const_smul g).comp continuous_fst).prodMk continuous_snd⟩
  obtain ⟨f, hf, hf₀, hf₁, hfv⟩ := exists_cylinder_data ha hi φ ψ hφ hψ v hv hv₀ hv₁
  have hz : ∀ g : G, ∀ y ∈ ({0} : Set Y), g • y ∈ ({0} : Set Y) := by
    rintro g _ rfl
    exact h0 g
  have he (g : G) (p q : cylinderDataSet A) (hq : q.val = g • p.val) :
      f q = g • f p := (congrArg f (Subtype.ext hq)).trans (hf g p)
  obtain ⟨F, hF, hpres, hfin⟩ := exists_extension_of_finiteTraceSteps
    (isClosed_cylinderDataSet ha) (cylinderDataSet_invariant hi) f he hz (hs f hf hf₀ hf₁ hfv)
  have h₀ (x : X) : F (x, 0) = φ x :=
    (hpres ⟨(x, 0), Or.inr (Or.inl rfl)⟩).trans (hf₀ x)
  have h₁ (x : X) : F (x, 1) = ψ x :=
    (hpres ⟨(x, 1), Or.inr (Or.inr rfl)⟩).trans (hf₁ x)
  have hside (a : A) (t : I) : F (a.val, t) = v (a, t) :=
    (hpres ⟨(a.val, t), Or.inl a.2⟩).trans (hfv a t)
  have hd : Disjoint (F ⁻¹' {0}) (cylinderDataSet A) := by
    rw [Set.disjoint_left]
    rintro ⟨x, t⟩ hx ht
    change F (x, t) = 0 at hx
    change x ∈ A ∨ t = 0 ∨ t = 1 at ht
    rcases ht with h | rfl | rfl
    · exact hvz _ ((hside ⟨x, h⟩ t).symm.trans hx)
    · exact hφ₀ x ((h₀ x).symm.trans hx)
    · exact hψ₀ x ((h₁ x).symm.trans hx)
  exact ⟨F, fun g x t => hF g (x, t), h₀, h₁, hside,
    hfin.subset fun _ hx => ⟨hx, Set.disjoint_left.mp hd hx⟩, hd⟩

end Cylinder

end KushkuleyBalanov
