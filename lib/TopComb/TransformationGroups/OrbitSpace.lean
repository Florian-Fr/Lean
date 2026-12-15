module

public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Compactness.LocallyCompact
public import TauCeti.Topology.Algebra.ProperAction.Basic

/-!
# Actions of compact groups and their orbit spaces

Results of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Chapter I, Sections 1 and 3, for an action of a topological group `G` on a space `X`; the orbit
space is `MulAction.orbitRel.Quotient G X` with the quotient topology and `π` is
`Quotient.mk (MulAction.orbitRel G X)`.

* `actionKernel G X` is the kernel of the action, a closed normal subgroup for Hausdorff `X`,
  and `quotientActionKernelMulAction` is the induced effective continuous action of
  `G ⧸ actionKernel G X` (Proposition I.1.1 of the book).
* `isClosedMap_smul_of_compactSpace`: the action map `G × X → X` of a compact group is closed
  (Theorem I.1.2); `isClosed_univ_smul_of_compactSpace` gives closed saturations (Corollary
  I.1.3).
* For compact `G` and Hausdorff `X`: the orbit space is Hausdorff, `π` is closed and proper, and
  `X` is compact, or locally compact, exactly when the orbit space is (Theorem I.3.1).
* `exists_continuous_section_of_isClosed`, `isClosed_range_of_section`: closed sets meeting
  every orbit once are the images of continuous sections of `π` (Proposition I.3.2).
* `existsUnique_equivariant_extension_of_isClosed`,
  `existsUnique_equivariant_extension_of_section`:
  extension of maps from a closed set to its saturation and from a cross section (Theorem I.3.3,
  Corollary I.3.4).
-/

@[expose] public section

open Set Filter Topology MulAction Pointwise

namespace TopComb

variable (G X : Type*) [Group G] [MulAction G X]

/-- The kernel of an action: the elements of `G` fixing every point of `X`. -/
def actionKernel : Subgroup G := (MulAction.toPermHom G X).ker

variable {G X}

theorem mem_actionKernel_iff {g : G} : g ∈ actionKernel G X ↔ ∀ x : X, g • x = x := by
  simp [actionKernel, MonoidHom.mem_ker, Equiv.ext_iff]

instance : (actionKernel G X).Normal := MonoidHom.normal_ker _

/-- The kernel of a continuous action on a Hausdorff space is closed. -/
theorem isClosed_actionKernel [TopologicalSpace G] [TopologicalSpace X] [T2Space X]
    [ContinuousSMul G X] : IsClosed (actionKernel G X : Set G) := by
  have : (actionKernel G X : Set G) = ⋂ x : X, {g : G | g • x = x} := by
    ext g; simp [mem_actionKernel_iff]
  rw [this]
  exact isClosed_iInter fun x => isClosed_eq (by fun_prop) continuous_const

variable (G X) in
/-- The action of `G ⧸ ker` induced by an action of `G`, through the injective homomorphism
`G ⧸ ker → Equiv.Perm X`. It is a definition rather than an instance. -/
@[instance_reducible]
def quotientActionKernelMulAction : MulAction (G ⧸ actionKernel G X) X :=
  MulAction.compHom X (QuotientGroup.kerLift (MulAction.toPermHom G X))

theorem quotientActionKernel_smul_mk (g : G) (x : X) :
    letI := quotientActionKernelMulAction G X
    ((g : G ⧸ actionKernel G X) • x) = g • x :=
  rfl

/-- The induced action of `G ⧸ ker` is effective. -/
theorem faithfulSMul_quotientActionKernel :
    letI := quotientActionKernelMulAction G X
    FaithfulSMul (G ⧸ actionKernel G X) X := by
  let := quotientActionKernelMulAction G X
  refine ⟨fun {q₁ q₂} h => QuotientGroup.kerLift_injective (MulAction.toPermHom G X) ?_⟩
  ext x
  exact h x

/-- The induced action of `G ⧸ ker` is continuous (Proposition I.1.1 of Bredon, *Introduction to
Compact Transformation Groups*): `G × X → G ⧸ ker × X` is an open quotient map. -/
theorem continuousSMul_quotientActionKernel [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [ContinuousSMul G X] :
    letI := quotientActionKernelMulAction G X
    ContinuousSMul (G ⧸ actionKernel G X) X := by
  let := quotientActionKernelMulAction G X
  refine ⟨?_⟩
  have hq : IsQuotientMap (Prod.map (QuotientGroup.mk : G → G ⧸ actionKernel G X) (id : X → X)) :=
    (QuotientGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).isQuotientMap
  exact hq.continuous_iff.2 (continuous_smul (M := G) (X := X) :)

/-- The saturation of `A` is the preimage of its image in the orbit space. -/
theorem preimage_image_orbitRel_mk (A : Set X) :
    Quotient.mk (orbitRel G X) ⁻¹' (Quotient.mk (orbitRel G X) '' A) = (univ : Set G) • A := by
  rw [show Quotient.mk (orbitRel G X) = @Quotient.mk' _ (orbitRel G X) from rfl,
    MulAction.quotient_preimage_image_eq_union_mul (G := G) A]
  ext x
  simp [Set.mem_smul, Set.mem_smul_set]

section Compact

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [ContinuousSMul G X]

/-- The action map of a compact group is closed (Theorem I.1.2 of Bredon, *Introduction to
Compact Transformation Groups*): it is the shear homeomorphism `(g, x) ↦ (g, g • x)` followed by
the projection `G × X → X`, which is closed because `G` is compact. -/
theorem isClosedMap_smul_of_compactSpace [CompactSpace G] :
    IsClosedMap fun p : G × X => p.1 • p.2 := by
  let e : G × X ≃ₜ G × X :=
    { toFun := fun p => (p.1, p.1 • p.2)
      invFun := fun p => (p.1, p.1⁻¹ • p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact (isClosedMap_snd_of_compactSpace (X := G) (Y := X)).comp e.isClosedMap

/-- The saturation `G(A)` of a closed set `A` under a compact group is closed (Corollary I.1.3 of
Bredon, *Introduction to Compact Transformation Groups*). -/
theorem isClosed_univ_smul_of_compactSpace [CompactSpace G] {A : Set X} (hA : IsClosed A) :
    IsClosed ((univ : Set G) • A) := by
  have : (univ : Set G) • A = (fun p : G × X => p.1 • p.2) '' (univ ×ˢ A) := by
    rw [← image2_smul, image_prod]
  rw [this]
  exact isClosedMap_smul_of_compactSpace _ (isClosed_univ.prod hA)

/-- For a compact group the orbit projection is closed (Theorem I.3.1(2) of Bredon,
*Introduction to Compact Transformation Groups*). -/
theorem isClosedMap_orbitRel_mk [CompactSpace G] :
    IsClosedMap (Quotient.mk (orbitRel G X)) := fun A hA => by
  rw [← isQuotientMap_quotient_mk'.isClosed_preimage]
  rw [show @Quotient.mk' _ (orbitRel G X) = Quotient.mk (orbitRel G X) from rfl,
    preimage_image_orbitRel_mk]
  exact isClosed_univ_smul_of_compactSpace hA

/-- For a compact group the orbit projection is proper (Theorem I.3.1(3) of Bredon,
*Introduction to Compact Transformation Groups*): it is closed with compact fibres, the orbits. -/
theorem isProperMap_orbitRel_mk [CompactSpace G] :
    IsProperMap (Quotient.mk (orbitRel G X)) := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.2
    ⟨continuous_quotient_mk', isClosedMap_orbitRel_mk, fun q => ?_⟩
  induction q using Quotient.inductionOn with
  | h x =>
    have : Quotient.mk (orbitRel G X) ⁻¹' {Quotient.mk (orbitRel G X) x} =
        range fun g : G => g • x := by
      ext y
      simp [Quotient.eq, orbitRel_apply, mem_orbit_iff]
    rw [this]
    exact isCompact_range (by fun_prop)

omit [IsTopologicalGroup G] in
/-- For a compact group acting on a Hausdorff space, the orbit space is Hausdorff (Theorem
I.3.1(1) of Bredon, *Introduction to Compact Transformation Groups*). -/
theorem t2Space_orbitRel_quotient [CompactSpace G] [T2Space X] :
    T2Space (orbitRel.Quotient G X) :=
  haveI := TauCeti.properSMul_of_compactSpace G X
  t2Space_quotient_mulAction_of_properSMul

/-- For a compact group, `X` is compact exactly when the orbit space is (Theorem I.3.1(4) of
Bredon, *Introduction to Compact Transformation Groups*). -/
theorem compactSpace_iff_orbitRel_quotient [CompactSpace G] :
    CompactSpace X ↔ CompactSpace (orbitRel.Quotient G X) := by
  refine ⟨fun _ => inferInstance, fun _ => ⟨?_⟩⟩
  simpa using
    isProperMap_orbitRel_mk.isCompact_preimage (isCompact_univ (X := orbitRel.Quotient G X))

/-- For a compact group acting on a Hausdorff space, `X` is locally compact exactly when the
orbit space is (Theorem I.3.1(5) of Bredon, *Introduction to Compact Transformation Groups*):
the orbit projection is open, and preimages of compact neighbourhoods are compact
neighbourhoods. -/
theorem locallyCompactSpace_iff_orbitRel_quotient [CompactSpace G] [T2Space X] :
    LocallyCompactSpace X ↔ LocallyCompactSpace (orbitRel.Quotient G X) := by
  refine ⟨fun _ => MulAction.isOpenQuotientMap_quotientMk.locallyCompactSpace, fun _ => ?_⟩
  have : WeaklyLocallyCompactSpace X := ⟨fun x => by
    obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds (Quotient.mk (orbitRel G X) x)
    exact ⟨_, isProperMap_orbitRel_mk.isCompact_preimage hK,
      continuous_quotient_mk'.continuousAt.preimage_mem_nhds hKx⟩⟩
  infer_instance

/-- A closed set meeting every orbit in exactly one point is the image of a continuous section
of the orbit projection, namely `x* ↦` the point of `G(x) ∩ C` (Proposition I.3.2 of Bredon,
*Introduction to Compact Transformation Groups*). The projection restricted to `C` is a closed
continuous bijection onto the orbit space. -/
theorem exists_continuous_section_of_isClosed [CompactSpace G] {C : Set X} (hC : IsClosed C)
    (h : ∀ x : X, ∃! c, c ∈ C ∧ c ∈ orbit G x) :
    ∃ σ : C(orbitRel.Quotient G X, X), (∀ q, Quotient.mk (orbitRel G X) (σ q) = q) ∧
      ∀ x : X, σ (Quotient.mk (orbitRel G X) x) ∈ orbit G x ∩ C := by
  let p : C → orbitRel.Quotient G X := fun c => Quotient.mk (orbitRel G X) (c : X)
  have hp : Function.Bijective p := by
    constructor
    · intro c c' hcc'
      have h1 : (c' : X) ∈ orbit G (c : X) :=
        orbitRel_apply.1 (Quotient.exact hcc'.symm)
      exact Subtype.ext ((h c).unique ⟨c.2, mem_orbit_self _⟩ ⟨c'.2, h1⟩)
    · intro q
      induction q using Quotient.inductionOn with
      | h x =>
        obtain ⟨c, ⟨hcC, hco⟩, -⟩ := h x
        exact ⟨⟨c, hcC⟩, Quotient.sound (orbitRel_apply.2 hco)⟩
  let e := (Equiv.ofBijective p hp).toHomeomorphOfContinuousClosed
    (continuous_quot_mk.comp continuous_subtype_val)
    (isClosedMap_orbitRel_mk.comp hC.isClosedMap_subtype_val)
  have he : ∀ q, Quotient.mk (orbitRel G X) (e.symm q : X) = q := fun q => e.apply_symm_apply q
  refine ⟨⟨fun q => (e.symm q : X), continuous_subtype_val.comp e.symm.continuous⟩, he,
    fun x => ⟨orbitRel_apply.1 (Quotient.exact (he _)), (e.symm _).2⟩⟩

/-- An equivariant extension of a map from a closed set to its saturation (Theorem I.3.3 of
Bredon, *Introduction to Compact Transformation Groups*). If `φ : C → Y` satisfies
`φ (g c) = g φ(c)` whenever `c` and `g c` lie in `C`, then `φ` extends uniquely to an equivariant
map on `G(C)`. The map `(g, c) ↦ g c` from `G × C` onto `G(C)` is closed, hence a quotient map,
and `(g, c) ↦ g φ(c)` is constant on its fibres. -/
theorem existsUnique_equivariant_extension_of_isClosed [CompactSpace G] {Y : Type*}
    [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {C : Set X} (hC : IsClosed C)
    (φ : C(C, Y)) (hφ : ∀ (g : G) (c : C) (h : g • (c : X) ∈ C), φ ⟨g • (c : X), h⟩ = g • φ c) :
    ∃! ψ : C(↥((univ : Set G) • C), Y),
      (∀ (g : G) (x y : ↥((univ : Set G) • C)), (y : X) = g • (x : X) → ψ y = g • ψ x) ∧
        ∀ (c : C) (x : ↥((univ : Set G) • C)), (x : X) = c → ψ x = φ c := by
  let S : Set X := (univ : Set G) • C
  let m : C(G × C, S) := ⟨fun p => ⟨p.1 • (p.2 : X), smul_mem_smul (mem_univ _) p.2.2⟩,
    (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  have hm : ∀ p : G × C, (m p : X) = p.1 • (p.2 : X) := fun p => rfl
  have hsurj : Function.Surjective m := by
    rintro ⟨x, hx⟩
    obtain ⟨g, -, c, hc, rfl⟩ := Set.mem_smul.1 hx
    exact ⟨(g, ⟨c, hc⟩), rfl⟩
  have hclosed : IsClosedMap m := by
    intro F hF
    have hj : Topology.IsClosedEmbedding (Prod.map (id : G → G) ((↑) : C → X)) :=
      Topology.IsClosedEmbedding.id.prodMap hC.isClosedEmbedding_subtypeVal
    have hF' : IsClosed ((fun p : G × X => p.1 • p.2) '' (Prod.map id (↑) '' F)) :=
      isClosedMap_smul_of_compactSpace _ (hj.isClosedMap _ hF)
    have himg : ((↑) : S → X) '' (m '' F) =
        (fun p : G × X => p.1 • p.2) '' (Prod.map id (↑) '' F) := by
      rw [image_image, image_image]
      rfl
    rw [Topology.IsInducing.subtypeVal.isClosed_iff]
    exact ⟨_, hF', by rw [← himg, Subtype.val_injective.preimage_image]⟩
  have hq : IsQuotientMap m := hclosed.isQuotientMap m.continuous hsurj
  let Φ : C(G × C, Y) := ⟨fun p => p.1 • φ p.2,
    continuous_fst.smul (φ.continuous.comp continuous_snd)⟩
  have hfac : Function.FactorsThrough Φ m := by
    rintro ⟨g, c⟩ ⟨g', c'⟩ hgc
    have hx : g • (c : X) = g' • (c' : X) := congrArg Subtype.val hgc
    have hmem : (g'⁻¹ * g) • (c : X) ∈ C := by rw [mul_smul, hx, inv_smul_smul]; exact c'.2
    have h1 := hφ (g'⁻¹ * g) c hmem
    have h2 : (⟨(g'⁻¹ * g) • (c : X), hmem⟩ : C) = c' :=
      Subtype.ext (show (g'⁻¹ * g) • (c : X) = c' by rw [mul_smul, hx, inv_smul_smul])
    rw [h2] at h1
    change g • φ c = g' • φ c'
    rw [h1, ← mul_smul, mul_inv_cancel_left]
  let ψ := hq.lift Φ hfac
  have hψ : ∀ p : G × C, ψ (m p) = p.1 • φ p.2 := fun p =>
    DFunLike.congr_fun (hq.lift_comp Φ hfac) p
  -- Any extension satisfying the two conditions has the values `g φ(c)` at `g c`.
  have hval : ∀ ψ' : C(S, Y), (∀ (g : G) (x y : S), (y : X) = g • (x : X) → ψ' y = g • ψ' x) →
      (∀ (c : C) (x : S), (x : X) = c → ψ' x = φ c) → ∀ p : G × C, ψ' (m p) = p.1 • φ p.2 := by
    intro ψ' h1 h2 p
    rw [h1 p.1 (m (1, p.2)) (m p) (by simp [hm]), h2 p.2 (m (1, p.2)) (by simp [hm])]
  refine ⟨ψ, ⟨fun g x y hxy => ?_, fun c x hx => ?_⟩, fun ψ' ⟨h1, h2⟩ => ?_⟩
  · obtain ⟨⟨g₀, c⟩, rfl⟩ := hsurj x
    have hy : y = m (g * g₀, c) := Subtype.ext (by rw [hxy, hm, hm, mul_smul])
    rw [hy, hψ, hψ, mul_smul]
  · have hx' : x = m (1, c) := Subtype.ext (by rw [hx, hm, one_smul])
    rw [hx', hψ, one_smul]
  · ext x
    obtain ⟨p, rfl⟩ := hsurj x
    rw [hval ψ' h1 h2 p, hψ]

/-- The equivariant extension of a map from a cross section (Corollary I.3.4 of Bredon,
*Introduction to Compact Transformation Groups*). If `C` is closed and meets every orbit in
exactly one point and `φ : C → Y` satisfies `G_c ⊆ G_{φ(c)}`, then `φ` extends uniquely to an
equivariant map `X → Y`. -/
theorem existsUnique_equivariant_extension_of_section [CompactSpace G] {Y : Type*}
    [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {C : Set X} (hC : IsClosed C)
    (hCs : ∀ x : X, ∃! c, c ∈ C ∧ c ∈ orbit G x) (φ : C(C, Y))
    (hφ : ∀ c : C, stabilizer G (c : X) ≤ stabilizer G (φ c)) :
    ∃! ψ : C(X, Y), (∀ (g : G) (x : X), ψ (g • x) = g • ψ x) ∧ ∀ c : C, ψ c = φ c := by
  have hcompat : ∀ (g : G) (c : C) (h : g • (c : X) ∈ C), φ ⟨g • (c : X), h⟩ = g • φ c := by
    intro g c h
    have hfix : g • (c : X) = c :=
      (hCs c).unique ⟨h, mem_orbit (c : X) g⟩ ⟨c.2, mem_orbit_self _⟩
    have hg : g ∈ stabilizer G (c : X) := hfix
    rw [show (⟨g • (c : X), h⟩ : C) = c from Subtype.ext hfix]
    exact (hφ c hg).symm
  have hS : ∀ x : X, x ∈ (univ : Set G) • C := fun x => by
    obtain ⟨c, ⟨hcC, hco⟩, -⟩ := hCs x
    obtain ⟨g, rfl⟩ := hco
    exact ⟨g⁻¹, mem_univ _, g • x, hcC, inv_smul_smul g x⟩
  obtain ⟨ψ₀, ⟨h1, h2⟩, huniq⟩ := existsUnique_equivariant_extension_of_isClosed hC φ hcompat
  let r : C(X, ↥((univ : Set G) • C)) := ⟨fun x => ⟨x, hS x⟩, continuous_id.subtype_mk _⟩
  refine ⟨ψ₀.comp r, ⟨fun g x => h1 g (r x) (r (g • x)) rfl, fun c => h2 c (r c) rfl⟩,
    fun ψ ⟨h1', h2'⟩ => ?_⟩
  -- The restriction of `ψ` to `G(C)` satisfies the conditions of Theorem I.3.3.
  have := huniq (ψ.comp ⟨((↑) : ↥((univ : Set G) • C) → X), continuous_subtype_val⟩)
    ⟨fun g x y hxy => by simp [hxy, h1'], fun c x hx => by simp [hx, h2']⟩
  ext x
  exact DFunLike.congr_fun this (r x)

end Compact

/-- The image of a continuous section of the orbit projection of a Hausdorff space is closed
(Proposition I.3.2 of Bredon, *Introduction to Compact Transformation Groups*): it is the set of
points `x` with `σ(x*) = x`. -/
theorem isClosed_range_of_section [TopologicalSpace X] [T2Space X]
    (σ : C(orbitRel.Quotient G X, X)) (hσ : ∀ q, Quotient.mk (orbitRel G X) (σ q) = q) :
    IsClosed (range σ) := by
  have : range σ = {x | σ (Quotient.mk (orbitRel G X) x) = x} := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      simp [hσ]
    · intro hx
      exact ⟨_, hx⟩
  rw [this]
  exact isClosed_eq (σ.continuous.comp continuous_quot_mk) continuous_id

end TopComb
