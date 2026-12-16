module

public import TopComb.TransformationGroups.TopologicalGroup
public import PaperLib.Topology.BorsukUlam.EquivariantHomotopy
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Topology.Algebra.ConstMulAction
public import TauCeti.Topology.Algebra.ConstMulAction
public import PaperLib.RepresentationTheory.BurnsideRing.OrbitType

/-!
# Orbit types and orbit structures

Orbit types and orbit structures from G. E. Bredon, *Introduction to Compact Transformation
Groups* (Academic Press, 1972), Chapter I, Exercises 4, 5, 10 and 11, and Lemma II.7.2. The orbit
space is `MulAction.orbitRel.Quotient G X` with the quotient topology.

* The orbit types (the book's `𝒪_G`) are the vendored PaperLib `OrbitType G`, the conjugacy
  classes of subgroups of `G`; `OrbitType.mk H` is the type of `G ⧸ H`, and
  `orbitType_mk_eq_mk_iff` says when two are equal, in terms of `Subgroup.map`.
* `orbitTypeOf G x`, the type of the orbit of `x`, and `orbitStructure G : X/G → OrbitType G`,
  the orbit structure of a `G`-space (the book's `τ`).
* `PreservesOrbitStructure t₁ t₂ f`: a map of spaces with orbit structures `t₁`, `t₂` preserves
  them. Orbit structures on a space are arbitrary functions to `OrbitType G`; the book asks them
  to be continuous for the topology of Exercise I.4.
* `orbitSpaceMap f hf : X/G → Y/G`, the map induced by an equivariant `f`.
* `stabilizer_eq_of_orbitTypeOf_eq`: for compact `G`, an equivariant map preserving the type of
  the orbit of `x` has `G_{f(x)} = G_x`; `preservesOrbitStructure_iff_forall_isEmbedding` and
  its companions characterise orbit structure preserving equivariant maps (Exercise I.5).
* `isOpenMap_orbitSpaceMap`, `isOpenMap_of_isOpenMap_orbitSpaceMap`: an equivariant orbit
  structure preserving map of a compact group is open iff the induced map is (Exercise I.10).
* `exists_equivariantHomeomorph_of_stabilizer_le`: an equivariant map with `G_{f(x)} ⊆ G_x`
  inducing a homeomorphism of orbit spaces is an equivalence;
  `exists_equivariantHomeomorph_of_orbitRel_mk_eq`: so is an equivariant self-map over `X/G`
  (Exercise I.11).
* `continuous_of_fixedPoints`: an equivariant map off the fixed point set that covers a map of
  orbit spaces carrying fixed orbits to fixed orbits extends continuously (Lemma II.7.2).
-/

@[expose] public section

open Set Filter Topology MulAction Pointwise

namespace TopComb

/-! ### Orbit types -/

section OrbitType

variable {G : Type*} [Group G]

/-- Every orbit type of `G` (the set `𝒪_G` of Bredon, *Introduction to Compact Transformation
Groups*, Chapter I, Exercise 4 (p. 68)) is the type `OrbitType.mk H` of some homogeneous space
`G ⧸ H`. -/
theorem orbitType_mk_surjective : Function.Surjective (OrbitType.mk : Subgroup G → OrbitType G) :=
  Quotient.mk_surjective

/-- Conjugation of a subgroup by `ConjAct.toConjAct a` is its image under `MulAut.conj a`. -/
theorem toConjAct_smul_subgroup (a : G) (H : Subgroup G) :
    ConjAct.toConjAct a • H = H.map (MulAut.conj a).toMonoidHom := by
  rw [Subgroup.pointwise_smul_def]
  congr 1

/-- **Equality of orbit types.** Two subgroups have the same orbit type exactly when they are
conjugate. -/
theorem orbitType_mk_eq_mk_iff {H K : Subgroup G} :
    OrbitType.mk H = OrbitType.mk K ↔ ∃ a : G, H.map (MulAut.conj a).toMonoidHom = K := by
  rw [OrbitType.mk_eq_mk_iff, Subgroup.isConjugate_iff]
  simp only [Subgroup.pointwise_smul_def]
  rfl

/-- In a compact group, a closed subgroup `H ≤ K` with `K` conjugate to `H` is equal to `K` (the
form of Proposition 0.1.9 of Bredon, *Introduction to Compact Transformation Groups*, used for
orbit types). -/
theorem eq_of_le_of_map_conj_eq [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {H K : Subgroup G} (hH : IsClosed (H : Set G)) (hHK : H ≤ K) {a : G}
    (ha : K.map (MulAut.conj a).toMonoidHom = H) : K = H := by
  have hmem : ∀ k ∈ K, a * k * a⁻¹ ∈ H := fun k hk => by
    rw [← ha]
    exact ⟨k, hk, rfl⟩
  have hN : a ∈ Subgroup.normalizer (H : Set G) :=
    (mem_normalizer_iff_forall_conj_mem hH).2 fun h hh => hmem h (hHK hh)
  refine le_antisymm (fun k hk => ?_) hHK
  exact (Subgroup.mem_normalizer_iff.1 hN k).2 (hmem k hk)

end OrbitType

/-! ### The orbit structure of a `G`-space -/

section OrbitStructure

variable (G : Type*) {X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]

/-- The orbit type of the orbit `G(x)`: the conjugacy class of the isotropy group `G_x`. -/
def orbitTypeOf (x : X) : OrbitType G := OrbitType.mk (stabilizer G x)

theorem orbitTypeOf_smul (g : G) (x : X) : orbitTypeOf G (g • x) = orbitTypeOf G x := by
  rw [orbitTypeOf, orbitTypeOf, stabilizer_smul_eq_stabilizer_map_conj, eq_comm,
    orbitType_mk_eq_mk_iff]
  exact ⟨g, rfl⟩

/-- **The orbit structure of a `G`-space.** The map `τ : X/G → 𝒪_G` assigning to an orbit its
type (Bredon, *Introduction to Compact Transformation Groups*, Chapter I, Exercises 4 and 5
(p. 68)). -/
def orbitStructure : orbitRel.Quotient G X → OrbitType G :=
  Quotient.lift (orbitTypeOf G) fun a b hab => by
    obtain ⟨g, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 hab)
    exact orbitTypeOf_smul G g b

@[simp]
theorem orbitStructure_mk (x : X) :
    orbitStructure G (Quotient.mk (orbitRel G X) x) = orbitTypeOf G x :=
  rfl

/-- **Maps preserving orbit structures.** A map `f : Y₁ → Y₂` of spaces with orbit structures
`t₁ : Y₁ → 𝒪_G` and `t₂ : Y₂ → 𝒪_G` preserves the orbit structures when `t₂ ∘ f = t₁`
(Bredon, *Introduction to Compact Transformation Groups*, Chapter I, Exercise 5 (p. 68)). An
orbit structure on a space is any function to `OrbitType G`. -/
def PreservesOrbitStructure {Y₁ Y₂ : Type*} (t₁ : Y₁ → OrbitType G) (t₂ : Y₂ → OrbitType G)
    (f : Y₁ → Y₂) : Prop :=
  ∀ y, t₂ (f y) = t₁ y

variable {G}

theorem quotient_mk_orbitRel_smul (g : G) (x : X) :
    Quotient.mk (orbitRel G X) (g • x) = Quotient.mk (orbitRel G X) x :=
  Quotient.sound (orbitRel_apply.2 (mem_orbit x g))

/-- The map `X/G → Y/G` induced by an equivariant map `f : X → Y`. -/
def orbitSpaceMap (f : X → Y) (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) :
    orbitRel.Quotient G X → orbitRel.Quotient G Y :=
  Quotient.map' f fun a b hab => by
    obtain ⟨g, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 hab)
    exact orbitRel_apply.2 ⟨g, (hf g b).symm⟩

@[simp]
theorem orbitSpaceMap_mk (f : X → Y) (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) (x : X) :
    orbitSpaceMap f hf (Quotient.mk (orbitRel G X) x) = Quotient.mk (orbitRel G Y) (f x) :=
  rfl

theorem continuous_orbitSpaceMap [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hc : Continuous f) (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) :
    Continuous (orbitSpaceMap f hf) :=
  hc.quotient_map' _

/-- An equivariant map preserves the orbit structure (the induced map of orbit spaces does)
exactly when it preserves the type of every orbit. -/
theorem preservesOrbitStructure_orbitSpaceMap_iff (f : X → Y)
    (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) :
    PreservesOrbitStructure G (orbitStructure G) (orbitStructure G) (orbitSpaceMap f hf) ↔
      ∀ x, orbitTypeOf G (f x) = orbitTypeOf G x :=
  ⟨fun h x => h (Quotient.mk _ x), fun h q => Quotient.inductionOn q h⟩

theorem stabilizer_le_stabilizer_apply {f : X → Y} (hf : ∀ (g : G) (x : X), f (g • x) = g • f x)
    (x : X) : stabilizer G x ≤ stabilizer G (f x) := fun g hg => by
  rw [mem_stabilizer_iff] at hg ⊢
  rw [← hf, hg]

/-- An equivariant map is injective on the orbit `G(x)` exactly when `G_{f(x)} ⊆ G_x`. -/
theorem injOn_orbit_iff_stabilizer_le {f : X → Y} (hf : ∀ (g : G) (x : X), f (g • x) = g • f x)
    (x : X) : InjOn f (orbit G x) ↔ stabilizer G (f x) ≤ stabilizer G x := by
  constructor
  · intro h g hg
    rw [mem_stabilizer_iff] at hg ⊢
    exact h (mem_orbit x g) (mem_orbit_self x) (by rw [hf, hg])
  · rintro h _ ⟨g, rfl⟩ _ ⟨g', rfl⟩ hgg'
    have hmem : g'⁻¹ * g ∈ stabilizer G (f x) := by
      rw [mem_stabilizer_iff, mul_smul, ← hf, hgg', hf, inv_smul_smul]
    have := h hmem
    rw [mem_stabilizer_iff, mul_smul] at this
    calc g • x = g' • g'⁻¹ • g • x := (smul_inv_smul g' _).symm
      _ = g' • x := by rw [this]

/-- **Exercise I.10, first half.** The map of orbit spaces induced by an open equivariant map is
open. -/
theorem isOpenMap_orbitSpaceMap [TopologicalSpace X] [TopologicalSpace Y]
    [ContinuousConstSMul G Y] {f : X → Y} (hf : ∀ (g : G) (x : X), f (g • x) = g • f x)
    (ho : IsOpenMap f) : IsOpenMap (orbitSpaceMap f hf) := by
  intro U hU
  have : orbitSpaceMap f hf '' U =
      Quotient.mk (orbitRel G Y) '' (f '' (Quotient.mk (orbitRel G X) ⁻¹' U)) := by
    conv_lhs => rw [← image_preimage_eq U Quotient.mk_surjective]
    rw [image_image, image_image]
    rfl
  rw [this]
  exact isOpenQuotientMap_quotientMk.isOpenMap _ (ho _ (hU.preimage continuous_quotient_mk'))

end OrbitStructure

/-! ### Orbit structure preserving maps of a compact group (Exercises I.5, I.10, I.11) -/

section Compact

variable {G X Y : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [MulAction G Y]

/-- For compact `G`, an equivariant map that preserves the type of the orbit of `x` has
`G_{f(x)} = G_x`: `G_x ⊆ G_{f(x)}` always, and a closed subgroup contained in a conjugate of
itself is equal to it (Proposition 0.1.9 of Bredon, *Introduction to Compact Transformation
Groups*). -/
theorem stabilizer_eq_of_orbitTypeOf_eq [IsTopologicalGroup G] [ContinuousSMul G X]
    [CompactSpace G] [T1Space X] {f : X → Y}
    (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) {x : X}
    (hx : orbitTypeOf G (f x) = orbitTypeOf G x) : stabilizer G (f x) = stabilizer G x := by
  obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 hx
  exact eq_of_le_of_map_conj_eq
    (TauCeti.isClosed_stabilizer (x := x) (continuous_id.smul continuous_const))
    (stabilizer_le_stabilizer_apply hf x) ha

/-- **Orbit structure preserving equivariant maps.** For compact `G`, an equivariant map
`f : X₁ → X₂` of `G`-spaces preserves the orbit structure exactly when `G_{f(x)} = G_x` for all
`x`. -/
theorem preservesOrbitStructure_iff_stabilizer_eq [IsTopologicalGroup G] [ContinuousSMul G X]
    [CompactSpace G]
    [T1Space X] {f : X → Y}
    (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) :
    PreservesOrbitStructure G (orbitStructure G) (orbitStructure G) (orbitSpaceMap f hf) ↔
      ∀ x, stabilizer G (f x) = stabilizer G x := by
  rw [preservesOrbitStructure_orbitSpaceMap_iff]
  refine ⟨fun h x => stabilizer_eq_of_orbitTypeOf_eq hf (h x), fun h x => ?_⟩
  rw [orbitTypeOf, orbitTypeOf, h x]

/-- **Exercise I.5, second part.** For compact `G`, an equivariant map `f : X₁ → X₂` of
`G`-spaces preserves the orbit structure if and only if its restriction to each orbit of `X₁` is
a homeomorphism onto its image (Bredon, *Introduction to Compact Transformation Groups*,
Chapter I, Exercise 5 (p. 68)). -/
theorem preservesOrbitStructure_iff_forall_isEmbedding [IsTopologicalGroup G] [TopologicalSpace Y]
    [ContinuousSMul G X]
    [CompactSpace G] [T1Space X] [T2Space Y] {f : X → Y} (hc : Continuous f)
    (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) :
    PreservesOrbitStructure G (orbitStructure G) (orbitStructure G) (orbitSpaceMap f hf) ↔
      ∀ x, IsEmbedding fun y : orbit G x => f (Subtype.val y) := by
  rw [preservesOrbitStructure_iff_stabilizer_eq hf]
  refine ⟨fun h x => ?_, fun h x => le_antisymm ?_ (stabilizer_le_stabilizer_apply hf x)⟩
  · have : CompactSpace (orbit G x) := by
      rw [← isCompact_iff_compactSpace]
      exact isCompact_range (continuous_id.smul continuous_const)
    refine (hc.comp continuous_subtype_val).isClosedEmbedding ?_ |>.isEmbedding
    exact ((injOn_orbit_iff_stabilizer_le hf x).2 (h x).le).injective
  · exact (injOn_orbit_iff_stabilizer_le hf x).1 fun a ha b hb hab =>
      congrArg Subtype.val (@(h x).injective ⟨a, ha⟩ ⟨b, hb⟩ hab)

/-- **Exercise I.10, second half.** For compact `G`, an equivariant map `f` with
`G_{f(x)} ⊆ G_x` for all `x` is open when the induced map of orbit spaces is open. A point
`y = g f(u)` near `f(x)` with `u` near `x` has `g u` near `G(x) ∩ U`: for `g` with `g x ∉ U`, the
points `g f(x)` and `f(x)` differ, which separates `g f(u)` from `f(x)`; compactness of `G`
makes the neighbourhoods uniform in `g`. -/
theorem isOpenMap_of_isOpenMap_orbitSpaceMap [TopologicalSpace Y] [ContinuousSMul G X]
    [ContinuousSMul G Y]
    [CompactSpace G] [T2Space Y] {f : X → Y}
    (hc : Continuous f) (hf : ∀ (g : G) (x : X), f (g • x) = g • f x)
    (hstab : ∀ x, stabilizer G (f x) ≤ stabilizer G x)
    (ho : IsOpenMap (orbitSpaceMap f hf)) : IsOpenMap f := by
  refine isOpenMap_iff_nhds_le.2 fun x => ?_
  intro V hV
  obtain ⟨U, hUV, hUo, hxU⟩ := mem_nhds_iff.1 (mem_map.1 hV)
  -- Uniformly in `g`: if `y = g f(u)` with `(u, y)` near `(x, f x)`, then `g u ∈ U`.
  have key : ∀ᶠ p : X × Y in 𝓝 (x, f x), ∀ g ∈ (univ : Set G), g • f p.1 = p.2 → g • p.1 ∈ U :=
    isCompact_univ.eventually_forall_of_forall_eventually fun g₀ _ => by
      by_cases hg₀ : g₀ • x ∈ U
      · have hcont : Continuous fun z : (X × Y) × G => z.2 • z.1.1 := by fun_prop
        have := (hcont.continuousAt (x := ((x, f x), g₀))).preimage_mem_nhds (hUo.mem_nhds hg₀)
        exact Filter.mem_of_superset this fun z hz _ => hz
      · have hne : g₀ • f x ≠ f x := fun h => hg₀ (by
          have := hstab x (mem_stabilizer_iff.2 h)
          rwa [mem_stabilizer_iff.1 this])
        obtain ⟨P, W, hPo, hWo, hP, hW, hPW⟩ := t2_separation hne
        have hcont : Continuous fun z : (X × Y) × G => z.2 • f z.1.1 := by fun_prop
        have h1 := (hcont.continuousAt (x := ((x, f x), g₀))).preimage_mem_nhds (hPo.mem_nhds hP)
        have h2 : {z : (X × Y) × G | z.1.2 ∈ W} ∈ 𝓝 ((x, f x), g₀) :=
          (continuous_snd.comp continuous_fst).continuousAt.preimage_mem_nhds (hWo.mem_nhds hW)
        exact Filter.mem_of_superset (inter_mem h1 h2) fun z hz hzy =>
          absurd (hzy ▸ hz.1 : z.1.2 ∈ P) (hPW.notMem_of_mem_right hz.2)
  rw [nhds_prod_eq] at key
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.eventually_prod_iff.1 key
  obtain ⟨A', hA'A, hA'o, hxA'⟩ := mem_nhds_iff.1 hA
  have hopen : IsOpen (Quotient.mk (orbitRel G Y) ⁻¹'
      (orbitSpaceMap f hf '' (Quotient.mk (orbitRel G X) '' A'))) :=
    (ho _ (isOpenQuotientMap_quotientMk.isOpenMap _ hA'o)).preimage continuous_quotient_mk'
  have hmem : f x ∈ Quotient.mk (orbitRel G Y) ⁻¹'
      (orbitSpaceMap f hf '' (Quotient.mk (orbitRel G X) '' A')) :=
    ⟨_, ⟨x, hxA', rfl⟩, rfl⟩
  refine Filter.mem_of_superset (inter_mem (hopen.mem_nhds hmem) hB) ?_
  rintro y ⟨⟨_, ⟨u, hu, rfl⟩, hy⟩, hyB⟩
  obtain ⟨g, hg⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact hy.symm))
  have := hUV (hAB (hA'A hu) hyB g (mem_univ g) hg)
  rwa [mem_preimage, hf, hg] at this

/-- **Equivariant maps inducing homeomorphisms of orbit spaces.** For compact `G`, an equivariant
map `f : X → Y` with `G_{f(x)} ⊆ G_x` for all `x` whose induced map `X/G → Y/G` is bijective and
open is an equivalence of `G`-spaces. It is bijective because it is injective on orbits and
bijective on the set of orbits, and open by Exercise I.10. -/
theorem exists_equivariantHomeomorph_of_stabilizer_le [TopologicalSpace Y] [ContinuousSMul G X]
    [ContinuousSMul G Y] [CompactSpace G] [T2Space Y] (f : EquivariantMap G X Y)
    (hstab : ∀ x, stabilizer G (f x) ≤ stabilizer G x)
    (hbij : Function.Bijective (orbitSpaceMap f f.map_smul))
    (ho : IsOpenMap (orbitSpaceMap f f.map_smul)) :
    ∃ e : EquivariantHomeomorph G X Y, ⇑e = ⇑f := by
  have hinj : Function.Injective f := fun a b hab => by
    have hq : Quotient.mk (orbitRel G X) a = Quotient.mk (orbitRel G X) b :=
      hbij.1 (by rw [orbitSpaceMap_mk, orbitSpaceMap_mk, hab])
    obtain ⟨g, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact hq))
    have hg : g ∈ stabilizer G (f b) := by
      rw [mem_stabilizer_iff, ← f.map_smul, hab]
    exact mem_stabilizer_iff.1 (hstab b hg)
  have hsurj : Function.Surjective f := fun y => by
    obtain ⟨q, hq⟩ := hbij.2 (Quotient.mk (orbitRel G Y) y)
    induction q using Quotient.inductionOn with
    | h x =>
      obtain ⟨g, hg⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact hq.symm))
      exact ⟨g • x, by rw [f.map_smul, hg]⟩
  have hopen : IsOpenMap f :=
    isOpenMap_of_isOpenMap_orbitSpaceMap f.continuous f.map_smul hstab ho
  exact ⟨⟨(Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen f.continuous hopen,
    f.map_smul⟩, rfl⟩

/-- **Exercise I.11.** For compact `G`, an equivariant map `f : X → X` with `π ∘ f = π` is an
equivalence of `G`-spaces (Bredon, *Introduction to Compact Transformation Groups*, Chapter I,
Exercise 11 (p. 69)). Since `f(x) = a x` for some `a`, `G_{f(x)}` is a conjugate of `G_x`
containing it, hence equal to it. -/
theorem exists_equivariantHomeomorph_of_orbitRel_mk_eq [IsTopologicalGroup G] [ContinuousSMul G X]
    [CompactSpace G] [T2Space X] (f : EquivariantMap G X X)
    (hf : ∀ x, Quotient.mk (orbitRel G X) (f x) = Quotient.mk (orbitRel G X) x) :
    ∃ e : EquivariantHomeomorph G X X, ⇑e = ⇑f := by
  have hid : orbitSpaceMap f f.map_smul = id := funext fun q => Quotient.inductionOn q hf
  refine exists_equivariantHomeomorph_of_stabilizer_le f (fun x => ?_)
    (hid ▸ Function.bijective_id) (hid ▸ IsOpenMap.id)
  obtain ⟨a, ha⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact (hf x)))
  have htype : orbitTypeOf G (f x) = orbitTypeOf G x := by rw [← ha, orbitTypeOf_smul]
  exact (stabilizer_eq_of_orbitTypeOf_eq f.map_smul htype).le

end Compact

/-! ### Extension over the fixed point set (Lemma II.7.2) -/

/-- **Lemma II.7.2**, in the form of a continuity criterion. Let `G` be compact, `φ : X → Y`
continuous off the fixed point set `X^G`, and `ψ : X/G → Y/G` continuous with
`π_Y ∘ φ = ψ ∘ π_X`, and let `φ` carry `X^G` into `Y^G`. Then `φ` is continuous. At a fixed
point `y = φ(x)` the invariant open sets `π_Y⁻¹(N)` form a basis of neighbourhoods (Theorem I.3.1
of Bredon, *Introduction to Compact Transformation Groups*), and `φ⁻¹(π_Y⁻¹(N)) = π_X⁻¹(ψ⁻¹(N))`
is open. -/
theorem continuous_of_fixedPoints {G X Y : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y]
    [ContinuousConstSMul G X] [ContinuousSMul G Y] [T2Space X] {φ : X → Y}
    (hφ : ContinuousOn φ (fixedPoints G X)ᶜ) {ψ : orbitRel.Quotient G X → orbitRel.Quotient G Y}
    (hψ : Continuous ψ)
    (hcomm : ∀ x, Quotient.mk (orbitRel G Y) (φ x) = ψ (Quotient.mk (orbitRel G X) x))
    (hfix : ∀ x ∈ fixedPoints G X, φ x ∈ fixedPoints G Y) : Continuous φ := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ fixedPoints G X
  · intro V hV
    obtain ⟨V', hV'V, hV'o, hxV'⟩ := mem_nhds_iff.1 hV
    let W : Set Y := {y | ∀ g : G, g • y ∈ V'}
    have hWo : IsOpen W := TauCeti.isOpen_setOf_forall_smul_mem hV'o
    have hNo : IsOpen (Quotient.mk (orbitRel G Y) '' W) :=
      isOpenQuotientMap_quotientMk.isOpenMap _ hWo
    have hxW : φ x ∈ W := fun g => by rwa [hfix x hx g]
    have hsub : ∀ y, Quotient.mk (orbitRel G Y) y ∈ Quotient.mk (orbitRel G Y) '' W → y ∈ V' := by
      rintro y ⟨w, hw, hwy⟩
      obtain ⟨g, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact hwy.symm))
      exact hw g
    have hopen :
        IsOpen (Quotient.mk (orbitRel G X) ⁻¹' (ψ ⁻¹' (Quotient.mk (orbitRel G Y) '' W))) :=
      (hNo.preimage hψ).preimage continuous_quotient_mk'
    have hmem : x ∈ Quotient.mk (orbitRel G X) ⁻¹' (ψ ⁻¹' (Quotient.mk (orbitRel G Y) '' W)) := by
      simp only [mem_preimage, ← hcomm]
      exact mem_image_of_mem _ hxW
    refine Filter.mem_map.2 (Filter.mem_of_superset (hopen.mem_nhds hmem) fun x' hx' => ?_)
    simp only [mem_preimage, ← hcomm] at hx'
    exact hV'V (hsub _ hx')
  · exact hφ.continuousAt
      ((TauCeti.isClosed_fixedPoints_of_continuousConstSMul).isOpen_compl.mem_nhds hx)

end TopComb
