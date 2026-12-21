module

public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Algebra.Group.Quotient
public import TopComb.TransformationGroups.OrbitCategories

/-!
# Mapping spaces and the homeomorphism group

The compact-open topology as used in T. tom Dieck, *Transformation Groups* (de Gruyter, 1987),
Sections I.1 and I.3:

* `continuous_curry_of_t2Space`, `isEmbedding_curry`, `isHomeomorph_curry`: the adjoint map
  `C(X × Y, Z) → C(X, C(Y, Z))` is continuous for Hausdorff `X`, an embedding for Hausdorff `X`
  and `Y`, and a homeomorphism if moreover `Y` is locally compact ((1.18) of the book, with its
  hypotheses; Mathlib's `ContinuousMap.continuous_curry` assumes `X × Y` locally compact);
* `CompactOpenHomeo X`: the group `Homeo(X)` of self-homeomorphisms with the topology induced from
  `C(X, X)`; the action homomorphism `actionHom : G →* CompactOpenHomeo X` of a group acting by
  homeomorphisms is continuous when the action is (`continuous_actionHom`), and conversely for
  locally compact `X`; composition and evaluation are continuous for locally compact `X`, and
  `Homeo(X)` is a topological group for compact Hausdorff `X` ((1.21), (1.22));
* `conjMap g f = g ∘ f ∘ g⁻¹`: the action of `G` on `C(X, Y)`, whose fixed points are the
  `G`-maps, continuous for locally compact `X` (Exercise I.1.25.14);
* the compact-open topology on `EquivariantMap G X Y` (the subspace topology of `C(X, Y)`), and
  the homeomorphism `X^H ≅ C_G(G/H, X)` (`fixedPointHomeomorph`, (3.8)).
-/

@[expose] public section

open Set Filter Topology

namespace TopComb

/-! ### Currying -/

section Curry

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- In a Hausdorff space, every neighbourhood of a point of a compact set `K` contains a compact
neighbourhood of the point within `K`. -/
theorem exists_isCompact_mem_nhdsWithin_subset [T2Space X] {K N : Set X} (hK : IsCompact K)
    {x : X} (hx : x ∈ K) (hN : N ∈ 𝓝 x) : ∃ C, IsCompact C ∧ C ⊆ N ∩ K ∧ C ∈ 𝓝[K] x := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  obtain ⟨C', hC'x, hC'N, hC'⟩ := local_compact_nhds (x := (⟨x, hx⟩ : K))
    (n := Subtype.val ⁻¹' N) (continuous_subtype_val.continuousAt.preimage_mem_nhds hN)
  refine ⟨Subtype.val '' C', hC'.image continuous_subtype_val, ?_, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact ⟨hC'N hc, c.2⟩
  · rw [nhdsWithin_eq_map_subtype_coe hx]
    exact image_mem_map hC'x

/-- **The adjoint map is continuous for Hausdorff `X`** (tom Dieck, *Transformation Groups*,
(1.18)(i)): `curry : C(X × Y, Z) → C(X, C(Y, Z))` is continuous for the compact-open topologies,
for every space `Y`. -/
theorem continuous_curry_of_t2Space [T2Space X] :
    Continuous (ContinuousMap.curry : C(X × Y, Z) → C(X, C(Y, Z))) := by
  refine continuous_iff_continuousAt.2 fun f => ?_
  rw [ContinuousAt, ContinuousMap.tendsto_nhds_compactOpen]
  intro K hK W hW hfKW
  refine hK.induction_on (p := fun s => ∀ᶠ g in 𝓝 f, MapsTo (ContinuousMap.curry g) s W)
    (Eventually.of_forall fun _ => mapsTo_empty _ _)
    (fun s t hst ht => ht.mono fun g hg => hg.mono_left hst)
    (fun s t hs ht => by filter_upwards [hs, ht] with g h1 h2 using h1.union h2) ?_
  intro x hx
  have key : Tendsto (fun p : C(X × Y, Z) × X => p.1.curry p.2) (𝓝 f ×ˢ 𝓝[K] x)
      (𝓝 (f.curry x)) := by
    rw [ContinuousMap.tendsto_nhds_compactOpen]
    intro L hL U hU hxLU
    obtain ⟨u, v, hu, -, hxu, hLv, huv⟩ := generalized_tube_lemma isCompact_singleton hL
      (hU.preimage f.continuous) (by
        rintro ⟨a, b⟩ ⟨ha, hb⟩
        rw [mem_singleton_iff] at ha
        subst ha
        exact hxLU hb)
    obtain ⟨C, hC, hCN, hCK⟩ :=
      exists_isCompact_mem_nhdsWithin_subset hK hx (hu.mem_nhds (hxu rfl))
    have h1 : ∀ᶠ g : C(X × Y, Z) in 𝓝 f, MapsTo g (C ×ˢ L) U :=
      ContinuousMap.eventually_mapsTo (hC.prod hL) hU fun p hp => huv ⟨(hCN hp.1).1, hLv hp.2⟩
    filter_upwards [prod_mem_prod h1 hCK] with p hp y hy
    exact hp.1 (mk_mem_prod hp.2 hy)
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 (key (hW.mem_nhds (hfKW hx)))
  refine ⟨B, hB, ?_⟩
  filter_upwards [hA] with g hg y hy using hAB (mk_mem_prod hg hy)

/-- **The adjoint map is an embedding for Hausdorff `X` and `Y`** (tom Dieck, *Transformation
Groups*, (1.18)(iii)). -/
theorem isEmbedding_curry [T2Space X] [T2Space Y] :
    IsEmbedding (ContinuousMap.curry : C(X × Y, Z) → C(X, C(Y, Z))) := by
  refine ⟨isInducing_iff_nhds.2 fun f => le_antisymm
    (continuous_curry_of_t2Space.tendsto f).le_comap ?_, fun f g h => ?_⟩
  · rw [ContinuousMap.nhds_compactOpen f]
    simp only [le_iInf_iff, le_principal_iff]
    intro C hC U hU hfCU
    have hA : IsCompact (Prod.fst '' C) := hC.image continuous_fst
    have hB : IsCompact (Prod.snd '' C) := hC.image continuous_snd
    refine hC.induction_on (p := fun s =>
        {g : C(X × Y, Z) | MapsTo g s U} ∈ comap ContinuousMap.curry (𝓝 f.curry))
      (mem_of_superset univ_mem fun _ _ => mapsTo_empty _ _)
      (fun s t hst ht => mem_of_superset ht fun g hg => hg.mono_left hst)
      (fun s t hs ht => mem_of_superset (inter_mem hs ht) fun g hg => hg.1.union hg.2) ?_
    rintro ⟨a, b⟩ hc
    obtain ⟨u, v, hu, hv, hau, hbv, huv⟩ :=
      isOpen_prod_iff.1 (hU.preimage f.continuous) a b (hfCU hc)
    obtain ⟨K, hK, hKu, hKA⟩ :=
      exists_isCompact_mem_nhdsWithin_subset hA ⟨_, hc, rfl⟩ (hu.mem_nhds hau)
    obtain ⟨L, hL, hLv, hLB⟩ :=
      exists_isCompact_mem_nhdsWithin_subset hB ⟨_, hc, rfl⟩ (hv.mem_nhds hbv)
    refine ⟨K ×ˢ L, ?_, ?_⟩
    · have hsub : C ⊆ (Prod.fst '' C) ×ˢ (Prod.snd '' C) := fun p hp =>
        ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩
      refine nhdsWithin_mono _ hsub ?_
      rw [nhdsWithin_prod_eq]
      exact prod_mem_prod hKA hLB
    · refine mem_comap.2 ⟨{φ : C(X, C(Y, Z)) | MapsTo φ K {ψ | MapsTo ψ L U}},
        (ContinuousMap.isOpen_setOfPred_mapsTo hK
          (ContinuousMap.isOpen_setOfPred_mapsTo hL hU)).mem_nhds ?_, ?_⟩
      · intro k hk l hl
        exact huv ⟨(hKu hk).1, (hLv hl).1⟩
      · rintro g hg ⟨k, l⟩ ⟨hk, hl⟩
        exact hg hk hl
  · ext ⟨x, y⟩
    exact congrArg (fun φ : C(X, C(Y, Z)) => φ x y) h

/-- **The adjoint map is a homeomorphism for Hausdorff `X` and `Y` with `Y` locally compact**
(tom Dieck, *Transformation Groups*, (1.18)(iv)). -/
theorem isHomeomorph_curry [T2Space X] [T2Space Y] [LocallyCompactSpace Y] :
    IsHomeomorph (ContinuousMap.curry : C(X × Y, Z) → C(X, C(Y, Z))) :=
  isHomeomorph_iff_isEmbedding_surjective.2
    ⟨isEmbedding_curry, fun g => ⟨ContinuousMap.uncurry g, by ext; rfl⟩⟩

end Curry

/-! ### The homeomorphism group with the compact-open topology -/

/-- The group `Homeo(X)` of self-homeomorphisms of `X` with the compact-open topology, the
topology induced by `Homeo(X) → C(X, X)` (tom Dieck, *Transformation Groups*, p. 7). The group
structure is that of `X ≃ₜ X`: `(f * g) x = f (g x)`. -/
def CompactOpenHomeo (X : Type*) [TopologicalSpace X] : Type _ := X ≃ₜ X

namespace CompactOpenHomeo

variable {X : Type*} [TopologicalSpace X]

/-- The homeomorphism underlying an element of `CompactOpenHomeo X`. -/
def toHomeomorph (f : CompactOpenHomeo X) : X ≃ₜ X := f

/-- An element of `CompactOpenHomeo X` from a homeomorphism. -/
def ofHomeomorph (f : X ≃ₜ X) : CompactOpenHomeo X := f

instance : Group (CompactOpenHomeo X) := inferInstanceAs (Group (X ≃ₜ X))

/-- The underlying continuous map. -/
def toContinuousMap (f : CompactOpenHomeo X) : C(X, X) :=
  ⟨f.toHomeomorph, f.toHomeomorph.continuous⟩

instance : TopologicalSpace (CompactOpenHomeo X) :=
  TopologicalSpace.induced toContinuousMap ContinuousMap.compactOpen

theorem isInducing_toContinuousMap : IsInducing (toContinuousMap : CompactOpenHomeo X → C(X, X)) :=
  ⟨rfl⟩

theorem isEmbedding_toContinuousMap :
    IsEmbedding (toContinuousMap : CompactOpenHomeo X → C(X, X)) :=
  ⟨isInducing_toContinuousMap, fun _ _ h => Homeomorph.ext fun x =>
    congrArg (fun φ : C(X, X) => φ x) h⟩

@[simp]
theorem toContinuousMap_apply (f : CompactOpenHomeo X) (x : X) :
    toContinuousMap f x = f.toHomeomorph x :=
  rfl

@[simp]
theorem toHomeomorph_mul (f g : CompactOpenHomeo X) (x : X) :
    (f * g).toHomeomorph x = f.toHomeomorph (g.toHomeomorph x) :=
  rfl

@[simp]
theorem toHomeomorph_inv (f : CompactOpenHomeo X) (x : X) :
    f⁻¹.toHomeomorph x = f.toHomeomorph.symm x :=
  rfl

@[simp]
theorem toHomeomorph_one (x : X) : (1 : CompactOpenHomeo X).toHomeomorph x = x :=
  rfl

/-- Composition `Homeo(X) × Homeo(X) → Homeo(X)` is continuous for locally compact `X`
(tom Dieck, *Transformation Groups*, (1.21)(ii)). -/
theorem continuous_mul [LocallyCompactSpace X] :
    Continuous fun p : CompactOpenHomeo X × CompactOpenHomeo X => p.1 * p.2 := by
  rw [isInducing_toContinuousMap.continuous_iff]
  have h := (ContinuousMap.continuous_comp' (X := X) (Y := X) (Z := X)).comp
    ((isInducing_toContinuousMap.continuous.comp continuous_snd).prodMk
      (isInducing_toContinuousMap.continuous.comp continuous_fst))
  exact h.congr fun p => by ext x; rfl

/-- Evaluation `Homeo(X) × X → X` is continuous for locally compact `X` (tom Dieck,
*Transformation Groups*, (1.21)(ii)). -/
theorem continuous_eval [LocallyCompactSpace X] :
    Continuous fun p : CompactOpenHomeo X × X => p.1.toHomeomorph p.2 :=
  (ContinuousEval.continuous_eval (F := C(X, X))).comp
    ((isInducing_toContinuousMap.continuous.comp continuous_fst).prodMk continuous_snd)

/-- Inversion `Homeo(X) → Homeo(X)` is continuous for compact Hausdorff `X`: the preimage of
`{h | h(K) ⊆ U}` is `{f | f(X ∖ U) ⊆ X ∖ K}`. -/
theorem continuous_inv [CompactSpace X] [T2Space X] :
    Continuous fun f : CompactOpenHomeo X => f⁻¹ := by
  rw [isInducing_toContinuousMap.continuous_iff, ContinuousMap.continuous_compactOpen]
  intro K hK U hU
  convert isOpen_induced (f := (toContinuousMap : CompactOpenHomeo X → C(X, X)))
    (ContinuousMap.isOpen_setOfPred_mapsTo hU.isClosed_compl.isCompact
      hK.isClosed.isOpen_compl) using 1
  ext f
  simp only [mem_preimage, Function.comp_apply, mem_ofPred_eq, MapsTo, toContinuousMap_apply,
    toHomeomorph_inv, mem_compl_iff]
  constructor
  · intro hf x hxU hxK
    exact hxU (by simpa using hf hxK)
  · intro hf y hy
    by_contra hyU
    exact hf hyU (by simpa using hy)

/-- **`Homeo(X)` is a topological group for compact Hausdorff `X`** (tom Dieck, *Transformation
Groups*, (1.22)). -/
instance [CompactSpace X] [T2Space X] : IsTopologicalGroup (CompactOpenHomeo X) where
  continuous_mul := continuous_mul
  continuous_inv := continuous_inv

variable {G : Type*} [Group G] [MulAction G X] [ContinuousConstSMul G X]

/-- The homomorphism `ρ̂ : G → Homeo(X)`, `g ↦ (x ↦ g x)`, of an action by homeomorphisms. -/
def actionHom : G →* CompactOpenHomeo X where
  toFun g := ofHomeomorph (Homeomorph.smul g)
  map_one' := Homeomorph.ext fun x => one_smul G x
  map_mul' g h := Homeomorph.ext fun x => mul_smul g h x

@[simp]
theorem actionHom_apply (g : G) (x : X) : (actionHom g).toHomeomorph x = g • x :=
  rfl

variable [TopologicalSpace G]

/-- **`ρ̂ : G → Homeo(X)` is continuous for a continuous action** (tom Dieck, *Transformation
Groups*, (1.21)(i)). -/
theorem continuous_actionHom [ContinuousSMul G X] :
    Continuous (actionHom : G → CompactOpenHomeo X) :=
  isInducing_toContinuousMap.continuous_iff.2
    ((ContinuousMap.curry ⟨fun p : G × X => p.1 • p.2, continuous_smul⟩).continuous.congr
      fun g => by ext x; rfl)

/-- **Conversely, for locally compact `X`, the action is continuous if `ρ̂` is** (tom Dieck,
*Transformation Groups*, (1.21)(i)). -/
theorem continuousSMul_of_continuous_actionHom [LocallyCompactSpace X]
    (h : Continuous (actionHom : G → CompactOpenHomeo X)) : ContinuousSMul G X :=
  ⟨continuous_eval.comp ((h.comp continuous_fst).prodMk continuous_snd)⟩

end CompactOpenHomeo

/-! ### The action of `G` on mapping spaces -/

section ConjMap

variable {G X Y : Type*} [Group G] [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X]
  [MulAction G Y] [ContinuousConstSMul G X] [ContinuousConstSMul G Y]

/-- The action of `g ∈ G` on `C(X, Y)`: `(g f)(x) = g f(g⁻¹ x)` (tom Dieck, *Transformation
Groups*, Exercise I.1.25.14). -/
def conjMap (g : G) (f : C(X, Y)) : C(X, Y) :=
  ⟨fun x => g • f (g⁻¹ • x), (continuous_const_smul g).comp
    (f.continuous.comp (continuous_const_smul g⁻¹))⟩

@[simp]
theorem conjMap_apply (g : G) (f : C(X, Y)) (x : X) : conjMap g f x = g • f (g⁻¹ • x) :=
  rfl

theorem conjMap_one (f : C(X, Y)) : conjMap (1 : G) f = f := by
  ext x
  simp

theorem conjMap_mul (g h : G) (f : C(X, Y)) : conjMap (g * h) f = conjMap g (conjMap h f) := by
  ext x
  simp [mul_smul]

/-- The fixed points of the action on `C(X, Y)` are the `G`-maps. -/
theorem forall_conjMap_eq_iff (f : C(X, Y)) :
    (∀ g : G, conjMap g f = f) ↔ ∀ (g : G) (x : X), f (g • x) = g • f x := by
  constructor
  · intro h g x
    have := congrArg (fun φ : C(X, Y) => φ (g • x)) (h g)
    simp only [conjMap_apply, inv_smul_smul] at this
    exact this.symm
  · intro h g
    ext x
    rw [conjMap_apply, h, smul_inv_smul]

/-- **The action `G × C(X, Y) → C(X, Y)` is continuous for locally compact `X`** (tom Dieck,
*Transformation Groups*, Exercise I.1.25.14). -/
theorem continuous_conjMap [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G X]
    [ContinuousSMul G Y] [LocallyCompactSpace X] :
    Continuous fun p : G × C(X, Y) => conjMap p.1 p.2 := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  change Continuous fun q : (G × C(X, Y)) × X => q.1.1 • q.1.2 (q.1.1⁻¹ • q.2)
  refine (continuous_fst.comp continuous_fst).smul ?_
  exact ContinuousEval.continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
    ((continuous_fst.comp continuous_fst).inv.smul continuous_snd))

end ConjMap

/-! ### Equivariant mapping spaces -/

section EquivariantMaps

variable {G X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [SMul G X] [SMul G Y]

/-- The compact-open topology on the space `C_G(X, Y)` of `G`-maps: the subspace topology of
`C(X, Y)` (tom Dieck, *Transformation Groups*, (3.8)). -/
instance EquivariantMap.instTopologicalSpace : TopologicalSpace (EquivariantMap G X Y) :=
  TopologicalSpace.induced EquivariantMap.toContinuousMap ContinuousMap.compactOpen

theorem EquivariantMap.isInducing_toContinuousMap :
    IsInducing (EquivariantMap.toContinuousMap : EquivariantMap G X Y → C(X, Y)) :=
  ⟨rfl⟩

end EquivariantMaps

section FixedPoints

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X]

/-- **`X^H ≅ C_G(G/H, X)`** (tom Dieck, *Transformation Groups*, (3.8)): the bijection
`fixedPointEquiv`, `x ↦ x(eH)`, is a homeomorphism for the compact-open topology on `G`-maps
`G/H → X`, for every subgroup `H` of a topological group `G`. -/
def fixedPointHomeomorph (H : Subgroup G) :
    EquivariantMap G (G ⧸ H) X ≃ₜ {a : X // ∀ h ∈ H, h • a = a} where
  toEquiv := fixedPointEquiv H
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_eval_const (F := C(G ⧸ H, X)) ((1 : G) : G ⧸ H)).comp
      EquivariantMap.isInducing_toContinuousMap.continuous
  continuous_invFun := by
    rw [EquivariantMap.isInducing_toContinuousMap.continuous_iff]
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    rw [← (IsOpenQuotientMap.id.prodMap QuotientGroup.isOpenQuotientMap_mk).continuous_comp_iff]
    exact (continuous_snd.smul (continuous_subtype_val.comp continuous_fst) :
      Continuous fun p : {a : X // ∀ h ∈ H, h • a = a} × G => p.2 • (p.1 : X))

@[simp]
theorem fixedPointHomeomorph_apply (H : Subgroup G) (x : EquivariantMap G (G ⧸ H) X) :
    (fixedPointHomeomorph H x : X) = x ((1 : G) : G ⧸ H) :=
  rfl

@[simp]
theorem fixedPointHomeomorph_symm_apply (H : Subgroup G) (a : {a : X // ∀ h ∈ H, h • a = a})
    (g : G) : (fixedPointHomeomorph H).symm a (g : G ⧸ H) = g • (a : X) :=
  rfl

end FixedPoints

end TopComb
