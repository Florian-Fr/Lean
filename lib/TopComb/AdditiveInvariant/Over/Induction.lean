module

public import TopComb.AdditiveInvariant.Over.Operations
public import TopComb.TransformationGroups.PathLifting
public import TopComb.TransformationGroups.MappingCylinderDisk

/-!
# Induction `U(H; X) ≅ U(G; G ×_H X)`

Let `H` be a closed subgroup of a compact group `G` and `X` an `H`-space.

* `TopComb.GSpaceCat.induce H X = G ×_H X` and `GSpaceCat.induceHom f = G ×_H f`.
* `TopComb.FiniteGComplex.induce hH Z = G ×_H Z` for a finite `H`-complex `Z`: a cell `H/K × Dⁿ`
  gives a cell `G/K × Dⁿ`.
* `UniversalAdditiveGroupOver.induce hH : U(H; X) → U(G; G ×_H X)`, `[f] ↦ [G ×_H f]`;
  `induce_map`: naturality in `X`.
* `ComponentClass.induce_bijective`: for a compact Lie group `G`, the isomorphism classes of objects
  of `π₀(H, X)` correspond to those of `π₀(G, G ×_H X)`. For injectivity a path in
  `(G ×_H X)^K` over a path in `(G/H)^K` is moved into the fibre `X` by a path in the normalizer
  `NK`, which exists since `NK` has finitely many orbits in `(G/H)^K`
  (`exists_lift_path_normalizer`).
* `UniversalAdditiveGroupOver.induceEquiv`: **the isomorphism `U(H; X) ≅ U(G; G ×_H X)`**
  (T. tom Dieck, *Transformation Groups*, IV(1.21)); `induceEquiv_symm_mk`: its inverse is given by
  restriction to `H ×_H X ≅ X`.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory Metric MulAction
open scoped Manifold ContDiff

namespace TopComb

universe u v

local notation "I" => unitInterval

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {H : Subgroup G}

/-! ### Induced spaces and complexes -/

namespace GSpaceCat

variable (H) in
/-- The induced `G`-space `G ×_H X` of an `H`-space `X`. -/
abbrev induce (X : GSpaceCat.{u} H) : GSpaceCat.{u} G := ⟨TwistedProduct H X⟩

/-- The induced map `G ×_H f`. -/
def induceHom {Z X : GSpaceCat.{u} H} (f : Z ⟶ X) : induce H Z ⟶ induce H X where
  toFun := ⟨TwistedProduct.map f.toFun f.map_smul, TwistedProduct.continuous_map f.toFun.continuous⟩
  map_smul := TwistedProduct.map_smul _ _

theorem induceHom_mk {Z X : GSpaceCat.{u} H} (f : Z ⟶ X) (g : G) (z : Z) :
    (induceHom f).toFun (TwistedProduct.mk g z) = TwistedProduct.mk g (f.toFun z) :=
  TwistedProduct.map_mk _ _ g z

theorem induceHom_comp {Z X Y : GSpaceCat.{u} H} (f : Z ⟶ X) (φ : X ⟶ Y) :
    induceHom (f ≫ φ) = induceHom f ≫ induceHom φ :=
  hom_ext_apply fun z ↦ by
    obtain ⟨g, a, rfl⟩ := TwistedProduct.mk_surjective z
    change _ = (induceHom φ).toFun ((induceHom f).toFun _)
    rw [induceHom_mk, induceHom_mk, induceHom_mk]
    rfl

end GSpaceCat

omit [IsTopologicalGroup G] in
theorem isClosed_map_subtype (hH : IsClosed (H : Set G)) {K : Subgroup H}
    (hK : IsClosed (K : Set H)) : IsClosed (K.map H.subtype : Set G) := by
  rw [Subgroup.coe_map]
  exact hH.isClosedEmbedding_subtypeVal.isClosedMap _ hK

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem mk_one_mem_fixedSet {X : Type*} [MulAction H X] {K : Subgroup H} {x : X}
    (hx : x ∈ fixedSet K X) :
    (TwistedProduct.mk 1 x : TwistedProduct H X) ∈ fixedSet (K.map H.subtype) _ := by
  rintro _ ⟨k, hk, rfl⟩
  exact (TwistedProduct.mk_one_smul k x).symm.trans (by rw [hx k hk])

/-- The cells of the induced space: `H/K × Dⁿ` gives `G/K × Dⁿ`. -/
def FiniteCellData.induce (hH : IsClosed (H : Set G)) {Z : GSpaceCat.{u} H}
    (D : FiniteCellData Z) : FiniteCellData (GSpaceCat.induce H Z) where
  ι := D.ι
  finite := D.finite
  isotropy i := (D.isotropy i).map H.subtype
  isClosed_isotropy i := isClosed_map_subtype hH (D.isClosed_isotropy i)
  charMap i := ⟨fun x ↦ TwistedProduct.mk 1 (D.charMap i x),
    TwistedProduct.continuous_mk_one.comp (D.charMap i).continuous⟩
  smul_charMap i k hk x := mk_one_mem_fixedSet (fun h hh ↦ D.smul_charMap i h hh x) k hk
  injective {_ i j g g' x y} hx hy e := by
    change g • TwistedProduct.mk 1 (D.charMap i x) = g' • TwistedProduct.mk 1 (D.charMap j y) at e
    rw [TwistedProduct.smul_mk, TwistedProduct.smul_mk, mul_one, mul_one,
      TwistedProduct.mk_eq_mk_iff] at e
    obtain ⟨h, rfl, e⟩ := e
    obtain ⟨h1, h2, h3⟩ := D.injective (g := 1) (h := h) hx hy (by rwa [one_smul])
    exact ⟨h1, h2, h, by simpa using h3, by simp⟩
  dim_eq {_ _ i j g g' x y} hx hy e := by
    change g • TwistedProduct.mk 1 (D.charMap i x) = g' • TwistedProduct.mk 1 (D.charMap j y) at e
    rw [TwistedProduct.smul_mk, TwistedProduct.smul_mk, TwistedProduct.mk_eq_mk_iff] at e
    obtain ⟨h, -, e⟩ := e
    exact D.dim_eq (g := 1) (h := h) hx hy (by rwa [one_smul])
  exists_eq z := by
    obtain ⟨g, a, rfl⟩ := TwistedProduct.mk_surjective z
    obtain ⟨n, i, h, x, hx, rfl⟩ := D.exists_eq a
    refine ⟨n, i, g * h, x, hx, ?_⟩
    change (g * h) • TwistedProduct.mk 1 (D.charMap i x) = _
    rw [TwistedProduct.smul_mk, mul_one, TwistedProduct.mk_mul_smul]
  boundary i x hx := by
    obtain ⟨m, hm, j, h, y, hy, e⟩ := D.boundary i x hx
    refine ⟨m, hm, j, h, y, hy, ?_⟩
    change (h : G) • TwistedProduct.mk 1 (D.charMap j y) = TwistedProduct.mk 1 (D.charMap i x)
    rw [← TwistedProduct.mk_one_smul, e]

/-- The induced complex `G ×_H Z` of a finite `H`-complex `Z`. -/
def FiniteGComplex.induce [CompactSpace G] [T2Space G] (hH : IsClosed (H : Set G))
    (Z : FiniteGComplex H) : FiniteGComplex G :=
  have := Z.t2Space
  have : T2Space (GSpaceCat.induce H Z.space) := TwistedProduct.t2Space hH _
  (Z.cellData.induce hH).toComplex

theorem FiniteGComplex.induce_space [CompactSpace G] [T2Space G] (hH : IsClosed (H : Set G))
    (Z : FiniteGComplex H) : (Z.induce hH).space = GSpaceCat.induce H Z.space := rfl

/-! ### Induction on the component category -/

namespace ComponentClass

variable {X : GSpaceCat.{u} H}

/-- The class of `G/K → G ×_H X` for a class `H/K → X`. -/
def induce (hH : IsClosed (H : Set G)) (c : ComponentClass H X) :
    ComponentClass G (GSpaceCat.induce H X) :=
  .ofPoint _ (isClosed_map_subtype hH c.exists_eq_ofPoint.choose_spec.choose)
    (mk_one_mem_fixedSet c.exists_eq_ofPoint.choose_spec.choose_spec.choose_spec.choose)

theorem induce_ofPoint (hH : IsClosed (H : Set G)) {K : Subgroup H} (hK : IsClosed (K : Set H))
    {x : X} (hx : x ∈ fixedSet K X) : induce hH (.ofPoint K hK hx) =
      .ofPoint _ (isClosed_map_subtype hH hK) (mk_one_mem_fixedSet hx) := by
  let c : ComponentClass H X := .ofPoint K hK hx
  obtain ⟨h, hh, hj⟩ := ofPoint_eq_ofPoint_iff.1
    c.exists_eq_ofPoint.choose_spec.choose_spec.choose_spec.choose_spec.symm
  refine ofPoint_eq_ofPoint_iff.2 ⟨h, fun g ↦ ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨h⁻¹ * k * h, (hh k).1 hk, rfl⟩
  · rintro ⟨k, hk, e⟩
    have e' : g = ((h * k * h⁻¹ : H) : G) := by
      change (k : G) = _ at e
      push_cast
      rw [e]
      group
    rw [e']
    exact ⟨_, (hh (h * k * h⁻¹)).2 (by rwa [show h⁻¹ * (h * k * h⁻¹) * h = k by group]), rfl⟩
  · rw [← TwistedProduct.mk_one_smul]
    exact ⟨hj.somePath.map TwistedProduct.continuous_mk_one, fun t ↦
      mk_one_mem_fixedSet (hj.somePath_mem t)⟩

end ComponentClass

namespace UniversalAdditiveGroupOver

variable [CompactSpace G] [T2Space G] [FiniteFixedOrbits G] [CompactSpace H] [FiniteFixedOrbits H]
  {X Y : GSpaceCat.{u} H}

/-- **The homomorphism `U(H; X) → U(G; G ×_H X)`** with `[f] ↦ [G ×_H f]`
(tom Dieck IV(1.21)). -/
def induce (hH : IsClosed (H : Set G)) :
    UniversalAdditiveGroupOver X →+ UniversalAdditiveGroupOver (GSpaceCat.induce H X) :=
  ofClasses fun c ↦ orbitClass (c.induce hH)

theorem induce_orbitClass (hH : IsClosed (H : Set G)) (c : ComponentClass H X) :
    induce hH (orbitClass c) = orbitClass (c.induce hH) := ofClasses_orbitClass _ c

theorem induce_mk (hH : IsClosed (H : Set G)) {Z : FiniteGComplex H} (f : Z.space ⟶ X) :
    induce hH (mk f) = mk (Z := Z.induce hH) (GSpaceCat.induceHom f) := by
  have := Z.t2Space
  have : T2Space (GSpaceCat.induce H Z.space) := TwistedProduct.t2Space hH _
  refine (ofClasses_mk _ f).trans (Eq.symm ?_)
  refine ((Z.cellData.induce hH).apply_toComplex (of _) (GSpaceCat.induceHom f)).trans ?_
  refine finsum_congr fun p ↦ congrArg _ (congrArg orbitClass (Eq.symm ?_))
  refine (ComponentClass.induce_ofPoint hH _ _).trans
    (ComponentClass.ofPoint_eq_of_smul 1 (fun h ↦ ?_) ?_)
  · rw [inv_one, one_mul, mul_one]
    rfl
  · rw [one_smul]
    exact (GSpaceCat.induceHom_mk f 1 _).symm

/-- The homomorphisms `U(H; X) → U(G; G ×_H X)` are natural in `X`. -/
theorem induce_map (hH : IsClosed (H : Set G)) (φ : X ⟶ Y) (x : UniversalAdditiveGroupOver X) :
    induce hH (map φ x) = map (GSpaceCat.induceHom φ) (induce hH x) := by
  obtain ⟨Z, f, rfl⟩ := mk_surjective x
  rw [map_mk, induce_mk, induce_mk, GSpaceCat.induceHom_comp]
  exact (map_mk (Z := Z.induce hH) (GSpaceCat.induceHom φ) (GSpaceCat.induceHom f)).symm

end UniversalAdditiveGroupOver

/-! ### Paths in `(G/H)^K` -/

/-- Compact Lie groups have the finiteness property `FiniteFixedOrbits`. -/
theorem FiniteFixedOrbits.of_isFiniteDimRealLieGroup {G : Type u} [Group G] [TopologicalSpace G]
    [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) : FiniteFixedOrbits G := by
  obtain ⟨_, d, cs, h⟩ := hG
  let _ := cs
  have : LieGroup (𝓡 d) ∞ G := h
  exact .of_lieGroup (𝓡 d)

/-- **Paths in `(G/H)^K` are moved by paths in the normalizer `NK`**: a path `c` in `(G/H)^K`
starting at `eH` has the form `c(t) = n(t) H` for a path `n` in `NK` starting at `e`. The group `NK`
has finitely many orbits in `(G/H)^K`, so `c` runs in the orbit of `eH`. -/
theorem exists_lift_path_normalizer [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hH : IsClosed (H : Set G)) {K : Subgroup G}
    (hK : IsClosed (K : Set G)) (c : C(I, G ⧸ H)) (hc : ∀ t, ∀ k ∈ K, k • c t = c t)
    (h0 : c 0 = ((1 : G) : G ⧸ H)) : ∃ n : C(I, G), n 0 = 1 ∧
      (∀ t, n t ∈ Subgroup.normalizer (K : Set G)) ∧ ∀ t, ((n t : G) : G ⧸ H) = c t := by
  have := hG.t2Space
  have := FiniteFixedOrbits.of_isFiniteDimRealLieGroup hG
  let N := Subgroup.normalizer (K : Set G)
  have hN : IsClosed (N : Set G) := Subgroup.isClosed_normalizer hK
  have : CompactSpace N := isCompact_iff_compactSpace.1 hN.isCompact
  let L : Subgroup N := H.subgroupOf N
  have hL : IsClosed (L : Set N) := hH.preimage continuous_subtype_val
  have : CompactSpace L := isCompact_iff_compactSpace.1 hL.isCompact
  have hT : T2Space (G ⧸ H) := inferInstance
  -- `c` runs in the orbit of `eH`
  have horb : ∀ t, ∃ n ∈ N, ((n : G) : G ⧸ H) = c t := by
    let F := fixedPointsNormalizer K H
    have : T2Space F := inferInstanceAs (T2Space {q : G ⧸ H // q ∈ F})
    have hfin : Finite (orbitRel.Quotient N F) := FiniteFixedOrbits.finite K H hK hH
    have hT2 : T2Space (orbitRel.Quotient N F) := t2Space_orbitRel_quotient
    let c' : I → orbitRel.Quotient N F := fun t ↦ Quotient.mk _ ⟨c t, hc t⟩
    have hc' : Continuous c' := continuous_quotient_mk'.comp (c.continuous.subtype_mk _)
    intro t
    have h1 : c' t = c' 0 := hc'.isConst_of_preconnectedSpace _ _
    obtain ⟨n, hn⟩ : ∃ n : N, n • (⟨c 0, hc 0⟩ : F) = ⟨c t, hc t⟩ := Quotient.exact h1
    refine ⟨n, n.2, ?_⟩
    have h2 : (n : G) • c 0 = c t := congrArg Subtype.val hn
    rw [← h2, h0]
    exact congrArg _ (mul_one _).symm
  -- `L \ N → G/H`, `L n ↦ n⁻¹ H`
  let j : orbitRel.Quotient L N → G ⧸ H :=
    Quotient.lift (s := orbitRel L N) (fun n ↦ (((n : G)⁻¹ : G) : G ⧸ H)) (by
      rintro _ n ⟨l, rfl⟩
      refine QuotientGroup.eq.2 ?_
      change (((l : N) : G) * n)⁻¹⁻¹ * (n : G)⁻¹ ∈ H
      rw [inv_inv, mul_inv_cancel_right]
      exact l.2)
  have hjc : Continuous j := (QuotientGroup.continuous_mk.comp
    (continuous_inv.comp continuous_subtype_val)).quotient_lift _
  have hji : Function.Injective j := by
    intro p q h
    induction p using Quotient.inductionOn with
    | _ n =>
      induction q using Quotient.inductionOn with
      | _ m =>
        have h1 : (n : G)⁻¹⁻¹ * (m : G)⁻¹ ∈ H := QuotientGroup.eq.1 h
        rw [inv_inv] at h1
        exact Quotient.sound (s := orbitRel L N) ⟨⟨n * m⁻¹, h1⟩, by
          change n * m⁻¹ * m = n
          group⟩
  have hje := hjc.isClosedEmbedding hji
  have hrange : ∀ t, c t ∈ range j := fun t ↦ by
    obtain ⟨n, hn, h⟩ := horb t
    refine ⟨Quotient.mk _ (⟨n, hn⟩⁻¹ : N), Eq.trans ?_ h⟩
    change (((n : G)⁻¹⁻¹ : G) : G ⧸ H) = _
    rw [inv_inv]
  let f : C(I, orbitRel.Quotient L N) := ⟨fun t ↦ hje.isEmbedding.toHomeomorph.symm ⟨c t, hrange t⟩,
    by fun_prop⟩
  have hf : ∀ t, j (f t) = c t := fun t ↦
    congrArg Subtype.val (hje.isEmbedding.toHomeomorph.apply_symm_apply ⟨c t, hrange t⟩)
  have hLie := isFiniteDimRealLieGroup_subgroup_of_isClosed
    (isFiniteDimRealLieGroup_subgroup_of_isClosed hG N hN) L hL
  obtain ⟨m, hm, hm0⟩ := exists_lift_path_of_mk_eq hLie f (x₀ := (1 : N)) (hji (by
    rw [hf, h0]
    exact congrArg _ (inv_one (G := G))))
  refine ⟨⟨fun t ↦ ((m t : N) : G)⁻¹, by fun_prop⟩, ?_, fun t ↦ inv_mem (m t).2, fun t ↦ ?_⟩
  · change ((m 0 : N) : G)⁻¹ = 1
    rw [hm0]
    exact inv_one
  · rw [← hf, ← hm]
    rfl

/-! ### The isomorphism -/

namespace ComponentClass

variable [CompactSpace G] {X : GSpaceCat.{u} H}

variable (H X) in
/-- The projection `G ×_H X → G/H`. -/
def induceProj : C(GSpaceCat.induce H X, G ⧸ H) :=
  ⟨TwistedProduct.lift (fun g _ ↦ (g : G ⧸ H)) fun g h _ ↦ QuotientGroup.eq.2 (by simp),
    TwistedProduct.continuous_lift (QuotientGroup.continuous_mk.comp continuous_fst)⟩

omit [CompactSpace G] in
theorem induceProj_mk (g : G) (x : X) :
    induceProj H X (TwistedProduct.mk g x) = (g : G ⧸ H) := by
  exact TwistedProduct.lift_mk (H := H) (A := X) (fun g _ ↦ (g : G ⧸ H))
    (fun g h _ ↦ QuotientGroup.eq.2 (by simp)) g x

omit [CompactSpace G] in
theorem induceProj_smul (g : G) (z : GSpaceCat.induce H X) :
    induceProj H X (g • z) = g • induceProj H X z := by
  obtain ⟨g', x, rfl⟩ := TwistedProduct.mk_surjective z
  rw [TwistedProduct.smul_mk, induceProj_mk, induceProj_mk]
  rfl

omit [CompactSpace G] in
/-- Every object `G/K → G ×_H X` is isomorphic to an induced one. -/
theorem induce_surjective (hH : IsClosed (H : Set G)) :
    Function.Surjective (induce hH : ComponentClass H X → _) := by
  intro c
  obtain ⟨K, hK, z, hz, rfl⟩ := c.exists_eq_ofPoint
  obtain ⟨u, x, rfl⟩ := TwistedProduct.mk_surjective z
  have key : ∀ k ∈ K, ∃ h : H, (h : G) = u⁻¹ * k * u ∧ h • x = x := by
    intro k hk
    have h1 := hz k hk
    rw [TwistedProduct.smul_mk, TwistedProduct.mk_eq_mk_iff] at h1
    obtain ⟨h, h1, h2⟩ := h1
    refine ⟨h⁻¹, ?_, by rw [inv_smul_eq_iff, ← h2]⟩
    rw [eq_comm, Subgroup.coe_inv, eq_inv_iff_mul_eq_one]
    calc u⁻¹ * k * u * h = u⁻¹ * (k * u * h) := by group
      _ = 1 := by rw [← h1, inv_mul_cancel]
  let K₀ : Subgroup H := (K.comap (MulAut.conj u).toMonoidHom).comap H.subtype
  have hK₀ : ∀ h : H, h ∈ K₀ ↔ u * h * u⁻¹ ∈ K := fun _ ↦ Iff.rfl
  have hK₀c : IsClosed (K₀ : Set H) := hK.preimage (f := fun h : H ↦ u * h * u⁻¹) (by fun_prop)
  have hx : x ∈ fixedSet K₀ X := fun h hh ↦ by
    obtain ⟨h', h1, h2⟩ := key _ ((hK₀ h).1 hh)
    rwa [show h' = h from Subtype.ext (h1.trans (by group))] at h2
  refine ⟨.ofPoint K₀ hK₀c hx, ?_⟩
  rw [induce_ofPoint]
  refine (ofPoint_eq_of_smul u (fun k ↦ ⟨fun hk ↦ ?_, ?_⟩) ?_).symm
  · obtain ⟨h, h1, -⟩ := key k hk
    refine ⟨h, (hK₀ h).2 ?_, h1⟩
    rw [h1]
    convert hk using 1
    group
  · rintro ⟨h, hh, h1⟩
    have h2 := (hK₀ h).1 hh
    rw [show (h : G) = u⁻¹ * k * u from h1] at h2
    convert h2 using 1
    group
  · rw [TwistedProduct.smul_mk, mul_one]

/-- For a compact Lie group, objects of `π₀(H, X)` are isomorphic if the induced objects are. -/
theorem induce_injective (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) :
    Function.Injective (induce hH : ComponentClass H X → _) := by
  intro c c' e
  obtain ⟨K, hK, x, hx, rfl⟩ := c.exists_eq_ofPoint
  obtain ⟨K', hK', x', hx', rfl⟩ := c'.exists_eq_ofPoint
  rw [induce_ofPoint, induce_ofPoint, ofPoint_eq_ofPoint_iff] at e
  obtain ⟨g, hg, hj⟩ := e
  have hKG := isClosed_map_subtype hH hK
  let p : C(I, GSpaceCat.induce H X) := hj.somePath.toContinuousMap
  have hp : ∀ t, p t ∈ fixedSet (K.map H.subtype) _ := hj.somePath_mem
  have hp0 : p 0 = TwistedProduct.mk 1 x := hj.somePath.source
  have hp1 : p 1 = g • TwistedProduct.mk 1 x' := hj.somePath.target
  obtain ⟨n, hn0, hnN, hn⟩ := exists_lift_path_normalizer hG hH hKG
    ((induceProj H X).comp p) (fun t k hk ↦ by
      change k • induceProj H X (p t) = induceProj H X (p t)
      rw [← induceProj_smul, hp t k hk]) (by
      change induceProj H X (p 0) = _
      rw [hp0, induceProj_mk])
  -- the path `n(t)⁻¹ p(t)` lies in the fibre `X`
  let q : C(I, GSpaceCat.induce H X) := ⟨fun t ↦ (n t)⁻¹ • p t, by fun_prop⟩
  have hιe := TwistedProduct.isClosedEmbedding_mk_one (A := X) hH
  have hq : ∀ t, q t ∈ range fun a : X ↦ (TwistedProduct.mk 1 a : TwistedProduct H X) := fun t ↦ by
    obtain ⟨u, a, hu⟩ := TwistedProduct.mk_surjective (q t)
    have h1 : induceProj H X (q t) = ((1 : G) : G ⧸ H) := by
      change induceProj H X ((n t)⁻¹ • p t) = _
      rw [induceProj_smul]
      change (n t)⁻¹ • ((induceProj H X).comp p) t = _
      rw [← hn, MulAction.Quotient.smul_mk, smul_eq_mul, inv_mul_cancel]
    rw [← hu, induceProj_mk] at h1
    have h2 : u ∈ H := by simpa using QuotientGroup.eq.1 h1.symm
    refine ⟨(⟨u, h2⟩ : H) • a, Eq.trans ?_ hu⟩
    change TwistedProduct.mk 1 _ = _
    rw [TwistedProduct.mk_one_smul, TwistedProduct.smul_mk, mul_one]
  let r : C(I, X) := ⟨fun t ↦ hιe.isEmbedding.toHomeomorph.symm ⟨q t, hq t⟩, by fun_prop⟩
  have hr : ∀ t, (TwistedProduct.mk 1 (r t) : TwistedProduct H X) = q t := fun t ↦
    congrArg Subtype.val (hιe.isEmbedding.toHomeomorph.apply_symm_apply ⟨q t, hq t⟩)
  have hrK : ∀ t, r t ∈ fixedSet K X := fun t k hk ↦ by
    refine hιe.injective ?_
    change TwistedProduct.mk 1 (k • r t) = TwistedProduct.mk 1 (r t)
    rw [TwistedProduct.mk_one_smul, hr]
    change (k : G) • (n t)⁻¹ • p t = (n t)⁻¹ • p t
    have h1 : n t * k * (n t)⁻¹ ∈ K.map H.subtype :=
      (Subgroup.mem_normalizer_iff.1 (hnN t) k).1 ⟨k, hk, rfl⟩
    rw [eq_inv_smul_iff, smul_smul, smul_smul]
    exact (congrArg (· • p t) (by group)).trans (hp t _ h1)
  have hr0 : r 0 = x := hιe.injective (by
    rw [hr]
    change (n 0)⁻¹ • p 0 = _
    rw [hn0, hp0, inv_one, one_smul])
  have hh : (n 1)⁻¹ * g ∈ H := by
    refine QuotientGroup.eq.1 ((hn 1).trans ?_)
    change induceProj H X (p 1) = _
    rw [hp1, TwistedProduct.smul_mk, mul_one, induceProj_mk]
  let h : H := ⟨(n 1)⁻¹ * g, hh⟩
  have hr1 : r 1 = h • x' := hιe.injective (by
    rw [hr, TwistedProduct.mk_one_smul]
    change (n 1)⁻¹ • p 1 = ((n 1)⁻¹ * g) • _
    rw [hp1, mul_smul])
  refine ofPoint_eq_ofPoint_iff.2 ⟨h, fun k ↦ ?_, ⟨⟨r, hr0, hr1⟩, hrK⟩⟩
  have hmem : ∀ {L : Subgroup H} (a : H), (a : G) ∈ L.map H.subtype ↔ a ∈ L := fun {L} a ↦
    ⟨fun ⟨b, hb, e⟩ ↦ (Subtype.ext e : b = a) ▸ hb, fun ha ↦ ⟨a, ha, rfl⟩⟩
  rw [← hmem, ← hmem, Subgroup.mem_normalizer_iff.1 (hnN 1) k, hg]
  refine iff_of_eq (congrArg (· ∈ K'.map H.subtype) ?_)
  change g⁻¹ * (n 1 * k * (n 1)⁻¹) * g = ((n 1)⁻¹ * g)⁻¹ * k * ((n 1)⁻¹ * g)
  group

theorem induce_bijective (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) :
    Function.Bijective (induce hH : ComponentClass H X → _) :=
  ⟨induce_injective hG hH, induce_surjective hH⟩

end ComponentClass

namespace UniversalAdditiveGroupOver

variable [CompactSpace G] [T2Space G] [FiniteFixedOrbits G] [CompactSpace H] [FiniteFixedOrbits H]
  (X : GSpaceCat.{u} H)

/-- **The isomorphism `U(H; X) ≅ U(G; G ×_H X)`**, `[f] ↦ [G ×_H f]`, for a closed subgroup `H` of
a compact Lie group `G` (tom Dieck IV(1.21)). -/
def induceEquiv (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hH : IsClosed (H : Set G)) :
    UniversalAdditiveGroupOver X ≃+ UniversalAdditiveGroupOver (GSpaceCat.induce H X) :=
  ((basis X).equiv (basis (GSpaceCat.induce H X))
    (Equiv.ofBijective _ (ComponentClass.induce_bijective hG hH))).toAddEquiv

theorem induceEquiv_apply (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) (x : UniversalAdditiveGroupOver X) :
    induceEquiv X hG hH x = induce hH x := by
  refine DFunLike.congr_fun (hom_ext_orbitClass (φ := (induceEquiv X hG hH).toAddMonoidHom)
    (ψ := induce hH) fun c ↦ ?_) x
  rw [induce_orbitClass, ← basis_apply, ← basis_apply]
  exact (basis X).equiv_apply _ _ _

theorem induceEquiv_mk (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) {Z : FiniteGComplex H} (f : Z.space ⟶ X) :
    induceEquiv X hG hH (mk f) = mk (Z := Z.induce hH) (GSpaceCat.induceHom f) :=
  (induceEquiv_apply X hG hH _).trans (induce_mk hH f)

/-- **The inverse of `[f] ↦ [G ×_H f]`** is given by restriction to `H ×_H X ≅ X` (tom Dieck
IV(1.21)): let `F : Z → G ×_H X` be given and let the finite `H`-complex `W` be the subspace
`F⁻¹(H ×_H X)` of `Z`, embedded by `j`, with `f : W → X` the restriction of `F`. Then the inverse
maps `[F]` to `[f]`. -/
theorem induceEquiv_symm_mk (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hH : IsClosed (H : Set G)) {Z : FiniteGComplex G} (F : Z.space ⟶ GSpaceCat.induce H X)
    {W : FiniteGComplex H} (f : W.space ⟶ X) (j : C(W.space, Z.space))
    (hj : ∀ (h : H) w, j (h • w) = (h : G) • j w) (hinj : Function.Injective j)
    (hF : ∀ w, F.toFun (j w) = TwistedProduct.mk 1 (f.toFun w))
    (hr : ∀ z x, F.toFun z = TwistedProduct.mk 1 x → z ∈ range j) :
    (induceEquiv X hG hH).symm (mk F) = mk f := by
  have := Z.t2Space
  have : CompactSpace (GSpaceCat.induce H W.space) := (W.induce hH).compactSpace
  rw [AddEquiv.symm_apply_eq, induceEquiv_mk]
  have hwd : ∀ (g : G) (h : H) (w : W.space), (g * h) • j w = g • j (h • w) := fun g h w ↦ by
    rw [hj, mul_smul]
  let σ : GSpaceCat.induce H W.space ⟶ Z.space :=
    ⟨⟨TwistedProduct.lift (fun g w ↦ g • j w) hwd,
      TwistedProduct.continuous_lift (by fun_prop)⟩, fun g z ↦ by
        obtain ⟨g', w, rfl⟩ := TwistedProduct.mk_surjective z
        rw [TwistedProduct.smul_mk]
        change TwistedProduct.lift (fun g w ↦ g • j w) hwd (TwistedProduct.mk (g * g') w) =
          g • TwistedProduct.lift (fun g w ↦ g • j w) hwd (TwistedProduct.mk g' w)
        rw [TwistedProduct.lift_mk, TwistedProduct.lift_mk, mul_smul]⟩
  have hσ : ∀ g w, σ.toFun (TwistedProduct.mk g w) = g • j w := fun g w ↦
    TwistedProduct.lift_mk (fun g w ↦ g • j w) hwd g w
  have hFσ : ∀ g w, F.toFun (σ.toFun (TwistedProduct.mk g w)) =
      TwistedProduct.mk g (f.toFun w) := fun g w ↦ by
    rw [hσ, F.map_smul, hF, TwistedProduct.smul_mk, mul_one]
  have hbij : Function.Bijective σ.toFun := by
    refine ⟨fun a b h ↦ ?_, fun z ↦ ?_⟩
    · obtain ⟨g, w, rfl⟩ := TwistedProduct.mk_surjective a
      obtain ⟨g', w', rfl⟩ := TwistedProduct.mk_surjective b
      have h1 := congrArg F.toFun h
      rw [hFσ, hFσ, TwistedProduct.mk_eq_mk_iff] at h1
      obtain ⟨u, rfl, -⟩ := h1
      rw [hσ, hσ, hwd] at h
      rw [TwistedProduct.mk_mul_smul, hinj (smul_left_cancel g h)]
    · obtain ⟨g, x, h⟩ := TwistedProduct.mk_surjective (F.toFun z)
      obtain ⟨w, hw⟩ := hr (g⁻¹ • z) x (by
        rw [F.map_smul, ← h, TwistedProduct.smul_mk, inv_mul_cancel])
      exact ⟨TwistedProduct.mk g w, by rw [hσ, hw, smul_inv_smul]⟩
  let e : GSpaceCat.induce H W.space ≃ₜ Z.space :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij) σ.toFun.continuous
  have hσF : σ ≫ F = GSpaceCat.induceHom f := GSpaceCat.hom_ext_apply fun z ↦ by
    obtain ⟨g, w, rfl⟩ := TwistedProduct.mk_surjective z
    exact (hFσ g w).trans (GSpaceCat.induceHom_mk f g w).symm
  have hσF' : GSpaceCat.GHomotopic (σ ≫ F) (GSpaceCat.induceHom f) :=
    hσF ▸ GSpaceCat.gHomotopic_refl _
  exact ((of (GSpaceCat.induce H X)).congr' (Z₀ := W.induce hH) σ
    (GSpaceCat.isGHomotopyEquiv_of_homeomorph σ e fun _ ↦ rfl) hσF').symm

end UniversalAdditiveGroupOver

end TopComb
