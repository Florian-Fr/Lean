module

public import TopComb.TransformationGroups.DiscreteManifold
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# The discrete fundamental category for simply connected fixed point sets

Let `X` be a `G`-space whose fixed point sets are simply connected, as in (11.44), Exercise 5, of
Chapter I of T. tom Dieck, *Transformation Groups* (de Gruyter, 1987). Then a morphism of the
discrete fundamental category is determined by the homotopy class of its map of orbits
(`DiscreteFundamental.homClass_bijective`). For a closed subgroup `H` of finite index, `α : H/K → X`
and `β : G/L → X`, the morphisms from the induced object of `α` to `β` correspond to `[H/K, G/L]_H`
(`DiscreteFundamental.inducedClass_bijective`), and the irreducible morphisms of (11.35) to the
classes with injective representatives (`DiscreteFundamental.irreducibleClassEquiv`). The index
counts the orbits of type `H/K` in the restriction of `G/L`
(`DiscreteFundamental.index_of_simplyConnected`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Topology MulAction

universe u

namespace TopComb

/-! ### Homotopy classes of equivariant automorphisms -/

section Automorphisms

variable (G A : Type*) [Group G] [TopologicalSpace A] [MulAction G A]

variable {G A} in
/-- The equivariant map underlying an equivariant self-homeomorphism. -/
def autoMap (e : equivariantHomeomorphSubgroup G A) : EquivariantMap G A A where
  toContinuousMap := ⟨e.1, e.1.continuous⟩
  map_smul' := e.2

/-- The equivariant self-homeomorphisms which are equivariantly homotopic to the identity. -/
def autoHomotopicToId : Subgroup (equivariantHomeomorphSubgroup G A) where
  carrier := {e | EquivariantHomotopic (autoMap e) (EquivariantMap.id G A)}
  one_mem' := EquivariantHomotopic.refl _
  mul_mem' {e f} he hf := (EquivariantHomotopic.comp_right he (autoMap f)).trans hf
  inv_mem' {e} he := by
    have h := EquivariantHomotopic.comp_right he (autoMap e⁻¹)
    have h1 : (autoMap e).comp (autoMap e⁻¹) = EquivariantMap.id G A :=
      EquivariantMap.ext fun x => e.1.apply_symm_apply x
    rw [h1] at h
    exact h.symm

instance autoHomotopicToId_normal : (autoHomotopicToId G A).Normal where
  conj_mem n hn g := by
    have h := EquivariantHomotopic.comp_left (EquivariantHomotopic.comp_right hn (autoMap g⁻¹))
      (autoMap g)
    refine EquivariantHomotopic.trans h ?_
    have h1 : (autoMap g).comp ((EquivariantMap.id G A).comp (autoMap g⁻¹)) =
        EquivariantMap.id G A := EquivariantMap.ext fun x => g.1.apply_symm_apply x
    rw [h1]

/-- The group `π₀(Aut_G(A))` of equivariant homotopy classes of equivariant self-homeomorphisms. -/
abbrev AutoComponents : Type _ := equivariantHomeomorphSubgroup G A ⧸ autoHomotopicToId G A

variable {G A}

theorem autoComponents_mk_eq_iff (e f : equivariantHomeomorphSubgroup G A) :
    (e : AutoComponents G A) = f ↔ EquivariantHomotopic (autoMap e) (autoMap f) := by
  rw [QuotientGroup.eq]
  constructor
  · intro h
    have h1 := EquivariantHomotopic.comp_left h (autoMap e)
    have h2 : (autoMap e).comp (autoMap (e⁻¹ * f)) = autoMap f :=
      EquivariantMap.ext fun x => e.1.apply_symm_apply (f.1 x)
    rw [h2] at h1
    exact h1.symm
  · intro h
    have h1 := EquivariantHomotopic.comp_left h (autoMap e⁻¹)
    have h2 : (autoMap e⁻¹).comp (autoMap e) = EquivariantMap.id G A :=
      EquivariantMap.ext fun x => e.1.symm_apply_apply x
    rw [h2] at h1
    exact h1.symm

end Automorphisms

namespace DiscreteFundamental

variable {G X : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- Two equivariant maps from a homogeneous space are equivariantly homotopic if and only if they
are joined by a path in the space of equivariant maps. -/
theorem homotopic_iff_joined {G Z : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z] {K : Subgroup G}
    (a b : EquivariantMap G (G ⧸ K) Z) : EquivariantHomotopic a b ↔ Joined a b := by
  rw [equivariantHomotopic_iff_joined]
  refine ⟨fun h => ?_, fun h => h.map (fixedPointHomeomorph K).continuous⟩
  have := h.map (fixedPointHomeomorph K).symm.continuous
  change Joined ((fixedPointHomeomorph K).symm (fixedPointHomeomorph K a))
    ((fixedPointHomeomorph K).symm (fixedPointHomeomorph K b)) at this
  simpa only [Homeomorph.symm_apply_apply] using this

variable {x y z : DiscreteFundamental G X}

/-- The homotopy class of the map of orbits of a morphism. -/
def homClass : (x ⟶ y) → EquivariantHomotopyClasses G x.Orb y.Orb :=
  Quotient.lift (fun f : Arrow x y => EquivariantHomotopyClasses.mk f.base) (by
    rintro f g ⟨p, _⟩
    exact EquivariantHomotopyClasses.mk_eq_mk_iff.2 ((homotopic_iff_joined _ _).2 ⟨p⟩))

omit [ContinuousSMul G X] in
theorem homClass_arrow (f : Arrow x y) :
    homClass (arrow f) = EquivariantHomotopyClasses.mk f.base := rfl

/-- If the fixed point set `X^K` is simply connected, then so is the space of `G`-maps
`G/K → X`. -/
theorem simplyConnected_maps {G Z : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z] (K : Subgroup G)
    [SimplyConnectedSpace {a : Z // ∀ g ∈ K, g • a = a}] :
    SimplyConnectedSpace (EquivariantMap G (G ⧸ K) Z) :=
  (fixedPointHomeomorph K).toHomotopyEquiv.simplyConnectedSpace

/-- **Morphisms for simply connected fixed point sets**: if `X^H` is simply connected, then the
morphisms from `x : G/H → X` to `y : G/K → X` in the discrete fundamental category correspond to the
homotopy classes of `G`-maps `G/H → G/K`. -/
theorem homClass_bijective (x y : DiscreteFundamental G X)
    [SimplyConnectedSpace {a : X // ∀ g ∈ x.sub, g • a = a}] :
    Function.Bijective (homClass (x := x) (y := y)) := by
  have := simplyConnected_maps (Z := X) x.sub
  constructor
  · intro u v h
    obtain ⟨f, rfl⟩ := arrow_surjective u
    obtain ⟨g, rfl⟩ := arrow_surjective v
    obtain ⟨p⟩ := (homotopic_iff_joined _ _).1 (EquivariantHomotopyClasses.mk_eq_mk_iff.1 h)
    exact arrow_eq.2 ⟨p, Subsingleton.elim _ _⟩
  · intro c
    induction c using EquivariantHomotopyClasses.ind with
    | h a =>
      exact ⟨arrow ⟨a, Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath _ _)⟩, rfl⟩

omit [ContinuousSMul G X] in
/-- An injective equivariant map between homogeneous spaces of a compact group which underlies a
morphism is invertible. -/
theorem isIso_of_base_injective (f : Arrow x y) (hf : Function.Injective f.base) :
    IsIso (arrow f) := by
  have hs : Function.Surjective f.base := by
    intro q
    obtain ⟨g, hg⟩ := exists_smul_eq G (f.base x.basePt) q
    exact ⟨g • x.basePt, (f.base.map_smul g _).trans hg⟩
  let e : x.Orb ≃ₜ y.Orb := (Equiv.ofBijective f.base ⟨hf, hs⟩).toHomeomorphOfContinuousClosed
    f.base.continuous f.base.continuous.isClosedMap
  let τ : EquivariantMap G y.Orb x.Orb :=
    ⟨⟨e.symm, e.symm.continuous⟩, fun g q => e.injective (by
      have h1 : e (g • e.symm q) = g • e (e.symm q) := f.base.map_smul g _
      refine (e.apply_symm_apply _).trans ?_
      rw [e.apply_symm_apply] at h1
      exact h1.symm)⟩
  exact isIso_of_base_inverse f τ (EquivariantMap.ext e.symm_apply_apply)
    (EquivariantMap.ext e.apply_symm_apply)

omit [ContinuousSMul G X] in
/-- The orbit map underlying an isomorphism is injective. -/
theorem base_injective_of_isIso (f : Arrow x y) [IsIso (arrow f)] :
    Function.Injective f.base := by
  obtain ⟨g, _⟩ := arrow_surjective (inv (arrow f))
  obtain ⟨⟨e, he⟩, _⟩ := equivariantHomeomorph_of_equivariantMap_of_equivariantMap
    x.closed f.base g.base
  rw [← he]
  exact e.toHomeomorph.injective

/-- **Automorphisms for simply connected fixed point sets**: if `X^H` is simply connected, then the
automorphism group of `x : G/H → X` in the discrete fundamental category is the group
`π₀(Aut_G(G/H))`. -/
theorem exists_autoComponents_mulEquiv (x : DiscreteFundamental G X)
    [SimplyConnectedSpace {a : X // ∀ g ∈ x.sub, g • a = a}] :
    ∃ e : AutoComponents G x.Orb ≃* Aut x, ∀ σ : equivariantHomeomorphSubgroup G x.Orb,
      homClass (e σ).asIso.hom = EquivariantHomotopyClasses.mk (autoMap σ) := by
  have hb := homClass_bijective x x
  choose u hu using fun σ : equivariantHomeomorphSubgroup G x.Orb =>
    hb.2 (EquivariantHomotopyClasses.mk (autoMap σ))
  have hcomp (σ τ) : u τ ≫ u σ = u (σ * τ) := by
    apply hb.1
    rw [hu]
    obtain ⟨f, hf⟩ := arrow_surjective (u τ)
    obtain ⟨g, hg⟩ := arrow_surjective (u σ)
    have h1 := hu τ
    have h2 := hu σ
    rw [← hf, homClass_arrow, EquivariantHomotopyClasses.mk_eq_mk_iff] at h1
    rw [← hg, homClass_arrow, EquivariantHomotopyClasses.mk_eq_mk_iff] at h2
    rw [← hf, ← hg, arrow_comp, homClass_arrow, EquivariantHomotopyClasses.mk_eq_mk_iff]
    exact (EquivariantHomotopic.comp_right h2 f.base).trans
      (EquivariantHomotopic.comp_left h1 (autoMap σ))
  let φ : equivariantHomeomorphSubgroup G x.Orb →* Aut x :=
    { toFun := fun σ =>
        have := IsEICategory.isIso_of_endo (u σ)
        .of (asIso (u σ))
      map_one' := Aut.ext (Iso.ext (hb.1 (hu 1)))
      map_mul' := fun σ τ => Aut.ext (Iso.ext (hcomp σ τ).symm) }
  have hφ (σ) : homClass (φ σ).asIso.hom = EquivariantHomotopyClasses.mk (autoMap σ) := hu σ
  have hs : Function.Surjective φ := by
    intro a
    obtain ⟨f, hf⟩ := arrow_surjective a.asIso.hom
    obtain ⟨⟨e, he⟩, _⟩ := equivariantHomeomorph_of_equivariantMap_of_equivariantMap
      x.closed f.base f.base
    refine ⟨⟨e.toHomeomorph, e.map_smul⟩, Aut.ext (Iso.ext (hb.1 ?_))⟩
    rw [hφ, ← hf, homClass_arrow]
    exact congrArg _ (EquivariantMap.ext fun q => congrFun he q)
  have hk : φ.ker = autoHomotopicToId G x.Orb := by
    ext σ
    rw [MonoidHom.mem_ker]
    constructor
    · intro h
      have h1 := hφ σ
      rw [h] at h1
      exact (EquivariantHomotopyClasses.mk_eq_mk_iff.1 h1).symm
    · intro h
      refine Aut.ext (Iso.ext (hb.1 ?_))
      rw [hφ]
      exact EquivariantHomotopyClasses.mk_eq_mk_iff.2 h
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hk.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ hs), hφ⟩

/-! ### Morphisms from induced objects -/

section Induced

open DiscreteSubgroup

variable {H : Subgroup G} [IsClosed (H : Set G)] [CompactSpace H] [Finite (G ⧸ H)]
  (x x' : DiscreteFundamental H X) (y y' : DiscreteFundamental G X)

variable {x y} in
/-- The restriction to `H/K` of the orbit map `G/K → G/L` of a morphism from an induced object. -/
def restrictBase (f : Arrow ((changeGroup X H).obj x) y) : EquivariantMap H x.Orb y.Orb :=
  (expand (X := y.Orb) x.sub).symm f.base

/-- The homotopy class in `[H/K, G/L]_H` of a morphism from the object induced by `α : H/K → X` to
`β : G/L → X`. -/
def inducedClass : ((changeGroup X H).obj x ⟶ y) → EquivariantHomotopyClasses H x.Orb y.Orb :=
  Quotient.lift (fun f : Arrow ((changeGroup X H).obj x) y =>
    EquivariantHomotopyClasses.mk (restrictBase f)) (by
      rintro f g ⟨p, _⟩
      exact EquivariantHomotopyClasses.mk_eq_mk_iff.2 ((homotopic_iff_joined _ _).2
        ⟨p.map (expand (X := y.Orb) x.sub).symm.continuous⟩))

variable {x y} in
theorem inducedClass_arrow (f : Arrow ((changeGroup X H).obj x) y) :
    inducedClass x y (arrow f) = EquivariantHomotopyClasses.mk (restrictBase f) := rfl

/-- If `X^K` is simply connected, then the morphisms from the object induced by `α : H/K → X` to
`β : G/L → X` correspond to the `H`-homotopy classes of `H`-maps `H/K → G/L`. -/
theorem inducedClass_bijective
    [SimplyConnectedSpace {a : X // ∀ g ∈ x.sub.map H.subtype, g • a = a}] :
    Function.Bijective (inducedClass x y) := by
  have : SimplyConnectedSpace {a : X // ∀ g ∈ ((changeGroup X H).obj x).sub, g • a = a} :=
    ‹SimplyConnectedSpace {a : X // ∀ g ∈ x.sub.map H.subtype, g • a = a}›
  have hb := homClass_bijective ((changeGroup X H).obj x) y
  constructor
  · intro u v h
    obtain ⟨f, rfl⟩ := arrow_surjective u
    obtain ⟨g, rfl⟩ := arrow_surjective v
    apply hb.1
    have h1 := ((homotopic_iff_joined _ _).1 (EquivariantHomotopyClasses.mk_eq_mk_iff.1 h)).map
      (expand (X := y.Orb) x.sub).continuous
    refine EquivariantHomotopyClasses.mk_eq_mk_iff.2 ((homotopic_iff_joined _ _).2 ?_)
    have e1 := (expand (X := y.Orb) x.sub).apply_symm_apply f.base
    have e2 := (expand (X := y.Orb) x.sub).apply_symm_apply g.base
    exact e1 ▸ e2 ▸ h1
  · intro c
    induction c using EquivariantHomotopyClasses.ind with
    | h a =>
      obtain ⟨u, hu⟩ := hb.2 (EquivariantHomotopyClasses.mk (expand (X := y.Orb) x.sub a))
      obtain ⟨f, rfl⟩ := arrow_surjective u
      refine ⟨arrow f, EquivariantHomotopyClasses.mk_eq_mk_iff.2 ((homotopic_iff_joined _ _).2 ?_)⟩
      have h1 := ((homotopic_iff_joined _ _).1 (EquivariantHomotopyClasses.mk_eq_mk_iff.1 hu)).map
        (expand (X := y.Orb) x.sub).symm.continuous
      change Joined _ ((expand (X := y.Orb) x.sub).symm (expand (X := y.Orb) x.sub a)) at h1
      rw [Homeomorph.symm_apply_apply] at h1
      exact h1

omit [ContinuousSMul G X] [CompactSpace H] [Finite (G ⧸ H)] [IsClosed (H : Set G)]
  [CompactSpace G] in
/-- The value at `eK` does not change under the restriction of a `G`-map `G/K → G/L` to `H/K`. -/
theorem expand_symm_apply_one (K : Subgroup H) (y : DiscreteFundamental G X)
    (f : EquivariantMap G (G ⧸ K.map H.subtype) y.Orb) :
    (expand (X := y.Orb) K).symm f ((1 : H) : H ⧸ K) = f ((1 : G) : G ⧸ K.map H.subtype) := by
  have h := expand_one K ((expand (X := y.Orb) K).symm f)
  rw [Homeomorph.apply_symm_apply] at h
  exact h.symm

variable {x x' y y'}

theorem restrictBase_comp (f : Arrow ((changeGroup X H).obj x) y) (b : Arrow y y') :
    restrictBase (f.comp b) = (b.base.restrictSubgroup H).comp (restrictBase f) := by
  refine (fixedPointEquiv x.sub).injective (Subtype.ext ?_)
  refine (expand_symm_apply_one x.sub y' (b.base.comp f.base)).trans ?_
  exact congrArg b.base (expand_symm_apply_one x.sub y f.base).symm

omit [CompactSpace G] [Finite (G ⧸ H)] in
/-- Extension from `H/K` to `G/K` is compatible with composition, for maps into any `G`-space. -/
theorem expand_comp_baseExpand {Z : Type u} [TopologicalSpace Z] [MulAction G Z]
    [ContinuousSMul G Z] (a : EquivariantMap H x.Orb x'.Orb) (b : EquivariantMap H x'.Orb Z) :
    (expand x'.sub b).comp (baseExpand x x' a) = expand x.sub (b.comp a) := by
  refine (fixedPointEquiv (x.sub.map H.subtype)).injective (Subtype.ext ?_)
  change expand x'.sub b (baseExpand x x' a (indObj x).obj.basePt) = _
  rw [baseExpand_one, expand_embed]
  exact (expand_one x.sub (b.comp a)).symm

theorem restrictBase_indArrow_comp (a : Arrow x x') (f : Arrow ((changeGroup X H).obj x') y) :
    restrictBase (x := x) ((indArrow a).comp f) = (restrictBase f).comp a.base := by
  refine (expand (X := y.Orb) x.sub).injective (((expand (X := y.Orb) x.sub).apply_symm_apply
    _).trans ?_)
  refine Eq.trans ?_ (expand_comp_baseExpand a.base (restrictBase f))
  exact congrArg (fun t => EquivariantMap.comp t (baseExpand x x' a.base))
    ((expand (X := y.Orb) x'.sub).apply_symm_apply f.base).symm

/-- `[u ≫ b] = [b] ∘ [u]`. -/
theorem inducedClass_comp (u : (changeGroup X H).obj x ⟶ y) (b : Arrow y y') :
    inducedClass x y' (u ≫ arrow b) =
      EquivariantHomotopyClasses.postcomp (b.base.restrictSubgroup H) (inducedClass x y u) := by
  obtain ⟨f, rfl⟩ := arrow_surjective u
  exact congrArg EquivariantHomotopyClasses.mk (restrictBase_comp f b)

/-- `[F(a) ≫ u] = [u] ∘ [a]`. -/
theorem inducedClass_map_comp (a : Arrow x x') (u : (changeGroup X H).obj x' ⟶ y) :
    inducedClass x y ((changeGroup X H).map (arrow a) ≫ u) =
      EquivariantHomotopyClasses.precomp a.base (inducedClass x' y u) := by
  obtain ⟨f, rfl⟩ := arrow_surjective u
  exact congrArg EquivariantHomotopyClasses.mk (restrictBase_indArrow_comp a f)

/-! ### Irreducible morphisms -/

/-- An equivariant map `b : H/K → Z` is injective if and only if the isotropy group of `b(eK)`
is `K`. -/
theorem injective_iff_stabilizer_eq {H Z : Type*} [Group H] [TopologicalSpace H]
    [TopologicalSpace Z] [MulAction H Z] {K : Subgroup H} (b : EquivariantMap H (H ⧸ K) Z) :
    Function.Injective b ↔ stabilizer H (b ((1 : H) : H ⧸ K)) = K := by
  have h1 (g : H) : b (g : H ⧸ K) = g • b ((1 : H) : H ⧸ K) := apply_mk_eq_smul K b g
  constructor
  · intro hb
    ext g
    rw [mem_stabilizer_iff, ← h1, hb.eq_iff, eq_comm, QuotientGroup.eq, inv_one, one_mul]
  · intro hb q q'
    induction q using QuotientGroup.induction_on with
    | H g =>
      induction q' using QuotientGroup.induction_on with
      | H g' =>
        intro h
        replace h := (h1 g).symm.trans (h.trans (h1 g'))
        rw [smul_eq_iff_eq_inv_smul, smul_smul, eq_comm] at h
        exact QuotientGroup.eq.2 (hb ▸ mem_stabilizer_iff.2 h)

/-- For a subgroup `H` of finite index, an `H`-map `H/K → G/L` which is `H`-homotopic to an
injective one is injective. -/
theorem injective_of_homotopic {a c : EquivariantMap H x.Orb y.Orb} (ha : Function.Injective a)
    (h : EquivariantHomotopic a c) : Function.Injective c := by
  obtain ⟨p⟩ := ((homotopic_iff_joined _ _).1 h).map (expand (X := y.Orb) x.sub).continuous
  have h1 := (congrArg (fun q : EquivariantMap G (indObj x).obj.Orb y.Orb =>
    piece H (q (indObj x).obj.basePt)) p.target).symm.trans
      (piece_path (x := (indObj x).obj) H p 1)
  obtain ⟨k, hk⟩ := (piece_eq H).1 h1
  have hk' : k • a ((1 : H) : H ⧸ x.sub) = c ((1 : H) : H ⧸ x.sub) :=
    (congrArg (k • ·) (expand_one x.sub a)).symm.trans (hk.trans (expand_one x.sub c))
  rw [injective_iff_stabilizer_eq] at ha ⊢
  have h2 (g : H) : g ∈ stabilizer H (c ((1 : H) : H ⧸ x.sub)) ↔ k⁻¹ * g * k ∈ x.sub := by
    refine Iff.trans ?_ (SetLike.ext_iff.1 ha (k⁻¹ * g * k))
    rw [mem_stabilizer_iff, mem_stabilizer_iff, ← hk', mul_smul, mul_smul, inv_smul_eq_iff]
  have h3 : k⁻¹ ∈ Subgroup.normalizer (x.sub : Set H) := by
    refine (mem_normalizer_iff_forall_conj_mem x.closed).2 fun g hg => ?_
    rw [inv_inv]
    exact (h2 g).1 ((fixedPointEquiv x.sub c).2 g hg)
  ext g
  rw [h2, Subgroup.mem_normalizer_iff.1 h3 g, inv_inv]

/-- **Irreducible morphisms for simply connected fixed point sets**: if `X^K` is simply connected,
then a morphism from the object induced by `α : H/K → X` to `β : G/L → X` is irreducible if and only
if its class in `[H/K, G/L]_H` has an injective representative. -/
theorem mem_irreducibleArrows_iff
    [SimplyConnectedSpace {a : X // ∀ g ∈ x.sub.map H.subtype, g • a = a}]
    (u : (changeGroup X H).obj x ⟶ y) :
    u ∈ irreducibleArrows (changeGroup X H) x y ↔
      ∃ a : EquivariantMap H x.Orb y.Orb, Function.Injective a ∧
        EquivariantHomotopyClasses.mk a = inducedClass x y u := by
  constructor
  · intro hu
    obtain ⟨f, rfl⟩ := arrow_surjective u
    have hSC : SimplyConnectedSpace (EquivariantMap H x.Orb X) := by
      have := simplyConnected_maps (Z := X) (x.sub.map H.subtype)
      exact (expand (X := X) x.sub).toHomotopyEquiv.simplyConnectedSpace
    let a := restrictBase f
    let t : y.Orb := a ((1 : H) : H ⧸ x.sub)
    let S : Subgroup H := stabilizer H t
    have hS : IsClosed (S : Set H) := isClosed_eq (by fun_prop) continuous_const
    let z : DiscreteFundamental H X := ⟨S, hS, (fixedPointEquiv S).symm ⟨y.map t, fun g hg =>
      (y.map.map_smul (g : G) t).symm.trans (congrArg y.map hg)⟩⟩
    let i : EquivariantMap H z.Orb y.Orb := (fixedPointEquiv S).symm ⟨t, fun _ hg => hg⟩
    have hi1 : i ((1 : H) : H ⧸ S) = t := one_smul H t
    let p : EquivariantMap H x.Orb z.Orb := (fixedPointEquiv x.sub).symm
      ⟨((1 : H) : H ⧸ S), fun g hg => by
        have h1 : g ∈ S := (fixedPointEquiv x.sub a).2 g hg
        rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
        exact QuotientGroup.eq.2 (by simpa using h1)⟩
    have hp1 : p ((1 : H) : H ⧸ x.sub) = ((1 : H) : H ⧸ S) :=
      congrArg Subtype.val ((fixedPointEquiv x.sub).apply_symm_apply _)
    have hip : i.comp p = a := by
      refine (fixedPointEquiv x.sub).injective (Subtype.ext ?_)
      exact (congrArg i hp1).trans hi1
    let h : Arrow x z := ⟨p, Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath _ _)⟩
    have hz : ((changeGroup X H).obj z).map = y.map.comp (expand (X := y.Orb) S i) := by
      refine (fixedPointEquiv (S.map H.subtype)).injective (Subtype.ext ?_)
      refine (expand_one S z.map).trans (Eq.trans ?_
        (congrArg y.map ((expand_one S i).trans hi1)).symm)
      exact one_smul H (y.map t)
    let g : Arrow ((changeGroup X H).obj z) y :=
      ⟨expand (X := y.Orb) S i, (Path.Homotopic.Quotient.refl _).cast rfl hz.symm⟩
    have hg : restrictBase g = i := (expand (X := y.Orb) S).symm_apply_apply i
    have hfac : (changeGroup X H).map (arrow h) ≫ arrow g = arrow f := by
      apply (inducedClass_bijective x y).1
      rw [inducedClass_map_comp, inducedClass_arrow, hg]
      exact congrArg EquivariantHomotopyClasses.mk hip
    have := hu z (arrow h) (arrow g) hfac
    refine ⟨a, ?_, rfl⟩
    have hi : Function.Injective i :=
      (injective_iff_stabilizer_eq i).2 (congrArg (stabilizer H) hi1)
    rw [← hip]
    exact hi.comp (base_injective_of_isIso h)
  · rintro ⟨a, ha, h⟩ z v w hvw
    obtain ⟨p, rfl⟩ := arrow_surjective v
    obtain ⟨q, rfl⟩ := arrow_surjective w
    rw [← hvw, inducedClass_map_comp] at h
    have h1 := injective_of_homotopic ha (EquivariantHomotopyClasses.mk_eq_mk_iff.1 h)
    exact isIso_of_base_injective p (Function.Injective.of_comp h1)

variable (x y) in
/-- For simply connected `X^K`, the irreducible morphisms from the object induced by `α : H/K → X`
to `β : G/L → X` correspond to the set of `H`-homotopy classes of `H`-maps `H/K → G/L` which have
injective representatives. -/
def irreducibleClassEquiv
    [SimplyConnectedSpace {a : X // ∀ g ∈ x.sub.map H.subtype, g • a = a}] :
    irreducibleArrows (changeGroup X H) x y ≃
      {c : EquivariantHomotopyClasses H x.Orb y.Orb // ∃ a : EquivariantMap H x.Orb y.Orb,
        Function.Injective a ∧ EquivariantHomotopyClasses.mk a = c} :=
  Equiv.subtypeEquiv (Equiv.ofBijective _ (inducedClass_bijective x y)) mem_irreducibleArrows_iff

variable (x y) in
/-- For simply connected `X^K` the index is the number of `H`-orbits of `G/L` which contain a point
with isotropy group `K`, that is, the number of orbits of type `H/K`. -/
theorem index_of_simplyConnected
    [SimplyConnectedSpace {a : X // ∀ g ∈ x.sub.map H.subtype, g • a = a}] :
    irreducibleIndex (changeGroup X H) x y =
      Cardinal.mk {ω : orbitRel.Quotient H y.Orb // ∃ t : y.Orb,
        Quotient.mk (orbitRel H y.Orb) t = ω ∧ stabilizer H t = x.sub} := by
  rw [changeGroup_index]
  refine Cardinal.mk_congr (Equiv.subtypeEquivRight fun i => ?_)
  constructor
  · rintro ⟨t, ht, hs, _⟩
    exact ⟨t, ht, hs⟩
  · rintro ⟨t, ht, hs⟩
    have : SimplyConnectedSpace {a : X // ∀ h ∈ x.sub, h • a = a} :=
      (Homeomorph.setCongr (fixed_eq (X := X) x.sub)).toHomotopyEquiv.simplyConnectedSpace
    exact ⟨t, ht, hs, ⟨y.map t, fun g hg => (y.map.map_smul (g : G) t).symm.trans
      (congrArg y.map (show g ∈ stabilizer H t from hs ▸ hg))⟩, rfl, PathConnectedSpace.joined _ _⟩

variable (x y) in
/-- **Irreducible morphisms as a set with two actions**: if the fixed point sets of closed subgroups
of `G` are simply connected, the correspondence of `irreducibleClassEquiv` is compatible with the
left action of `Aut(β) ≅ π₀(Aut_G(G/L))` and the right action of `Aut(α) ≅ π₀(Aut_H(H/K))`. -/
theorem exists_irreducibleEquiv_equivariant
    (hX : ∀ K : Subgroup G, IsClosed (K : Set G) →
      SimplyConnectedSpace {a : X // ∀ g ∈ K, g • a = a}) :
    ∃ (Φ : irreducibleArrows (changeGroup X H) x y ≃
        {c : EquivariantHomotopyClasses H x.Orb y.Orb // ∃ a : EquivariantMap H x.Orb y.Orb,
          Function.Injective a ∧ EquivariantHomotopyClasses.mk a = c})
      (eβ : AutoComponents G y.Orb ≃* Aut y) (eα : AutoComponents H x.Orb ≃* Aut x),
      (∀ (σ : equivariantHomeomorphSubgroup G y.Orb) u,
        (Φ (irrPost (changeGroup X H) x y (eβ σ).asIso.hom u)).1 =
          EquivariantHomotopyClasses.postcomp ((autoMap σ).restrictSubgroup H) (Φ u).1) ∧
      ∀ (τ : equivariantHomeomorphSubgroup H x.Orb) u,
        (Φ (irrPre (changeGroup X H) x y (eα τ).asIso.hom u)).1 =
          EquivariantHomotopyClasses.precomp (autoMap τ) (Φ u).1 := by
  have h1 : SimplyConnectedSpace {a : X // ∀ g ∈ x.sub.map H.subtype, g • a = a} :=
    hX _ (indObj x).obj.closed
  have h2 : SimplyConnectedSpace {a : X // ∀ g ∈ y.sub, g • a = a} := hX _ y.closed
  have h3 : SimplyConnectedSpace {a : X // ∀ h ∈ x.sub, h • a = a} :=
    (Homeomorph.setCongr (fixed_eq (X := X) x.sub)).toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨eβ, hβ⟩ := exists_autoComponents_mulEquiv y
  obtain ⟨eα, hα⟩ := exists_autoComponents_mulEquiv x
  refine ⟨irreducibleClassEquiv x y, eβ, eα, fun σ u => ?_, fun τ u => ?_⟩
  · obtain ⟨b, hb⟩ := arrow_surjective (eβ σ).asIso.hom
    have h4 := hβ σ
    rw [← hb, homClass_arrow, EquivariantHomotopyClasses.mk_eq_mk_iff] at h4
    change inducedClass x y (u.val ≫ (eβ σ).asIso.hom) = EquivariantHomotopyClasses.postcomp
      ((autoMap σ).restrictSubgroup H) (inducedClass x y u.val)
    rw [← hb, inducedClass_comp]
    induction inducedClass x y u.val using EquivariantHomotopyClasses.ind with
    | h a =>
      exact EquivariantHomotopyClasses.mk_eq_mk_iff.2
        (EquivariantHomotopic.comp_right (h4.restrictSubgroup H) a)
  · obtain ⟨b, hb⟩ := arrow_surjective (eα τ).asIso.hom
    have h4 := hα τ
    rw [← hb, homClass_arrow, EquivariantHomotopyClasses.mk_eq_mk_iff] at h4
    change inducedClass x y ((changeGroup X H).map (eα τ).asIso.hom ≫ u.val) =
      EquivariantHomotopyClasses.precomp (autoMap τ) (inducedClass x y u.val)
    rw [← hb, inducedClass_map_comp]
    induction inducedClass x y u.val using EquivariantHomotopyClasses.ind with
    | h a =>
      exact EquivariantHomotopyClasses.mk_eq_mk_iff.2 (EquivariantHomotopic.comp_left h4 a)

end Induced

end DiscreteFundamental

end TopComb
