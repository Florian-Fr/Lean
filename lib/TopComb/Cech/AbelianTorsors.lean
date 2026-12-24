module

public import TopComb.Cech.DoubleCoverCohomology
public import TopComb.Cech.DoubleCoverSimplyConnected

@[expose] public section

/-!
# Principal bundles with a discrete abelian group and orbit spaces

A principal bundle over `X` with a discrete abelian group `A` is described by local trivializations:
`t x` is a trivialization near `x`, a function defined near `x`, and the difference of two
trivializations is locally constant. For `A = ZMod 2` this is the sheet data of
`TopComb.Cech.DoubleCoverTrivial`.

* `Cech.IsTorsorData`, `Cech.IsTorsorSection`, `Cech.TrivialTorsorsOn`: the data of a bundle, its
  sections, and the sets on which all bundles have sections.
* `Cech.trivialTorsorsOn_univ_of_simplyConnected`: simply connected spaces.
* `Cech.exists_character_of_isTorsorData`: for a bundle over an orbit space `X/G` whose pullback
  to the connected space `X` has a section, the section changes under `g ∈ G` by a constant
  `χ(g)`, and `χ : G → A` is a homomorphism which vanishes on all isotropy groups.
* `Cech.trivialTorsorsOn_orbitSpace`: if `X` has only trivial bundles, and every homomorphism
  `G → A` with open kernel containing the isotropy groups is trivial, then `X/G` has only trivial
  bundles.
* `Cech.TrivialTorsorsOn.subsingleton_cohomology_one`: `Ȟ¹(X; R) = 0` if all bundles with the
  additive group of the ring `R` are trivial.
-/

noncomputable section

open Set Filter Topology

namespace TopComb.Cech

section Defs

variable {A : Type*} [AddCommGroup A] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Trivializations of a principal bundle**: `t x` is a trivialization near `x ∈ S`, and the
difference of the trivializations at `x` and at a point `y` near `x` is constant near `y`. -/
def IsTorsorData (S : Set X) (t : X → X → A) : Prop :=
  ∀ x ∈ S, ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, t x z - t y z = t x y - t y y

/-- **Sections of a principal bundle**: `m y` is the position of the section at `y` relative to the
trivialization at `y`; relative to the trivialization at `x` it is constant near `x`. -/
def IsTorsorSection (S : Set X) (t : X → X → A) (m : X → A) : Prop :=
  ∀ x ∈ S, ∀ᶠ y in 𝓝 x, t x y + m y = t x x + m x

variable (A) in
/-- **All principal `A`-bundles over `S` are trivial.** -/
def TrivialTorsorsOn (S : Set X) : Prop :=
  ∀ t : X → X → A, IsTorsorData S t → ∃ m, IsTorsorSection S t m

/-- Double covers are principal bundles with the group `ZMod 2`. -/
theorem trivialTorsorsOn_zmod_two_iff {S : Set X} :
    TrivialTorsorsOn (ZMod 2) S ↔ TrivialDoubleCoversOn S :=
  Iff.rfl

theorem IsTorsorData.mono {S S' : Set X} {t : X → X → A} (h : IsTorsorData S t)
    (hS : S' ⊆ S) : IsTorsorData S' t := fun x hx => h x (hS hx)

/-- Pullbacks of principal bundles. -/
theorem IsTorsorData.comp {f : X → Y} (hf : Continuous f) {S : Set Y} {t : Y → Y → A}
    (ht : IsTorsorData S t) : IsTorsorData (f ⁻¹' S) fun x x' => t (f x) (f x') := fun x hx => by
  filter_upwards [hf.continuousAt.eventually (ht (f x) hx)] with y hy
  exact hf.continuousAt.eventually hy

/-- Two sections of the same bundle differ by a locally constant function. -/
theorem IsTorsorSection.eventually_sub_eq {S S' : Set X} {t : X → X → A}
    {m m' : X → A} (h : IsTorsorSection S t m) (h' : IsTorsorSection S' t m') {x : X}
    (hx : x ∈ S) (hx' : x ∈ S') : ∀ᶠ y in 𝓝 x, m y - m' y = m x - m' x := by
  filter_upwards [h x hx, h' x hx'] with y h1 h2
  have : (t x y + m y) - (t x y + m' y) = (t x x + m x) - (t x x + m' x) := by rw [h1, h2]
  simpa only [add_sub_add_left_eq_sub] using this

/-- Triviality of principal bundles is invariant under homeomorphisms. -/
theorem TrivialTorsorsOn.homeomorph (h : TrivialTorsorsOn A (univ : Set X)) (e : X ≃ₜ Y) :
    TrivialTorsorsOn A (univ : Set Y) := fun t ht => by
  obtain ⟨m, hm⟩ := h _ (ht.comp e.continuous)
  refine ⟨fun y => m (e.symm y), fun y _ => ?_⟩
  filter_upwards [e.symm.continuous.continuousAt.eventually (hm (e.symm y) (mem_univ _))] with z hz
  simpa only [e.apply_symm_apply] using hz

end Defs

section SimplyConnected

variable {A : Type*} [AddCommGroup A] {X : Type*} [TopologicalSpace X] {t : X → X → A}

/-- The points near which the trivializations at `x` and at nearby points differ by constants. -/
def torsorDomain (t : X → X → A) (x : X) : Set X :=
  interior {y | ∀ᶠ z in 𝓝 y, t x z - t y z = t x y - t y y}

theorem IsTorsorData.mem_torsorDomain (ht : IsTorsorData univ t) (x : X) :
    x ∈ torsorDomain t x :=
  mem_interior_iff_mem_nhds.2 (ht x (mem_univ x))

/-- **The principal bundle of a family of trivializations**: the fibre bundle over `X` with fibre
the discrete space `A` whose coordinate change from `i` to `j` is translation by
`t i x - t j x`. -/
def IsTorsorData.bundleCore [TopologicalSpace A] [DiscreteTopology A] (ht : IsTorsorData univ t) :
    FiberBundleCore X X A where
  baseSet := torsorDomain t
  isOpen_baseSet _ := isOpen_interior
  indexAt := id
  mem_baseSet_at := ht.mem_torsorDomain
  coordChange i j x v := v + (t i x - t j x)
  coordChange_self i x _ v := by rw [sub_self, add_zero]
  continuousOn_coordChange i j := by
    rintro ⟨x, v⟩ ⟨⟨hi, hj⟩, -⟩
    refine ContinuousAt.continuousWithinAt ?_
    have hi' : ∀ᶠ y in 𝓝 x, t i y - t x y = t i x - t x x :=
      interior_subset (s := {y | ∀ᶠ z in 𝓝 y, t i z - t y z = t i y - t y y}) hi
    have hj' : ∀ᶠ y in 𝓝 x, t j y - t x y = t j x - t x x :=
      interior_subset (s := {y | ∀ᶠ z in 𝓝 y, t j z - t y z = t j y - t y y}) hj
    have h : ∀ᶠ y in 𝓝 x, t i y - t j y = t i x - t j x := by
      filter_upwards [hi', hj'] with y h1 h2
      rw [← sub_sub_sub_cancel_right (t i y) (t j y) (t x y), h1, h2, sub_sub_sub_cancel_right]
    have hv : ∀ᶠ w in 𝓝 v, w = v := by rw [nhds_discrete]; exact rfl
    rw [ContinuousAt, nhds_discrete A, tendsto_pure, nhds_prod_eq]
    filter_upwards [h.prod_mk hv] with p hp
    rw [hp.1, hp.2]
  coordChange_comp i j k x _ v := by abel

/-- **Simply connected spaces have only trivial principal bundles with discrete groups.** -/
theorem trivialTorsorsOn_univ_of_simplyConnected (A : Type*) [AddCommGroup A] (X : Type*)
    [TopologicalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] :
    TrivialTorsorsOn A (univ : Set X) := by
  intro t ht
  let _ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  let Z := ht.bundleCore
  have hcov : IsCoveringMap (Bundle.TotalSpace.proj : Bundle.TotalSpace A Z.Fiber → X) :=
    FiberBundle.isCoveringMap
  let x₀ : X := Classical.arbitrary X
  obtain ⟨F, ⟨-, hF⟩, -⟩ := hcov.existsUnique_continuousMap_lifts (ContinuousMap.id X) x₀
    (⟨x₀, (0 : A)⟩ : Bundle.TotalSpace A Z.Fiber) rfl
  have hF' : ∀ x, (F x).proj = x := fun x => congrFun hF x
  let f : X → A := fun x => (F x).snd
  -- `f y` is the value of the lift in the trivialization at `y`
  refine ⟨fun x => -(f x) - t x x, fun x _ => ?_⟩
  have hc : ContinuousAt (fun y => (Z.localTriv x (F y)).2) x := by
    refine continuousAt_snd.comp (ContinuousAt.comp ?_ F.continuous.continuousAt)
    refine (Z.localTriv x).continuousAt ?_
    rw [FiberBundleCore.mem_localTriv_source, hF']
    exact ht.mem_torsorDomain x
  rw [ContinuousAt, nhds_discrete A, tendsto_pure] at hc
  have key : ∀ y, (Z.localTriv x (F y)).2 = f y + (t y y - t x y) := fun y => by
    rw [FiberBundleCore.localTriv_apply]
    change f y + (t (F y).proj (F y).proj - t x (F y).proj) = _
    rw [hF' y]
  filter_upwards [hc] with y hy
  rw [key, key] at hy
  calc t x y + (-(f y) - t y y) = -(f y + (t y y - t x y)) := by abel
    _ = t x x + (-(f x) - t x x) := by rw [hy]; abel

end SimplyConnected

section Orbits

variable {A : Type*} [AddCommGroup A] {G X : Type*} [Group G] [TopologicalSpace X]
  [MulAction G X]

open MulAction

/-- **The character of a principal bundle over an orbit space.** Let `t` describe a principal
bundle with group `A` over `X/G`, `X` connected, whose pullback to `X` has a section `m`. Then the
section changes under `g ∈ G` by a constant `χ(g)`, and `χ : G → A` is a homomorphism. -/
theorem exists_character_of_isTorsorData [ContinuousConstSMul G X] [PreconnectedSpace X]
    [Nonempty X] {t : orbitRel.Quotient G X → orbitRel.Quotient G X → A} {m : X → A}
    (hm : IsTorsorSection univ (fun x x' : X => t (Quotient.mk _ x) (Quotient.mk _ x')) m) :
    ∃ χ : G →* Multiplicative A, ∀ (g : G) (x : X), m (g • x) = (χ g).toAdd + m x := by
  have hq : ∀ (g : G) (x : X), Quotient.mk (orbitRel G X) (g • x) = Quotient.mk _ x :=
    fun g x => Quotient.sound ⟨g, rfl⟩
  have hc : ∀ (g : G) (x y : X), m (g • x) - m x = m (g • y) - m y := fun g x y =>
    eq_of_eventually_eq (isPreconnected_univ (α := X)) (f := fun x => m (g • x) - m x)
      (fun z _ => eventually_nhdsWithin_of_eventually_nhds <| by
        filter_upwards [hm z (mem_univ z), (continuous_const_smul g).continuousAt.eventually
          (hm (g • z) (mem_univ _))] with y h1 h2
        simp only [hq] at h1 h2
        have h3 := congrArg₂ (· - ·) h2 h1
        simpa only [add_sub_add_left_eq_sub] using h3) (mem_univ y) (mem_univ x)
  let x₀ : X := Classical.arbitrary X
  refine ⟨MonoidHom.mk' (fun g => Multiplicative.ofAdd (m (g • x₀) - m x₀)) fun g h => ?_,
    fun g x => ?_⟩
  · rw [← ofAdd_add, mul_smul, ← hc g (h • x₀) x₀, sub_add_sub_cancel]
  · change _ = m (g • x₀) - m x₀ + m x
    rw [hc g x₀ x, sub_add_cancel]

variable [TopologicalSpace G]

/-- **Principal bundles over orbit spaces.** Let `X` be connected with only trivial principal
bundles with group `A`. If every homomorphism `G → A` with open kernel containing all isotropy
groups is trivial, then `X/G` has only trivial principal bundles with group `A`. -/
theorem trivialTorsorsOn_orbitSpace [ContinuousMul G] [ContinuousSMul G X] [PreconnectedSpace X]
    [Nonempty X] (hX : TrivialTorsorsOn A (univ : Set X))
    (hχ : ∀ χ : G →* Multiplicative A, IsOpen (χ.ker : Set G) →
      (∀ x : X, stabilizer G x ≤ χ.ker) → χ = 1) :
    TrivialTorsorsOn A (univ : Set (orbitRel.Quotient G X)) := by
  intro t ht
  have hπ : Continuous (Quotient.mk (orbitRel G X)) := continuous_quotient_mk'
  obtain ⟨m, hm⟩ := hX _ (ht.comp hπ)
  obtain ⟨χ, hχm⟩ := exists_character_of_isTorsorData (G := G) hm
  have h1 : χ = 1 := by
    refine hχ χ (Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_) fun x g hg => ?_
    · let x : X := Classical.arbitrary X
      have hc : ContinuousAt (fun g : G => g • x) 1 :=
        (continuous_id.smul continuous_const).continuousAt
      filter_upwards [hc.eventually (by simpa only [one_smul] using hm x (mem_univ x))] with g hg
      have hq : Quotient.mk (orbitRel G X) (g • x) = Quotient.mk _ x := Quotient.sound ⟨g, rfl⟩
      rw [hq, hχm] at hg
      have h2 := add_left_cancel hg
      exact MonoidHom.mem_ker.2 (Multiplicative.toAdd.injective (add_eq_right.1 h2))
    · have h2 := hχm g x
      rw [mem_stabilizer_iff.1 hg] at h2
      exact MonoidHom.mem_ker.2 (Multiplicative.toAdd.injective (right_eq_add.1 h2))
  have hconst : ∀ x y : X, Quotient.mk (orbitRel G X) x = Quotient.mk _ y → m x = m y := by
    intro x y hxy
    obtain ⟨g, rfl⟩ := Quotient.exact hxy
    change m (g • y) = _
    rw [hχm, h1, MonoidHom.one_apply, toAdd_one, zero_add]
  refine ⟨fun q => m q.out, fun q _ => ?_⟩
  induction q using Quotient.inductionOn with | h x => ?_
  have h2 := (MulAction.isOpenQuotientMap_quotientMk (Γ := G) (T := X)).isOpenMap.image_mem_nhds
    (hm x (mem_univ x))
  filter_upwards [h2]
  rintro _ ⟨y, hy, rfl⟩
  rw [hconst _ y (Quotient.out_eq _), hconst _ x (Quotient.out_eq _)]
  exact hy

end Orbits

end TopComb.Cech

namespace TopComb.Smith

open CategoryTheory Limits AbstractSimplicialComplex TauCeti

universe u

variable {R : Type} [CommRing R] {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι}

/-- The `0`-cochain with values `b v` on the vertices. -/
def vertexCochainOf (K : AbstractSimplicialComplex ι) (L : PreAbstractSimplicialComplex ι)
    (b : ι → R) :
    (relChainComplex K L (R)).X 0 ⟶ fieldCoeff.{0, u} (R) :=
  ModuleCat.ofHom (Finsupp.linearCombination (R) fun e : RelCell K L 0 =>
    (ULift.up (b (e.cell.vertexEmbedding 0)) : ULift.{u} (R)))

theorem cochainHom_vertexCochainOf (b : ι → R) (e : RelCell K L 0) :
    cochainHom (vertexCochainOf K L b) (Finsupp.single e 1) =
      ULift.up (b (e.cell.vertexEmbedding 0)) := by
  refine (Finsupp.linearCombination_single _ _ _).trans ?_
  rw [one_smul]

/-- The value of `Smith.vertexCochainOf` on a vertex. -/
theorem tupleEval_vertexCochainOf {b : ι → R} (hL : ∀ s, s ∉ L) {g : Fin 1 → ι}
    (hg : Finset.univ.image g ∈ K) :
    tupleEval (vertexCochainOf K L b) g = ULift.up (b (g 0)) := by
  obtain ⟨e, σ, rfl⟩ := RealizationCell.exists_eq_vertexEmbedding_comp
    (Function.injective_of_subsingleton g) hg
  have : Subsingleton (Equiv.Perm (Fin (0 + 1))) :=
    inferInstanceAs (Subsingleton (Equiv.Perm (Fin 1)))
  obtain rfl : σ = 1 := Subsingleton.elim _ _
  rw [tupleEval, OrderedSimplicialChain.tupleChain_vertexEmbedding_comp, Units.smul_def,
    map_zsmul, map_zsmul, RelChain.proj_single_of_notMem (hL _), cochainHom_vertexCochainOf]
  simp

/-- The coboundary of a `1`-cochain on a triple. -/
theorem tupleEval_d_edge_ring {M : ModuleCat.{u} (R)}
    (φ : (relChainComplex K L (R)).X 1 ⟶ M) {a b c : ι}
    (h : Finset.univ.image ![a, b, c] ∈ K) :
    tupleEval ((relChainComplex K L (R)).d 2 1 ≫ φ) ![a, b, c] =
      tupleEval φ ![b, c] - tupleEval φ ![a, c] + tupleEval φ ![a, b] := by
  rw [tupleEval_d φ h, Fin.sum_univ_three]
  have h0 : ![a, b, c] ∘ (0 : Fin 3).succAbove = ![b, c] := by ext i; fin_cases i <;> rfl
  have h1 : ![a, b, c] ∘ (1 : Fin 3).succAbove = ![a, c] := by ext i; fin_cases i <;> rfl
  have h2 : ![a, b, c] ∘ (2 : Fin 3).succAbove = ![a, b] := by ext i; fin_cases i <;> rfl
  rw [h0, h1, h2]
  simp [sub_eq_add_neg]

/-- The coboundary of a `0`-cochain on an edge. -/
theorem tupleEval_d_vertex_ring {M : ModuleCat.{u} (R)}
    (φ : (relChainComplex K L (R)).X 0 ⟶ M) {g : Fin 2 → ι}
    (h : Finset.univ.image g ∈ K) :
    tupleEval ((relChainComplex K L (R)).d 1 0 ≫ φ) g =
      tupleEval φ ![g 1] - tupleEval φ ![g 0] := by
  rw [tupleEval_d φ h, Fin.sum_univ_two]
  have h0 : g ∘ (0 : Fin 2).succAbove = ![g 1] := by ext i; fin_cases i; rfl
  have h1 : g ∘ (1 : Fin 2).succAbove = ![g 0] := by ext i; fin_cases i; rfl
  rw [h0, h1]
  simp [sub_eq_add_neg]

open TauCeti.ChainComplex in
/-- **Vanishing of a pulled back class** in degree one: the pullback of the class of a cocycle `a`
vanishes exactly when the pulled back cocycle is a coboundary. -/
theorem cohomologyMap_homologyπ_eq_zero_iff_ring {κ : Type u} [LinearOrder κ]
    {K' : AbstractSimplicialComplex κ} {L' : PreAbstractSimplicialComplex κ}
    {M : ModuleCat.{u} (R)}
    (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      K'.toPreAbstractSimplicialComplex) (hf : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∈ L')
    (a : (relCochainComplex K' L' (R) M).cycles 1) :
    (cohomologyMap (relChainComplexMap (R) f hf) M 1).hom
        ((relCochainComplex K' L' (R) M).homologyπ 1 a) = 0 ↔
      ∃ β : (relChainComplex K L (R)).X 0 ⟶ M,
        (relChainComplexMap (R) f hf).f 1 ≫ (relCochainComplex K' L' (R) M).iCycles 1 a =
          (relChainComplex K L (R)).d 1 0 ≫ β := by
  rw [homologyMap_linearYonedaFunctor_map_homologyπ_apply,
    (relCochainComplex K L (R) M).moduleCat_homologyπ_eq_zero_iff
      (CochainComplex.prev_nat_succ 0)]
  refine exists_congr fun β => ?_
  rw [← (HomologicalComplex.moduleCat_iCycles_injective
    (relCochainComplex K L (R) M) 1).eq_iff,
    HomologicalComplex.moduleCat_iCycles_toCycles_apply,
    iCycles_cyclesMap_linearYonedaFunctor_map_apply]
  exact eq_comm

end TopComb.Smith

namespace TopComb.Cech

universe u

open CategoryTheory Limits AbstractSimplicialComplex TauCeti GCovering TauCeti.ChainComplex

variable {R : Type} [CommRing R] {X : Type u} [TopologicalSpace X]

variable (R) in
/-- The cochains of the nerve of a covering with coefficients in the ring `R`. -/
abbrev nerveCochainsOf (𝒰 : Covering X) :=
  Smith.relCochainComplex 𝒰.nerve (𝒰.subnerve .rel ∅) R (Smith.fieldCoeff.{0, u} R)

/-- A pulled back `1`-cochain of a nerve is the coboundary of `b` if its values on the edges are
the differences of `b`. -/
theorem exists_comp_eq_d_comp {𝒱 𝒰 : Covering X} {p : 𝒱.Vertex → 𝒰.Vertex}
    (hπ : IsProjection 𝒱 𝒰 p)
    (φ : (Smith.relChainComplex 𝒰.nerve (𝒰.subnerve .rel ∅) R).X 1 ⟶ Smith.fieldCoeff.{0, u} R)
    (b : 𝒱.Vertex → R)
    (h : ∀ (v w : 𝒱.Vertex) (x : X), x ∈ v.val → x ∈ w.val →
      (Smith.tupleEval φ ![p v, p w]).down = b w - b v) :
    ∃ β : (Smith.relChainComplex 𝒱.nerve (𝒱.subnerve .rel ∅) R).X 0 ⟶ Smith.fieldCoeff.{0, u} R,
      (Smith.relChainComplexMap R hπ.simplicialMap (fun _ hs => IsProjectionAlong.image_mem_subnerve
        (f := id) hπ (subset_rfl : (∅ : Set X) ⊆ ∅) hs)).f 1 ≫
        φ = (Smith.relChainComplex 𝒱.nerve (𝒱.subnerve .rel ∅) R).d 1 0 ≫ β := by
  refine ⟨Smith.vertexCochainOf _ _ b, Smith.cochain_ext fun e => ?_⟩
  rw [← Smith.tupleEval_vertexEmbedding, ← Smith.tupleEval_vertexEmbedding]
  have he : Finset.univ.image e.cell.vertexEmbedding ∈ 𝒱.nerve :=
    e.cell.image_vertexEmbedding ▸ e.cell.1.2
  generalize (e.cell.vertexEmbedding : Fin (1 + 1) → 𝒱.Vertex) = g at he ⊢
  obtain ⟨-, x, hx⟩ := mem_nerve.1 he
  have hx' : ∀ j, x ∈ (g j).val := fun j => mem_iInter₂.1 hx _ (Finset.mem_image_of_mem _
    (Finset.mem_univ j))
  have hx1 : ∀ j, {g j} ∈ 𝒱.nerve := fun j => mem_nerve.2
    ⟨Finset.singleton_nonempty _, x, by simpa using hx' j⟩
  refine (Smith.tupleEval_map _ _ _ _ he).trans ?_
  rw [Smith.tupleEval_d_vertex_ring _ he,
    Smith.tupleEval_vertexCochainOf (notMem_subnerve_empty 𝒱) (by simpa using hx1 1),
    Smith.tupleEval_vertexCochainOf (notMem_subnerve_empty 𝒱) (by simpa using hx1 0)]
  have h6 : ⇑hπ.simplicialMap ∘ g = ![p (g 0), p (g 1)] := by
    ext j
    fin_cases j <;> rfl
  refine ULift.down_injective ?_
  rw [h6]
  exact h _ _ x (hx' 0) (hx' 1)

/-- The values of a `1`-cocycle of a nerve satisfy the cocycle condition. -/
theorem tupleEval_iCycles_cocycle {𝒰 : Covering X} (a : (nerveCochainsOf R 𝒰).cycles 1)
    (V₀ V₁ V₂ : 𝒰.Vertex) (x : X) (h0 : x ∈ V₀.val) (h1 : x ∈ V₁.val) (h2 : x ∈ V₂.val) :
    (Smith.tupleEval ((nerveCochainsOf R 𝒰).iCycles 1 a) ![V₁, V₂]).down -
      (Smith.tupleEval ((nerveCochainsOf R 𝒰).iCycles 1 a) ![V₀, V₂]).down +
      (Smith.tupleEval ((nerveCochainsOf R 𝒰).iCycles 1 a) ![V₀, V₁]).down = 0 := by
  have hφ : (Smith.relChainComplex 𝒰.nerve (𝒰.subnerve .rel ∅) R).d 2 1 ≫
      (nerveCochainsOf R 𝒰).iCycles 1 a = 0 := d_comp_linearYonedaObj_iCycles _ _ a
  have hK : Finset.univ.image ![V₀, V₁, V₂] ∈ 𝒰.nerve :=
    image_univ_mem_nerve (x := x) (by intro i; fin_cases i <;> assumption)
  have h3 := Smith.tupleEval_d_edge_ring ((nerveCochainsOf R 𝒰).iCycles 1 a) hK
  rw [hφ, Smith.tupleEval_zero] at h3
  exact (congrArg ULift.down h3).symm

/-- **Trivial principal bundles give `Ȟ¹(X; R) = 0`**: a `1`-cocycle `c` of the nerve of `𝒰` with
values in the ring `R` gives the principal bundle with trivializations `y ↦ c(U_x, U_y)`, `U_x` a
chosen member containing `x`; a section makes `c` a coboundary on a refinement. -/
theorem TrivialTorsorsOn.subsingleton_cohomology_one
    (h : TrivialTorsorsOn R (univ : Set X)) :
    Subsingleton (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} R) 1) := by
  classical
  refine subsingleton_of_forall_eq 0 fun z => ?_
  obtain ⟨𝒰, y, rfl⟩ := exists_rep_toCohomology z
  obtain ⟨a, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective (nerveCochainsOf R 𝒰) 1 y
  let c : 𝒰.Vertex → 𝒰.Vertex → R := fun V W =>
    (Smith.tupleEval ((nerveCochainsOf R 𝒰).iCycles 1 a) ![V, W]).down
  have hc : ∀ (V₀ V₁ V₂ : 𝒰.Vertex) (x : X), x ∈ V₀.val → x ∈ V₁.val → x ∈ V₂.val →
      c V₁ V₂ - c V₀ V₂ + c V₀ V₁ = 0 := tupleEval_iCycles_cocycle a
  have hc0 : ∀ V : 𝒰.Vertex, c V V = 0 := fun V => by
    obtain ⟨x, hx⟩ := V.nonempty
    simpa using hc V V V x hx hx hx
  have hi : ∀ x : X, ∃ V : 𝒰.Vertex, x ∈ V.val := fun x => by
    obtain ⟨U, hU, hx⟩ := 𝒰.exists_mem x
    exact ⟨⟨U, hU, x, hx⟩, hx⟩
  choose i hi using hi
  let t : X → X → R := fun x y => c (i x) (i y)
  obtain ⟨m, hm⟩ := h t fun x _ => by
    filter_upwards [(𝒰.isOpen _ (i x).mem).mem_nhds (hi x)] with y hy
    filter_upwards [(𝒰.isOpen _ (i x).mem).mem_nhds hy,
      (𝒰.isOpen _ (i y).mem).mem_nhds (hi y)] with z hz hz'
    have := hc (i x) (i y) (i z) z hz hz' (hi z)
    simp only [t, hc0]
    linear_combination -this
  have hW : ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ (i x).val ∧
      ∀ y ∈ W, t x y + m y = t x x + m x := fun x => by
    obtain ⟨W, hWs, hWo, hxW⟩ := mem_nhds_iff.1
      (inter_mem ((𝒰.isOpen _ (i x).mem).mem_nhds (hi x)) (hm x (mem_univ x)))
    exact ⟨W, hWo, hxW, fun y hy => (hWs hy).1, fun y hy => (hWs hy).2⟩
  choose W hWo hxW hWi hWm using hW
  let 𝒱 : Covering X := GCovering.ofSets (range W) (by rintro _ ⟨x, rfl⟩; exact hWo x)
    (eq_univ_of_forall fun x => mem_sUnion.2 ⟨W x, ⟨x, rfl⟩, hxW x⟩)
  have hq : ∀ V : 𝒱.Vertex, ∃ x, W x = V.val := fun V => V.mem
  choose q hq using hq
  have hπ : IsProjection 𝒱 𝒰 fun V => i (q V) := fun V => (hq V).ge.trans (hWi _)
  have hre : 𝒱.Refines 𝒰 := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, (i x).mem, hWi x⟩
  rw [← toCohomology_projection_apply hre hπ]
  -- the pulled back cocycle is the coboundary of `-(m ∘ q)`
  have key : (hπ.cohomologyMap .rel ∅ (Smith.fieldCoeff.{0, u} R) 1).hom
      ((nerveCochainsOf R 𝒰).homologyπ 1 a) = 0 := by
    refine (Smith.cohomologyMap_homologyπ_eq_zero_iff_ring _ _ a).2
      (exists_comp_eq_d_comp hπ _ (fun V => -(m (q V))) fun v w x hv hw => ?_)
    have h2 : x ∈ W (q v) := (hq v).symm ▸ hv
    have h2' : x ∈ W (q w) := (hq w).symm ▸ hw
    have h3 := hWm _ _ h2
    have h4 := hWm _ _ h2'
    have h5 := hc (i (q v)) (i (q w)) (i x) x (hWi _ h2) (hWi _ h2') (hi x)
    simp only [t, hc0] at h3 h4
    change c _ _ = _
    linear_combination h5 - h4 + h3
  exact (congrArg _ key).trans (map_zero _)

end TopComb.Cech
