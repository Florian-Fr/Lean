module

public import TopComb.EquivariantHomotopy.StableComplexes.CellComponents
public import TopComb.EquivariantHomotopy.StableSplitting.ClassifyingModels
public import TopComb.TransformationGroups.EquivariantFibration.Basic

/-!
# The groups `ω₀ᵂ(Y⁺)` of free `W`-spaces and `ω₀ᵂ((EW × X)⁺)`

Let `W` be a finite group.

* If `Y` is a free Hausdorff `W`-space with open path components, then `ω₀ᵂ(Y⁺)` is a free abelian
  group with a basis indexed by the path components of `Y/W`; the basis element of the component of
  the orbit `Wy` is the element `x(f)` of the `W`-map `f : W → Y`, `f(w) = wy`
  (`TopComb.exists_basis_of_free`).
* If `EW` is a classifying space of the family `{1}` and `X` is a Hausdorff `W`-space with open path
  components, then `ω₀ᵂ((EW × X)⁺)` is a free abelian group with a basis indexed by the path
  components of `X/W` (`TopComb.exists_basis_classifying_prod`). A cell structure of `EW × X` is not
  needed.

A `W`-complex `X` has open path components (`TopComb.RelGCWComplex.isOpen_pathComponent`), and then
the path components of `X/W` are its connected components (`TopComb.isOpen_pathComponent_orbits`,
`TopComb.zerothHomotopyEquivConnectedComponents`).

T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, II.(8.13), Exercise 6, p. 160.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction

namespace TopComb

/-! ### Path components of an orbit space -/

/-- The path component of the orbit `Wx` in the orbit space `X/W`. -/
def orbitPathComponent (W : Type*) [Group W] {X : Type*} [TopologicalSpace X] [MulAction W X]
    (x : X) : ZerothHomotopy (orbitRel.Quotient W X) :=
  Quotient.mk _ (Quotient.mk _ x)

section Orbits

variable {W : Type*} [Group W] {X : Type*} [TopologicalSpace X] [MulAction W X]
  [ContinuousConstSMul W X]

/-- The path component of an orbit `Wx` is the image of the path component of `x`, if the path
components of `X` are open. -/
theorem joined_orbit_iff (hX : ∀ x : X, IsOpen (pathComponent x)) {x y : X} :
    Joined (Quotient.mk (orbitRel W X) x) (Quotient.mk (orbitRel W X) y) ↔
      ∃ g : W, Joined x (g • y) := by
  constructor
  · rintro ⟨γ⟩
    -- the orbits which meet the path component of `x`
    let U : Set X := {z | ∃ g : W, Joined x (g • z)}
    have hU : IsOpen U := isOpen_iff_forall_mem_open.2 fun z ⟨g, hg⟩ ↦
      ⟨pathComponent z, fun w hw ↦ ⟨g, hg.trans (Joined.map hw (continuous_const_smul g))⟩, hX z,
        mem_pathComponent_self z⟩
    have hU' : IsOpen Uᶜ := isOpen_iff_forall_mem_open.2 fun z hz ↦
      ⟨pathComponent z, fun w hw ⟨g, hg⟩ ↦
        hz ⟨g, hg.trans (Joined.map (Joined.symm hw) (continuous_const_smul g))⟩, hX z,
        mem_pathComponent_self z⟩
    let V : Set (orbitRel.Quotient W X) := Quotient.mk (orbitRel W X) '' U
    have hV : Quotient.mk (orbitRel W X) ⁻¹' V = U := by
      refine Subset.antisymm ?_ (subset_preimage_image _ _)
      rintro z ⟨w, ⟨g, hg⟩, hw⟩
      obtain ⟨k, rfl⟩ : ∃ k : W, k • z = w := Quotient.exact hw
      exact ⟨g * k, by rwa [mul_smul]⟩
    have hq : IsQuotientMap (Quotient.mk (orbitRel W X)) := isQuotientMap_quotient_mk'
    have hVo : IsClopen V := ⟨isOpen_compl_iff.1 (hq.isOpen_preimage.1 (by
      rwa [preimage_compl, hV])), hq.isOpen_preimage.1 (by rwa [hV])⟩
    have h0 : Quotient.mk (orbitRel W X) x ∈ V := ⟨x, ⟨1, by rw [one_smul]⟩, rfl⟩
    have h1 := (isPreconnected_range γ.continuous).subset_isClopen hVo
      ⟨_, ⟨0, γ.source⟩, h0⟩ ⟨1, γ.target⟩
    exact hV.subset h1
  · rintro ⟨g, h⟩
    have h1 : Quotient.mk (orbitRel W X) (g • y) = Quotient.mk (orbitRel W X) y :=
      Quotient.sound ⟨g, rfl⟩
    exact h1 ▸ h.map continuous_quotient_mk'

omit [ContinuousConstSMul W X] in
/-- The path components of the orbit space `X/W` are open, if the path components of `X` are open.
-/
theorem isOpen_pathComponent_orbits (hX : ∀ x : X, IsOpen (pathComponent x))
    (z : orbitRel.Quotient W X) : IsOpen (pathComponent z) := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep z
  refine (isQuotientMap_quotient_mk' (s := orbitRel W X)).isOpen_preimage.1 ?_
  refine isOpen_iff_forall_mem_open.2 fun y hy ↦
    ⟨pathComponent y, fun w hw ↦ ?_, hX y, mem_pathComponent_self y⟩
  exact Joined.trans hy (Joined.map hw continuous_quotient_mk')

/-- If the path components of a space are open, then they are the connected components. -/
def zerothHomotopyEquivConnectedComponents {Z : Type*} [TopologicalSpace Z]
    (h : ∀ z : Z, IsOpen (pathComponent z)) : ZerothHomotopy Z ≃ ConnectedComponents Z :=
  Quotient.congr (.refl Z) fun a b ↦ by
    have h1 : pathComponent a = connectedComponent a :=
      (pathComponent_subset_component a).antisymm
        ((isClopen_pathComponent h a).connectedComponent_subset (mem_pathComponent_self a))
    change b ∈ pathComponent a ↔ connectedComponent a = connectedComponent b
    rw [h1, eq_comm]
    exact connectedComponent_eq_iff_mem.symm

/-- The bijection from path components to connected components preserves points. -/
theorem zerothHomotopyEquivConnectedComponents_mk {Z : Type*} [TopologicalSpace Z]
    (h : ∀ z : Z, IsOpen (pathComponent z)) (z : Z) :
    zerothHomotopyEquivConnectedComponents h (Quotient.mk _ z) = (z : ConnectedComponents Z) := rfl

end Orbits

/-! ### Free `W`-spaces -/

/-- A free `W`-space with open path components satisfies `TopComb.HasOpenFixedComponents`. -/
theorem hasOpenFixedComponents_of_free {W : Type*} [Group W] {Y : Type*} [TopologicalSpace Y]
    [MulAction W Y] (hf : ∀ (w : W) (y : Y), w • y = y → w = 1)
    (hY : ∀ y : Y, IsOpen (pathComponent y)) : HasOpenFixedComponents W Y := by
  intro H y
  have hu (z : Y) : z ∈ fixedPoints H Y := fun k ↦ by
    have h1 : (k : W) = 1 := hf k y.1 (y.2 k)
    change (k : W) • z = z
    rw [h1, one_smul]
  convert (hY y.1).preimage (continuous_subtype_val (p := (· ∈ fixedPoints H Y))) using 1
  ext z
  refine ⟨fun h ↦ Joined.map h continuous_subtype_val, fun ⟨γ⟩ ↦ ?_⟩
  exact ⟨⟨⟨fun t ↦ ⟨γ t, hu _⟩, γ.continuous.subtype_mk _⟩, Subtype.ext γ.source,
    Subtype.ext γ.target⟩⟩

section Free

variable {W : Type} [Group W] [Finite W] [TopologicalSpace W] [DiscreteTopology W]
  {Y : Type*} [TopologicalSpace Y] [MulAction W Y] [ContinuousSMul W Y]
  {X : Type*} [TopologicalSpace X] [MulAction W X] [ContinuousSMul W X]

omit [Finite W] [TopologicalSpace W] [DiscreteTopology W] [TopologicalSpace Y] [ContinuousSMul W Y]
  in
/-- The trivial subgroup fixes each point. -/
theorem bot_smul_eq (y : Y) : ∀ k ∈ (⊥ : Subgroup W), k • y = y := fun k hk ↦ by
  rw [Subgroup.mem_bot.1 hk, one_smul]

/-- Let `p : Y → X` be a surjective `W`-map, where `Y` is a free Hausdorff `W`-space and the path
components of `Y` and `X` are open, such that points of `Y` can be joined by a path if their images
can. Then `ω₀ᵂ(Y⁺)` is free abelian with a basis indexed by the path components of `X/W`. -/
theorem exists_basis_of_free_of_map [T2Space Y] (hf : ∀ (w : W) (y : Y), w • y = y → w = 1)
    (hY : ∀ y : Y, IsOpen (pathComponent y)) (hX : ∀ x : X, IsOpen (pathComponent x))
    (p : EquivariantMap W Y X) (hp : Function.Surjective p)
    (hj : ∀ y y', Joined (p y) (p y') → Joined y y') :
    ∃ b : Module.Basis (ZerothHomotopy (orbitRel.Quotient W X)) ℤ (PlusClasses W Y),
      ∀ y : Y, b (orbitPathComponent W (p y)) = pointClass.{0} ⊥ y (bot_smul_eq y) := by
  have hbot : IsClosed ((⊥ : Subgroup W) : Set W) := isClosed_discrete _
  let c (y : Y) : ComponentClass W Y := .ofPoint ⊥ hbot (bot_smul_eq y)
  have hc : Function.Surjective c := fun a ↦ by
    obtain ⟨H, hH, y, hy, rfl⟩ := a.exists_eq_ofPoint
    obtain rfl : H = ⊥ := (Subgroup.eq_bot_iff_forall _).2 fun k hk ↦ hf k y (hy k hk)
    exact ⟨y, rfl⟩
  have hiff (y y' : Y) : c y = c y' ↔
      Joined (Quotient.mk (orbitRel W X) (p y)) (Quotient.mk (orbitRel W X) (p y')) := by
    rw [joined_orbit_iff hX]
    refine ComponentClass.ofPoint_eq_ofPoint_iff.trans ?_
    refine exists_congr fun g ↦ ⟨fun h ↦ ?_, fun h ↦ ⟨fun k ↦ ?_, ?_⟩⟩
    · rw [← p.map_smul]
      exact h.2.joined.map p.continuous
    · simp only [Subgroup.mem_bot]
      constructor
      · rintro rfl
        group
      · intro h
        have h1 : k = g * (g⁻¹ * k * g) * g⁻¹ := by group
        rw [h1, h]
        group
    · obtain ⟨γ⟩ := hj y (g • y') (by rwa [p.map_smul])
      exact ⟨γ, fun t ↦ bot_smul_eq _⟩
  let F (a : ComponentClass W Y) : ZerothHomotopy (orbitRel.Quotient W X) :=
    orbitPathComponent W (p (hc a).choose)
  have hF (y : Y) : F (c y) = orbitPathComponent W (p y) :=
    Quotient.sound ((hiff _ _).1 (hc (c y)).choose_spec)
  have hFb : Function.Bijective F := by
    constructor
    · intro a a' h
      obtain ⟨y, rfl⟩ := hc a
      obtain ⟨y', rfl⟩ := hc a'
      rw [hF, hF] at h
      exact (hiff _ _).2 (Quotient.exact h)
    · intro z
      obtain ⟨z, rfl⟩ := Quotient.exists_rep z
      obtain ⟨x, rfl⟩ := Quotient.exists_rep z
      obtain ⟨y, rfl⟩ := hp x
      exact ⟨c y, hF y⟩
  refine ⟨(componentBasis (hasOpenFixedComponents_of_free hf hY)).reindex (.ofBijective F hFb),
    fun y ↦ ?_⟩
  rw [Module.Basis.reindex_apply, componentBasis_apply, ← hF y]
  have h1 : (Equiv.ofBijective F hFb).symm (F (c y)) = c y :=
    (Equiv.ofBijective F hFb).symm_apply_apply (c y)
  rw [h1]
  exact ComponentClass.transferElement_ofPoint hbot (bot_smul_eq y)

/-- **The group** `ω₀ᵂ(Y⁺)` **of a free** `W`-**space**, for a finite group `W` and a free Hausdorff
`W`-space `Y` with open path components, for example a free `W`-complex: it is free abelian with a
basis indexed by the path components of `Y/W`. The basis element of the component of `Wy` is the
element `x(f)` of the `W`-map `f : W → Y`, `f(w) = wy`. -/
theorem exists_basis_of_free [T2Space Y] (hf : ∀ (w : W) (y : Y), w • y = y → w = 1)
    (hY : ∀ y : Y, IsOpen (pathComponent y)) :
    ∃ b : Module.Basis (ZerothHomotopy (orbitRel.Quotient W Y)) ℤ (PlusClasses W Y),
      ∀ y : Y, b (orbitPathComponent W y) = pointClass.{0} ⊥ y (bot_smul_eq y) :=
  exists_basis_of_free_of_map hf hY hY (.id W Y) Function.surjective_id fun _ _ h ↦ h

end Free

/-! ### The space `EW × X` -/

section Product

/-- The product of an equivariant homotopy with the identity of a further space. -/
theorem equivariantHomotopic_prodMap_id {W : Type*} [Group W] {E E' X : Type*} [TopologicalSpace E]
    [MulAction W E] [TopologicalSpace E'] [MulAction W E'] [TopologicalSpace X] [MulAction W X]
    {φ ψ : EquivariantMap W E E'} (h : EquivariantHomotopic φ ψ) :
    EquivariantHomotopic (EquivariantMap.prodMap φ (EquivariantMap.id W X))
      (EquivariantMap.prodMap ψ (EquivariantMap.id W X)) := by
  obtain ⟨h⟩ := h
  exact ⟨{
    toFun := fun p ↦ (h (p.1, p.2.1), p.2.2)
    continuous_toFun := by fun_prop
    map_zero_left := fun z ↦ Prod.ext (h.apply_zero z.1) rfl
    map_one_left := fun z ↦ Prod.ext (h.apply_one z.1) rfl
    prop' := fun t g z ↦ Prod.ext (h.map_smul t g z.1) rfl }⟩

variable {W : Type} [Group W] [Finite W] [TopologicalSpace W] [DiscreteTopology W]
  {X : Type*} [TopologicalSpace X] [T2Space X] [MulAction W X] [ContinuousSMul W X]

/-- The case of the classifying space `E(𝔉)`, `𝔉 = {1}`, of
`TopComb.exists_basis_classifying_prod`. -/
theorem exists_basis_familyClassifyingSpace_prod (hX : ∀ x : X, IsOpen (pathComponent x)) :
    ∃ b : Module.Basis (ZerothHomotopy (orbitRel.Quotient W X)) ℤ
        (PlusClasses W (FamilyClassifyingSpace {(⊥ : Subgroup W)} × X)),
      ∀ z, b (orbitPathComponent W z.2) = pointClass.{0} ⊥ z (bot_smul_eq z) := by
  have : T2Space (FamilyClassifyingSpace {(⊥ : Subgroup W)}) :=
    t2Space_familyClassifyingSpace fun H _ ↦ isClosed_discrete _
  have : ContractibleSpace (FamilyClassifyingSpace {(⊥ : Subgroup W)}) :=
    contractibleSpace_familyClassifyingSpace (singleton_nonempty _)
  have hfree (w : W) (e : FamilyClassifyingSpace {(⊥ : Subgroup W)}) (h : w • e = e) : w = 1 := by
    obtain ⟨K, rfl, g, hg⟩ := (fixedPoints_nonempty_iff (stabilizer W e)).1
      ⟨e, fun k ↦ k.2⟩
    have h1 := Subgroup.mem_bot.1 (hg w h)
    have h2 : w = g * (g⁻¹ * w * g) * g⁻¹ := by group
    rw [h2, h1]
    group
  have hjoin (y y' : FamilyClassifyingSpace {(⊥ : Subgroup W)} × X) (h : Joined y.2 y'.2) :
      Joined y y' := by
    obtain ⟨γ⟩ := h
    exact ⟨(PathConnectedSpace.somePath y.1 y'.1).prod γ⟩
  refine exists_basis_of_free_of_map (fun w z h ↦ hfree w z.1 (congrArg Prod.fst h)) (fun z ↦ ?_)
    hX ⟨⟨Prod.snd, continuous_snd⟩, fun _ _ ↦ rfl⟩ (fun x ↦ ⟨(Classical.arbitrary _, x), rfl⟩) hjoin
  convert (hX z.2).preimage (continuous_snd (X := FamilyClassifyingSpace {(⊥ : Subgroup W)}))
    using 1
  ext z'
  exact ⟨fun h ↦ Joined.map h continuous_snd, fun h ↦ hjoin z z' h⟩

/-- **The group** `ω₀ᵂ((EW × X)⁺)` for a finite group `W`, a classifying space `EW` of the family
`{1}` and a Hausdorff `W`-space `X` with open path components, for example a `W`-complex: it is free
abelian with a basis indexed by the path components of `X/W` (T. tom Dieck, *Transformation Groups*,
II.(8.13), Exercise 6, p. 160). The basis element of the component of `Wx` is the element `x(f)` of
the `W`-map `f : W → EW × X`, `f(w) = (we, wx)`, for each point `e ∈ EW`. -/
theorem exists_basis_classifying_prod {E : Type} [TopologicalSpace E] [MulAction W E]
    (hE : IsFamilyClassifying {(⊥ : Subgroup W)} E)
    (hX : ∀ x : X, IsOpen (pathComponent x)) :
    ∃ b : Module.Basis (ZerothHomotopy (orbitRel.Quotient W X)) ℤ (PlusClasses W (E × X)),
      ∀ (e : E) (x : X), b (orbitPathComponent W x) =
        pointClass.{0} ⊥ (e, x) (bot_smul_eq (e, x)) := by
  obtain ⟨b, hb⟩ := exists_basis_familyClassifyingSpace_prod (W := W) hX
  have hE' := isFamilyClassifying_familyClassifyingSpace {(⊥ : Subgroup W)}
  obtain ⟨φ⟩ := hE'.nonempty_map hE.isFamilyNumerable
  obtain ⟨ψ, h1, h2⟩ := hE.exists_inverse hE' φ
  let φ' : EquivariantMap W (E × X) (FamilyClassifyingSpace {(⊥ : Subgroup W)} × X) :=
    EquivariantMap.prodMap φ (EquivariantMap.id W X)
  let ψ' : EquivariantMap W (FamilyClassifyingSpace {(⊥ : Subgroup W)} × X) (E × X) :=
    EquivariantMap.prodMap ψ (EquivariantMap.id W X)
  let Φ : PlusClasses W (FamilyClassifyingSpace {(⊥ : Subgroup W)} × X) ≃+ PlusClasses W (E × X) :=
    StableClasses.mapAddEquiv (.id W _) (AddBasepoint.map ψ') (.id W _) (AddBasepoint.map φ')
      (.refl _) (.refl _) (by
        rw [AddBasepoint.map_comp, ← AddBasepoint.map_id]
        exact AddBasepoint.map_homotopic (equivariantHomotopic_prodMap_id h2)) (by
        rw [AddBasepoint.map_comp, ← AddBasepoint.map_id]
        exact AddBasepoint.map_homotopic (equivariantHomotopic_prodMap_id h1))
  refine ⟨b.map Φ.toIntLinearEquiv, fun e x ↦ ?_⟩
  have h3 := hb (φ e, x)
  rw [Module.Basis.map_apply]
  refine Φ.symm.injective ((Φ.symm_apply_apply _).trans (h3.trans ?_))
  exact (plusHom_pointClass φ' ⊥ (e, x) (bot_smul_eq _)).symm

end Product

namespace RelGCWComplex

/-- The path components of a `W`-complex are open, for a discrete group `W`. -/
theorem isOpen_pathComponent {W : Type*} [Group W] [TopologicalSpace W] [DiscreteTopology W]
    {X : Type*} [TopologicalSpace X] [MulAction W X] [ContinuousSMul W X]
    (K : GCWComplex W (univ : Set X)) (x : X) : IsOpen (pathComponent x) := by
  have h : IsClosed (pathComponent x)ᶜ :=
    K.isClosed_of_joinedIn ⊥ (fun z _ k ↦ by
      change (k : W) • z = z
      rw [Subgroup.mem_bot.1 k.2, one_smul]) fun z hz w hw h ↦
      hz (Joined.trans h hw.joined.symm)
  exact isClosed_compl_iff.1 h

end RelGCWComplex

end TopComb
