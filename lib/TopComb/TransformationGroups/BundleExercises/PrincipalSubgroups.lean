module

public import TopComb.EquivariantHomotopy.FamilyHomology.JoinModels
public import TopComb.TransformationGroups.UniversalTwistedEquivalence
public import TopComb.TransformationGroups.StructureReduction
public import TopComb.TransformationGroups.InductionFormulas

/-!
# Principal bundles and subgroups of the structure group

Statements on principal bundles from (8.22), Exercises 2, 7 and 8, of T. tom Dieck, *Transformation
Groups* (de Gruyter, 1987). The structure group acts from the left.

* `isNumerablePrincipal_iff_isFamilyNumerable`: numerable principal spaces are the spaces which are
  numerable for the family of the trivial subgroup, and `hasEquivariantCharts_of_numerable`: their
  orbit projections are principal bundles;
* `IsUniversalPrincipal`, `isUniversalPrincipal_iff`: a numerable principal bundle is universal if
  and only if its total space is contractible;
* `hasEquivariantCharts_coset_iff`: `G → G/H` is a principal `H`-bundle if and only if it has a
  local section at `eH`;
* `HasEquivariantCharts.restrictSubgroup`: `E → E/H` is a principal `H`-bundle if `E → B` is a
  principal `G`-bundle and `G → G/H` has a local section;
* `IsNumerablePrincipal.restrictSubgroup`, `IsUniversalPrincipal.restrictSubgroup`: the statement
  for numerable and universal bundles;
* `HasEquivariantCharts.isStructureBundle_orbitQuotient`: `E/H → B` is a bundle with fibre `G/H` and
  structure group `G`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function TauCeti
open scoped unitInterval

namespace TopComb

universe uG u v w

open MilnorJoin

/-! ### Numerable and universal principal spaces -/

section Universal

variable {G : Type uG} [Group G] [TopologicalSpace G] {X : Type u} [TopologicalSpace X]
  [MulAction G X]

/-- A principal space is numerable if and only if it is numerable for the family consisting of the
trivial subgroup. -/
theorem isNumerablePrincipal_iff_isFamilyNumerable :
    IsNumerablePrincipal G X ↔ IsFamilyNumerable ({⊥} : Set (Subgroup G)) X :=
  ⟨fun ⟨l, hl⟩ => (isFamilyNumerable_familyClassifyingSpace _).comap
      ((freeFamilyEquiv (G := G)).toFun.comp ⟨l, hl⟩),
    fun h => ⟨((freeFamilyEquiv (G := G)).invFun.comp h.classifyingMap).toContinuousMap,
      ((freeFamilyEquiv (G := G)).invFun.comp h.classifyingMap).map_smul⟩⟩

/-- A space with an equivariant map to a numerable principal space is a numerable principal
space. -/
theorem MilnorJoin.IsNumerablePrincipal.comap {Y : Type*} [TopologicalSpace Y] [MulAction G Y]
    (hY : IsNumerablePrincipal G Y) (f : C(X, Y)) (hf : ∀ (g : G) x, f (g • x) = g • f x) :
    IsNumerablePrincipal G X :=
  let ⟨l, hl⟩ := hY
  ⟨l.comp f, fun g x => (congrArg l (hf g x)).trans (hl g _)⟩

theorem isNumerablePrincipal_milnorJoin : IsNumerablePrincipal G (MilnorJoin G) :=
  ⟨.id _, fun _ _ => rfl⟩

/-- The orbit projection of a numerable principal space is a principal bundle. -/
theorem hasEquivariantCharts_of_numerable [IsTopologicalGroup G] [ContinuousSMul G X]
    (h : IsNumerablePrincipal G X) : HasEquivariantCharts G (Quotient.mk (orbitRel G X)) := by
  obtain ⟨l, hl⟩ := h
  refine hasEquivariantCharts_of_local_maps G fun x => ?_
  obtain ⟨n, hn⟩ := (l x).exists_pos
  let c : {y | 0 < (l y).weight n} → {z : MilnorJoin G // 0 < z.weight n} := fun y => ⟨l y, y.2⟩
  have hc : Continuous c := (l.continuous.comp continuous_subtype_val).subtype_mk _
  refine ⟨{y | 0 < (l y).weight n},
    isOpen_lt continuous_const ((continuous_weight n).comp l.continuous), hn, fun g y hy => ?_,
    ⟨fun y => (l y).label n y.2, (continuous_label n).comp hc⟩,
    fun g y hy => ?_⟩
  · change 0 < (l (g • y)).weight n
    rw [hl]
    exact hy
  · have h' (z : MilnorJoin G) (hz : z = g • l y) (h : 0 < z.weight n) :
        z.label n h = g * (l y).label n y.2 := by
      subst hz
      rfl
    exact h' _ (hl g y) hy

omit [TopologicalSpace G] in
/-- A space is contractible with respect to the trivial subgroup if and only if it is
contractible. -/
theorem subgroupContractible_bot_iff :
    SubgroupContractible (⊥ : Subgroup G) X ↔ ContractibleSpace X := by
  constructor
  · rintro ⟨x₀, k, -, h0, h1⟩
    exact contractible_iff_id_nullhomotopic X |>.2 ⟨x₀, ⟨⟨k, h0, h1⟩⟩⟩
  · intro h
    obtain ⟨x₀, ⟨H⟩⟩ := (contractible_iff_id_nullhomotopic X).1 h
    refine ⟨x₀, H.toContinuousMap, fun t a ha x => ?_, H.apply_zero, H.apply_one⟩
    rw [Subgroup.mem_bot.1 ha, one_smul, one_smul]

variable (G X) in
/-- **Universal principal bundles** (tom Dieck, *Transformation Groups*, p. 60): the numerable
principal `G`-space `X` receives a `G`-map, unique up to `G`-homotopy, from every numerable
principal `G`-space. The test spaces are taken in the universe of `G` and `X`; by
`isUniversalPrincipal_iff` this gives the property in every universe. -/
def IsUniversalPrincipal : Prop :=
  IsNumerablePrincipal G X ∧ ∀ (Y : Type (max uG u)) [TopologicalSpace Y] [MulAction G Y]
    [ContinuousSMul G Y], IsNumerablePrincipal G Y →
      Nonempty (EquivariantMap G Y X) ∧ ∀ f g : EquivariantMap G Y X, EquivariantHomotopic f g

variable [IsTopologicalGroup G] [ContinuousSMul G X]

/-- A contractible principal space receives an equivariant map, unique up to equivariant homotopy,
from every numerable principal space. -/
theorem nonempty_map_and_homotopic_of_contractible (hX : ContractibleSpace X) {Y : Type w}
    [TopologicalSpace Y] [MulAction G Y] (hY : IsNumerablePrincipal G Y) :
    Nonempty (EquivariantMap G Y X) ∧
      ∀ f g : EquivariantMap G Y X, EquivariantHomotopic f g := by
  obtain ⟨Φ⟩ := exists_parametricContraction (Y := X) (𝔉 := ({⊥} : Set (Subgroup G)))
    (by rintro _ rfl; exact subgroupContractible_bot_iff.2 hX)
    (isNumerablePrincipal_iff_isFamilyNumerable.1 hY)
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  refine ⟨⟨⟨⟨fun y => Φ.toMap (1, y, x₀), by fun_prop⟩, fun a y => ?_⟩⟩,
    Φ.homotopic (EquivariantMap.id _ Y)⟩
  change Φ.toMap (1, a • y, x₀) = a • Φ.toMap (1, y, x₀)
  rw [← Φ.map_smul]
  exact Φ.one _ _ _

/-- **A numerable principal `G`-bundle is universal if and only if its total space is
contractible** (tom Dieck, *Transformation Groups*, (8.22), Exercise 2). -/
theorem isUniversalPrincipal_iff :
    IsUniversalPrincipal G X ↔ IsNumerablePrincipal G X ∧ ContractibleSpace X := by
  refine ⟨fun h => ⟨h.1, ?_⟩, fun ⟨h, hc⟩ =>
    ⟨h, fun Y _ _ _ hY => nonempty_map_and_homotopic_of_contractible hc hY⟩⟩
  have hG : IsNumerablePrincipal G (G ⧸ (⊥ : Subgroup G)) :=
    isNumerablePrincipal_iff_isFamilyNumerable.2 (isFamilyNumerable_quotient rfl)
  have : ContinuousSMul G (ULift.{u} (G ⧸ (⊥ : Subgroup G))) :=
    ⟨continuous_uliftUp.comp (continuous_fst.smul (continuous_uliftDown.comp continuous_snd))⟩
  obtain ⟨⟨i⟩, -⟩ := h.2 (ULift.{u} (G ⧸ (⊥ : Subgroup G)))
    (hG.comap ⟨ULift.down, continuous_uliftDown⟩ fun _ _ => rfl)
  refine subgroupContractible_bot_iff.1 (subgroupContractible_of_homotopic (G := G)
    ⟨⟨fun x => i ⟨x⟩, i.continuous.comp continuous_uliftUp⟩, fun a x => i.map_smul a ⟨x⟩⟩ ?_)
  exact (h.2 _ (hG.comap ⟨Prod.fst, continuous_fst⟩ fun _ _ => rfl)).2

/-- Milnor's space `EG` is a universal principal `G`-space. -/
theorem isUniversalPrincipal_milnorJoin : IsUniversalPrincipal G (MilnorJoin G) := by
  refine isUniversalPrincipal_iff.2 ⟨isNumerablePrincipal_milnorJoin, ?_⟩
  have h := contractibleSpace_familyClassifyingSpace (G := G) (𝔉 := {⊥}) ⟨⊥, rfl⟩
  exact (freeFamilyEquiv (G := G)).toHomotopyEquiv.contractibleSpace

/-- Two universal principal `G`-spaces are `G`-homotopy equivalent. -/
theorem IsUniversalPrincipal.nonempty_equiv {X' : Type v} [TopologicalSpace X'] [MulAction G X']
    [ContinuousSMul G X'] (h : IsUniversalPrincipal G X) (h' : IsUniversalPrincipal G X') :
    Nonempty (EquivariantHomotopyEquiv G X X') := by
  have k := isUniversalPrincipal_iff.1 h
  have k' := isUniversalPrincipal_iff.1 h'
  obtain ⟨φ⟩ := (nonempty_map_and_homotopic_of_contractible k'.2 h.1).1
  obtain ⟨ψ⟩ := (nonempty_map_and_homotopic_of_contractible k.2 h'.1).1
  exact ⟨⟨φ, ψ, (nonempty_map_and_homotopic_of_contractible k.2 h.1).2 _ _,
    (nonempty_map_and_homotopic_of_contractible k'.2 h'.1).2 _ _⟩⟩

end Universal

/-! ### The principal bundle `G → G/H` -/

section Coset

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {H : Subgroup G}

variable (H) in
/-- The action `h · g = g h⁻¹` of a subgroup `H` on `G`, whose orbits are the cosets `g H`. -/
abbrev cosetRightAction : MulAction H G where
  smul h g := g * (h : G)⁻¹
  one_smul g := by
    change g * ((1 : H) : G)⁻¹ = g
    simp
  mul_smul h k g := by
    change g * ((h * k : H) : G)⁻¹ = g * (k : G)⁻¹ * (h : G)⁻¹
    simp [mul_assoc]

/-- Local sections of `G → G/H` near every point, defined on open sets. -/
theorem exists_section_of_hasLocalSection (hs : TwistedProduct.HasLocalSection H) (q : G ⧸ H) :
    ∃ U : Set (G ⧸ H), IsOpen U ∧ q ∈ U ∧
      ∃ τ : U → G, Continuous τ ∧ ∀ u, (τ u : G ⧸ H) = u := by
  obtain ⟨U, hU, h1, s, hsc, hsU⟩ := hs
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have hm (u : (g⁻¹ • · : G ⧸ H → G ⧸ H) ⁻¹' U) : g⁻¹ • (u : G ⧸ H) ∈ U := u.2
  refine ⟨(g⁻¹ • ·) ⁻¹' U, hU.preimage (continuous_const_smul _), ?_,
    fun u => g * s (g⁻¹ • (u : G ⧸ H)), ?_, fun u => ?_⟩
  · change g⁻¹ • ((g : G) : G ⧸ H) ∈ U
    rwa [MulAction.Quotient.smul_coe, smul_eq_mul, inv_mul_cancel]
  · exact continuous_const.mul (hsc.comp_continuous
      ((continuous_const_smul _).comp continuous_subtype_val) hm)
  · change ((g * s (g⁻¹ • (u : G ⧸ H)) : G) : G ⧸ H) = u
    rw [← smul_eq_mul, ← MulAction.Quotient.smul_coe, hsU _ (hm u), smul_inv_smul]

/-- **`G → G/H` is a principal `H`-bundle if and only if it has a local section** (tom Dieck,
*Transformation Groups*, (8.22), Exercise 7). The group `H` acts by `h · g = g h⁻¹`. -/
theorem hasEquivariantCharts_coset_iff :
    letI := cosetRightAction H
    HasEquivariantCharts H (QuotientGroup.mk : G → G ⧸ H) ↔
      TwistedProduct.HasLocalSection H := by
  classical
  let := cosetRightAction H
  constructor
  · intro h
    obtain ⟨φ, -, h1⟩ := h.exists_chart ((1 : G) : G ⧸ H)
    refine ⟨φ.base, φ.isOpen_base, h1, fun u => if hu : u ∈ φ.base then φ (1, ⟨u, hu⟩) else 1,
      ?_, fun u hu => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have hc : Continuous fun u : φ.base => φ ((1 : H), u) :=
        φ.continuous_apply.comp (continuous_const.prodMk continuous_id)
      refine hc.congr fun u => ?_
      change _ = if hu : (u : G ⧸ H) ∈ φ.base then φ ((1 : H), ⟨u, hu⟩) else 1
      rw [dite_eq_left u.2]
    · change (((if hu : u ∈ φ.base then φ ((1 : H), ⟨u, hu⟩) else 1 : G)) : G ⧸ H) = u
      rw [dite_eq_left hu]
      exact φ.proj_apply _
  · intro hs
    have h := isPrincipalBundle_cosetCharts (exists_section_of_hasLocalSection hs)
    exact h.hasEquivariantCharts fun φ hφ m n u => hφ m n u

/-- If `G → G/H` has a local section, then `G` is covered by open sets which are invariant under
left multiplication by `H` and have an `H`-map to `H`. -/
theorem exists_subgroupCoordinate (hs : TwistedProduct.HasLocalSection H) (g : G) :
    ∃ U : Set G, IsOpen U ∧ g ∈ U ∧ (∀ (h : H) x, x ∈ U → (h : G) * x ∈ U) ∧
      ∃ k : C(U, H), ∀ (h : H) (x : U) (hx : (h : G) * x.1 ∈ U), k ⟨h * x.1, hx⟩ = h * k x := by
  obtain ⟨V, hV, hg, τ, hτ, hτV⟩ := exists_section_of_hasLocalSection hs ((g⁻¹ : G) : G ⧸ H)
  let r : G → G ⧸ H := fun x => ((x⁻¹ : G) : G ⧸ H)
  have hr : Continuous r := QuotientGroup.continuous_mk.comp continuous_inv
  have hrh (h : H) (x : G) : r (h * x) = r x := by
    change (((h * x : G)⁻¹ : G) : G ⧸ H) = _
    rw [mul_inv_rev]
    exact QuotientGroup.mk_mul_of_mem _ (H.inv_mem h.2)
  have hk (x : r ⁻¹' V) : x.1 * τ ⟨r x.1, x.2⟩ ∈ H := by
    have := QuotientGroup.eq.1 (hτV ⟨r x.1, x.2⟩).symm
    rwa [inv_inv] at this
  refine ⟨r ⁻¹' V, hV.preimage hr, hg, fun h x hx => ?_, ⟨fun x => ⟨_, hk x⟩,
    (continuous_subtype_val.mul (hτ.comp ((hr.comp continuous_subtype_val).subtype_mk
      fun x => x.2))).subtype_mk _⟩, fun h x hx => Subtype.ext ?_⟩
  · rw [mem_preimage, hrh]
    exact hx
  · change h * x.1 * τ ⟨r (h * x.1), hx⟩ = h * (x.1 * τ ⟨r x.1, x.2⟩)
    rw [mul_assoc]
    congr 3
    exact Subtype.ext (hrh h x.1)

/-- The numerability of `G → G/H` does not depend on whether `H` acts by left multiplication or by
`h · g = g h⁻¹`. -/
theorem isNumerablePrincipal_coset_iff :
    (letI := cosetRightAction H; IsNumerablePrincipal H G) ↔ IsNumerablePrincipal H G := by
  constructor
  · rintro ⟨l, hl⟩
    refine ⟨l.comp ⟨fun g => g⁻¹, continuous_inv⟩, fun h g => ?_⟩
    refine Eq.trans (congrArg l ?_) (hl h g⁻¹)
    exact mul_inv_rev _ _
  · rintro ⟨l, hl⟩
    refine ⟨l.comp ⟨fun g => g⁻¹, continuous_inv⟩, fun h g => ?_⟩
    refine Eq.trans (congrArg l ?_) (hl h g⁻¹)
    change (g * (h : G)⁻¹)⁻¹ = h * g⁻¹
    rw [mul_inv_rev, inv_inv]

end Coset

/-! ### Bundles with homeomorphic total spaces -/

section CongrTotal

variable {F K E E' B : Type*} [TopologicalSpace F] [TopologicalSpace K] [TopologicalSpace E]
  [TopologicalSpace E'] [TopologicalSpace B] {p : E → B}

/-- A chart of `p` gives a chart of `q = p ∘ e` for a homeomorphism `e` of the total spaces. -/
def BundleChart.congrTotal (φ : BundleChart F p) (e : E' ≃ₜ E) {q : E' → B}
    (hq : ∀ z, q z = p (e z)) : BundleChart F q where
  base := φ.base
  isOpen_base := φ.isOpen_base
  toHomeomorph := φ.toHomeomorph.trans (e.symm.subtype fun z => by
    rw [mem_preimage, mem_preimage, hq, e.apply_symm_apply])
  proj_toHomeomorph z := (hq _).trans
    ((congrArg _ (e.apply_symm_apply _)).trans (φ.proj_toHomeomorph z))

/-- A bundle with structure group stays one after a homeomorphism of its total space. -/
theorem IsStructureBundle.congrTotal {r : F → K → F} {Φ : Set (BundleChart F p)}
    (h : IsStructureBundle r p Φ) (e : E' ≃ₜ E) {q : E' → B} (hq : ∀ z, q z = p (e z)) :
    IsStructureBundle r q {ψ | ∃ φ ∈ Φ, ∃ hb : ψ.base ⊆ φ.base, ∀ (f : F) (u : ψ.base),
      e (ψ (f, u)) = φ (f, inclusion hb u)} := by
  refine ⟨(h.continuous_proj.comp e.continuous).congr fun z => (hq z).symm, fun b => ?_, ?_, ?_⟩
  · obtain ⟨φ, hφ, hbφ⟩ := h.exists_mem b
    exact ⟨φ.congrTotal e hq, ⟨φ, hφ, subset_rfl, fun f u => e.apply_symm_apply _⟩, hbφ⟩
  · rintro ψ ⟨φ, hφ, hbφ, h⟩ V hV hVU
    exact ⟨φ, hφ, hVU.trans hbφ, fun f u => h f ⟨u, hVU u.2⟩⟩
  · rintro ψ₁ ⟨φ₁, hφ₁, hb₁, h₁⟩ ψ₂ ⟨φ₂, hφ₂, hb₂, h₂⟩ hbase
    obtain ⟨θ, hθ⟩ := h.exists_transition_inter hφ₁ hφ₂
    have hm (u : ψ₂.base) : (u : B) ∈ φ₁.base ∩ φ₂.base := ⟨hb₁ (hbase.ge u.2), hb₂ u.2⟩
    refine ⟨θ.comp ⟨fun u => ⟨u, hm u⟩, continuous_subtype_val.subtype_mk _⟩, fun f u => ?_⟩
    apply e.injective
    exact (h₂ f u).trans ((hθ f ⟨u, hm u⟩).trans (h₁ _ (inclusion hbase.ge u)).symm)

end CongrTotal

/-! ### Restriction of the structure group -/

section Restrict

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {H : Subgroup G}
  {E : Type u} [TopologicalSpace E] [MulAction G E]

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace E] in
theorem subgroup_smul_def' (h : H) (x : E) : h • x = (h : G) • x := rfl

/-- **`E → E/H` is a principal `H`-bundle** if `E → B` is a principal `G`-bundle and `G → G/H` has
a local section (tom Dieck, *Transformation Groups*, (8.22), Exercise 8 (i)). -/
theorem HasEquivariantCharts.restrictSubgroup {B : Type*} [TopologicalSpace B] {p : E → B}
    (hp : HasEquivariantCharts G p) (hs : TwistedProduct.HasLocalSection H) :
    HasEquivariantCharts H (Quotient.mk (orbitRel H E)) := by
  have := hp.continuousSMul
  refine hasEquivariantCharts_of_local_maps H fun x => ?_
  obtain ⟨φ, hφ, hx⟩ := hp.exists_chart (p x)
  let c : p ⁻¹' φ.base → G := fun y => (φ.inv y y.2).1
  have hc : Continuous c := continuous_fst.comp φ.continuous_inv
  have hm (h : H) (y : p ⁻¹' φ.base) : h • y.1 ∈ p ⁻¹' φ.base := by
    rw [mem_preimage, subgroup_smul_def', hp.proj_smul]
    exact y.2
  have hcs (h : H) (y : p ⁻¹' φ.base) : c ⟨h • y.1, hm h y⟩ = h * c y := by
    have : φ.inv (h • y.1) (hm h y) = ((h : G) * c y, (φ.inv y y.2).2) := by
      rw [φ.inv_eq_iff, hφ, Prod.mk.eta, φ.apply_inv, subgroup_smul_def']
    exact congrArg Prod.fst this
  obtain ⟨U, hU, hxU, hUH, k, hk⟩ := exists_subgroupCoordinate hs (c ⟨x, hx⟩)
  let W : Set E := Subtype.val '' (c ⁻¹' U)
  have hWo : IsOpen W :=
    (φ.isOpen_base.preimage hp.continuous_proj).isOpenMap_subtype_val _ (hU.preimage hc)
  have hWb (y : W) : (y : E) ∈ p ⁻¹' φ.base := by
    obtain ⟨_, z, -, rfl⟩ := y
    exact z.2
  have hWU (y : W) : c ⟨y, hWb y⟩ ∈ U := by
    obtain ⟨_, z, hz, rfl⟩ := y
    exact hz
  refine ⟨W, hWo, ⟨⟨x, hx⟩, hxU, rfl⟩, fun h y hy => ?_,
    ⟨fun y => k ⟨c ⟨y, hWb y⟩, hWU y⟩, k.continuous.comp ((hc.comp
      (continuous_subtype_val.subtype_mk _)).subtype_mk _)⟩, fun h y hy => ?_⟩
  · refine ⟨⟨h • y, hm h ⟨y, hWb ⟨y, hy⟩⟩⟩, ?_, rfl⟩
    rw [mem_preimage, hcs h ⟨y, hWb ⟨y, hy⟩⟩]
    exact hUH h _ (hWU ⟨y, hy⟩)
  · refine Eq.trans (congrArg k (Subtype.ext (hcs h ⟨y, hWb y⟩))) (hk h ⟨_, hWU y⟩ ?_)
    exact hUH h _ (hWU y)

omit [IsTopologicalGroup G] in
/-- **`E → E/H` is numerable** if `E → B` is a numerable principal `G`-bundle and `G → G/H` is
numerable (tom Dieck, *Transformation Groups*, (8.22), Exercise 8 (ii)). -/
theorem MilnorJoin.IsNumerablePrincipal.restrictSubgroup (hE : IsNumerablePrincipal G E)
    (hG : IsNumerablePrincipal H G) : IsNumerablePrincipal H E := by
  have hG' := isNumerablePrincipal_iff_isFamilyNumerable.1 hG
  have hJ : IsNumerablePrincipal H (MilnorJoin G) :=
    isNumerablePrincipal_iff_isFamilyNumerable.2 (.of_posSet
      (fun n => ⟨fun x => x.weight n, continuous_weight n⟩) (fun n x => x.nonneg n) (fun x => x.sum)
      (fun _ _ _ => rfl) fun n => hG'.comap
        ⟨⟨fun x => x.1.label n x.2, continuous_label n⟩, fun _ _ => rfl⟩)
  obtain ⟨l, hl⟩ := hE
  exact hJ.comap l fun h x => hl h x

/-- **`E → E/H` is universal** if `E → B` is a universal principal `G`-bundle and `G → G/H` is
numerable (tom Dieck, *Transformation Groups*, (8.22), Exercise 8 (iii)). -/
theorem IsUniversalPrincipal.restrictSubgroup [ContinuousSMul G E] (hE : IsUniversalPrincipal G E)
    (hG : IsNumerablePrincipal H G) : IsUniversalPrincipal H E := by
  have : ContinuousSMul H E :=
    ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩
  exact isUniversalPrincipal_iff.2
    ⟨hE.1.restrictSubgroup hG, (isUniversalPrincipal_iff.1 hE).2⟩

variable (H) in
/-- The map `E/H → B`, `H x ↦ p x`, for a map `p : E → B` constant on the orbits of `G`. -/
def orbitQuotientProj {B : Type*} {p : E → B} (hp : ∀ (g : G) x, p (g • x) = p x) :
    orbitRel.Quotient H E → B :=
  Quotient.lift p (by rintro x y ⟨h, rfl⟩; exact hp h y)

/-- The charts of `E/H → B` with fibre `G/H` which come from the associated bundle
`(G/H) ×_G E → B` by the homeomorphism `H x ↦ [eH, x]`. -/
def orbitQuotientCharts [ContinuousSMul G E] {B : Type*} [TopologicalSpace B] {p : E → B}
    (hp : HasEquivariantCharts G p) :
    Set (BundleChart (G ⧸ H) (orbitQuotientProj H hp.proj_smul)) :=
  {ψ | ∃ φ ∈ HasEquivariantCharts.balancedCharts (K := G) (p := p) (G ⧸ H),
    ∃ hb : ψ.base ⊆ φ.base, ∀ (f : G ⧸ H) (u : ψ.base),
      orbitBalancedHomeomorph H (ψ (f, u)) = φ (f, inclusion hb u)}

/-- **`E/H → B` is a fibre bundle with fibre `G/H` and structure group `G`** for a principal
`G`-bundle `E → B` (tom Dieck, *Transformation Groups*, (8.22), Exercise 8 (iii)): it is the bundle
associated with `E` and the `G`-space `G/H`. An element `g` acts on the fibre from the right by
`q ↦ g⁻¹ q`. -/
theorem HasEquivariantCharts.isStructureBundle_orbitQuotient [ContinuousSMul G E] {B : Type*}
    [TopologicalSpace B] {p : E → B} (hp : HasEquivariantCharts G p) :
    IsStructureBundle (fun (q : G ⧸ H) (g : G) => g⁻¹ • q) (orbitQuotientProj H hp.proj_smul)
      (orbitQuotientCharts (H := H) hp) := by
  refine hp.isStructureBundle_balanced.congrTotal (orbitBalancedHomeomorph H (Y := E)) fun z => ?_
  induction z using Quotient.inductionOn with | h x =>
  exact (balancedProj_mk hp.proj_smul _ _).symm

end Restrict

end TopComb
