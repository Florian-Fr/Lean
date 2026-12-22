module

public import TopComb.TransformationGroups.DoldFamily
public import TopComb.TransformationGroups.DoldPrincipal
public import TopComb.TransformationGroups.UniversalTwistedEquivalence

/-!
# Principal bundles over paracompact bases are numerable

A principal bundle with equivariant charts over a paracompact Hausdorff base carries an invariant
partition of unity on the total space with equivariant group coordinates on the positive sets
(T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), I (8.9)). Passing to the rank
partition of tom Dieck (6.12) makes it countable, so the total space admits an equivariant map to
the Milnor join: the bundle is numerable in the sense of
`TopComb.MilnorJoin.IsNumerablePrincipal`.

* `TopComb.Dold.exists_partition_of_paracompact`: the invariant partition with group coordinates.
* `TopComb.Dold.isNumerablePrincipal_of_partition` (with the group coordinates on the rank
  partition of `TopComb.Dold.exists_rankCoordinate`),
  `TopComb.Dold.isNumerablePrincipal_of_paracompact`: numerability.
* `TopComb.Dold.exists_equivariantLift_of_paracompact`: the equivariant covering homotopy over a
  paracompact Hausdorff base, from `TopComb.MilnorJoin.lift_homotopy`.

Sections of an associated bundle `F ×_K X → B` with contractible fibre `F` over a paracompact
Hausdorff base exist and are unique up to vertical homotopy (tom Dieck, I (8.16), through
`TopComb.Dold.projection_of_contractible`):

* `TopComb.Dold.balancedSwap`: the homeomorphism `F ×_K X ≅ X ×_K F`, `[f, x] ↦ [x, f]`,
  between the two orders of the factors of a balanced product;
* `TopComb.Dold.exists_section_of_contractible`,
  `TopComb.Dold.exists_sectionHomotopy_of_contractible`: existence of sections, and a homotopy
  through sections between any two of them.
-/

@[expose] public section

noncomputable section

open Set ContinuousMap TauCeti MulAction

namespace TopComb.Dold

variable {G E B : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace E] [TopologicalSpace B]
  [MulAction G E] {p : E → B}

/-- **Invariant partitions from charts.** Over a paracompact Hausdorff base, a principal bundle
with equivariant charts has a partition of unity on the total space, invariant under the group,
whose positive sets carry group coordinates `s` with `s (g e) = g s(e)`. -/
theorem exists_partition_of_paracompact [T2Space B] [ParacompactSpace B]
    (h : HasEquivariantCharts G p) :
    ∃ π : PartitionOfUnity B E, (∀ i (g : G) e, π i (g • e) = π i e) ∧
      ∀ i, ∃ s : C({e : E // 0 < π i e}, G),
        ∀ (g : G) e (h : 0 < π i (g • e.val)), s ⟨g • e.val, h⟩ = g * s e := by
  choose c hc hu using h.exists_chart
  obtain ⟨π, hπ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun b => (c b).base) (fun b => (c b).isOpen_base)
    (fun b _ => mem_iUnion.mpr ⟨b, hu b⟩)
  have hπc : ∀ i b, 0 < π i b → b ∈ (c i).base := fun i _ hb => hπ i (subset_closure hb.ne')
  let ρ : PartitionOfUnity B E := {
    toFun i := (π i).comp ⟨p, h.continuous_proj⟩
    locallyFinite' := π.locallyFinite.preimage_continuous h.continuous_proj
    nonneg' i e := π.nonneg i (p e)
    sum_eq_one' e _ := π.sum_eq_one (mem_univ (p e))
    sum_le_one' e := π.sum_le_one (p e) }
  refine ⟨ρ, fun i g e => congrArg (π i) (h.proj_smul g e), fun i => ?_⟩
  exact ⟨⟨fun z => (c i).groupCoord z.val,
    (c i).continuousOn_groupCoord.comp_continuous continuous_subtype_val
      (fun z => hπc _ _ z.property)⟩,
    fun g e _ => chartCoordinate _ (hc i) g e.val (hπc _ _ e.property)⟩

/-- **Numerability from an invariant partition.** An invariant partition of unity with group
coordinates on its positive sets, of any index type, makes the action numerable principal. -/
theorem isNumerablePrincipal_of_partition {ι : Type*} (π : PartitionOfUnity ι E)
    (hi : ∀ i (g : G) e, π i (g • e) = π i e)
    (hsec : ∀ i, ∃ s : C({e : E // 0 < π i e}, G),
      ∀ (g : G) e (h : 0 < π i (g • e.val)), s ⟨g • e.val, h⟩ = g * s e) :
    MilnorJoin.IsNumerablePrincipal G E :=
  MilnorJoin.isNumerablePrincipal_iff.mpr ⟨rankPartition π,
    fun n g e => rankPartition_apply_eq (fun i => hi i g e) n,
    fun n => exists_rankCoordinate π hi hsec n (rankPartition π n)
      (fun _ h => exists_rankFun_ne_zero_of_rankPartition_ne_zero π h.ne')⟩

/-- **Principal bundles over paracompact bases are numerable** (tom Dieck, *Transformation
Groups*, I (8.9)). A principal bundle with equivariant charts over a paracompact Hausdorff base
admits an equivariant map of its total space to the Milnor join. -/
theorem isNumerablePrincipal_of_paracompact [T2Space B] [ParacompactSpace B]
    (h : HasEquivariantCharts G p) : MilnorJoin.IsNumerablePrincipal G E := by
  obtain ⟨π, hi, hs⟩ := exists_partition_of_paracompact h
  exact isNumerablePrincipal_of_partition π hi hs

/-! ### The equivariant covering homotopy -/

section Lift

variable {G P C : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace C] [T2Space C] [ParacompactSpace C]
  {p : P → C}

/-- **Equivariant covering homotopy** (tom Dieck, *Transformation Groups*, I (8.9) and I (8.11)).
For a principal bundle `p : P → C` with equivariant charts over a paracompact Hausdorff base,
every homotopy `k : I × C → C` starting at the identity lifts to an equivariant homotopy
`K : I × P → P` starting at the identity: `p (K (u, z)) = k (u, p z)`. -/
theorem exists_equivariantLift_of_paracompact (h : HasEquivariantCharts G p)
    (k : C(unitInterval × C, C)) (hk : ∀ c, k (0, c) = c) :
    ∃ K : C(unitInterval × P, P), (∀ z, K (0, z) = z) ∧
      (∀ u (g : G) z, K (u, g • z) = g • K (u, z)) ∧ ∀ u z, p (K (u, z)) = k (u, p z) := by
  obtain ⟨l, hl⟩ := isNumerablePrincipal_of_paracompact h
  have := h.continuousSMul
  let e := h.orbitHomeomorph
  let f₁ : C(orbitRel.Quotient G P, orbitRel.Quotient G P) :=
    ⟨fun q => e.symm (k (1, e q)), e.symm.continuous.comp
      (k.continuous.comp (continuous_const.prodMk e.continuous))⟩
  let H : (ContinuousMap.id (orbitRel.Quotient G P)).Homotopy f₁ :=
    { toFun := fun z => e.symm (k (z.1, e z.2))
      continuous_toFun := e.symm.continuous.comp (k.continuous.comp
        (continuous_fst.prodMk (e.continuous.comp continuous_snd)))
      map_zero_left := fun q => by
        simp only [ContinuousMap.id_apply]
        rw [hk, Homeomorph.symm_apply_apply]
      map_one_left := fun _ => rfl }
  obtain ⟨K, hK0, hKs, hKq⟩ := MilnorJoin.lift_homotopy l hl H
  refine ⟨K, hK0, hKs, fun u z => ?_⟩
  have h1 : e (Quotient.mk _ (K (u, z))) = e (H (u, Quotient.mk _ z)) := congrArg e (hKq u z)
  refine h1.trans ?_
  show e (e.symm (k (u, e (Quotient.mk _ z)))) = _
  rw [Homeomorph.apply_symm_apply]
  rfl

end Lift

/-! ### Sections with contractible fibre -/

section Swap

variable (K : Type*) [Group K] (F X : Type*) [TopologicalSpace F] [TopologicalSpace X]
  [MulAction K F] [MulAction K X]

/-- The homeomorphism `F ×_K X ≅ X ×_K F`, `[f, x] ↦ [x, f]`, exchanging the factors of a balanced
product. -/
def balancedSwap : BalancedProduct K F X ≃ₜ BalancedProduct K X F where
  toFun := Quotient.lift (fun z : F × X => BalancedProduct.mk K z.2 z.1) fun _ z ⟨g, h⟩ => by
    rw [← h]
    exact BalancedProduct.mk_eq_mk_iff.mpr ⟨g, rfl, rfl⟩
  invFun := Quotient.lift (fun z : X × F => BalancedProduct.mk K z.2 z.1) fun _ z ⟨g, h⟩ => by
    rw [← h]
    exact BalancedProduct.mk_eq_mk_iff.mpr ⟨g, rfl, rfl⟩
  left_inv z := Quotient.inductionOn z fun _ => rfl
  right_inv z := Quotient.inductionOn z fun _ => rfl
  continuous_toFun := (continuous_quotient_mk'.comp continuous_swap).quotient_lift _
  continuous_invFun := (continuous_quotient_mk'.comp continuous_swap).quotient_lift _

@[simp]
theorem balancedSwap_mk (f : F) (x : X) :
    balancedSwap K F X (BalancedProduct.mk K f x) = BalancedProduct.mk K x f :=
  rfl

@[simp]
theorem balancedSwap_symm_mk (x : X) (f : F) :
    (balancedSwap K F X).symm (BalancedProduct.mk K x f) = BalancedProduct.mk K f x :=
  rfl

end Swap

variable {K F X : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [TopologicalSpace F] [TopologicalSpace X] [MulAction K F] [MulAction K X] [ContinuousSMul K F]
  [ContractibleSpace F] {p : X → B}

omit [IsTopologicalGroup K] [ContinuousSMul K F] [ContractibleSpace F] in
/-- The projection of `F ×_K X` is the projection of `X ×_K F` after exchanging the factors. -/
theorem projection_balancedSwap (h : HasEquivariantCharts K p) (z : BalancedProduct K F X) :
    projection K F ⟨p, h.continuous_proj⟩ h.proj_smul (balancedSwap K F X z) =
      balancedProj K F p z :=
  Quotient.inductionOn z fun w => (balancedProj_mk h.proj_smul w.1 w.2).symm

variable [T2Space B] [ParacompactSpace B]

/-- The fibre homotopy equivalence of `X ×_K F → B` with the identity of `B` for contractible
`F`, over a paracompact Hausdorff base. -/
theorem exists_fiberHomotopyEquiv_of_contractible (h : HasEquivariantCharts K p) :
    Nonempty (FiberHomotopyEquiv (projection K F ⟨p, h.continuous_proj⟩ h.proj_smul)
      (ContinuousMap.id B)) := by
  have := h.continuousSMul
  choose c hc hu using h.exists_chart
  obtain ⟨π, hπ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun b => (c b).base) (fun b => (c b).isOpen_base)
    (fun b _ => mem_iUnion.mpr ⟨b, hu b⟩)
  obtain ⟨D, -⟩ := projection_of_contractible F h c hc π
    (fun i _ hb => hπ i (subset_closure hb.ne'))
  exact ⟨D⟩

/-- **Sections with contractible fibre exist** (tom Dieck, *Transformation Groups*, I (8.16)).
For a principal `K`-bundle `p : X → B` over a paracompact Hausdorff base and a contractible
`K`-space `F`, the associated bundle `F ×_K X → B` has a section. -/
theorem exists_section_of_contractible (h : HasEquivariantCharts K p) :
    ∃ σ : C(B, BalancedProduct K F X), ∀ b, balancedProj K F p (σ b) = b := by
  obtain ⟨D⟩ := exists_fiberHomotopyEquiv_of_contractible (F := F) h
  refine ⟨((balancedSwap K F X).symm : C(_, _)).comp D.invFun, fun b => ?_⟩
  rw [← projection_balancedSwap h]
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_ofClass, Homeomorph.apply_symm_apply]
  exact ContinuousMap.congr_fun D.comp_invFun b

/-- **Sections with contractible fibre are unique up to vertical homotopy** (tom Dieck,
*Transformation Groups*, I (8.16)). For a principal `K`-bundle `p : X → B` over a paracompact
Hausdorff base and a contractible `K`-space `F`, any two sections `σ, σ'` of `F ×_K X → B` are
homotopic through sections. -/
theorem exists_sectionHomotopy_of_contractible (h : HasEquivariantCharts K p)
    (σ σ' : C(B, BalancedProduct K F X)) (hσ : ∀ b, balancedProj K F p (σ b) = b)
    (hσ' : ∀ b, balancedProj K F p (σ' b) = b) :
    ∃ H : C(B × unitInterval, BalancedProduct K F X), (∀ b, H (b, 0) = σ b) ∧
      (∀ b, H (b, 1) = σ' b) ∧ ∀ b t, balancedProj K F p (H (b, t)) = b := by
  obtain ⟨D⟩ := exists_fiberHomotopyEquiv_of_contractible (F := F) h
  let P := projection K F ⟨p, h.continuous_proj⟩ h.proj_smul
  let sw := balancedSwap K F X
  have hD : D.toFun = P := by simpa using D.comp_toFun
  obtain ⟨L⟩ := D.left_inv
  -- every section is homotopic through sections to `D.invFun`
  have key : ∀ s : C(B, BalancedProduct K F X), (∀ b, balancedProj K F p (s b) = b) →
      Nonempty (ContinuousMap.HomotopyWith D.invFun ((sw : C(_, _)).comp s)
        fun g => P.comp g = ContinuousMap.id B) := by
    intro s hs
    have hPs : ∀ b, P (sw (s b)) = b := fun b => (projection_balancedSwap h (s b)).trans (hs b)
    refine ⟨{
      toFun := fun z => L (z.1, sw (s z.2))
      continuous_toFun := L.continuous.comp (continuous_fst.prodMk
        (sw.continuous.comp (s.continuous.comp continuous_snd)))
      map_zero_left := fun b => by
        simp only [ContinuousMap.HomotopyWith.apply_zero, ContinuousMap.comp_apply, hD]
        rw [hPs]
      map_one_left := fun b => by simp
      prop' := fun t => ContinuousMap.ext fun b => by
        simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply]
        exact (apply_homotopyWith L t _).trans (hPs b) }⟩
  obtain ⟨K₁⟩ := key σ hσ
  obtain ⟨K₂⟩ := key σ' hσ'
  let M := K₁.symm.trans K₂
  refine ⟨⟨fun z => sw.symm (M (z.2, z.1)), sw.symm.continuous.comp
    (M.continuous.comp continuous_swap)⟩, fun b => ?_, fun b => ?_, fun b t => ?_⟩
  · simp
  · simp
  · rw [← projection_balancedSwap h]
    show P (sw (sw.symm (M (t, b)))) = b
    rw [Homeomorph.apply_symm_apply]
    exact ContinuousMap.congr_fun (M.prop t) b

end TopComb.Dold
