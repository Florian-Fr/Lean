import SphericalRips.RipsModelHomQ
import SphericalRips.RipsModelHomMV
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Degree
import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
import TauCeti.AlgebraicTopology.Singular.LocalHomology.TopHomology
import TauCeti.AlgebraicTopology.Singular.LocalHomology.IsFundamentalClass
import TauCeti.Geometry.Manifold.ModelTransport.Finrank

/-!
# The covering `A → Q₃` has degree `±4` on `H₃`

`A = SO(3)/C₃` and `Q₃ = SO(3)/A₄` are closed connected `3`-manifolds, charted through their
finite coverings by `SO(3)`, and their third integral homology is `ℤ`. A generator of `H₃` is a
fundamental class (its restriction to the local homology at every point is a generator,
`TauCeti.singularHomologyToLocalHomology_bijective_of_ne_zero`), hence an orientation. For these
orientations the covering `f : A → Q₃` forgetting the marked apex has local index `±1` at every
point, and this index is locally constant, hence constant on the connected space `A`. The degree
is the sum of the local indices over a fibre, which has `|A₄/C₃| = 4` points. Hence
`f_*[A] = ±4 [Q₃]` (`forgetApex_HThree`), the fact "the covering `A → Q₃` has degree four" used in
the proof of `prop:Wpmodels`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open CategoryTheory CategoryTheory.Limits Topology Set Module
open TopComb.CriticalSphere TopComb.CriticalSphere.RegularFrame

namespace SphericalRips.ModelHom

/-- The model space of `SO(n+1)`. -/
abbrev RotModel (n : ℕ) := EuclideanSpace ℝ (Fin ((n + 1).choose 2))

/-- Charts on `SO(n+1)` from the local trivializations of `SO(n) → SO(n+1) → Sⁿ` (the library's
construction for the simplex rotation quotients). -/
@[instance_reducible]
def rotChartedSpace (n : ℕ) : ChartedSpace (RotModel n) (Rotation n) := by
  induction n with
  | zero =>
    letI : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    letI : Subsingleton (Rotation 0) := ⟨fun a b => by
      apply Subtype.ext
      ext i j
      have hij : i = j := Subsingleton.elim _ _
      subst j
      calc
        a.val i i = a.val.det := (Matrix.det_eq_elem_of_subsingleton a.val i).symm
        _ = 1 := a.2.2
        _ = b.val.det := b.2.2.symm
        _ = b.val i i := Matrix.det_eq_elem_of_subsingleton b.val i⟩
    letI : Unique (RotModel 0) := by
      change Unique (EuclideanSpace ℝ (Fin 0))
      exact uniqueOfSubsingleton 0
    exact ChartedSpace.ofDiscreteTopology
  | succ n ih =>
    let B := Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + (n + 1)))) 1
    let EB := EuclideanSpace ℝ (Fin (n + 1))
    letI : NeZero (n + 1) := ⟨Nat.succ_ne_zero _⟩
    letI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (1 + (n + 1)))) = (n + 1) + 1) :=
      ⟨by simp [Nat.add_comm]⟩
    letI : ChartedSpace EB B := inferInstanceAs
      (ChartedSpace (EuclideanSpace ℝ (Fin (n + 1)))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + (n + 1)))) 1))
    letI : ChartedSpace (RotModel n) (Rotation n) := ih
    let p : Matrix.specialOrthogonalGroup (Fin (1 + (n + 1))) ℝ → B :=
      TauCeti.specialOrthogonalSphereMap (n + 1)
    have hchart (a : Matrix.specialOrthogonalGroup (Fin (1 + (n + 1))) ℝ) :
        ∃ c : OpenPartialHomeomorph (Matrix.specialOrthogonalGroup (Fin (1 + (n + 1))) ℝ)
            (EB × RotModel n), a ∈ c.source := by
      obtain ⟨e, he⟩ := TauCeti.exists_trivialization_specialOrthogonalSphereMap (p a)
      have ha : a ∈ e.source := e.mem_source.mpr (by
        rw [he]
        exact ne_neg_of_mem_unit_sphere ℝ (p a))
      refine ⟨e.toOpenPartialHomeomorph.trans
        ((chartAt EB (e a).1).prod (chartAt (RotModel n) (e a).2)), ?_⟩
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨ha, mem_chart_source EB _, mem_chart_source (RotModel n) _⟩
    choose c hc using hchart
    letI : ChartedSpace (EB × RotModel n)
        (Matrix.specialOrthogonalGroup (Fin (1 + (n + 1))) ℝ) :=
      ⟨range c, c, hc, fun a => ⟨a, rfl⟩⟩
    have hdim : finrank ℝ (EB × RotModel n) = finrank ℝ (RotModel (n + 1)) := by
      simp only [finrank_prod, finrank_euclideanSpace_fin, EB, RotModel]
      rw [Nat.choose_succ_succ' (n + 1) 1, Nat.choose_one_right]
    have := ChartedSpace.ofFinrankEq (𝕜 := ℝ) (E := EB × RotModel n)
      (E' := RotModel (n + 1)) (Matrix.specialOrthogonalGroup (Fin (1 + (n + 1))) ℝ) hdim
    rwa [Nat.add_comm 1 (n + 1)] at this

/-- The model space of the three-manifolds `A` and `Q₃`. -/
abbrev E3 := RotModel 2

theorem finrank_E3 : finrank ℝ E3 = 3 := by simp [E3, RotModel]

instance : ChartedSpace E3 SO3 := rotChartedSpace 2

instance : ChartedSpace E3 Q3 := rotationQuotientChartedSpace 2

instance : T2Space Q3 := (simplexModuliHomeomorph 2).symm.t2Space

instance : IsClosed (C3G : Set SO3) := finite_C3G.isClosed

instance : T2Space Aq := inferInstance

/-- `SO(3) → SO(3)/C₃` is a finite covering. -/
theorem isQuotientCoveringMap_Aq :
    IsQuotientCoveringMap (QuotientGroup.mk : SO3 → Aq) C3G.op :=
  C3G.isQuotientCoveringMap finite_C3G.isDiscrete

instance : ChartedSpace E3 Aq :=
  isQuotientCoveringMap_Aq.isCoveringMap.isLocalHomeomorph.chartedSpace
    isQuotientCoveringMap_Aq.surjective

/-! ### Orientations from top homology -/

section Orient

open TauCeti

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]

/-- Integral homology with coefficients in `ULift ℤ` (the coefficients of the library's local
homology). -/
abbrev HU (M : Type) [TopologicalSpace M] (n : ℕ) : ModuleCat.{0} ℤ :=
  (TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of ℤ (ULift.{0} ℤ)) n

variable [CompactSpace M] [ConnectedSpace M]

/-- **A generator of the top homology of a compact connected `3`-manifold is a fundamental
class.** -/
theorem isFundamentalClass_of_generator {μ : HU M 3} (hgen : ∀ y : HU M 3, ∃ c : ℤ, c • μ = y)
    (hμ : μ ≠ 0) : IsFundamentalClass μ := by
  refine (isFundamentalClass_iff_forall_isLocalOrientation μ).2 fun x ↦ ?_
  have hb := singularHomologyToLocalHomology_bijective_of_ne_zero
    (ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv finrank_E3 x hμ
  intro y
  obtain ⟨z, rfl⟩ := hb.2 y
  obtain ⟨c, rfl⟩ := hgen z
  exact ⟨c, (map_zsmul _ c μ).symm⟩

/-- The orientation defined by a fundamental class: its restriction to every point. -/
def orientationOf (μ : HU M 3) (hμ : IsFundamentalClass μ) :
    HomologicalOrientation M E3 3 where
  toFun x := ⟨singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) x 3 μ,
    (isFundamentalClass_iff_forall_isLocalOrientation μ).1 hμ x⟩
  localOrientationTransport_toFun' {x y} f := by
    apply Subtype.ext
    rw [coe_localOrientationTransport]
    simp only [singularHomologyToLocalHomology_apply]
    have := congrArg (fun φ ↦ φ.hom
      ((TopPair.ofSubset ((univ : Set (TopCat.of M))ᶜ)).singularHomologyπ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 3 μ))
      (localHomologyRestriction_univ_comp_localHomologyTransport
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (M := M) (E := E3) 3 f)
    rw [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    exact this

theorem fundamentalClass_orientationOf (μ : HU M 3) (hμ : IsFundamentalClass μ) :
    (orientationOf μ hμ).fundamentalClass finrank_E3 = μ :=
  ((orientationOf μ hμ).eq_fundamentalClass finrank_E3 fun _ ↦ rfl).symm

end Orient

/-! ### The local index of a local homeomorphism is locally constant -/

section LocalIndex

open TauCeti

variable {M N : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
  [TopologicalSpace N] [T2Space N] [ChartedSpace E3 N]
  (o : HomologicalOrientation M E3 3) (o' : HomologicalOrientation N E3 3)

/-- **The local index of a local homeomorphism is locally constant.** Near `x`, `f` restricts to
a homeomorphism `U ≃ V` of connected open sets, whose local index at each point is its degree. -/
theorem isLocallyConstant_localIndex {f : C(M, N)} (hf : IsLocalHomeomorph f) :
    IsLocallyConstant (o.localIndex o' f) := by
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace E3 M
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x ↦ ?_
  obtain ⟨e, hxe, hfe⟩ := hf x
  set U := connectedComponentIn e.source x with hUdef
  have hUo : IsOpen U := e.open_source.connectedComponentIn
  have hUs : U ⊆ e.source := connectedComponentIn_subset _ _
  have hxU : x ∈ U := mem_connectedComponentIn hxe
  have hUc : IsConnected U := isConnected_connectedComponentIn_iff.2 hxe
  let U' : TopologicalSpace.Opens M := ⟨U, hUo⟩
  let V' : TopologicalSpace.Opens N := ⟨e '' U, e.isOpen_image_of_subset_source hUo hUs⟩
  let h : U ≃ₜ (e '' U : Set N) := e.homeomorphOfImageSubsetSource hUs rfl
  let φ : C(U', V') := ⟨h, h.continuous⟩
  have hφ (z : U') : ((φ z : V') : N) = f z := by
    change e z.1 = f z.1
    rw [hfe]
  have : PreconnectedSpace V' :=
    Subtype.preconnectedSpace (hUc.image e (e.continuousOn.mono hUs)).isPreconnected
  have hprop : IsProperMap φ := h.isProperMap
  have key (z : U') : o.localIndex o' f z =
      (o.comap U'.isOpenEmbedding').degree (o'.comap V'.isOpenEmbedding') finrank_E3 φ := by
    rw [← HomologicalOrientation.localIndex_comap finrank_E3 o o' U'.isOpenEmbedding'
      V'.isOpenEmbedding'
      (f := φ) (g := f) (Filter.Eventually.of_forall fun w ↦ (hφ w).symm)]
    have hfib : φ ⁻¹' {φ z} = {z} := by
      ext w
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun hw ↦ h.injective (Subtype.ext (congrArg Subtype.val hw)),
        fun hw ↦ hw ▸ rfl⟩
    rw [← (o.comap U'.isOpenEmbedding').localDegree_eq_localIndex (o'.comap V'.isOpenEmbedding')
      finrank_E3 finrank_E3 φ hfib,
      (o.comap U'.isOpenEmbedding').localDegree_eq_degree (o'.comap V'.isOpenEmbedding')
      finrank_E3 finrank_E3 hprop]
  exact Filter.mem_of_superset (hUo.mem_nhds hxU) fun y hy ↦
    (key ⟨y, hy⟩).trans (key ⟨x, hxU⟩).symm

end LocalIndex

/-! ### The covering `SO(3)/C₃ → Q₃` -/

/-- `g ↦ g r⁻¹ A₄`. -/
def psiQ : SO3 → Q3 := fun g ↦ QuotientGroup.mk (g * rv⁻¹ : SO3)

theorem isLocalHomeomorph_psiQ : IsLocalHomeomorph psiQ :=
  (Mono.isQuotientCoveringMap_qmk 2).isCoveringMap.isLocalHomeomorph.comp
    (Homeomorph.mulRight rv⁻¹).isLocalHomeomorph

theorem isLocalHomeomorph_forgetApexAq : IsLocalHomeomorph forgetApexAq := by
  have h := (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1 isLocalHomeomorph_psiQ).of_comp_right
    (g := forgetApexAq) (f := (QuotientGroup.mk : SO3 → Aq))
    (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1
      isQuotientCoveringMap_Aq.isCoveringMap.isLocalHomeomorph)
  rwa [Set.image_univ, QuotientGroup.mk_surjective.range_eq,
    ← isLocalHomeomorph_iff_isLocalHomeomorphOn_univ] at h

/-- The subgroup of `A₄` of the rotations fixing the vertex `v₀`, as the conjugate of `C₃`. -/
def S0 : Subgroup (simplexRotationGroup 2) where
  carrier := {a | rv⁻¹ * (a : SO3) * rv ∈ C3G}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change rv⁻¹ * ((a : SO3) * b) * rv ∈ C3G
    rw [show rv⁻¹ * ((a : SO3) * b) * rv = (rv⁻¹ * a * rv) * (rv⁻¹ * b * rv) by group]
    exact mul_mem ha hb
  inv_mem' {a} ha := by
    change rv⁻¹ * ((a : SO3))⁻¹ * rv ∈ C3G
    rw [show rv⁻¹ * ((a : SO3))⁻¹ * rv = (rv⁻¹ * a * rv)⁻¹ by group]
    exact inv_mem ha

/-- The fibre of the covering over the base tetrahedron. -/
abbrev fibre0 : Set Aq := forgetApexAq ⁻¹' {(QuotientGroup.mk (1 : SO3) : Q3)}

theorem mem_fibre0_iff (g : SO3) :
    (QuotientGroup.mk g : Aq) ∈ fibre0 ↔ g * rv⁻¹ ∈ simplexRotationGroup 2 := by
  simp only [Set.mem_preimage, Set.mem_singleton_iff, forgetApexAq_mk]
  rw [eq_comm, QuotientGroup.eq, inv_one, one_mul]

/-- `a ↦ a r C₃`: the fibre is `A₄ / (A₄ ∩ r C₃ r⁻¹)`. -/
def fibreMap : simplexRotationGroup 2 ⧸ S0 → fibre0 :=
  Quotient.lift (fun a ↦ ⟨QuotientGroup.mk ((a : SO3) * rv), by
    rw [mem_fibre0_iff, mul_inv_cancel_right]; exact a.2⟩) (by
    intro a b h
    have h' : a⁻¹ * b ∈ S0 := QuotientGroup.leftRel_apply.1 h
    apply Subtype.ext
    apply QuotientGroup.eq.2
    change rv⁻¹ * ((a⁻¹ * b : simplexRotationGroup 2) : SO3) * rv ∈ C3G at h'
    rw [show ((a : SO3) * rv)⁻¹ * ((b : SO3) * rv) = rv⁻¹ * ((a⁻¹ * b : simplexRotationGroup 2) :
      SO3) * rv by simp [mul_assoc]]
    exact h')

theorem fibreMap_bijective : Function.Bijective fibreMap := by
  constructor
  · intro x y h
    induction x using QuotientGroup.induction_on with
    | H a =>
    induction y using QuotientGroup.induction_on with
    | H b =>
    apply QuotientGroup.eq.2
    have h' := QuotientGroup.eq.1 (congrArg Subtype.val h)
    change rv⁻¹ * ((a⁻¹ * b : simplexRotationGroup 2) : SO3) * rv ∈ C3G
    rwa [show ((a : SO3) * rv)⁻¹ * ((b : SO3) * rv) = rv⁻¹ * ((a⁻¹ * b : simplexRotationGroup 2) :
      SO3) * rv by simp [mul_assoc]] at h'
  · rintro ⟨x, hx⟩
    induction x using QuotientGroup.induction_on with
    | H g =>
    have hg := (mem_fibre0_iff g).1 hx
    refine ⟨QuotientGroup.mk ⟨g * rv⁻¹, hg⟩, Subtype.ext ?_⟩
    change (QuotientGroup.mk (g * rv⁻¹ * rv) : Aq) = QuotientGroup.mk g
    rw [inv_mul_cancel_right]

theorem card_C3 : Nat.card C3 = 3 := by
  rw [← zpowers_xK, Nat.card_zpowers, orderOf_xK]

theorem card_S0 : Nat.card S0 = 3 := by
  rw [← card_C3]
  have e : S0 ≃ C3 := Equiv.ofBijective
    (fun a ↦ ⟨⟨rv⁻¹ * (a.1 : SO3) * rv, by
      obtain ⟨k, hk, hk'⟩ := Subgroup.mem_map.1 a.2
      rw [← hk']; exact k.2⟩, by
      obtain ⟨k, hk, hk'⟩ := Subgroup.mem_map.1 a.2
      convert hk using 1
      exact Subtype.ext hk'.symm⟩) (by
    constructor
    · intro a b h
      have := congrArg (fun k : C3 ↦ ((k : K) : SO3)) h
      simp only [mul_left_inj, mul_right_inj] at this
      exact Subtype.ext (Subtype.ext this)
    · intro c
      have hc : ((c : K) : SO3) ∈ C3G := Subgroup.mem_map.2 ⟨c, c.2, rfl⟩
      refine ⟨⟨⟨rv * c * rv⁻¹, conj_mem_simplexRotationGroup hc⟩, ?_⟩, ?_⟩
      · change rv⁻¹ * (rv * ((c : K) : SO3) * rv⁻¹) * rv ∈ C3G
        rw [show rv⁻¹ * (rv * ((c : K) : SO3) * rv⁻¹) * rv = ((c : K) : SO3) by group]
        exact hc
      · apply Subtype.ext; apply Subtype.ext
        change rv⁻¹ * (rv * ((c : K) : SO3) * rv⁻¹) * rv = _
        group)
  exact Nat.card_congr e

theorem card_A4 : Nat.card (simplexRotationGroup 2) = 12 := by
  rw [simplexRotationGroup, ← Nat.card_congr
    (MonoidHom.ofInjective (alternatingRotation_injective 2)).toEquiv, nat_card_alternatingGroup,
    Nat.card_eq_fintype_card, Fintype.card_fin]
  rfl

theorem card_fibre0 : Nat.card fibre0 = 4 := by
  rw [← Nat.card_congr (Equiv.ofBijective _ fibreMap_bijective)]
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup S0
  rw [card_A4, card_S0] at h
  omega

/-! ### The degree -/

section Degree

open TauCeti

instance : CompactSpace Aq := Quotient.compactSpace
instance : ConnectedSpace Aq := inferInstance
instance : CompactSpace Q3 := Quotient.compactSpace
instance : ConnectedSpace Q3 := inferInstance

/-- `H₃(SO(3)/C₃; ℤ) ≅ ℤ`. -/
def HThreeAqIso : HS (TopCat.of Aq) 3 ≅ Rz :=
  (hsIso amarkHomeomorph 3).symm ≪≫ ATopIso ≪≫ Classical.choice hasSphereHomology_quotC3.top

/-- `H₃(Q₃; ℤ) ≅ ℤ` (library, `lem:Qhom`). -/
def HThreeQIso : HS (TopCat.of Q3) 3 ≃ₗ[ℤ] ℤ := rotationQuotientTopHomologyLinearEquiv 2

/-- The generator of `H₃(SO(3)/C₃)`. -/
def genAq : HS (TopCat.of Aq) 3 := HThreeAqIso.inv (1 : ℤ)
/-- The generator of `H₃(Q₃)`. -/
def genQ : HS (TopCat.of Q3) 3 := HThreeQIso.symm 1

theorem eq_zsmul_genAq (y : HS (TopCat.of Aq) 3) : ∃ c : ℤ, c • genAq = y :=
  ⟨HThreeAqIso.hom y, by
    rw [genAq, ← map_zsmul, smul_eq_mul, mul_one]
    exact HThreeAqIso.hom_inv_id_apply y⟩

theorem eq_zsmul_genQ (y : HS (TopCat.of Q3) 3) : ∃ c : ℤ, c • genQ = y :=
  ⟨HThreeQIso y, by rw [genQ, ← map_zsmul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]⟩

theorem genAq_ne_zero : genAq ≠ 0 := by
  intro h
  have := congrArg HThreeAqIso.hom h
  rw [genAq, Iso.inv_hom_id_apply, map_zero] at this
  exact one_ne_zero this

theorem genQ_ne_zero : genQ ≠ 0 := by
  intro h
  have := congrArg HThreeQIso h
  rw [genQ, LinearEquiv.apply_symm_apply, map_zero] at this
  exact one_ne_zero this

/-- Transport of generators to `ULift ℤ` coefficients. -/
theorem ulift_generator {X : Type} [TopologicalSpace X] {g : HS (TopCat.of X) 3}
    (hg : ∀ y, ∃ c : ℤ, c • g = y) (hg0 : g ≠ 0) :
    (∀ y : HU X 3, ∃ c : ℤ, c • (uliftIntHomologyIso (TopCat.of X) 3).inv g = y) ∧
      (uliftIntHomologyIso (TopCat.of X) 3).inv g ≠ 0 := by
  refine ⟨fun y ↦ ?_, fun h ↦ hg0 ?_⟩
  · obtain ⟨c, hc⟩ := hg ((uliftIntHomologyIso (TopCat.of X) 3).hom y)
    refine ⟨c, ?_⟩
    rw [← map_zsmul, hc, Iso.hom_inv_id_apply]
  · have := congrArg (uliftIntHomologyIso (TopCat.of X) 3).hom h
    rwa [Iso.inv_hom_id_apply, map_zero] at this

/-- **The covering `SO(3)/C₃ → Q₃` forgetting the marked apex has degree `±4` on `H₃`.** -/
theorem forgetApexAq_HThree :
    ∃ s : ℤ, (s = 4 ∨ s = -4) ∧ hs (TopCat.ofHom forgetApexAq) 3 genAq = s • genQ := by
  obtain ⟨hgA, hA0⟩ := ulift_generator eq_zsmul_genAq genAq_ne_zero
  obtain ⟨hgQ, hQ0⟩ := ulift_generator eq_zsmul_genQ genQ_ne_zero
  set μA := (uliftIntHomologyIso (TopCat.of Aq) 3).inv genAq
  set μQ := (uliftIntHomologyIso (TopCat.of Q3) 3).inv genQ
  let oA := orientationOf μA (isFundamentalClass_of_generator hgA hA0)
  let oQ := orientationOf μQ (isFundamentalClass_of_generator hgQ hQ0)
  have hf := isLocalHomeomorph_forgetApexAq
  -- The degree is four times the constant local index.
  have hfin : fibre0.Finite := Nat.finite_of_card_ne_zero (by rw [card_fibre0]; norm_num)
  have hdeg := oA.degree_eq_sum_localIndex oQ finrank_E3 finrank_E3
    forgetApexAq.continuous.isProperMap hfin
  have hconst (x : Aq) : oA.localIndex oQ forgetApexAq x =
      oA.localIndex oQ forgetApexAq (QuotientGroup.mk 1) :=
    (isLocallyConstant_localIndex oA oQ hf).apply_eq_of_preconnectedSpace _ _
  rw [Finset.sum_congr rfl fun x _ ↦ hconst x, Finset.sum_const,
    ← Nat.card_eq_card_finite_toFinset hfin, card_fibre0] at hdeg
  have hε := oA.localIndex_eq_one_or_eq_neg_one_of_isLocalHomeomorphOn oQ finrank_E3
    hf.isLocalHomeomorphOn (mem_univ (QuotientGroup.mk 1 : Aq))
  refine ⟨oA.degree oQ finrank_E3 forgetApexAq, ?_, ?_⟩
  · rw [hdeg]
    rcases hε with h | h <;> rw [h] <;> norm_num
  · have h1 := oA.mapFundamentalClass_eq_degree_smul oQ finrank_E3 finrank_E3 forgetApexAq
    rw [HomologicalOrientation.mapFundamentalClass_def, fundamentalClass_orientationOf,
      fundamentalClass_orientationOf] at h1
    have h2 := congrArg (uliftIntHomologyIso (TopCat.of Q3) 3).hom h1
    rw [map_zsmul, Iso.inv_hom_id_apply] at h2
    rw [← h2]
    have := congrArg (fun φ ↦ φ.hom μA)
      (homologyMap_comp_uliftIntHomologyIso_hom (TopCat.ofHom forgetApexAq) 3)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    rw [Iso.inv_hom_id_apply] at this
    exact this.symm

/-- The generator of `H₃(A)` corresponding to that of `H₃(SO(3)/C₃)`. -/
def genA : HS (TopCat.of Amark) 3 := (hsIso amarkHomeomorph 3).inv genAq

theorem eq_zsmul_genA (y : HS (TopCat.of Amark) 3) : ∃ c : ℤ, c • genA = y := by
  obtain ⟨c, hc⟩ := eq_zsmul_genAq ((hsIso amarkHomeomorph 3).hom y)
  exact ⟨c, by rw [genA, ← map_zsmul, hc, Iso.hom_inv_id_apply]⟩

/-- **The map `A → Q₃` forgetting the marked apex is multiplication by `±4` on `H₃ ≅ ℤ`.** -/
theorem forgetApex_HThree :
    ∃ s : ℤ, (s = 4 ∨ s = -4) ∧ hs (TopCat.ofHom forgetApex) 3 genA = s • genQ := by
  obtain ⟨s, hs4, hsg⟩ := forgetApexAq_HThree
  refine ⟨s, hs4, ?_⟩
  rw [← hsg, genA, forgetApex, ← hs_comp, ConcreteCategory.comp_apply]
  exact congrArg (hs (TopCat.ofHom forgetApexAq) 3).hom
    (Iso.inv_hom_id_apply (hsIso amarkHomeomorph 3) genAq)

end Degree

end SphericalRips.ModelHom
