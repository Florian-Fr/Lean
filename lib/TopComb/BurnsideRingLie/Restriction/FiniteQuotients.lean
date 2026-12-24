module

public import TopComb.BurnsideRingLie.Functoriality
public import TopComb.GCW.LefschetzCompact.FixedPointSum
public import TopComb.TransformationGroups.PrincipalOrbit

/-!
# Quotients by finite normal subgroups in the Burnside ring of a compact Lie group

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), (2.18) (p. 246). Let `φ : Γ → G` be a
continuous surjective homomorphism of compact Lie groups with finite kernel `N`. For a compact
`Γ`-ENR `X` the space `X/N` is a compact `G`-ENR.

* `IsGENR.eulerChar_fixedUnion_congr`: the Euler characteristic of a finite union of fixed point
  sets `X^U` is determined by the Euler characteristics of all fixed point sets of `X`;
* `IsGENR.card_ker_mul_fixedEulerChar`: `|N| χ((X/N)^H) = ∑_{n ∈ N} χ(⋃ X^U)`, the union over the
  finitely many closed subgroups `U` of `φ⁻¹(H)` with `N U = φ⁻¹(H)` and `n ∈ U`;
* `LieBurnsideRing.finiteQuotient φ`: the additive homomorphism `A(Γ) → A(G)`, `[X] ↦ [X/N]`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction

universe u

namespace TopComb

open Cech

/-! ### Unions of fixed point sets -/

/-- **Finite type of a union** of two closed sets, if both sets and their intersection are of finite
type. -/
theorem Cech.cohomologyFG_union {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {P Q : Set X} (hP : IsClosed P) (hQ : IsClosed Q) (h₁ : CohomologyFG ↥P ∅ intCoeff.{u})
    (h₂ : CohomologyFG ↥Q ∅ intCoeff.{u}) (h₃ : CohomologyFG ↥(P ∩ Q) ∅ intCoeff.{u}) :
    CohomologyFG ↥(P ∪ Q) ∅ intCoeff.{u} := by
  have : CompactSpace ↥P := isCompact_iff_compactSpace.1 hP.isCompact
  have : CompactSpace ↥(P ∪ Q) := isCompact_iff_compactSpace.1 (hP.union hQ).isCompact
  let g : ↥P → ↥(P ∪ Q) := inclusion subset_union_left
  let e₁ : ↥(g ⁻¹' (Subtype.val ⁻¹' Q) : Set ↥P) ≃ₜ ↥(P ∩ Q) :=
    { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let e₂ : ↥(Subtype.val ⁻¹' Q : Set ↥(P ∪ Q)) ≃ₜ ↥Q :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, Or.inr x.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hg : Continuous g := continuous_inclusion _
  have hQ' : IsClosed (Subtype.val ⁻¹' Q : Set ↥(P ∪ Q)) := hQ.preimage continuous_subtype_val
  have h₄ : CohomologyFG ↥P (g ⁻¹' (Subtype.val ⁻¹' Q)) intCoeff.{u} :=
    cohomologyFG_triple_quotient (hQ'.preimage hg) (empty_subset _) h₁
      (cohomologyFG_of_homeomorph e₁ rfl h₃)
  refine cohomologyFG_triple_middle hQ' (empty_subset _) ?_ (cohomologyFG_of_homeomorph e₂ rfl h₂)
  refine (cohomologyFG_iff_of_relHomeomorph hg hQ' (eq_univ_of_forall ?_)
    (inclusion_injective _).injOn).1 h₄
  rintro ⟨x, hx | hx⟩
  · exact Or.inl ⟨⟨x, hx⟩, rfl⟩
  · exact Or.inr hx

section Union

variable {G : Type u} [Group G]

/-- **The union `⋃_{U ∈ S} X^U`** of the fixed point sets of a set `S` of subgroups. -/
def fixedUnion (S : Set (Subgroup G)) (X : Type u) [MulAction G X] : Set X :=
  {x | ∃ U ∈ S, ∀ g ∈ U, g • x = x}

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y]

/-- A union of fixed point sets for finitely many subgroups is closed. -/
theorem isClosed_fixedUnion [ContinuousConstSMul G X] [T2Space X] {S : Set (Subgroup G)}
    (hS : S.Finite) : IsClosed (fixedUnion S X) := by
  have : fixedUnion S X = ⋃ U ∈ S, {x : X | ∀ g ∈ U, g • x = x} := by
    ext x
    simp [fixedUnion]
  rw [this]
  refine hS.isClosed_biUnion fun U _ => ?_
  simp only [ofPred_forall]
  exact isClosed_iInter fun g => isClosed_iInter fun _ =>
    isClosed_eq (continuous_const_smul g) continuous_id

variable [TopologicalSpace G]

/-- A finite union of fixed point sets of a compact `G`-ENR is of finite type, and its Euler
characteristic is determined by those of all fixed point sets. -/
theorem IsGENR.eulerChar_fixedUnion_congr_aux [CompactSpace X] [CompactSpace Y] (hX : IsGENR G X)
    (hY : IsGENR G Y) (h : ∀ U : Subgroup G, fixedEulerChar U X = fixedEulerChar U Y) (n : ℕ) :
    ∀ S : Finset (Subgroup G), S.card ≤ n →
      CohomologyFG ↥(fixedUnion (S : Set (Subgroup G)) X) ∅ intCoeff.{u} ∧
      CohomologyFG ↥(fixedUnion (S : Set (Subgroup G)) Y) ∅ intCoeff.{u} ∧
      eulerChar ↥(fixedUnion (S : Set (Subgroup G)) X) ∅ =
        eulerChar ↥(fixedUnion (S : Set (Subgroup G)) Y) ∅ := by
  classical
  have := hX.continuousSMul
  have := hY.continuousSMul
  have := hX.isENR.metrizableSpace
  have := hY.isENR.metrizableSpace
  have hempty : ∀ (Z : Type u) [TopologicalSpace Z] [MulAction G Z],
      IsEmpty ↥(fixedUnion ((∅ : Finset (Subgroup G)) : Set (Subgroup G)) Z) := fun Z _ _ =>
    ⟨fun ⟨_, U, hU, _⟩ => by simp at hU⟩
  have hinsert : ∀ (Z : Type u) [TopologicalSpace Z] [MulAction G Z] (V : Subgroup G)
      (S : Finset (Subgroup G)), fixedUnion ((insert V S : Finset _) : Set (Subgroup G)) Z =
        (fixedSubMulAction V Z : Set Z) ∪ fixedUnion (S : Set (Subgroup G)) Z := by
    intro Z _ _ V S
    ext x
    simp only [fixedUnion, Finset.coe_insert, mem_insert_iff, mem_ofPred_eq, exists_eq_or_imp]
    rfl
  have hinter : ∀ (Z : Type u) [TopologicalSpace Z] [MulAction G Z] (V : Subgroup G)
      (S : Finset (Subgroup G)), (fixedSubMulAction V Z : Set Z) ∩
      fixedUnion (S : Set (Subgroup G)) Z =
        fixedUnion ((S.image (V ⊔ ·) : Finset _) : Set (Subgroup G)) Z := by
    intro Z _ _ V S
    ext x
    constructor
    · rintro ⟨hx, U, hU, hxU⟩
      refine ⟨V ⊔ U, by simpa using ⟨U, hU, rfl⟩, fun g hg => ?_⟩
      exact (sup_le (fun g hg => hx g hg) (fun g hg => hxU g hg) : V ⊔ U ≤ stabilizer G x) hg
    · rintro ⟨W, hW, hxW⟩
      obtain ⟨U, hU, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hW)
      exact ⟨fun g hg => hxW g (Subgroup.mem_sup_left hg), U, hU,
        fun g hg => hxW g (Subgroup.mem_sup_right hg)⟩
  have hfg : ∀ (Z : Type u) [TopologicalSpace Z] [MulAction G Z] [CompactSpace Z],
      IsGENR G Z → ∀ V : Subgroup G,
        CohomologyFG ↥(fixedSubMulAction V Z : Set Z) ∅ intCoeff.{u} := by
    intro Z _ _ _ hZ V
    have := hZ.continuousSMul
    have := hZ.isENR.metrizableSpace
    have : CompactSpace (fixedSubMulAction V Z) :=
      isCompact_iff_compactSpace.1 (isClosed_fixedSubMulAction (H := V) (X := Z)).isCompact
    exact (hZ.fixedPoints V).isENR.cohomologyFG
  induction n with
  | zero =>
    intro S hS
    obtain rfl := Finset.card_eq_zero.1 (Nat.le_zero.1 hS)
    have := hempty X
    have := hempty Y
    exact ⟨cohomologyFG_of_isEmpty _ _, cohomologyFG_of_isEmpty _ _, by
      rw [eulerChar_of_isEmpty, eulerChar_of_isEmpty]⟩
  | succ n ih =>
    intro S hS
    rcases S.eq_empty_or_nonempty with rfl | ⟨V, hV⟩
    · exact ih _ (by simp)
    obtain ⟨S', hVS', rfl⟩ : ∃ S', V ∉ S' ∧ insert V S' = S :=
      ⟨S.erase V, Finset.notMem_erase V S, Finset.insert_erase hV⟩
    have hcard : S'.card ≤ n := by
      rw [Finset.card_insert_of_notMem hVS'] at hS
      omega
    obtain ⟨a₁, a₂, a₃⟩ := ih S' hcard
    obtain ⟨b₁, b₂, b₃⟩ := ih (S'.image (V ⊔ ·)) (Finset.card_image_le.trans hcard)
    have hcX := isClosed_fixedUnion (X := X) S'.finite_toSet
    have hcY := isClosed_fixedUnion (X := Y) S'.finite_toSet
    have hVX : IsClosed (fixedSubMulAction V X : Set X) := isClosed_fixedSubMulAction
    have hVY : IsClosed (fixedSubMulAction V Y : Set Y) := isClosed_fixedSubMulAction
    rw [hinsert X, hinsert Y]
    rw [← hinter X] at b₁ b₃
    rw [← hinter Y] at b₂ b₃
    have c₁ := Cech.cohomologyFG_union hVX hcX (hfg X hX V) a₁ b₁
    have c₂ := Cech.cohomologyFG_union hVY hcY (hfg Y hY V) a₂ b₂
    refine ⟨c₁, c₂, ?_⟩
    have d₁ := eulerChar_union_add_inter hVX hcX (hfg X hX V) a₁ b₁ c₁
    have d₂ := eulerChar_union_add_inter hVY hcY (hfg Y hY V) a₂ b₂ c₂
    have d₃ : eulerChar ↥(fixedSubMulAction V X : Set X) ∅ =
      eulerChar ↥(fixedSubMulAction V Y : Set Y) ∅ := h V
    omega

/-- **Finite unions of fixed point sets**: if `χ(X^U) = χ(Y^U)` for all subgroups `U`, then
`χ(⋃_{U ∈ S} X^U) = χ(⋃_{U ∈ S} Y^U)` for every finite set `S` of subgroups. -/
theorem IsGENR.eulerChar_fixedUnion_congr [CompactSpace X] [CompactSpace Y] (hX : IsGENR G X)
    (hY : IsGENR G Y) (h : ∀ U : Subgroup G, fixedEulerChar U X = fixedEulerChar U Y)
    {S : Set (Subgroup G)} (hS : S.Finite) :
    eulerChar ↥(fixedUnion S X) ∅ = eulerChar ↥(fixedUnion S Y) ∅ := by
  have := (hX.eulerChar_fixedUnion_congr_aux hY h _ hS.toFinset le_rfl).2.2
  rwa [hS.coe_toFinset] at this

end Union

/-- The fixed point set of a subgroup is the fixed point set of its closure. -/
theorem fixedEulerChar_topologicalClosure {G X : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
    (U : Subgroup G) : fixedEulerChar U.topologicalClosure X = fixedEulerChar U X := by
  refine eulerChar_eq_of_homeomorph (Homeomorph.setCongr (X := X) (Set.ext fun x => ?_))
    preimage_empty
  constructor
  · exact fun hx u hu => hx u (U.le_topologicalClosure hu)
  · exact fun hx u hu => (U.topologicalClosure_minimal (t := stabilizer G x) (fun g hg => hx g hg)
      (isClosed_stabilizer_of_continuousSMul x)) hu

/-! ### Subgroups of finite index -/

/-- **A compact Lie group has only finitely many closed subgroups of finite index**: they contain
the component of the identity. -/
theorem finite_setOf_isClosed_finiteIndex {L : Type*} [Group L] [TopologicalSpace L]
    [CompactSpace L] (hL : TopologicalGroup.IsFiniteDimRealLieGroup L) :
    {U : Subgroup L | IsClosed (U : Set L) ∧ U.FiniteIndex}.Finite := by
  have := hL.isTopologicalGroup
  have := locallyConnectedSpace_of_isFiniteDimRealLieGroup hL
  have : Finite (L ⧸ Subgroup.connectedComponentOfOne L) :=
    Subgroup.quotient_finite_of_isOpen _ isOpen_connectedComponent
  let π := QuotientGroup.mk' (Subgroup.connectedComponentOfOne L)
  refine (finite_range fun V : Subgroup (L ⧸ Subgroup.connectedComponentOfOne L) =>
    V.comap π).subset ?_
  rintro U ⟨hU, hf⟩
  refine ⟨U.map π, ?_⟩
  change (U.map π).comap π = U
  rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk']
  exact sup_eq_left.2 ((finiteIndex_iff_connectedComponentOfOne_le hU).1 hf)

section Quotient

variable {Γ G : Type u} [Group Γ] [TopologicalSpace Γ] [Group G] [TopologicalSpace G]

/-- The closed subgroups `U` of `φ⁻¹(H)` which contain `n` and satisfy `N U = φ⁻¹(H)`, for the
kernel `N` of `φ`. -/
def kernelSupplements (φ : Γ →* G) (H : Subgroup G) (n : Γ) : Set (Subgroup Γ) :=
  {U | IsClosed (U : Set Γ) ∧ U ≤ H.comap φ ∧ U.map φ = H ∧ n ∈ U}

variable [CompactSpace Γ]

/-- If the kernel `N` of `φ` is finite, there are only finitely many closed subgroups `U` with
`N U = φ⁻¹(H)`. -/
theorem finite_kernelSupplements (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ) {φ : Γ →* G}
    (hφ : Continuous φ) [Finite φ.ker] {H : Subgroup G} (hH : IsClosed (H : Set G)) (n : Γ) :
    (kernelSupplements φ H n).Finite := by
  have hP : IsClosed ((H.comap φ : Subgroup Γ) : Set Γ) := hH.preimage hφ
  have : CompactSpace (H.comap φ) := isCompact_iff_compactSpace.1 hP.isCompact
  refine ((finite_setOf_isClosed_finiteIndex (isFiniteDimRealLieGroup_subgroup_of_isClosed hΓ _
    hP)).image fun U => U.map (H.comap φ).subtype).subset ?_
  rintro U ⟨hU, hUP, hUH, -⟩
  refine ⟨U.subgroupOf (H.comap φ), ⟨hU.preimage continuous_subtype_val, ?_⟩, ?_⟩
  · let f : φ.ker → H.comap φ ⧸ U.subgroupOf (H.comap φ) := fun m =>
      QuotientGroup.mk ⟨m, by
        rw [Subgroup.mem_comap, MonoidHom.mem_ker.1 m.2]
        exact H.one_mem⟩
    have hf : Function.Surjective f := by
      intro q
      induction q using QuotientGroup.induction_on with | H p => ?_
      obtain ⟨u, hu, hup⟩ : φ p ∈ U.map φ := hUH.symm ▸ p.2
      refine ⟨⟨p * u⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, hup, mul_inv_cancel]⟩, ?_⟩
      refine QuotientGroup.eq.2 ?_
      change ((p : Γ) * u⁻¹)⁻¹ * p ∈ U
      simpa using hu
    have : Finite (H.comap φ ⧸ U.subgroupOf (H.comap φ)) := .of_surjective f hf
    exact Subgroup.finiteIndex_of_finite_quotient
  · change (U.subgroupOf _).map _ = U
    rw [Subgroup.subgroupOf_map_subtype, inf_eq_left.2 hUP]

variable [CompactSpace G] {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z]
  [MulAction Γ X] [MulAction G Z] [CompactSpace X] {φ : Γ →* G} {q : X → Z}

/-- **The Euler characteristics of `(X/N)^H`** for a compact `Γ`-ENR `X` and the finite kernel `N`
of `φ : Γ → G`: `|N| χ((X/N)^H) = ∑_{n ∈ N} χ(⋃ X^U)`, the union over the closed subgroups `U` of
`φ⁻¹(H)` with `N U = φ⁻¹(H)` and `n ∈ U` (cf. tom Dieck, *Transformation Groups*, (2.18)
(p. 246)). -/
theorem IsGENR.card_ker_mul_fixedEulerChar (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (h : IsGENR Γ X) (hφ : Continuous φ)
    (hφs : Function.Surjective φ) [Fintype φ.ker] (hq : IsQuotientMap q)
    (hqφ : ∀ γ x, q (γ • x) = φ γ • q x) (hker : ∀ x y, q x = q y → ∃ γ, φ γ = 1 ∧ γ • x = y)
    {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    (Nat.card φ.ker : ℤ) * fixedEulerChar H Z =
      ∑ n : φ.ker, eulerChar ↥(fixedUnion (kernelSupplements φ H n) X) ∅ := by
  have := hΓ.isTopologicalGroup
  have := hG.isTopologicalGroup
  have := h.continuousSMul
  have := h.isENR.metrizableSpace
  have := hG.t2Space
  have := hΓ.t2Space
  have hZ := h.of_quotientMap hΓ hG hφ hφs hq hqφ hker
  have := hZ.continuousSMul
  have := hZ.isENR.metrizableSpace
  have hP : IsClosed ((H.comap φ : Subgroup Γ) : Set Γ) := hH.preimage hφ
  have : CompactSpace (H.comap φ) := isCompact_iff_compactSpace.1 hP.isCompact
  have hPL := isFiniteDimRealLieGroup_subgroup_of_isClosed hΓ _ hP
  have hNP : φ.ker ≤ H.comap φ := fun n hn => by
    rw [Subgroup.mem_comap, MonoidHom.mem_ker.1 hn]
    exact H.one_mem
  -- the preimage `B` of `(X/N)^H`
  let B : SubMulAction (H.comap φ) X :=
    { carrier := {x | ∀ k ∈ H, k • q x = q x}
      smul_mem' := fun p x hx k hk => by
        change k • q ((p : Γ) • x) = q ((p : Γ) • x)
        have hp : φ p ∈ H := p.2
        rw [hqφ, hx _ hp, hx k hk] }
  have hBmem : ∀ x : X, x ∈ B ↔ (stabilizer Γ x ⊓ H.comap φ).map φ = H := by
    intro x
    have hle : (stabilizer Γ x ⊓ H.comap φ).map φ ≤ H :=
      Subgroup.map_le_iff_le_comap.2 inf_le_right
    constructor
    · refine fun hx => le_antisymm hle fun k hk => ?_
      obtain ⟨γ, rfl⟩ := hφs k
      obtain ⟨n, hn, hnx⟩ := hker (γ • x) x (by rw [hqφ, hx _ hk])
      refine ⟨n * γ, ⟨(mul_smul n γ x).trans hnx, ?_⟩, ?_⟩
      · change φ (n * γ) ∈ H
        rwa [map_mul, hn, one_mul]
      · rw [map_mul, hn, one_mul]
    · intro hx k hk
      obtain ⟨u, hu, rfl⟩ : k ∈ (stabilizer Γ x ⊓ H.comap φ).map φ := hx.symm ▸ hk
      rw [← hqφ, mem_stabilizer_iff.1 hu.1]
  have hBc : IsClosed (B : Set X) := by
    have : (B : Set X) = q ⁻¹' (fixedSubMulAction H Z : Set Z) := rfl
    rw [this]
    exact isClosed_fixedSubMulAction.preimage hq.continuous
  have hBE : IsGENR (H.comap φ) B := by
    refine (h.of_monoidHom (H.comap φ).subtype continuous_subtype_val
      fun _ _ => rfl).of_isClosed_of_forall_le hPL B hBc fun x hx y hxy => ?_
    refine (hBmem y).2 (le_antisymm (Subgroup.map_le_iff_le_comap.2 inf_le_right) ?_)
    refine ((hBmem x).1 hx).ge.trans (Subgroup.map_mono fun γ hγ => ⟨?_, hγ.2⟩)
    exact hxy (x := ⟨γ, hγ.2⟩) hγ.1
  have : CompactSpace B := isCompact_iff_compactSpace.1 hBc.isCompact
  have : DiscreteTopology φ.ker := Finite.instDiscreteTopology
  let _ : MulAction φ.ker B := MulAction.compHom B (Subgroup.inclusion hNP)
  have hBN : IsGENR φ.ker B := hBE.of_monoidHom (Subgroup.inclusion hNP)
    (continuous_subtype_val.subtype_mk _) fun _ _ => rfl
  have key := hBN.sum_eulerChar_fixedPoints
  -- `B/N` is `(X/N)^H`
  have : CompactSpace Z := ⟨by
    rw [← hq.surjective.range_eq]
    exact isCompact_range hq.continuous⟩
  let f : orbitRel.Quotient φ.ker B → fixedSubMulAction H Z :=
    Quotient.lift (fun x => ⟨q x, x.2⟩) (by
      rintro _ y ⟨n, rfl⟩
      refine Subtype.ext ?_
      change q ((n : Γ) • (y : X)) = q y
      rw [hqφ, MonoidHom.mem_ker.1 n.2, one_smul])
  have hf : Continuous f :=
    ((hq.continuous.comp continuous_subtype_val).subtype_mk _).quotient_lift _
  have hfb : Function.Bijective f := by
    constructor
    · intro a b hab
      induction a using Quotient.inductionOn with | h x => ?_
      induction b using Quotient.inductionOn with | h y => ?_
      obtain ⟨γ, hγ, hγx⟩ := hker (y : X) x (congrArg Subtype.val hab).symm
      exact Quotient.sound ⟨⟨γ, hγ⟩, Subtype.ext hγx⟩
    · rintro ⟨z, hz⟩
      obtain ⟨x, rfl⟩ := hq.surjective z
      exact ⟨Quotient.mk _ ⟨x, hz⟩, rfl⟩
  let e := (Equiv.ofBijective f hfb).toHomeomorphOfIsInducing
    (hf.isClosedEmbedding hfb.1).isInducing
  have he : eulerChar (orbitRel.Quotient φ.ker B) ∅ = fixedEulerChar H Z :=
    eulerChar_eq_of_homeomorph e preimage_empty
  rw [he] at key
  rw [← key]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hset : ∀ x : X, x ∈ fixedUnion (kernelSupplements φ H n) X ↔ x ∈ B ∧ (n : Γ) • x = x := by
    intro x
    constructor
    · rintro ⟨U, ⟨-, hUP, hUH, hnU⟩, hx⟩
      refine ⟨(hBmem x).2 (le_antisymm (Subgroup.map_le_iff_le_comap.2 inf_le_right) ?_),
        hx _ hnU⟩
      exact hUH.ge.trans (Subgroup.map_mono fun u hu => ⟨hx u hu, hUP hu⟩)
    · rintro ⟨hx, hnx⟩
      exact ⟨stabilizer Γ x ⊓ H.comap φ, ⟨(isClosed_stabilizer_of_continuousSMul x).inter hP,
        inf_le_right, (hBmem x).1 hx, ⟨hnx, hNP n.2⟩⟩, fun g hg => hg.1⟩
  exact eulerChar_eq_of_homeomorph
    { toFun := fun x => ⟨x.1.1, (hset _).2 ⟨x.1.2, congrArg Subtype.val x.2⟩⟩
      invFun := fun x => ⟨⟨x.1, ((hset _).1 x.2).1⟩, Subtype.ext ((hset _).1 x.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop } preimage_empty

end Quotient

/-! ### The homomorphism `A(Γ) → A(G)` -/

section Retract

variable {Γ G : Type u} [Group Γ] [Group G]

/-- The action of `G = Γ/N` on `X/N`, for a surjective homomorphism `φ : Γ → G` with kernel `N`. -/
@[implicit_reducible]
def kernelQuotientAction {φ : Γ →* G} (hφs : Function.Surjective φ) (X : Type u)
    [MulAction Γ X] : MulAction G (orbitRel.Quotient φ.ker X) :=
  have hmk : ∀ (γ γ' : Γ) (x y : X), φ γ = φ γ' →
      Quotient.mk (orbitRel φ.ker X) x = Quotient.mk _ y →
      Quotient.mk (orbitRel φ.ker X) (γ • x) = Quotient.mk _ (γ' • y) := by
    intro γ γ' x y hγ hxy
    obtain ⟨n, hn⟩ := Quotient.exact hxy
    change (n : Γ) • y = x at hn
    refine Quotient.sound ⟨⟨γ * n * γ'⁻¹, ?_⟩, ?_⟩
    · rw [MonoidHom.mem_ker, map_mul, map_mul, MonoidHom.mem_ker.1 n.2, mul_one, hγ, ← map_mul,
        mul_inv_cancel, map_one]
    · change (γ * n * γ'⁻¹) • γ' • y = γ • x
      rw [mul_smul, inv_smul_smul, mul_smul, hn]
  { smul := fun g => Quotient.map' (fun x => Function.surjInv hφs g • x) fun x y hxy =>
      Quotient.exact (hmk _ _ x y rfl (Quotient.sound hxy))
    one_smul := fun z => by
      induction z using Quotient.inductionOn with | h x => ?_
      refine (hmk _ 1 x x ?_ rfl).trans (by rw [one_smul])
      rw [Function.surjInv_eq hφs, map_one]
    mul_smul := fun g g' z => by
      induction z using Quotient.inductionOn with | h x => ?_
      refine (hmk _ (Function.surjInv hφs g * Function.surjInv hφs g') x x ?_ rfl).trans
        (by rw [mul_smul]; rfl)
      rw [Function.surjInv_eq hφs, map_mul, Function.surjInv_eq hφs, Function.surjInv_eq hφs] }

/-- `φ(γ) [x] = [γ x]`. -/
theorem kernelQuotientAction_smul {φ : Γ →* G} (hφs : Function.Surjective φ) (X : Type u)
    [MulAction Γ X] (γ : Γ) (x : X) :
    letI := kernelQuotientAction hφs X
    φ γ • (Quotient.mk (orbitRel φ.ker X) x) = Quotient.mk (orbitRel φ.ker X) (γ • x) := by
  refine Quotient.sound ⟨⟨Function.surjInv hφs (φ γ) * γ⁻¹, ?_⟩, ?_⟩
  · rw [MonoidHom.mem_ker, map_mul, Function.surjInv_eq hφs, map_inv, mul_inv_cancel]
  · change (Function.surjInv hφs (φ γ) * γ⁻¹) • γ • x = Function.surjInv hφs (φ γ) • x
    rw [mul_smul, inv_smul_smul]

variable [TopologicalSpace Γ] [CompactSpace Γ] [TopologicalSpace G] [CompactSpace G]

/-- **The `G`-space `X/N`** for a compact `Γ`-ENR `X` and a surjective homomorphism `φ : Γ → G` with
kernel `N`. -/
def CompactGENR.kernelQuotient (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (φ : Γ →* G) (hφ : Continuous φ)
    (hφs : Function.Surjective φ) (X : CompactGENR Γ) : CompactGENR G :=
  let _ := kernelQuotientAction hφs X
  { carrier := orbitRel.Quotient φ.ker X
    isGENR := X.isGENR.of_quotientMap hΓ hG hφ hφs isQuotientMap_quotient_mk'
      (fun γ x => (kernelQuotientAction_smul hφs X γ x).symm) fun x y hxy => by
        obtain ⟨n, hn⟩ := Quotient.exact hxy.symm
        exact ⟨n, n.2, hn⟩ }

end Retract

namespace LieBurnsideRing

variable {Γ G : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
  [T2Space Γ] [hΓ : Fact (TopologicalGroup.IsFiniteDimRealLieGroup Γ)]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- `[X] = [Y]` if and only if `χ(X^U) = χ(Y^U)` for all subgroups `U`, closed or not. -/
theorem ofGENR_eq_iff_forall {X Y : CompactGENR G} : ofGENR X = ofGENR Y ↔
    ∀ U : Subgroup G, fixedEulerChar U X = fixedEulerChar U Y := by
  refine ofGENR_eq_iff.trans ⟨fun h U => ?_, fun h U _ => h U⟩
  have := X.isGENR.continuousSMul
  have := Y.isGENR.continuousSMul
  have := X.isGENR.isENR.metrizableSpace
  have := Y.isGENR.isENR.metrizableSpace
  rw [← fixedEulerChar_topologicalClosure (X := X), ← fixedEulerChar_topologicalClosure (X := Y)]
  exact h _ U.isClosed_topologicalClosure

omit [IsTopologicalGroup G] [T2Space G] in
/-- **Quotients of equivalent `Γ`-ENRs by a finite normal subgroup are equivalent**: let
`φ : Γ → G` be surjective with finite kernel `N`, and let `Z`, `Z'` be `G`-spaces isomorphic to
`X/N`, `Y/N`. If `[X] = [Y]` in `A(Γ)`, then `χ(Z^H) = χ(Z'^H)` for all closed subgroups `H` of
`G`. -/
theorem fixedEulerChar_eq_of_quotientMap (φ : Γ →* G) (hφ : Continuous φ)
    (hφs : Function.Surjective φ) [Finite φ.ker] {X Y : CompactGENR Γ}
    (h : ofGENR X = ofGENR Y) {Z Z' : Type} [TopologicalSpace Z] [TopologicalSpace Z']
    [MulAction G Z] [MulAction G Z'] {q : X → Z} {q' : Y → Z'} (hq : IsQuotientMap q)
    (hqφ : ∀ γ x, q (γ • x) = φ γ • q x) (hker : ∀ x y, q x = q y → ∃ γ, φ γ = 1 ∧ γ • x = y)
    (hq' : IsQuotientMap q') (hqφ' : ∀ γ x, q' (γ • x) = φ γ • q' x)
    (hker' : ∀ x y, q' x = q' y → ∃ γ, φ γ = 1 ∧ γ • x = y) (H : Subgroup G)
    (hH : IsClosed (H : Set G)) : fixedEulerChar H Z = fixedEulerChar H Z' := by
  have := Fintype.ofFinite φ.ker
  have hN : (Nat.card φ.ker : ℤ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  refine mul_left_cancel₀ hN ?_
  rw [X.isGENR.card_ker_mul_fixedEulerChar hΓ.out hG.out hφ hφs hq hqφ hker hH,
    Y.isGENR.card_ker_mul_fixedEulerChar hΓ.out hG.out hφ hφs hq' hqφ' hker' hH]
  exact Finset.sum_congr rfl fun n _ => X.isGENR.eulerChar_fixedUnion_congr Y.isGENR
    (ofGENR_eq_iff_forall.1 h) (finite_kernelSupplements hΓ.out hφ hH n)

variable (φ : Γ →* G) (hφ : Continuous φ) (hφs : Function.Surjective φ) [Finite φ.ker]

/-- The class `[X/N]` depends only on the class `[X]`. -/
theorem ofGENR_kernelQuotient_congr {X Y : CompactGENR Γ} (h : ofGENR X = ofGENR Y) :
    ofGENR (X.kernelQuotient hΓ.out hG.out φ hφ hφs) =
      ofGENR (Y.kernelQuotient hΓ.out hG.out φ hφ hφs) := by
  let _ := kernelQuotientAction hφs X
  let _ := kernelQuotientAction hφs Y
  have hk : ∀ (W : CompactGENR Γ) (x y : W), Quotient.mk (orbitRel φ.ker W) x = Quotient.mk _ y →
      ∃ γ, φ γ = 1 ∧ γ • x = y := fun W x y hxy => by
    obtain ⟨n, hn⟩ := Quotient.exact hxy.symm
    exact ⟨n, n.2, hn⟩
  exact ofGENR_eq_iff.2 fun H hH => fixedEulerChar_eq_of_quotientMap φ hφ hφs h
    (q := Quotient.mk (orbitRel φ.ker X)) (q' := Quotient.mk (orbitRel φ.ker Y))
    isQuotientMap_quotient_mk' (fun γ x => (kernelQuotientAction_smul hφs X γ x).symm) (hk X)
    isQuotientMap_quotient_mk' (fun γ x => (kernelQuotientAction_smul hφs Y γ x).symm) (hk Y) H hH

/-- **Quotients by a finite normal subgroup** (tom Dieck, *Transformation Groups*, (2.18) (p. 246)):
for a continuous surjective homomorphism `φ : Γ → G` of compact Lie groups with finite kernel `N`,
the map `A(Γ) → A(G)`, `[X] ↦ [X/N]`. It is additive, see `finiteQuotient`. -/
def finiteQuotientFun (x : LieBurnsideRing Γ) : LieBurnsideRing G :=
  ofGENR ((Function.surjInv ofGENR_surjective x).kernelQuotient hΓ.out hG.out φ hφ hφs)

/-- `[X] ↦ [X/N]`. -/
theorem finiteQuotientFun_ofGENR (X : CompactGENR Γ) :
    finiteQuotientFun φ hφ hφs (ofGENR X) = ofGENR (X.kernelQuotient hΓ.out hG.out φ hφ hφs) :=
  ofGENR_kernelQuotient_congr φ hφ hφs (Function.surjInv_eq ofGENR_surjective _)

/-- The value of `[X] ↦ [X/N]` on `[X]`, for any compact `G`-ENR `Z` isomorphic to `X/N`. -/
theorem finiteQuotientFun_of_quotientMap {X : CompactGENR Γ} {Z : CompactGENR G} {q : X → Z}
    (hq : IsQuotientMap q) (hqφ : ∀ γ x, q (γ • x) = φ γ • q x)
    (hker : ∀ x y, q x = q y → ∃ γ, φ γ = 1 ∧ γ • x = y) :
    finiteQuotientFun φ hφ hφs (ofGENR X) = ofGENR Z := by
  rw [finiteQuotientFun_ofGENR]
  let _ := kernelQuotientAction hφs X
  exact ofGENR_eq_iff.2 fun H hH => fixedEulerChar_eq_of_quotientMap φ hφ hφs rfl
    (q := Quotient.mk (orbitRel φ.ker X))
    isQuotientMap_quotient_mk' (fun γ x => (kernelQuotientAction_smul hφs X γ x).symm)
    (fun x y hxy => by
      obtain ⟨n, hn⟩ := Quotient.exact hxy.symm
      exact ⟨n, n.2, hn⟩) hq hqφ hker H hH

/-- **The additive homomorphism `A(Γ) → A(G)`, `[X] ↦ [X/N]`** (tom Dieck, *Transformation Groups*,
(2.18) (p. 246)), for a continuous surjective homomorphism `φ : Γ → G` of compact Lie groups with
finite kernel `N`. -/
def finiteQuotient : LieBurnsideRing Γ →+ LieBurnsideRing G :=
  AddMonoidHom.mk' (finiteQuotientFun φ hφ hφs) fun x y => by
    obtain ⟨X, rfl⟩ := ofGENR_surjective x
    obtain ⟨Y, rfl⟩ := ofGENR_surjective y
    let X' := X.kernelQuotient hΓ.out hG.out φ hφ hφs
    let Y' := Y.kernelQuotient hΓ.out hG.out φ hφ hφs
    let qX : X → X' := Quotient.mk (orbitRel φ.ker X)
    let qY : Y → Y' := Quotient.mk (orbitRel φ.ker Y)
    have hX : ∀ x y, qX x = qX y → ∃ γ, φ γ = 1 ∧ γ • x = y := fun x y hxy => by
      obtain ⟨n, hn⟩ := Quotient.exact hxy.symm
      exact ⟨n, n.2, hn⟩
    have hY : ∀ x y, qY x = qY y → ∃ γ, φ γ = 1 ∧ γ • x = y := fun x y hxy => by
      obtain ⟨n, hn⟩ := Quotient.exact hxy.symm
      exact ⟨n, n.2, hn⟩
    rw [finiteQuotientFun_ofGENR, finiteQuotientFun_ofGENR, ← ofGENR_sum, ← ofGENR_sum]
    refine finiteQuotientFun_of_quotientMap φ hφ hφs (X := X.sum hΓ.out Y)
      (Z := X'.sum hG.out Y') (q := Sum.map qX qY) ?_ ?_ ?_
    · have := X.isGENR.continuousSMul
      have := Y.isGENR.continuousSMul
      have : ContinuousConstSMul φ.ker X := ⟨fun n => continuous_const_smul (n : Γ)⟩
      have : ContinuousConstSMul φ.ker Y := ⟨fun n => continuous_const_smul (n : Γ)⟩
      have h₁ : IsOpenQuotientMap qX := MulAction.isOpenQuotientMap_quotientMk
      have h₂ : IsOpenQuotientMap qY := MulAction.isOpenQuotientMap_quotientMk
      exact (h₁.isOpenMap.sumMap h₂.isOpenMap).isQuotientMap
        (h₁.continuous.sumMap h₂.continuous) (h₁.surjective.sumMap h₂.surjective)
    · rintro γ (x | y)
      · exact congrArg Sum.inl (kernelQuotientAction_smul hφs X γ x).symm
      · exact congrArg Sum.inr (kernelQuotientAction_smul hφs Y γ y).symm
    · rintro (x | y) (x' | y') h
      · obtain ⟨γ, hγ, h'⟩ := hX x x' (Sum.inl_injective h)
        exact ⟨γ, hγ, congrArg Sum.inl h'⟩
      · exact absurd h Sum.inl_ne_inr
      · exact absurd h Sum.inr_ne_inl
      · obtain ⟨γ, hγ, h'⟩ := hY y y' (Sum.inr_injective h)
        exact ⟨γ, hγ, congrArg Sum.inr h'⟩

/-- **`[X] ↦ [X/N]`.** -/
theorem finiteQuotient_ofGENR (X : CompactGENR Γ) :
    finiteQuotient φ hφ hφs (ofGENR X) = ofGENR (X.kernelQuotient hΓ.out hG.out φ hφ hφs) :=
  finiteQuotientFun_ofGENR φ hφ hφs X

/-- `[X] ↦ [Z]` for every compact `G`-ENR `Z` isomorphic to `X/N`. -/
theorem finiteQuotient_of_quotientMap {X : CompactGENR Γ} {Z : CompactGENR G} {q : X → Z}
    (hq : IsQuotientMap q) (hqφ : ∀ γ x, q (γ • x) = φ γ • q x)
    (hker : ∀ x y, q x = q y → ∃ γ, φ γ = 1 ∧ γ • x = y) :
    finiteQuotient φ hφ hφs (ofGENR X) = ofGENR Z :=
  finiteQuotientFun_of_quotientMap φ hφ hφs hq hqφ hker

end LieBurnsideRing

end TopComb
