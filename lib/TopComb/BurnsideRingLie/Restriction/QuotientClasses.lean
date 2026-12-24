module

public import TopComb.BurnsideRingLie.InducedRetracts
public import TopComb.EulerCharacteristicBundles.RetractRing

/-!
# Orbit spaces of normal subgroups in the group of compact equivariant retracts

Let `φ : Γ → G` be a continuous surjective homomorphism of compact Lie groups with kernel `N`. For a
compact `Γ`-ENR `W` the orbit space `W/N` is a compact `G`-ENR. We show that its class in the group
`U'(G)` of compact `G`-ENRs (T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Chapter IV,
Section 1) depends only on the class of `W` in `U'(Γ)`:

* `IsGENR.fixedOrbitEulerChar_quotient`: for a closed subgroup `K` of `G`,
  `χ((W/N)^K/NK) = ∑_(H) χ_c(W_(H)/Γ) |(G/φ(H))^K/NK|`;
* `EulerClassGroup.quotientHom φ : U'(Γ) → U'(G)`, `[W] ↦ [W/N]` (`quotientHom_of`), with
  `[Γ/H] ↦ [G/φ(H)]` (`quotientHom_orbit`);
* `EulerClassGroup.inflate φ : U'(G) → U'(Γ)`, the ring homomorphism `[Y] ↦ [Y]`, where `Γ` acts on
  `Y` by `φ` (`inflate_of`), with `[G/H] ↦ [Γ/φ⁻¹(H)]` (`inflate_orbit`).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction
open scoped Pointwise

universe u

namespace TopComb

open Cech

variable {Γ G : Type u} [Group Γ] [TopologicalSpace Γ] [Group G] [TopologicalSpace G]

section Quotient

variable {W Z : Type u} [TopologicalSpace W] [TopologicalSpace Z] [MulAction Γ W] [MulAction G Z]
  {φ : Γ →* G} {q : W → Z}

/-- The image in `W/N` of the points of `W` whose orbit types belong to `S`. -/
def quotientOfTypeIn (hφs : Function.Surjective φ) (hqφ : ∀ γ x, q (γ • x) = φ γ • q x)
    (S : Set (OrbitType Γ)) : SubMulAction G Z where
  carrier := q '' (pointsOfTypeIn S W : Set W)
  smul_mem' g z hz := by
    obtain ⟨x, hx, rfl⟩ := hz
    obtain ⟨γ, rfl⟩ := hφs g
    exact ⟨γ • x, (pointsOfTypeIn S W).smul_mem γ hx, hqφ γ x⟩

omit [TopologicalSpace Γ] [TopologicalSpace G] [TopologicalSpace W] [TopologicalSpace Z] in
/-- The class of `x` belongs to the image of the points with orbit types in `S` if and only if the
orbit type of `x` belongs to `S`. -/
theorem mk_mem_quotientOfTypeIn {hφs : Function.Surjective φ}
    {hqφ : ∀ γ x, q (γ • x) = φ γ • q x} (hker : ∀ x y, q x = q y → ∃ γ, φ γ = 1 ∧ γ • x = y)
    {S : Set (OrbitType Γ)} {x : W} :
    q x ∈ quotientOfTypeIn hφs hqφ S ↔ orbitTypeOf Γ x ∈ S := by
  refine ⟨?_, fun hx => ⟨x, hx, rfl⟩⟩
  rintro ⟨y, hy, hyx⟩
  obtain ⟨γ, -, rfl⟩ := hker y x hyx
  exact (pointsOfTypeIn S W).smul_mem γ hy

omit [TopologicalSpace Γ] [TopologicalSpace G] [TopologicalSpace W] [TopologicalSpace Z] in
/-- The orbit type of a point of `W/N`. -/
theorem orbitTypeOf_quotient (hφs : Function.Surjective φ) (hqφ : ∀ γ x, q (γ • x) = φ γ • q x)
    (hker : ∀ x y, q x = q y → ∃ γ, φ γ = 1 ∧ γ • x = y) (x : W) :
    orbitTypeOf G (q x) = OrbitType.mk ((orbitTypeOf Γ x).out.map φ) := by
  obtain ⟨γ, hγ⟩ := orbitType_mk_eq_mk_iff.1 (OrbitType.mk_out (orbitTypeOf Γ x))
  refine (orbitType_mk_eq_mk_iff.2 ⟨φ γ, ?_⟩).symm
  rw [stabilizer_eq_map_of_quotient hφs hqφ hker, ← hγ, Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext δ
  simp

variable [CompactSpace Γ] [CompactSpace G] [CompactSpace W] {K : Subgroup G}

/-- **One orbit type is removed**: let `S` and `S'` be sets of orbit types closed under passage to
larger orbit types of the compact `Γ`-ENR `W`, and let `S'` consist of the orbit types of `S` other
than `o = (H)`. Then
`χ((W_S/N)^K/NK) = χ((W_{S'}/N)^K/NK) + χ_c(W_(H)/Γ) |(G/φ(H))^K/NK|`. -/
theorem IsGENR.fixedOrbitEulerChar_quotient_step
    (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (h : IsGENR Γ W) (hφ : Continuous φ)
    (hφs : Function.Surjective φ) (hq : IsOpenQuotientMap q) [T2Space Z]
    (hqφ : ∀ γ x, q (γ • x) = φ γ • q x) (hker : ∀ x y, q x = q y → ∃ γ, φ γ = 1 ∧ γ • x = y)
    (hK : IsClosed (K : Set G)) {S S' : Set (OrbitType Γ)} {o : OrbitType Γ}
    (hS : ∀ x y : W, orbitTypeOf Γ x ∈ S → orbitTypeOf Γ x ≤ orbitTypeOf Γ y → orbitTypeOf Γ y ∈ S)
    (hS' : ∀ x y : W, orbitTypeOf Γ x ∈ S' → orbitTypeOf Γ x ≤ orbitTypeOf Γ y →
      orbitTypeOf Γ y ∈ S') {x₀ : W} (hx₀ : orbitTypeOf Γ x₀ = o) (hoS : o ∈ S)
    (hSS' : ∀ x : W, orbitTypeOf Γ x ∈ S' ↔ orbitTypeOf Γ x ∈ S ∧ orbitTypeOf Γ x ≠ o) :
    fixedOrbitEulerChar K (quotientOfTypeIn hφs hqφ S) =
      fixedOrbitEulerChar K (quotientOfTypeIn hφs hqφ S') +
        orbitTypeEulerChar W o * fixedOrbitNumber K (OrbitType.mk (o.out.map φ)) := by
  have := hΓ.isTopologicalGroup
  have := hG.isTopologicalGroup
  have := hG.t2Space
  have := h.continuousSMul
  have := h.isENR.metrizableSpace
  have hZG : IsGENR G Z := h.of_quotientMap hΓ hG hφ hφs hq.isQuotientMap hqφ hker
  have := hZG.continuousSMul
  -- the subspaces `W_S/N`
  have hpart : ∀ T : Set (OrbitType Γ), (∀ x y : W, orbitTypeOf Γ x ∈ T →
      orbitTypeOf Γ x ≤ orbitTypeOf Γ y → orbitTypeOf Γ y ∈ T) →
      IsClosed (quotientOfTypeIn hφs hqφ T : Set Z) ∧ IsGENR G (quotientOfTypeIn hφs hqφ T) := by
    intro T hT
    obtain ⟨hc, hE⟩ := h.isClosed_and_isGENR_pointsOfTypeIn hΓ hT
    have hc' : IsClosed (quotientOfTypeIn hφs hqφ T : Set Z) :=
      (hc.isCompact.image hq.continuous).isClosed
    refine ⟨hc', ?_⟩
    have : CompactSpace (pointsOfTypeIn T W) := isCompact_iff_compactSpace.1 hc.isCompact
    let p : pointsOfTypeIn T W → quotientOfTypeIn hφs hqφ T := fun x => ⟨q x, x, x.2, rfl⟩
    have hp : Continuous p := (hq.continuous.comp continuous_subtype_val).subtype_mk _
    refine hE.of_quotientMap (q := p) hΓ hG hφ hφs (IsQuotientMap.of_surjective_continuous ?_ hp)
      (fun γ x => Subtype.ext (hqφ γ x)) fun x y hxy => ?_
    · rintro ⟨_, x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    · obtain ⟨γ, hγ, hxy'⟩ := hker x y (congrArg Subtype.val hxy)
      exact ⟨γ, hγ, Subtype.ext hxy'⟩
  obtain ⟨hYc, hY⟩ := hpart S hS
  obtain ⟨hZc, hZ⟩ := hpart S' hS'
  set H := (o.out.map φ : Subgroup G) with hHdef
  have hH : IsClosed (H : Set G) := by
    have h₁ : IsClosed ((o.out : Subgroup Γ) : Set Γ) :=
      isClosed_of_orbitType_eq (hx₀.trans (OrbitType.mk_out o).symm)
        (isClosed_stabilizer_of_continuousSMul x₀)
    exact (h₁.isCompact.image hφ).isClosed
  have : CompactSpace Z := ⟨by
    rw [← hq.surjective.range_eq]
    exact isCompact_range hq.continuous⟩
  have : CompactSpace (quotientOfTypeIn hφs hqφ S) := isCompact_iff_compactSpace.1 hYc.isCompact
  have hMc := Subgroup.isClosed_normalizer hK
  have hML := isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ hMc
  have : CompactSpace (Subgroup.normalizer (K : Set G)) :=
    isCompact_iff_compactSpace.1 hMc.isCompact
  -- the subspace `B = W_{S'}/N` of `Y = W_S/N`
  let B : SubMulAction G (quotientOfTypeIn hφs hqφ S) :=
    { carrier := {y | (y : Z) ∈ quotientOfTypeIn hφs hqφ S'}
      smul_mem' := fun g y hy => (quotientOfTypeIn hφs hqφ S').smul_mem g hy }
  have hsub : ∀ z ∈ quotientOfTypeIn hφs hqφ S', z ∈ quotientOfTypeIn hφs hqφ S := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, ((hSS' x).1 hx).1, rfl⟩
  let eB : quotientOfTypeIn hφs hqφ S' ≃ₜ B :=
    { toFun := fun y => ⟨⟨y.1, hsub y.1 y.2⟩, y.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  have hBc : IsClosed (B : Set (quotientOfTypeIn hφs hqφ S)) :=
    hZc.preimage continuous_subtype_val
  have hB : IsGENR G B := hZ.of_homeomorph eB fun _ _ => rfl
  have htype : ∀ y ∉ B, orbitTypeOf G y = OrbitType.mk H := by
    rintro ⟨_, x, hx, rfl⟩ hy
    have h₁ : orbitTypeOf G (⟨q x, x, hx, rfl⟩ : quotientOfTypeIn hφs hqφ S) =
        orbitTypeOf G (q x) := congrArg OrbitType.mk (SubMulAction.stabilizer_of_subMul _)
    rw [h₁, orbitTypeOf_quotient hφs hqφ hker]
    have h₂ : orbitTypeOf Γ x = o := by
      by_contra hne
      exact hy ⟨x, (hSS' x).2 ⟨hx, hne⟩, rfl⟩
    rw [h₂]
  have key := eulerChar_fixedOrbitSpace_pair hG hY B hBc hB hH hK htype
  rw [card_fixedOrbitSpace_quotient] at key
  -- additivity for the pair `(Y^K/NK, B^K/NK)`
  have : CompactSpace (fixedSubMulAction K (quotientOfTypeIn hφs hqφ S)) :=
    isCompact_iff_compactSpace.1 (isClosed_fixedSubMulAction (H := K)
      (X := quotientOfTypeIn hφs hqφ S)).isCompact
  have hKi : ∀ n : Subgroup.normalizer (K : Set G),
      n • (fixedPointsIn K B : Set (fixedSubMulAction K (quotientOfTypeIn hφs hqφ S))) ⊆
        fixedPointsIn K B := by
    rintro n _ ⟨v, hv, rfl⟩
    exact (fixedPointsIn K B).smul_mem n hv
  have hTc : IsClosed (Quotient.mk _ '' (fixedPointsIn K B : Set _) :
      Set (FixedOrbitSpace K (quotientOfTypeIn hφs hqφ S))) :=
    isClosed_image_mk (hBc.preimage continuous_subtype_val) hKi
  let eT : FixedOrbitSpace K (quotientOfTypeIn hφs hqφ S') ≃ₜ ↥(Quotient.mk _ ''
      (fixedPointsIn K B : Set _) : Set (FixedOrbitSpace K (quotientOfTypeIn hφs hqφ S))) :=
    (fixedOrbitSpaceCongr K eB fun _ _ => rfl).trans (fixedOrbitSpaceSubHomeomorph K B)
  have hTe := (hZ.fixedPoints K).isENR_orbitSpace hML
  have hadd := IsENR.eulerChar_pair ((hY.fixedPoints K).isENR_orbitSpace hML) hTc
    (hTe.of_homeomorph eT)
  rw [key, ← eulerChar_eq_of_homeomorph eT (A := ∅) rfl] at hadd
  -- the stratum in the orbit space
  have hstr : eulerChar (orbitRel.Quotient G (quotientOfTypeIn hφs hqφ S))
      (Quotient.mk (orbitRel G (quotientOfTypeIn hφs hqφ S)) ''
        (B : Set (quotientOfTypeIn hφs hqφ S))) = orbitTypeEulerChar W o := by
    obtain ⟨hc, hE⟩ := h.isClosed_and_isGENR_pointsOfTypeIn hΓ hS
    have : CompactSpace (pointsOfTypeIn S W) := isCompact_iff_compactSpace.1 hc.isCompact
    rw [← eulerChar_orbitTypeStratum h hS hx₀ hoS hSS' hc
      (h.isClosed_and_isGENR_pointsOfTypeIn hΓ hS').1]
    let r : pointsOfTypeIn S W → orbitRel.Quotient G (quotientOfTypeIn hφs hqφ S) := fun x =>
      Quotient.mk _ ⟨q x, x, x.2, rfl⟩
    have hr : Continuous r := continuous_quotient_mk'.comp
      ((hq.continuous.comp continuous_subtype_val).subtype_mk _)
    have hr' : ∀ x y : pointsOfTypeIn S W, r x = r y ↔ ∃ γ : Γ, γ • (y : W) = x := by
      intro x y
      constructor
      · intro hxy
        obtain ⟨g, hg⟩ : ∃ g : G, g • (⟨q y, y, y.2, rfl⟩ : quotientOfTypeIn hφs hqφ S) =
          ⟨q x, x, x.2, rfl⟩ := Quotient.exact hxy
        obtain ⟨γ, rfl⟩ := hφs g
        obtain ⟨n, -, hn⟩ := hker (γ • (y : W)) x ((hqφ γ y).trans (congrArg Subtype.val hg))
        exact ⟨n * γ, by rw [mul_smul, hn]⟩
      · rintro ⟨γ, hγ⟩
        exact Quotient.sound ⟨φ γ, Subtype.ext (by
          change φ γ • q (y : W) = q x
          rw [← hqφ, hγ])⟩
    let ψ : orbitRel.Quotient Γ (pointsOfTypeIn S W) →
        orbitRel.Quotient G (quotientOfTypeIn hφs hqφ S) := Quotient.lift r (by
      rintro x y ⟨γ, hγ⟩
      exact (hr' x y).2 ⟨γ, congrArg Subtype.val hγ⟩)
    have hψ : Continuous ψ := hr.quotient_lift _
    have hψb : Function.Bijective ψ := by
      constructor
      · intro a b hab
        induction a using Quotient.inductionOn with | h x => ?_
        induction b using Quotient.inductionOn with | h y => ?_
        obtain ⟨γ, hγ⟩ := (hr' x y).1 hab
        exact Quotient.sound ⟨γ, Subtype.ext hγ⟩
      · intro a
        induction a using Quotient.inductionOn with | h z => ?_
        obtain ⟨_, x, hx, rfl⟩ := z
        exact ⟨Quotient.mk _ ⟨x, hx⟩, rfl⟩
    have : T2Space (orbitRel.Quotient G (quotientOfTypeIn hφs hqφ S)) := t2Space_orbitRel_quotient
    let e : orbitRel.Quotient Γ (pointsOfTypeIn S W) ≃ₜ
        orbitRel.Quotient G (quotientOfTypeIn hφs hqφ S) :=
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ hψb) hψ
    refine (eulerChar_eq_of_homeomorph
      (e.symm.trans (orbitQuotientSubHomeomorph (pointsOfTypeIn S W))) ?_)
    ext a
    obtain ⟨b, rfl⟩ := e.surjective a
    induction b using Quotient.inductionOn with | h x => ?_
    rw [mem_preimage, Homeomorph.trans_apply, e.symm_apply_apply]
    constructor
    · rintro ⟨y, hy, hxy⟩
      obtain ⟨γ, hγ⟩ : ∃ γ : Γ, γ • (x : W) = y := Quotient.exact hxy
      refine ⟨⟨q x, x, x.2, rfl⟩, ?_, rfl⟩
      refine (mk_mem_quotientOfTypeIn (S := S') (hφs := hφs) (hqφ := hqφ) hker).2 ?_
      rw [← orbitTypeOf_smul (G := Γ) γ, hγ]
      exact hy
    · rintro ⟨y, hy, hxy⟩
      obtain ⟨g, hg⟩ : ∃ g : G, g • (⟨q x, x, x.2, rfl⟩ : quotientOfTypeIn hφs hqφ S) = y :=
        Quotient.exact hxy
      refine ⟨x, ?_, rfl⟩
      refine (mk_mem_quotientOfTypeIn (S := S') (hφs := hφs) (hqφ := hqφ) hker).1 ?_
      have : g • (⟨q x, x, x.2, rfl⟩ : quotientOfTypeIn hφs hqφ S) ∈ B := hg ▸ hy
      have h₂ := B.smul_mem g⁻¹ this
      rwa [inv_smul_smul] at h₂
  rw [hstr] at hadd
  change eulerChar (FixedOrbitSpace K (quotientOfTypeIn hφs hqφ S)) ∅ =
    eulerChar (FixedOrbitSpace K (quotientOfTypeIn hφs hqφ S')) ∅ + _
  linarith

/-- **The Euler characteristics of the spaces `(W/N)^K/NK`**: for a continuous surjective
homomorphism `φ : Γ → G` of compact Lie groups with kernel `N`, a compact `Γ`-ENR `W` with orbit
space `q : W → Z = W/N`, and a closed subgroup `K` of `G`,
`χ((W/N)^K/NK) = ∑_(H) χ_c(W_(H)/Γ) |(G/φ(H))^K/NK|`, where `(H)` runs through the orbit types of
`W`. -/
theorem IsGENR.fixedOrbitEulerChar_quotient
    (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (h : IsGENR Γ W) (hφ : Continuous φ)
    (hφs : Function.Surjective φ) (hq : IsOpenQuotientMap q) [T2Space Z]
    (hqφ : ∀ γ x, q (γ • x) = φ γ • q x) (hker : ∀ x y, q x = q y → ∃ γ, φ γ = 1 ∧ γ • x = y)
    (hK : IsClosed (K : Set G)) :
    fixedOrbitEulerChar K Z = ∑ o ∈ (h.finite_range_orbitTypeOf hΓ).toFinset,
      orbitTypeEulerChar W o * fixedOrbitNumber K (OrbitType.mk (o.out.map φ)) := by
  classical
  have := hΓ.isTopologicalGroup
  have := h.continuousSMul
  have := h.isENR.metrizableSpace
  have key : ∀ (n : ℕ) (S : Finset (OrbitType Γ)), S.card = n →
      ((S : Set (OrbitType Γ)) ⊆ range (orbitTypeOf Γ : W → OrbitType Γ)) →
      (∀ x y : W, orbitTypeOf Γ x ∈ S → orbitTypeOf Γ x ≤ orbitTypeOf Γ y → orbitTypeOf Γ y ∈ S) →
      fixedOrbitEulerChar K (quotientOfTypeIn hφs hqφ (S : Set (OrbitType Γ))) =
        ∑ o ∈ S, orbitTypeEulerChar W o * fixedOrbitNumber K (OrbitType.mk (o.out.map φ)) := by
    intro n
    induction n with
    | zero =>
      intro S hcard _ _
      obtain rfl := Finset.card_eq_zero.1 hcard
      have : IsEmpty (quotientOfTypeIn hφs hqφ ((∅ : Finset (OrbitType Γ)) : Set (OrbitType Γ))) :=
        ⟨fun ⟨_, x, hx, _⟩ => Finset.notMem_empty _ hx⟩
      rw [fixedOrbitEulerChar_of_isEmpty, Finset.sum_empty]
    | succ n ih =>
      intro S hcard hST hS
      obtain ⟨o, hoS, hmin⟩ := S.exists_minimal (Finset.card_pos.1 (by omega))
      obtain ⟨x₀, hx₀⟩ := hST hoS
      have hS' : ∀ x y : W, orbitTypeOf Γ x ∈ S.erase o → orbitTypeOf Γ x ≤ orbitTypeOf Γ y →
          orbitTypeOf Γ y ∈ S.erase o := by
        intro x y hx hxy
        obtain ⟨hne, hxS⟩ := Finset.mem_erase.1 hx
        refine Finset.mem_erase.2 ⟨fun hyo => hne ?_, hS x y hxS hxy⟩
        have h₁ : orbitTypeOf Γ x ≤ o := hyo ▸ hxy
        have h₂ : o ≤ orbitTypeOf Γ x := hmin hxS h₁
        rw [← hx₀] at h₁ h₂ ⊢
        exact orbitType_mk_eq_of_le_of_le (isClosed_stabilizer_of_continuousSMul x) h₁ h₂
      have hstep := h.fixedOrbitEulerChar_quotient_step hΓ hG hφ hφs hq hqφ hker hK
        (S := (S : Set (OrbitType Γ))) (S' := (S.erase o : Finset (OrbitType Γ))) hS hS' hx₀ hoS
        fun x => by rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_coe, and_comm]
      rw [hstep, ih (S.erase o) (by rw [Finset.card_erase_of_mem hoS]; omega)
        (fun a ha => hST (Finset.mem_of_mem_erase ha)) hS', Finset.sum_erase_add _ _ hoS]
  have hT : ∀ x : W, orbitTypeOf Γ x ∈ (h.finite_range_orbitTypeOf hΓ).toFinset := fun x =>
    (Set.Finite.mem_toFinset _).2 (mem_range_self x)
  rw [← key _ _ rfl (by simp) fun _ y _ _ => hT y]
  have hTZ : ∀ z : Z, z ∈ quotientOfTypeIn hφs hqφ
      ((h.finite_range_orbitTypeOf hΓ).toFinset : Set (OrbitType Γ)) := fun z => by
    obtain ⟨x, rfl⟩ := hq.surjective z
    exact ⟨x, hT x, rfl⟩
  exact fixedOrbitEulerChar_congr K
    (Y := quotientOfTypeIn hφs hqφ ((h.finite_range_orbitTypeOf hΓ).toFinset : Set (OrbitType Γ)))
    { toFun := fun x => ⟨x, hTZ x⟩
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_id.subtype_mk _
      continuous_invFun := continuous_subtype_val } fun _ _ => rfl

end Quotient

/-! ### Homomorphisms between the groups `U'` -/

section Types

/-- The closed subgroups `φ(H)`, up to conjugation. -/
def ClosedOrbitType.map [IsTopologicalGroup G] [CompactSpace Γ] [T2Space G] (φ : Γ →* G)
    (hφ : Continuous φ) (o : ClosedOrbitType Γ) : ClosedOrbitType G :=
  .mk (o.1.out.map φ) (o.2.isCompact.image hφ).isClosed

/-- The closed subgroups `φ⁻¹(H)`, up to conjugation. -/
def ClosedOrbitType.comap [IsTopologicalGroup Γ] (φ : Γ →* G) (hφ : Continuous φ)
    (o : ClosedOrbitType G) : ClosedOrbitType Γ :=
  .mk (o.1.out.comap φ) (o.2.preimage hφ)

omit [TopologicalSpace Γ] [TopologicalSpace G] in
/-- `(φ(H))` depends only on `(H)`. -/
theorem orbitType_mk_map_congr (φ : Γ →* G) {H K : Subgroup Γ}
    (h : OrbitType.mk H = OrbitType.mk K) :
    OrbitType.mk (H.map φ) = OrbitType.mk (K.map φ) := by
  obtain ⟨γ, rfl⟩ := orbitType_mk_eq_mk_iff.1 h
  refine orbitType_mk_eq_mk_iff.2 ⟨φ γ, ?_⟩
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext δ
  simp

omit [TopologicalSpace Γ] [TopologicalSpace G] in
/-- For surjective `φ` one has `(φ⁻¹(H)) ≤ (φ⁻¹(K))` if and only if `(H) ≤ (K)`. -/
theorem orbitType_mk_comap_le_iff {φ : Γ →* G} (hφs : Function.Surjective φ) {H K : Subgroup G} :
    OrbitType.mk (H.comap φ) ≤ OrbitType.mk (K.comap φ) ↔ OrbitType.mk H ≤ OrbitType.mk K := by
  rw [orbitType_mk_le_mk_iff, orbitType_mk_le_mk_iff]
  constructor
  · rintro ⟨γ, hγ⟩
    refine ⟨φ γ, ?_⟩
    rintro _ ⟨h, hh, rfl⟩
    obtain ⟨δ, rfl⟩ := hφs h
    have : γ * δ * γ⁻¹ ∈ K.comap φ := hγ ⟨δ, hh, rfl⟩
    simpa using this
  · rintro ⟨g, hg⟩
    obtain ⟨γ, rfl⟩ := hφs g
    refine ⟨γ, ?_⟩
    rintro _ ⟨δ, hδ, rfl⟩
    have : φ γ * φ δ * (φ γ)⁻¹ ∈ K := hg ⟨φ δ, hδ, rfl⟩
    simpa using this

omit [TopologicalSpace Γ] [TopologicalSpace G] in
/-- For surjective `φ` one has `(φ⁻¹(H)) = (φ⁻¹(K))` if and only if `(H) = (K)`. -/
theorem orbitType_mk_comap_eq_iff {φ : Γ →* G} (hφs : Function.Surjective φ) {H K : Subgroup G} :
    OrbitType.mk (H.comap φ) = OrbitType.mk (K.comap φ) ↔ OrbitType.mk H = OrbitType.mk K := by
  constructor
  · intro h
    have := orbitType_mk_map_congr φ h
    rwa [Subgroup.map_comap_eq_self_of_surjective hφs,
      Subgroup.map_comap_eq_self_of_surjective hφs] at this
  · intro h
    obtain ⟨g, rfl⟩ := orbitType_mk_eq_mk_iff.1 h
    obtain ⟨γ, rfl⟩ := hφs g
    refine orbitType_mk_eq_mk_iff.2 ⟨γ, ?_⟩
    ext δ
    constructor
    · rintro ⟨ε, hε, rfl⟩
      exact ⟨φ ε, hε, by simp⟩
    · rintro ⟨h, hh, hδ⟩
      refine ⟨γ⁻¹ * δ * γ, ?_, by simp [mul_assoc]⟩
      have : φ (γ⁻¹ * δ * γ) = h := by
        rw [map_mul, map_mul, map_inv, ← hδ]
        simp [mul_assoc]
      exact (this ▸ hh : φ (γ⁻¹ * δ * γ) ∈ H)

end Types

namespace EulerClassGroup

variable [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ]
  [hΓ : Fact (TopologicalGroup.IsFiniteDimRealLieGroup Γ)] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

omit [T2Space G] [CompactSpace G] [IsTopologicalGroup G] [T2Space Γ] in
/-- **Homomorphisms on `U'(Γ)`**: a homomorphism maps the class of a compact `Γ`-ENR `X` to
`∑_(H) χ_c(X_(H)/Γ) f(Γ/H)`, the sum over the orbit types of `X`. -/
theorem map_of_eq_sum {A : Type*} [AddCommGroup A] (f : EulerClassGroup Γ →+ A)
    (a : OrbitType Γ → A) (ha : ∀ o : ClosedOrbitType Γ, f (orbitClass o) = a o.1)
    (X : CompactGENR Γ) :
    f (of X) = ∑ o ∈ (X.isGENR.finite_range_orbitTypeOf hΓ.out).toFinset,
      orbitTypeEulerChar X o • a o := by
  classical
  have := X.isGENR.continuousSMul
  have := X.isGENR.isENR.metrizableSpace
  set T := (X.isGENR.finite_range_orbitTypeOf hΓ.out).toFinset with hT
  let p : OrbitType Γ → Prop := fun o => IsClosed ((Quotient.out o : Subgroup Γ) : Set Γ)
  let S : Finset (ClosedOrbitType Γ) := T.subtype p
  have hS : (Function.support fun o : ClosedOrbitType Γ =>
      orbitTypeEulerChar X o.1 • orbitClass o) ⊆ S := by
    intro o ho
    by_contra hoS
    refine ho ?_
    change orbitTypeEulerChar X o.1 • orbitClass o = 0
    rw [orbitTypeEulerChar_eq_zero X fun x hx => lt_of_le_not_ge hx fun hle => hoS ?_, zero_smul]
    have hxc : IsClosed ((orbitTypeOf Γ x).out : Set Γ) :=
      isClosed_of_orbitType_eq (Quotient.out_eq _).symm (isClosed_stabilizer_of_continuousSMul x)
    have : (⟨orbitTypeOf Γ x, hxc⟩ : ClosedOrbitType Γ) = o := ClosedOrbitType.antisymm hle hx
    rw [← this]
    exact Finset.mem_subtype.2 ((Set.Finite.mem_toFinset _).2 ⟨x, rfl⟩)
  rw [(of_eq_finsum X).2, finsum_eq_sum_of_support_subset (s := S) _ hS, map_sum,
    ← Finset.sum_subtype_of_mem (p := p) (fun o => orbitTypeEulerChar X o • a o) fun o ho => ?_]
  · exact Finset.sum_congr rfl fun (o : ClosedOrbitType Γ) _ => by rw [map_zsmul, ha]
  · obtain ⟨x, rfl⟩ := (Set.Finite.mem_toFinset _).1 ho
    exact isClosed_of_orbitType_eq (Quotient.out_eq _).symm
      (isClosed_stabilizer_of_continuousSMul x)

variable (φ : Γ →* G) (hφ : Continuous φ)

/-- **Orbit spaces of a normal subgroup**: for a continuous surjective homomorphism `φ : Γ → G` of
compact Lie groups with kernel `N` this is the homomorphism `U'(Γ) → U'(G)`, `[W] ↦ [W/N]`; see
`quotientHom_of`. For arbitrary `φ` it is defined by `[Γ/H] ↦ [G/φ(H)]`. -/
def quotientHom : EulerClassGroup Γ →+ EulerClassGroup G :=
  ((basis Γ).constr ℤ fun o => orbitClass (o.map φ hφ)).toAddMonoidHom

omit [IsTopologicalGroup Γ] [T2Space Γ] in
/-- `[Γ/H] ↦ [G/φ(H)]` for the conjugacy classes `(H)`. -/
theorem quotientHom_orbitClass (o : ClosedOrbitType Γ) :
    quotientHom φ hφ (orbitClass o) = orbitClass (o.map φ hφ) := by
  rw [← basis_apply]
  exact (basis Γ).constr_basis ℤ (fun o => orbitClass (o.map φ hφ)) o

omit [IsTopologicalGroup Γ] [T2Space Γ] in
/-- `[Γ/H] ↦ [G/φ(H)]`. -/
theorem quotientHom_orbit {H : Subgroup Γ} (hH : IsClosed (H : Set Γ)) :
    quotientHom φ hφ (of (.orbit hΓ.out H hH)) =
      of (.orbit hG.out (H.map φ) (hH.isCompact.image hφ).isClosed) := by
  refine (congrArg _ (of_orbit hH)).trans ((quotientHom_orbitClass φ hφ _).trans ?_)
  refine Eq.trans ?_ (of_orbit (hH.isCompact.image hφ).isClosed).symm
  exact congrArg orbitClass (Subtype.ext (orbitType_mk_map_congr φ (OrbitType.mk_out _)))

variable {φ}

omit [T2Space Γ] in
/-- **The class of `W/N` depends only on the class of `W`**: if `q : W → Z` is the orbit map of the
action of the kernel `N` of `φ` on a compact `Γ`-ENR `W`, then `quotientHom φ` sends `[W]` to
`[Z]`. -/
theorem quotientHom_of (hφs : Function.Surjective φ) (W : CompactGENR Γ) (Z : CompactGENR G)
    {q : W → Z} (hq : IsOpenQuotientMap q) (hqφ : ∀ (γ : Γ) x, q (γ • x) = φ γ • q x)
    (hker : ∀ x y, q x = q y → ∃ γ : Γ, φ γ = 1 ∧ γ • x = y) :
    quotientHom φ hφ (of W) = of Z := by
  have := Z.isGENR.isENR.metrizableSpace
  refine ext_eulerHom fun K hK => ?_
  rw [eulerHom_of, W.isGENR.fixedOrbitEulerChar_quotient hΓ.out hG.out hφ hφs hq hqφ hker hK]
  refine (map_of_eq_sum ((eulerHom hK).comp (quotientHom φ hφ))
    (fun o => (fixedOrbitNumber K (OrbitType.mk (o.out.map φ)) : ℤ)) (fun o => ?_) W).trans
      (Finset.sum_congr rfl fun _ _ => smul_eq_mul _ _)
  rw [AddMonoidHom.comp_apply, quotientHom_orbitClass, eulerHom_orbitClass]
  rfl

/-! ### Restriction along a surjective homomorphism -/

omit [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] hΓ [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] hG in
/-- The `Γ`-space `Y` with the action `γ y = φ(γ) y`, for a compact `G`-ENR `Y`. -/
def _root_.TopComb.CompactGENR.restrictAlong (φ : Γ →* G) (hφ : Continuous φ) (Y : CompactGENR G) :
    CompactGENR Γ :=
  let _ : MulAction Γ Y := MulAction.compHom Y φ
  ⟨Y, Y.isGENR.of_monoidHom φ hφ fun _ _ => rfl⟩

omit [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] hΓ [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] hG in
theorem orbitTypeOf_restrictAlong (hφs : Function.Surjective φ) (Y : CompactGENR G) (y : Y) :
    orbitTypeOf Γ (X := Y.restrictAlong φ hφ) y =
      OrbitType.mk ((orbitTypeOf G y).out.comap φ) := by
  change OrbitType.mk ((stabilizer G y).comap φ) = _
  exact (orbitType_mk_comap_eq_iff hφs).2 (OrbitType.mk_out _).symm

omit [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] hΓ [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] hG in
/-- The strata of `Y` for the groups `Γ` and `G` have the same orbit spaces. -/
theorem orbitTypeEulerChar_restrictAlong (hφs : Function.Surjective φ) (Y : CompactGENR G)
    (o : OrbitType G) :
    orbitTypeEulerChar (Y.restrictAlong φ hφ) (OrbitType.mk (o.out.comap φ)) =
      orbitTypeEulerChar Y o := by
  have h₁ : ∀ y : Y, OrbitType.mk (o.out.comap φ) ≤
      orbitTypeOf Γ (X := Y.restrictAlong φ hφ) y ↔ o ≤ orbitTypeOf G y := fun y => by
    rw [orbitTypeOf_restrictAlong hφ hφs, orbitType_mk_comap_le_iff hφs, OrbitType.mk_out,
      OrbitType.mk_out]
  have h₂ : ∀ y : Y, OrbitType.mk (o.out.comap φ) <
      orbitTypeOf Γ (X := Y.restrictAlong φ hφ) y ↔ o < orbitTypeOf G y := fun y => by
    rw [lt_iff_le_not_ge, lt_iff_le_not_ge, h₁ y, orbitTypeOf_restrictAlong hφ hφs,
      orbitType_mk_comap_le_iff hφs, OrbitType.mk_out, OrbitType.mk_out]
  have h₃ : orbitRel Γ (Y.restrictAlong φ hφ) = orbitRel G Y := by
    ext x y
    constructor
    · rintro ⟨γ, hγ⟩
      exact ⟨φ γ, hγ⟩
    · rintro ⟨g, hg⟩
      obtain ⟨γ, rfl⟩ := hφs g
      exact ⟨γ, hg⟩
  have h₄ : {y : Y.restrictAlong φ hφ | OrbitType.mk (o.out.comap φ) ≤ orbitTypeOf Γ y} =
      {y : Y | o ≤ orbitTypeOf G y} := Set.ext h₁
  have h₅ : {y : Y.restrictAlong φ hφ | OrbitType.mk (o.out.comap φ) < orbitTypeOf Γ y} =
      {y : Y | o < orbitTypeOf G y} := Set.ext h₂
  unfold orbitTypeEulerChar
  rw [h₄, h₅, h₃]
  rfl

variable (φ) in
/-- The homomorphism `U'(G) → U'(Γ)` with `[G/H] ↦ [Γ/φ⁻¹(H)]`. -/
def inflateHom : EulerClassGroup G →+ EulerClassGroup Γ :=
  ((basis G).constr ℤ fun o => orbitClass (o.comap φ hφ)).toAddMonoidHom

omit [T2Space Γ] [T2Space G] [IsTopologicalGroup G] in
theorem inflateHom_orbitClass (o : ClosedOrbitType G) :
    inflateHom φ hφ (orbitClass o) = orbitClass (o.comap φ hφ) := by
  rw [← basis_apply]
  exact (basis G).constr_basis ℤ (fun o => orbitClass (o.comap φ hφ)) o

omit [T2Space Γ] [T2Space G] in
/-- For surjective `φ`, the homomorphism `inflateHom φ` sends the class of `Y` to the class of the
`Γ`-space `Y`. -/
theorem inflateHom_of (hφs : Function.Surjective φ) (Y : CompactGENR G) :
    inflateHom φ hφ (of Y) = of (Y.restrictAlong φ hφ) := by
  classical
  refine ext_eulerHom fun K hK => ?_
  refine (map_of_eq_sum ((eulerHom hK).comp (inflateHom φ hφ))
    (fun o => (fixedOrbitNumber K (OrbitType.mk (o.out.comap φ)) : ℤ)) (fun o => ?_) Y).trans ?_
  · rw [AddMonoidHom.comp_apply, inflateHom_orbitClass, eulerHom_orbitClass]
    rfl
  refine Eq.trans ?_ ((Y.restrictAlong φ hφ).isGENR.eulerChar_fixedOrbitSpace hΓ.out hK).symm
  have himg : ((Y.restrictAlong φ hφ).isGENR.finite_range_orbitTypeOf hΓ.out).toFinset =
      (Y.isGENR.finite_range_orbitTypeOf hG.out).toFinset.image
        fun o => OrbitType.mk (o.out.comap φ) := by
    ext o
    rw [Set.Finite.mem_toFinset, Finset.mem_image]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨_, (Set.Finite.mem_toFinset _).2 (mem_range_self (y : Y)),
        (orbitTypeOf_restrictAlong hφ hφs Y y).symm⟩
    · rintro ⟨_, ho, rfl⟩
      obtain ⟨y, rfl⟩ := (Set.Finite.mem_toFinset _).1 ho
      exact ⟨y, orbitTypeOf_restrictAlong hφ hφs Y y⟩
  rw [himg, Finset.sum_image fun o _ p _ hop => ?_]
  · refine Finset.sum_congr rfl fun o _ => ?_
    rw [orbitTypeEulerChar_restrictAlong hφ hφs, smul_eq_mul]
  · rw [← OrbitType.mk_out o, ← OrbitType.mk_out p]
    exact (orbitType_mk_comap_eq_iff hφs).1 hop

/-- **Restriction along a surjective homomorphism** `φ : Γ → G`: the ring homomorphism
`U'(G) → U'(Γ)`, `[Y] ↦ [Y]`, where `Γ` acts on `Y` by `φ`; see `inflate_of`. -/
def inflate (hφs : Function.Surjective φ) : EulerClassGroup G →+* EulerClassGroup Γ :=
  { inflateHom φ hφ with
    map_one' := (inflateHom_of hφ hφs _).trans rfl
    map_mul' := fun x y => by
      obtain ⟨X, rfl⟩ := of_surjective x
      obtain ⟨Y, rfl⟩ := of_surjective y
      change inflateHom φ hφ (of X * of Y) = inflateHom φ hφ (of X) * inflateHom φ hφ (of Y)
      rw [of_mul_of, inflateHom_of hφ hφs, inflateHom_of hφ hφs, inflateHom_of hφ hφs, of_mul_of]
      rfl }

omit [T2Space Γ] [T2Space G] in
/-- `inflate φ` sends the class of `Y` to the class of `Y` with the action of `Γ`. -/
theorem inflate_of (hφs : Function.Surjective φ) (Y : CompactGENR G) :
    inflate hφ hφs (of Y) = of (Y.restrictAlong φ hφ) := inflateHom_of hφ hφs Y

omit [T2Space Γ] [T2Space G] in
/-- `[G/H] ↦ [Γ/φ⁻¹(H)]`. -/
theorem inflate_orbit (hφs : Function.Surjective φ) {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    inflate hφ hφs (of (.orbit hG.out H hH)) =
      of (.orbit hΓ.out (H.comap φ) (hH.preimage hφ)) := by
  refine (congrArg (inflateHom φ hφ) (of_orbit hH)).trans
    ((inflateHom_orbitClass hφ _).trans ?_)
  refine Eq.trans ?_ (of_orbit (hH.preimage hφ)).symm
  exact congrArg orbitClass (Subtype.ext
    ((orbitType_mk_comap_eq_iff hφs).2 (OrbitType.mk_out _)))

end EulerClassGroup

end TopComb
