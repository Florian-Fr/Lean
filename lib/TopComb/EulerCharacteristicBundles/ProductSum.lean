module

public import TopComb.EulerCharacteristicBundles.ProductStratum

@[expose] public section

/-!
# The Euler characteristics of the fixed orbit spaces of a product

For compact `G`-ENRs `X` and `Y` of a compact Lie group `G` and a closed subgroup `K`,

`χ((X × Y)^K/NK) = ∑_(H) χ_c(Y_(H)/G) χ((X × G/H)^K/NK)`  (`IsGENR.fixedOrbitEulerChar_prod`),

where `(H)` runs through the orbit types of `Y`. In particular these numbers depend on `Y` only
through the numbers `χ_c(Y_(H)/G)`.
-/

noncomputable section

open Set Topology CategoryTheory MulAction
open scoped Pointwise

universe u

namespace TopComb

open Cech

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G] {K : Subgroup G}
  {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y]
  [CompactSpace X] [CompactSpace Y]

/-- **One orbit type is removed from a factor**: let `S` and `S'` be sets of orbit types closed
under passage to larger orbit types of the compact `G`-ENR `Y`, and let `S'` consist of the orbit
types of `S` other than `o = (H)`. Then
`χ((X × Y_S)^K/NK) = χ((X × Y_{S'})^K/NK) + χ_c(Y_(H)/G) χ((X × G/H)^K/NK)`. -/
theorem IsGENR.fixedOrbitEulerChar_prod_step (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsGENR G X) (h : IsGENR G Y) (hK : IsClosed (K : Set G)) {S S' : Set (OrbitType G)}
    {o : OrbitType G}
    (hS : ∀ x y : Y, orbitTypeOf G x ∈ S → orbitTypeOf G x ≤ orbitTypeOf G y → orbitTypeOf G y ∈ S)
    (hS' : ∀ x y : Y, orbitTypeOf G x ∈ S' → orbitTypeOf G x ≤ orbitTypeOf G y →
      orbitTypeOf G y ∈ S') {x₀ : Y} (hx₀ : orbitTypeOf G x₀ = o) (hoS : o ∈ S)
    (hSS' : ∀ x : Y, orbitTypeOf G x ∈ S' ↔ orbitTypeOf G x ∈ S ∧ orbitTypeOf G x ≠ o) :
    fixedOrbitEulerChar K (X × pointsOfTypeIn S Y) =
      fixedOrbitEulerChar K (X × pointsOfTypeIn S' Y) +
        orbitTypeEulerChar Y o * fixedOrbitEulerChar K (X × G ⧸ o.out) := by
  have := hG.isTopologicalGroup
  have := h.continuousSMul
  have := h.isENR.metrizableSpace
  have := hX.continuousSMul
  have := hX.isENR.metrizableSpace
  obtain ⟨hYc, hY⟩ := h.isClosed_and_isGENR_pointsOfTypeIn hG hS
  obtain ⟨hZc, hZ⟩ := h.isClosed_and_isGENR_pointsOfTypeIn hG hS'
  have ho : OrbitType.mk o.out = o := Quotient.out_eq _
  have hH : IsClosed ((o.out : Subgroup G) : Set G) :=
    isClosed_of_orbitType_eq (hx₀.trans ho.symm) (isClosed_stabilizer_of_continuousSMul x₀)
  have : CompactSpace (pointsOfTypeIn S Y) := isCompact_iff_compactSpace.1 hYc.isCompact
  have hMc := Subgroup.isClosed_normalizer hK
  have hML := isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ hMc
  have : CompactSpace (Subgroup.normalizer (K : Set G)) :=
    isCompact_iff_compactSpace.1 hMc.isCompact
  -- the subspace `B` of the points of `Y_S` with orbit type in `S'`
  let B : SubMulAction G (pointsOfTypeIn S Y) :=
    { carrier := {y | (y : Y) ∈ pointsOfTypeIn S' Y}
      smul_mem' := fun g y hy => (pointsOfTypeIn S' Y).smul_mem g hy }
  let eB : pointsOfTypeIn S' Y ≃ₜ B :=
    { toFun := fun y => ⟨⟨y.1, ((hSS' y.1).1 y.2).1⟩, y.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  have hBc : IsClosed (B : Set (pointsOfTypeIn S Y)) := hZc.preimage continuous_subtype_val
  have hB : IsGENR G B := hZ.of_homeomorph eB fun _ _ => rfl
  have htype : ∀ y ∉ B, orbitTypeOf G y = OrbitType.mk o.out := fun y hy => by
    have h₁ : orbitTypeOf G y = orbitTypeOf G (y : Y) :=
      congrArg OrbitType.mk (SubMulAction.stabilizer_of_subMul y)
    rw [h₁, ho]
    by_contra hne
    exact hy ((hSS' y.1).2 ⟨y.2, hne⟩)
  have key := eulerChar_fixedOrbitSpace_prod_pair (K := K) hG hX hY B hBc hB hH hK htype
  -- additivity for the pair `(X × Y_S, X × B)`
  let P := prodRightSubMulAction X B
  have hXY : IsGENR G (X × pointsOfTypeIn S Y) := hX.prod hG hY
  have : CompactSpace (fixedSubMulAction K (X × pointsOfTypeIn S Y)) :=
    isCompact_iff_compactSpace.1 (isClosed_fixedSubMulAction (H := K)
      (X := X × pointsOfTypeIn S Y)).isCompact
  have hKi : ∀ n : Subgroup.normalizer (K : Set G),
      n • (fixedPointsIn K P : Set (fixedSubMulAction K (X × pointsOfTypeIn S Y))) ⊆
        fixedPointsIn K P := by
    rintro n _ ⟨v, hv, rfl⟩
    exact (fixedPointsIn K P).smul_mem n hv
  have hTc : IsClosed (Quotient.mk _ '' (fixedPointsIn K P : Set _) :
      Set (FixedOrbitSpace K (X × pointsOfTypeIn S Y))) :=
    isClosed_image_mk ((hBc.preimage continuous_snd).preimage continuous_subtype_val) hKi
  let eX : X × pointsOfTypeIn S' Y ≃ₜ P :=
    ((Homeomorph.refl X).prodCongr eB).trans (prodRightHomeomorph X B)
  let eT : FixedOrbitSpace K (X × pointsOfTypeIn S' Y) ≃ₜ ↥(Quotient.mk _ ''
      (fixedPointsIn K P : Set _) : Set (FixedOrbitSpace K (X × pointsOfTypeIn S Y))) :=
    (fixedOrbitSpaceCongr K eX fun _ _ => rfl).trans (fixedOrbitSpaceSubHomeomorph K P)
  have hTe := ((hX.prod hG hZ).fixedPoints K).isENR_orbitSpace hML
  have hadd := IsENR.eulerChar_pair ((hXY.fixedPoints K).isENR_orbitSpace hML) hTc
    (hTe.of_homeomorph eT)
  rw [key, ← eulerChar_eq_of_homeomorph eT (A := ∅) rfl] at hadd
  -- the stratum in the orbit space
  have hstr : Cech.eulerChar (orbitRel.Quotient G (pointsOfTypeIn S Y))
      (Quotient.mk (orbitRel G (pointsOfTypeIn S Y)) '' (B : Set (pointsOfTypeIn S Y))) =
        orbitTypeEulerChar Y o := by
    rw [← eulerChar_orbitTypeStratum h hS hx₀ hoS hSS' hYc hZc]
    refine eulerChar_eq_of_homeomorph (orbitQuotientSubHomeomorph (pointsOfTypeIn S Y)) ?_
    ext q
    induction q using Quotient.inductionOn with | h y => ?_
    constructor
    · rintro ⟨x, hx, hxy⟩
      obtain ⟨g, hg⟩ : ∃ g : G, g • (y : Y) = x := Quotient.exact hxy
      refine ⟨y, ?_, rfl⟩
      have : g • (y : Y) ∈ pointsOfTypeIn S' Y := hg ▸ hx
      change (y : Y) ∈ pointsOfTypeIn S' Y
      simpa using (pointsOfTypeIn S' Y).smul_mem g⁻¹ this
    · rintro ⟨x, hx, hxy⟩
      obtain ⟨g, hg⟩ : ∃ g : G, g • y = x := Quotient.exact hxy
      exact ⟨x, hx, Quotient.sound ⟨g, congrArg Subtype.val hg⟩⟩
  rw [hstr] at hadd
  change Cech.eulerChar (FixedOrbitSpace K (X × pointsOfTypeIn S Y)) ∅ =
    Cech.eulerChar (FixedOrbitSpace K (X × pointsOfTypeIn S' Y)) ∅ + _
  linarith

/-- The Euler characteristics of `(X × Y_S)^K/NK` for a finite closed family `S` of orbit types of
`Y`, as a sum over `S`. -/
theorem IsGENR.fixedOrbitEulerChar_prod_pointsOfTypeIn
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hX : IsGENR G X) (h : IsGENR G Y)
    (hK : IsClosed (K : Set G)) (n : ℕ) (S : Finset (OrbitType G)) (hcard : S.card = n)
    (hST : (S : Set (OrbitType G)) ⊆ range (orbitTypeOf G : Y → OrbitType G))
    (hS : ∀ x y : Y, orbitTypeOf G x ∈ S → orbitTypeOf G x ≤ orbitTypeOf G y →
      orbitTypeOf G y ∈ S) :
    fixedOrbitEulerChar K (X × pointsOfTypeIn (S : Set (OrbitType G)) Y) =
      ∑ o ∈ S, orbitTypeEulerChar Y o * fixedOrbitEulerChar K (X × G ⧸ o.out) := by
  classical
  have := hG.isTopologicalGroup
  have := h.continuousSMul
  have := h.isENR.metrizableSpace
  induction n generalizing S with
  | zero =>
    obtain rfl := Finset.card_eq_zero.1 hcard
    have : IsEmpty (X × pointsOfTypeIn ((∅ : Finset (OrbitType G)) : Set (OrbitType G)) Y) :=
      ⟨fun x => Finset.notMem_empty _ x.2.2⟩
    rw [fixedOrbitEulerChar_of_isEmpty, Finset.sum_empty]
  | succ n ih =>
    obtain ⟨o, hoS, hmin⟩ := S.exists_minimal (Finset.card_pos.1 (by omega))
    obtain ⟨x₀, hx₀⟩ := hST hoS
    have hS' : ∀ x y : Y, orbitTypeOf G x ∈ S.erase o → orbitTypeOf G x ≤ orbitTypeOf G y →
        orbitTypeOf G y ∈ S.erase o := by
      intro x y hx hxy
      obtain ⟨hne, hxS⟩ := Finset.mem_erase.1 hx
      refine Finset.mem_erase.2 ⟨fun hyo => hne ?_, hS x y hxS hxy⟩
      have h₁ : orbitTypeOf G x ≤ o := hyo ▸ hxy
      have h₂ : o ≤ orbitTypeOf G x := hmin hxS h₁
      rw [← hx₀] at h₁ h₂ ⊢
      exact orbitType_mk_eq_of_le_of_le (isClosed_stabilizer_of_continuousSMul x) h₁ h₂
    have hstep := hX.fixedOrbitEulerChar_prod_step hG h hK (S := (S : Set (OrbitType G)))
      (S' := (S.erase o : Finset (OrbitType G))) hS hS' hx₀ hoS fun x => by
        rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_coe, and_comm]
    rw [hstep, ih (S.erase o) (by rw [Finset.card_erase_of_mem hoS]; omega)
      (fun a ha => hST (Finset.mem_of_mem_erase ha)) hS', Finset.sum_erase_add _ _ hoS]

/-- **The Euler characteristics of the fixed orbit spaces of a product**: for compact `G`-ENRs `X`
and `Y` of a compact Lie group `G` and a closed subgroup `K`, the Euler characteristic of
`(X × Y)^K/NK` is the sum over the orbit types `(H)` of `Y` of `χ_c(Y_(H)/G) χ((X × G/H)^K/NK)`. -/
theorem IsGENR.fixedOrbitEulerChar_prod (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsGENR G X) (h : IsGENR G Y) (hK : IsClosed (K : Set G)) :
    fixedOrbitEulerChar K (X × Y) = ∑ o ∈ (h.finite_range_orbitTypeOf hG).toFinset,
      orbitTypeEulerChar Y o * fixedOrbitEulerChar K (X × G ⧸ o.out) := by
  have hT : ∀ x : Y, orbitTypeOf G x ∈ (h.finite_range_orbitTypeOf hG).toFinset := fun x =>
    (Set.Finite.mem_toFinset _).2 (mem_range_self x)
  rw [← hX.fixedOrbitEulerChar_prod_pointsOfTypeIn hG h hK _ _ rfl (by simp) fun _ y _ _ => hT y]
  let e : Y ≃ₜ pointsOfTypeIn ((h.finite_range_orbitTypeOf hG).toFinset : Set (OrbitType G)) Y :=
    { toFun := fun x => ⟨x, hT x⟩
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_id.subtype_mk _
      continuous_invFun := continuous_subtype_val }
  exact fixedOrbitEulerChar_congr K ((Homeomorph.refl X).prodCongr e) fun _ _ => rfl

end TopComb
