module

public import TopComb.EulerCharacteristic.OrbitStratum

@[expose] public section

/-!
# The Euler characteristics `χ(X^K/NK)` as sums over the orbit types

T. tom Dieck, *Transformation Groups*, Chapter IV, p. 230. Let `G` be a compact Lie group and `X` a
compact `G`-ENR. For a conjugacy class `o = (H)` let
`χ_c(X_(H)/G) = χ(GX^H/G, GX^{>H}/G)` (`orbitTypeEulerChar`), the Euler characteristic with compact
support of the orbit space of the points of orbit type `(H)`. Then

`χ(X^K/NK) = ∑_(H) χ_c(X_(H)/G) · |(G/H)^K/NK|`

for every closed subgroup `K`, the sum over the finitely many orbit types of `X`
(`IsGENR.eulerChar_fixedOrbitSpace`). The proof removes the orbit types one at a time, a minimal
one first, by `eulerChar_fixedOrbitSpace_pair`.
-/

noncomputable section

open Set Topology CategoryTheory MulAction
open scoped Pointwise

universe u

namespace TopComb

open Cech

variable {G : Type u} [Group G]

section Definition

variable (X : Type u) [TopologicalSpace X] [MulAction G X]

/-- **The Euler characteristic with compact support of the stratum of orbit type `o = (H)`** in the
orbit space: `χ_c(X_(H)/G) = χ(GX^H/G, GX^{>H}/G)`, where `GX^H` consists of the points whose orbit
type is at least `(H)`, and `GX^{>H}` of those whose orbit type is larger. -/
def orbitTypeEulerChar (o : OrbitType G) : ℤ :=
  eulerChar ↥(Quotient.mk (orbitRel G X) '' {x | o ≤ orbitTypeOf G x})
    (Subtype.val ⁻¹' (Quotient.mk (orbitRel G X) '' {x | o < orbitTypeOf G x}))

/-- The strata of the orbit types that do not occur have Euler characteristic `0`. -/
theorem orbitTypeEulerChar_eq_zero {o : OrbitType G}
    (ho : ∀ x : X, o ≤ orbitTypeOf G x → o < orbitTypeOf G x) : orbitTypeEulerChar X o = 0 := by
  rw [orbitTypeEulerChar, show (Subtype.val ⁻¹' (Quotient.mk (orbitRel G X) ''
    {x | o < orbitTypeOf G x}) : Set ↥(Quotient.mk (orbitRel G X) '' {x | o ≤ orbitTypeOf G x})) =
      univ from eq_univ_of_forall ?_, eulerChar_univ]
  rintro ⟨_, x, hx, rfl⟩
  exact ⟨x, ho x hx, rfl⟩

end Definition

section Congr

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y]

/-- **`X^K/NK` is functorial for `G`-homeomorphisms.** -/
def fixedOrbitSpaceCongr (K : Subgroup G) (e : X ≃ₜ Y) (he : ∀ (g : G) x, e (g • x) = g • e x) :
    FixedOrbitSpace K X ≃ₜ FixedOrbitSpace K Y :=
  orbitQuotientCongr
    { toFun := fun x => ⟨e x, fun k hk => by rw [← he, x.2 k hk]⟩
      invFun := fun y => ⟨e.symm y, fun k hk => e.injective (by
        rw [he, e.apply_symm_apply, y.2 k hk])⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y)
      continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
    fun n x => Subtype.ext (he n x)

end Congr

/-- `|(G/H)^K/NK|` is the number of orbits of `NK` on `(G/H)^K`. -/
theorem card_fixedOrbitSpace_quotient (H K : Subgroup G) :
    Nat.card (FixedOrbitSpace K (G ⧸ H)) = fixedOrbitNumber K (OrbitType.mk H) :=
  (fixedOrbitNumber_mk K H).symm

section Union

variable {X : Type u} [TopologicalSpace X] [MulAction G X]

/-- The points of `X` whose orbit type belongs to a set `S` of orbit types. -/
def pointsOfTypeIn (S : Set (OrbitType G)) (X : Type u) [MulAction G X] : SubMulAction G X where
  carrier := {x | orbitTypeOf G x ∈ S}
  smul_mem' g x hx := by
    change orbitTypeOf G (g • x) ∈ S
    rwa [orbitTypeOf_smul]

variable [TopologicalSpace G] [CompactSpace G]

/-- **Closed families of orbit types**: if the set `S` of orbit types contains with an orbit type
of `X` all larger orbit types of `X`, the points with orbit type in `S` form a closed subspace,
and a `G`-ENR if `X` is one. -/
theorem IsGENR.isClosed_and_isGENR_pointsOfTypeIn (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (h : IsGENR G X) {S : Set (OrbitType G)}
    (hS : ∀ x y : X, orbitTypeOf G x ∈ S → orbitTypeOf G x ≤ orbitTypeOf G y →
      orbitTypeOf G y ∈ S) :
    IsClosed (pointsOfTypeIn S X : Set X) ∧ IsGENR G (pointsOfTypeIn S X) := by
  have := hG.isTopologicalGroup
  have := h.continuousSMul
  have := h.isENR.metrizableSpace
  have hc : IsClosed (pointsOfTypeIn S X : Set X) := by
    have hfin := (h.finite_range_orbitTypeOf hG).inter_of_right S
    have : (pointsOfTypeIn S X : Set X) =
        ⋃ o ∈ S ∩ range (orbitTypeOf G : X → OrbitType G), {x | o ≤ orbitTypeOf G x} := by
      ext x
      simp only [mem_iUnion]
      constructor
      · exact fun hx => ⟨_, ⟨hx, mem_range_self x⟩, le_refl (orbitTypeOf G x)⟩
      · rintro ⟨_, ⟨ho, y, rfl⟩, hx⟩
        exact hS y x ho hx
    rw [this]
    refine hfin.isClosed_biUnion fun o _ => ?_
    obtain ⟨H, rfl⟩ := Quotient.exists_rep o
    exact isClosed_pointsOfTypeLE (G := G) (H := H) (X := X)
  exact ⟨hc, h.of_isClosed_of_forall_le hG _ hc fun x hx y hxy =>
    hS x y hx (orbitType_mk_mono hxy)⟩

end Union

section Formula

variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [MulAction G X] [TopologicalSpace G]
  [CompactSpace G] {K : Subgroup G}

omit [CompactSpace X] [CompactSpace G] in
/-- The Euler characteristic of the stratum of orbit type `o` is the Euler characteristic of the
pair `(X_S/G, X_{S'}/G)` for closed families `S`, `S'` of orbit types that differ by `o`. -/
theorem eulerChar_orbitTypeStratum [IsTopologicalGroup G] [CompactSpace G]
    (h : IsGENR G X) [CompactSpace X] {S S' : Set (OrbitType G)} {o : OrbitType G}
    (hS : ∀ x y : X, orbitTypeOf G x ∈ S → orbitTypeOf G x ≤ orbitTypeOf G y → orbitTypeOf G y ∈ S)
    {x₀ : X} (hx₀ : orbitTypeOf G x₀ = o) (hoS : o ∈ S)
    (hSS' : ∀ x : X, orbitTypeOf G x ∈ S' ↔ orbitTypeOf G x ∈ S ∧ orbitTypeOf G x ≠ o)
    (hYc : IsClosed (pointsOfTypeIn S X : Set X)) (hZc : IsClosed (pointsOfTypeIn S' X : Set X)) :
    eulerChar ↥(Quotient.mk (orbitRel G X) '' (pointsOfTypeIn S X : Set X))
      (Subtype.val ⁻¹' (Quotient.mk (orbitRel G X) '' (pointsOfTypeIn S' X : Set X))) =
        orbitTypeEulerChar X o := by
  have := h.continuousSMul
  have := h.isENR.metrizableSpace
  have : T2Space (orbitRel.Quotient G X) := t2Space_orbitRel_quotient
  have hS'i : ∀ g : G, g • (pointsOfTypeIn S' X : Set X) ⊆ pointsOfTypeIn S' X := by
    rintro n _ ⟨v, hv, rfl⟩
    exact (pointsOfTypeIn S' X).smul_mem n hv
  have hsub : Quotient.mk (orbitRel G X) '' {x | o ≤ orbitTypeOf G x} ⊆
      Quotient.mk (orbitRel G X) '' (pointsOfTypeIn S X : Set X) :=
    image_mono fun x hx => hS x₀ x (hx₀ ▸ hoS) (hx₀ ▸ hx)
  have hPc : IsClosed {x : X | o ≤ orbitTypeOf G x} := by
    rw [← hx₀]
    exact isClosed_pointsOfTypeLE (G := G) (H := stabilizer G x₀) (X := X)
  have : CompactSpace ↥(Quotient.mk (orbitRel G X) '' {x | o ≤ orbitTypeOf G x}) :=
    isCompact_iff_compactSpace.1 (hPc.isCompact.image continuous_quotient_mk')
  have hge : ∀ x : X, orbitTypeOf G x ≤ o → o ≤ orbitTypeOf G x → orbitTypeOf G x = o := by
    intro x h₁ h₂
    rw [← hx₀] at h₁ h₂ ⊢
    exact orbitType_mk_eq_of_le_of_le (isClosed_stabilizer_of_continuousSMul x) h₁ h₂
  have : CompactSpace ↥(Quotient.mk (orbitRel G X) '' (pointsOfTypeIn S X : Set X)) :=
    isCompact_iff_compactSpace.1 (hYc.isCompact.image continuous_quotient_mk')
  let g := inclusion hsub
  have hg : Continuous g := continuous_inclusion hsub
  have hA : IsClosed (Subtype.val ⁻¹'
      (Quotient.mk (orbitRel G X) '' (pointsOfTypeIn S' X : Set X)) :
      Set ↥(Quotient.mk (orbitRel G X) '' (pointsOfTypeIn S X : Set X))) :=
    (isClosed_image_mk hZc hS'i).preimage continuous_subtype_val
  have hpre : g ⁻¹' (Subtype.val ⁻¹'
      (Quotient.mk (orbitRel G X) '' (pointsOfTypeIn S' X : Set X))) =
      Subtype.val ⁻¹' (Quotient.mk (orbitRel G X) '' {x | o < orbitTypeOf G x}) := by
    ext ⟨q, x, hx, rfl⟩
    have hx : o ≤ orbitTypeOf G x := hx
    refine (mk_mem_image_mk_iff hS'i).trans (Iff.trans ?_
      (mk_mem_image_mk_iff (A := {x | o < orbitTypeOf G x}) ?_).symm)
    · refine (hSS' x).trans ⟨fun hx' => lt_of_le_not_ge hx fun hle => hx'.2 (hge x hle hx),
        fun hlt => ⟨hS x₀ x (hx₀ ▸ hoS) (hx₀ ▸ hx), fun he => ?_⟩⟩
      exact (lt_iff_le_not_ge.1 hlt).2 he.le
    · rintro n _ ⟨v, hv, rfl⟩
      change o < orbitTypeOf G (n • v)
      rwa [orbitTypeOf_smul]
  rw [orbitTypeEulerChar, ← hpre]
  refine (eulerChar_eq_of_relHomeomorph hg hA (eq_univ_of_forall ?_)
    (inclusion_injective hsub).injOn).symm
  rintro ⟨_, x, hx, rfl⟩
  by_cases hxo : orbitTypeOf G x = o
  · exact Or.inl ⟨⟨_, x, hxo.ge, rfl⟩, rfl⟩
  · exact Or.inr ⟨x, (hSS' x).2 ⟨hx, hxo⟩, rfl⟩

/-- **One orbit type is removed**: let `S` and `S'` be sets of orbit types closed under passage to
larger orbit types of the compact `G`-ENR `X`, and let `S'` consist of the orbit types of `S` other
than `o = (H)`. Then `χ(X_S^K/NK) = χ(X_{S'}^K/NK) + χ_c(X_(H)/G) |(G/H)^K/NK|`. -/
theorem IsGENR.eulerChar_fixedOrbitSpace_step (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (h : IsGENR G X) (hK : IsClosed (K : Set G)) {S S' : Set (OrbitType G)} {o : OrbitType G}
    (hS : ∀ x y : X, orbitTypeOf G x ∈ S → orbitTypeOf G x ≤ orbitTypeOf G y → orbitTypeOf G y ∈ S)
    (hS' : ∀ x y : X, orbitTypeOf G x ∈ S' → orbitTypeOf G x ≤ orbitTypeOf G y →
      orbitTypeOf G y ∈ S') {x₀ : X} (hx₀ : orbitTypeOf G x₀ = o) (hoS : o ∈ S)
    (hSS' : ∀ x : X, orbitTypeOf G x ∈ S' ↔ orbitTypeOf G x ∈ S ∧ orbitTypeOf G x ≠ o) :
    eulerChar (FixedOrbitSpace K (pointsOfTypeIn S X)) ∅ =
      eulerChar (FixedOrbitSpace K (pointsOfTypeIn S' X)) ∅ +
        orbitTypeEulerChar X o * fixedOrbitNumber K o := by
  have := hG.isTopologicalGroup
  have := h.continuousSMul
  have := h.isENR.metrizableSpace
  obtain ⟨hYc, hY⟩ := h.isClosed_and_isGENR_pointsOfTypeIn hG hS
  obtain ⟨hZc, hZ⟩ := h.isClosed_and_isGENR_pointsOfTypeIn hG hS'
  set H := stabilizer G x₀
  have ho : OrbitType.mk H = o := hx₀
  have hH : IsClosed (H : Set G) := isClosed_stabilizer_of_continuousSMul x₀
  have : CompactSpace (pointsOfTypeIn S X) := isCompact_iff_compactSpace.1 hYc.isCompact
  have hMc := Subgroup.isClosed_normalizer hK
  have hML := isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ hMc
  have : CompactSpace (Subgroup.normalizer (K : Set G)) :=
    isCompact_iff_compactSpace.1 hMc.isCompact
  -- the subspace `B` of the points of `Y = X_S` with orbit type in `S'`
  let B : SubMulAction G (pointsOfTypeIn S X) :=
    { carrier := {y | (y : X) ∈ pointsOfTypeIn S' X}
      smul_mem' := fun g y hy => (pointsOfTypeIn S' X).smul_mem g hy }
  let eB : pointsOfTypeIn S' X ≃ₜ B :=
    { toFun := fun y => ⟨⟨y.1, ((hSS' y.1).1 y.2).1⟩, y.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  have hBc : IsClosed (B : Set (pointsOfTypeIn S X)) := hZc.preimage continuous_subtype_val
  have hB : IsGENR G B := hZ.of_homeomorph eB fun _ _ => rfl
  have htype : ∀ y ∉ B, orbitTypeOf G y = OrbitType.mk H := fun y hy => by
    have h₁ : orbitTypeOf G y = orbitTypeOf G (y : X) :=
      congrArg OrbitType.mk (SubMulAction.stabilizer_of_subMul y)
    rw [h₁, ho]
    by_contra hne
    exact hy ((hSS' y.1).2 ⟨y.2, hne⟩)
  have key := eulerChar_fixedOrbitSpace_pair hG hY B hBc hB hH hK htype
  rw [card_fixedOrbitSpace_quotient, ho] at key
  -- additivity for the pair `(Y^K/NK, B^K/NK)`
  have : CompactSpace (fixedSubMulAction K (pointsOfTypeIn S X)) :=
    isCompact_iff_compactSpace.1 (isClosed_fixedSubMulAction (H := K)
      (X := pointsOfTypeIn S X)).isCompact
  have hKi : ∀ n : Subgroup.normalizer (K : Set G),
      n • (fixedPointsIn K B : Set (fixedSubMulAction K (pointsOfTypeIn S X))) ⊆
        fixedPointsIn K B := by
    rintro n _ ⟨v, hv, rfl⟩
    exact (fixedPointsIn K B).smul_mem n hv
  have hTc : IsClosed (Quotient.mk _ '' (fixedPointsIn K B : Set _) :
      Set (FixedOrbitSpace K (pointsOfTypeIn S X))) :=
    isClosed_image_mk (hBc.preimage continuous_subtype_val) hKi
  let eT : FixedOrbitSpace K (pointsOfTypeIn S' X) ≃ₜ ↥(Quotient.mk _ ''
      (fixedPointsIn K B : Set _) : Set (FixedOrbitSpace K (pointsOfTypeIn S X))) :=
    (fixedOrbitSpaceCongr K eB fun _ _ => rfl).trans (fixedOrbitSpaceSubHomeomorph K B)
  have hTe := (hZ.fixedPoints K).isENR_orbitSpace hML
  have hadd := IsENR.eulerChar_pair ((hY.fixedPoints K).isENR_orbitSpace hML) hTc
    (hTe.of_homeomorph eT)
  rw [key, ← eulerChar_eq_of_homeomorph eT (A := ∅) rfl] at hadd
  -- the stratum in the orbit space
  have hstr : eulerChar (orbitRel.Quotient G (pointsOfTypeIn S X))
      (Quotient.mk (orbitRel G (pointsOfTypeIn S X)) '' (B : Set (pointsOfTypeIn S X))) =
        orbitTypeEulerChar X o := by
    rw [← eulerChar_orbitTypeStratum h hS hx₀ hoS hSS' hYc hZc]
    refine eulerChar_eq_of_homeomorph (orbitQuotientSubHomeomorph (pointsOfTypeIn S X)) ?_
    ext q
    induction q using Quotient.inductionOn with | h y => ?_
    constructor
    · rintro ⟨x, hx, hxy⟩
      obtain ⟨g, hg⟩ : ∃ g : G, g • (y : X) = x := Quotient.exact hxy
      refine ⟨y, ?_, rfl⟩
      have : g • (y : X) ∈ pointsOfTypeIn S' X := hg ▸ hx
      change (y : X) ∈ pointsOfTypeIn S' X
      simpa using (pointsOfTypeIn S' X).smul_mem g⁻¹ this
    · rintro ⟨x, hx, hxy⟩
      obtain ⟨g, hg⟩ : ∃ g : G, g • y = x := Quotient.exact hxy
      exact ⟨x, hx, Quotient.sound ⟨g, congrArg Subtype.val hg⟩⟩
  rw [hstr] at hadd
  linarith

/-- The Euler characteristics of `X_S^K/NK` for a finite closed family `S` of orbit types of `X`,
as a sum over `S`. -/
theorem IsGENR.eulerChar_fixedOrbitSpace_pointsOfTypeIn
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (h : IsGENR G X) (hK : IsClosed (K : Set G))
    (n : ℕ) (S : Finset (OrbitType G)) (hcard : S.card = n)
    (hST : (S : Set (OrbitType G)) ⊆ range (orbitTypeOf G : X → OrbitType G))
    (hS : ∀ x y : X, orbitTypeOf G x ∈ S → orbitTypeOf G x ≤ orbitTypeOf G y →
      orbitTypeOf G y ∈ S) :
    eulerChar (FixedOrbitSpace K (pointsOfTypeIn (S : Set (OrbitType G)) X)) ∅ =
      ∑ o ∈ S, orbitTypeEulerChar X o * fixedOrbitNumber K o := by
  classical
  have := hG.isTopologicalGroup
  have := h.continuousSMul
  have := h.isENR.metrizableSpace
  induction n generalizing S with
  | zero =>
    obtain rfl := Finset.card_eq_zero.1 hcard
    have : IsEmpty (FixedOrbitSpace K (pointsOfTypeIn
        ((∅ : Finset (OrbitType G)) : Set (OrbitType G)) X)) := by
      refine ⟨fun q => ?_⟩
      induction q using Quotient.inductionOn with | h y => ?_
      exact Finset.notMem_empty _ y.1.2
    rw [eulerChar_of_isEmpty, Finset.sum_empty]
  | succ n ih =>
    obtain ⟨o, hoS, hmin⟩ := S.exists_minimal (Finset.card_pos.1 (by omega))
    obtain ⟨x₀, hx₀⟩ := hST hoS
    have hS' : ∀ x y : X, orbitTypeOf G x ∈ S.erase o → orbitTypeOf G x ≤ orbitTypeOf G y →
        orbitTypeOf G y ∈ S.erase o := by
      intro x y hx hxy
      obtain ⟨hne, hxS⟩ := Finset.mem_erase.1 hx
      refine Finset.mem_erase.2 ⟨fun hyo => hne ?_, hS x y hxS hxy⟩
      have h₁ : orbitTypeOf G x ≤ o := hyo ▸ hxy
      have h₂ : o ≤ orbitTypeOf G x := hmin hxS h₁
      rw [← hx₀] at h₁ h₂ ⊢
      exact orbitType_mk_eq_of_le_of_le (isClosed_stabilizer_of_continuousSMul x) h₁ h₂
    have hstep := h.eulerChar_fixedOrbitSpace_step hG hK (S := (S : Set (OrbitType G)))
      (S' := (S.erase o : Finset (OrbitType G))) hS hS' hx₀ hoS fun x => by
        rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_coe, and_comm]
    rw [hstep, ih (S.erase o) (by rw [Finset.card_erase_of_mem hoS]; omega)
      (fun a ha => hST (Finset.mem_of_mem_erase ha)) hS', Finset.sum_erase_add _ _ hoS]

/-- **The Euler characteristics of the spaces `X^K/NK`** (tom Dieck, Chapter IV, p. 230): for a
compact `G`-ENR `X` of a compact Lie group `G` and a closed subgroup `K`, the Euler characteristic
of `X^K/NK` is the sum over the orbit types `(H)` of `X` of `χ_c(X_(H)/G) |(G/H)^K/NK|`. -/
theorem IsGENR.eulerChar_fixedOrbitSpace (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (h : IsGENR G X) (hK : IsClosed (K : Set G)) :
    eulerChar (FixedOrbitSpace K X) ∅ = ∑ o ∈ (h.finite_range_orbitTypeOf hG).toFinset,
      orbitTypeEulerChar X o * fixedOrbitNumber K o := by
  have hT : ∀ x : X, orbitTypeOf G x ∈ (h.finite_range_orbitTypeOf hG).toFinset := fun x =>
    (Set.Finite.mem_toFinset _).2 (mem_range_self x)
  rw [← h.eulerChar_fixedOrbitSpace_pointsOfTypeIn hG hK _ _ rfl (by simp) fun _ y _ _ => hT y]
  exact eulerChar_eq_of_homeomorph (fixedOrbitSpaceCongr K
    (Y := pointsOfTypeIn ((h.finite_range_orbitTypeOf hG).toFinset : Set (OrbitType G)) X)
    { toFun := fun x => ⟨x, hT x⟩
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_id.subtype_mk _
      continuous_invFun := continuous_subtype_val } fun _ _ => rfl) rfl

end Formula

end TopComb
