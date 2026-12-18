module

public import TopComb.Cech.NerveSurjective
public import TopComb.Cech.SmithNaturality
public import TopComb.Cech.FreeActions
public import TopComb.Cech.Transfer

@[expose] public section

/-!
# Newman's theorem for actions of `ℤ_p`

Bredon, *Introduction to Compact Transformation Groups*, Theorem III.9.2 (pp. 154–155). Let `G`
be cyclic of prime order `p` acting effectively on a paracompact Hausdorff finitistic space `X`,
`A ⊆ X` closed and invariant, and suppose that, with coefficients `M` over `𝔽_p`,
`Ȟⁱ(X, A; M) = 0` for `i > n`, `Ȟⁿ(X, A; M) ≅ ℤ_p`, the restriction of `Ȟⁿ(X, A; M)` to every
proper closed subspace vanishes, and `Hⁿ(K(𝒰), K(𝒰|A); M) → Ȟⁿ(X, A; M)` is onto for an open
covering `𝒰`. Then some orbit lies in no member of `𝒰`.

* `Cech.smithCohomologyFixedInclusion_snd`: the second component of the map `i^*` of (7.5) is
  the restriction `Ȟⁿ(X, A) → Ȟⁿ(X^G, A^G)` to the fixed point set, the map of the inclusion
  `X^G → X` (`Cech.cohomologyMap` of `Subtype.val`).
* `Cech.saturatedCovering`: for an open covering `𝒰` of `X` in whose members the orbits lie, the
  images in `X*` of the saturated open sets `{x | G x ⊆ U}`, `U ∈ 𝒰`, form an open covering
  `𝒱` of `X*` with `π⁻¹𝒱` refining `𝒰` (`Cech.refines_comap_saturatedCovering`).
* `Cech.false_of_forall_orbit_subset`: **Theorem III.9.2**, with coefficients in any
  `𝔽_p`-vector space `M`.

The proof is the book's: by Lemma III.9.1, `π^* : Ȟⁿ(X*, A*) → Ȟⁿ(X, A)` is onto; Theorem 7.9
and the Smith sequence (7.5) give `Ȟⁿ(X^G, A^G) = 0` (here `X^G ≠ X` since the action is
effective); (7.8) makes `σ^*` onto, and the Smith sequence for `ρ = τ` makes the Smith component
of `i^* : Ȟⁿ(X, A) → Ȟⁿ_σ(X, A)` onto. Since `g^* = 1` on `Ȟⁿ(X, A) ≅ ℤ_p`, the composite
`σ^* i^*` vanishes (`Cech.smithCohomologyProjection_inclusion_eq_zero`), so `Ȟⁿ(X, A) = 0`, a
contradiction.
-/

noncomputable section

open Set CategoryTheory Limits AbstractSimplicialComplex PreAbstractSimplicialComplex MulAction
open scoped Pointwise

namespace TopComb.Cech

universe u v

open GCovering

section Restriction

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  {A : Set X} (hA : ∀ g : G, g • A ⊆ A) {p : ℕ} (g : G) (M : ModuleCat.{u} (ZMod p))
  [Finite G] [ContinuousConstSMul G X] [ParacompactSpace X] [T2Space X] (hAc : IsClosed A)

omit [Finite G] [ContinuousConstSMul G X] [ParacompactSpace X] [T2Space X] in
include hA in
/-- **The restriction to the fixed point set on the nerves**: for a `G`-covering `𝒰`, the map
`Hⁿ(K(𝒰), K(𝒰|A)) → Hⁿ(K(𝒰)^G, K(𝒰|A)^G)` of the inclusion of the fixed complex, followed by
the comparison `s^*` of a projection `s = r ∘ q` along `X^G → X` (`q` to the open covering
underlying `𝒰`, `r` back to `𝒰`), is `r^*` followed by `q^*`. -/
@[reassoc]
theorem fixedPointsCohomologyMap_comp_fixedChainComplexMap {𝒰 : GCovering G X}
    {𝒲 : Covering ↥(fixedPoints G X)} {q : 𝒲.Vertex → 𝒰.toCovering.Vertex}
    (hq : IsProjectionAlong Subtype.val 𝒲 𝒰.toCovering q)
    (hp : IsProjectionAlong Subtype.val 𝒲 𝒰 (𝒰.ofToCoveringVertex ∘ q)) (n : ℕ) :
    haveI := 𝒰.isInvariant_subnerve .rel hA
    Smith.cohomologyMap (Smith.fixedChainComplexMap (K := 𝒰.nerve) (L := 𝒰.subnerve .rel A) G
        (ZMod p)) M n ≫ hp.fixedPointsCohomologyMap A M n =
      𝒰.isProjection_ofToCoveringVertex.cohomologyMap .rel A M n ≫
        hq.cohomologyMap .rel (subset_rfl : (Subtype.val ⁻¹' A : Set (fixedPoints G X)) ⊆ _) M
          n := by
  have := 𝒰.isInvariant_subnerve .rel hA
  have ho := 𝒰.isProjection_ofToCoveringVertex
  have e₁ := cohomologyMap_relChainComplexMap_comp hp.fixedMap (hp.fixedMap_mapsTo A)
    (Smith.fixedInclusion 𝒰.nerve G) (Smith.fixedInclusion_mapsTo (L := 𝒰.subnerve .rel A) G)
    hp.simplicialMap (fun _ hs => hp.image_mem_subnerve (k := .rel)
      (subset_rfl : (Subtype.val ⁻¹' A : Set (fixedPoints G X)) ⊆ _) hs)
    (fun _ => rfl) M n
  have e₂ := cohomologyMap_relChainComplexMap_comp hq.simplicialMap
    (fun _ hs => hq.image_mem_subnerve (k := .rel)
      (subset_rfl : (Subtype.val ⁻¹' A : Set (fixedPoints G X)) ⊆ _) hs)
    ho.simplicialMap (fun _ hs => ho.image_mem_nerveRel hs)
    hp.simplicialMap (fun _ hs => hp.image_mem_subnerve (k := .rel)
      (subset_rfl : (Subtype.val ⁻¹' A : Set (fixedPoints G X)) ⊆ _) hs)
    (fun _ => rfl) M n
  exact e₁.trans e₂.symm

/-- **The fixed point component of `i^*` is the restriction to `X^G`** (Bredon, (7.5), p. 143):
the second component of `i^* : Ȟⁿ(X, A; M) → Ȟⁿ_ρ̄(X, A; M) × Ȟⁿ(X^G, A^G; M)` is the map of the
inclusion `(X^G, A^G) → (X, A)`, read through the isomorphism of Theorem III.6.1. -/
theorem smithCohomologyFixedInclusion_snd (j n : ℕ) (x : cohomology G X A M n .rel) :
    ((smithCohomologyFixedInclusion G X hA p g M hAc j n).hom x).2 =
      (cohomologyMap (G := PUnit.{1}) .rel M n
        (continuous_subtype_val : Continuous (Subtype.val : fixedPoints G X → X))
        (fun _ _ => rfl) (subset_rfl : (Subtype.val ⁻¹' A : Set (fixedPoints G X)) ⊆ _)).hom
        ((cohomologyIsoCovering (G := G) .rel A M n).hom x) := by
  obtain ⟨𝒰, y, rfl⟩ := exists_toCohomology_eq x
  have := 𝒰.isInvariant_subnerve .rel hA
  let 𝒲 : Covering ↥(fixedPoints G X) :=
    𝒰.toCovering.comap Subtype.val continuous_subtype_val fun _ _ => rfl
  have hq : IsProjectionAlong Subtype.val 𝒲 𝒰.toCovering
      (comapProjection continuous_subtype_val (fun _ _ => rfl) 𝒰.toCovering) :=
    isProjectionAlong_comapProjection continuous_subtype_val (fun _ _ => rfl) 𝒰.toCovering
  have hp : IsProjectionAlong Subtype.val 𝒲 𝒰
      (𝒰.ofToCoveringVertex ∘ comapProjection continuous_subtype_val (fun _ _ => rfl)
        𝒰.toCovering) := fun W => hq W
  have key : Smith.cohomologyMap (Smith.fixedChainComplexMap (K := 𝒰.nerve)
      (L := 𝒰.subnerve .rel A) G (ZMod p)) M n ≫
        colimit.ι (fixedCohomologyDiagram G X .rel A M n) 𝒰 ≫
          (fixedPointsCohomologyIso A M n hAc).hom =
      toCohomology .rel A M n 𝒰 ≫ (cohomologyIsoCovering (G := G) .rel A M n).hom ≫
        cohomologyMap (G := PUnit.{1}) .rel M n
          (continuous_subtype_val : Continuous (Subtype.val : fixedPoints G X → X))
          (fun _ _ => rfl) (subset_rfl : (Subtype.val ⁻¹' A : Set (fixedPoints G X)) ⊆ _) := by
    refine (congrArg (Smith.cohomologyMap (Smith.fixedChainComplexMap (K := 𝒰.nerve)
      (L := 𝒰.subnerve .rel A) G (ZMod p)) M n ≫ ·)
        (ι_fixedPointsCohomologyIso_hom hAc 𝒰 hp)).trans ?_
    refine (fixedPointsCohomologyMap_comp_fixedChainComplexMap_assoc hA M hq hp n _).trans ?_
    refine Eq.trans ?_ (toCohomology_cohomologyIsoCovering_hom_assoc (G := G) .rel A M n 𝒰 _).symm
    exact congrArg (_ ≫ ·) (toCohomology_comp_cohomologyMap continuous_subtype_val
      (fun _ _ => rfl) hq _).symm
  have hsnd : ((smithCohomologyFixedInclusion G X hA p g M hAc j n).hom
      ((toCohomology .rel A M n 𝒰).hom y)).2 =
      (fixedPointsCohomologyIso A M n hAc).hom.hom
        ((colimit.ι (fixedCohomologyDiagram G X .rel A M n) 𝒰).hom
          ((Smith.cohomologyMap (Smith.fixedChainComplexMap (K := 𝒰.nerve)
            (L := 𝒰.subnerve .rel A) G (ZMod p)) M n).hom y)) := by
    change (fixedPointsCohomologyIso A M n hAc).hom.hom ((smithCohomologyInclusion G X hA .rel p
      g M j n).hom ((toCohomology .rel A M n 𝒰).hom y)).2 = _
    rw [smithCohomologyInclusion_toCohomology]
    rfl
  rw [hsnd]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom key) y

end Restriction

section Orbit

variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] {A : Set X} {R : Type v} [CommRing R]

omit [TopologicalSpace X] [ContinuousConstSMul G X] in
/-- **An invariant set is saturated**: `π⁻¹(π(A)) = A` for the orbit map `π : X → X*`. -/
theorem preimage_image_orbit_eq (hA : ∀ g : G, g • A ⊆ A) :
    Quotient.mk (orbitRel G X) ⁻¹' (Quotient.mk (orbitRel G X) '' A) = A := by
  refine Subset.antisymm (fun x ⟨a, ha, hax⟩ => ?_) (subset_preimage_image _ A)
  obtain ⟨h, hh⟩ := orbitRel_apply.mp (Quotient.exact hax)
  have hx := hA h⁻¹ (smul_mem_smul_set ha)
  rwa [← hh, inv_smul_smul] at hx

omit [TopologicalSpace X] [ContinuousConstSMul G X] in
/-- **The saturated set `{x | G x ⊆ U}`** is saturated. -/
theorem mem_saturated_of_orbitRel {U : Set X} {x y : X} (hx : ∀ g : G, g • x ∈ U)
    (h : Quotient.mk (orbitRel G X) y = Quotient.mk (orbitRel G X) x) :
    ∀ g : G, g • y ∈ U := by
  obtain ⟨k, rfl⟩ := orbitRel_apply.mp (Quotient.exact h)
  intro g
  rw [smul_smul]
  exact hx (g * k)

/-- `{x | G x ⊆ U}` is open for open `U`, `G` finite. -/
theorem isOpen_setOf_forall_smul_mem [Finite G] {U : Set X} (hU : IsOpen U) :
    IsOpen {x : X | ∀ g : G, g • x ∈ U} := by
  rw [ofPred_forall]
  exact isOpen_iInter_of_finite fun g => hU.preimage (continuous_const_smul g)

/-- The image in `X*` of `{x | G x ⊆ U}` is open. -/
theorem isOpen_image_setOf_forall_smul_mem [Finite G] {U : Set X} (hU : IsOpen U) :
    IsOpen (Quotient.mk (orbitRel G X) '' {x : X | ∀ g : G, g • x ∈ U}) := by
  refine isQuotientMap_quotient_mk'.isOpen_preimage.mp ?_
  convert isOpen_setOf_forall_smul_mem (G := G) hU using 1
  refine Subset.antisymm (fun y ⟨x, hx, hxy⟩ => mem_saturated_of_orbitRel hx hxy.symm)
    (subset_preimage_image _ _)

variable [Finite G]

/-- **The covering of the orbit space** (Bredon, proof of Theorem III.9.2, p. 155): for an open
covering `𝒰` of `X` such that each orbit lies in a member of `𝒰`, the images in `X*` of the
saturated open sets `{x | G x ⊆ U}`, `U ∈ 𝒰`. -/
def saturatedCovering (𝒰 : Covering X) (horb : ∀ x : X, ∃ U ∈ 𝒰.sets, orbit G x ⊆ U) :
    Covering (orbitRel.Quotient G X) :=
  GCovering.ofSets
    {V | ∃ U ∈ 𝒰.sets, V = Quotient.mk (orbitRel G X) '' {x : X | ∀ g : G, g • x ∈ U}}
    (fun _ ⟨U, hU, hV⟩ => hV ▸ isOpen_image_setOf_forall_smul_mem (𝒰.isOpen U hU))
    (eq_univ_of_forall fun y => by
      obtain ⟨x, rfl⟩ := Quotient.mk_surjective y
      obtain ⟨U, hU, hxU⟩ := horb x
      exact mem_sUnion.mpr ⟨_, ⟨U, hU, rfl⟩, x, fun g => hxU (mem_orbit x g), rfl⟩)

/-- **`π⁻¹𝒱` refines `𝒰`** for the covering `𝒱` of the orbit space of `Cech.saturatedCovering`
(Bredon, proof of Theorem III.9.2, p. 155). -/
theorem refines_comap_saturatedCovering (𝒰 : Covering X)
    (horb : ∀ x : X, ∃ U ∈ 𝒰.sets, orbit G x ⊆ U) :
    ((saturatedCovering 𝒰 horb).comap (Quotient.mk (orbitRel G X)) continuous_quotient_mk'
      fun _ _ => rfl).Refines 𝒰 := by
  intro W hW
  obtain ⟨⟨V, rfl⟩, -⟩ := mem_comap_sets.mp hW
  obtain ⟨U, hU, hV⟩ := V.mem
  refine ⟨U, hU, fun x hx => ?_⟩
  rw [mem_preimage, hV] at hx
  obtain ⟨x', hx', hxx'⟩ := hx
  simpa using mem_saturated_of_orbitRel hx' hxx'.symm 1

end Orbit

section Newman

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {A : Set X}
  {p : ℕ} [Fact p.Prime] (M : ModuleCat.{u} (ZMod p))

/-- **Theorem III.9.2** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem III.9.2, p. 154). Let `X` be a paracompact Hausdorff finitistic space, `A ⊆ X` closed,
`p` a prime and `M` a vector space over `𝔽_p` (the book's `ℤ_p` is `M = 𝔽_p`). Suppose that
`Ȟⁱ(X, A; M) = 0` for `i > n`, that `Ȟⁿ(X, A; M) ≅ ℤ_p`, that the restriction
`Ȟⁿ(X, A; M) → Ȟⁿ(C, C ∩ A; M)` is `0` for every proper closed subspace `C ⊆ X`, and that
`Hⁿ(K(𝒰), K(𝒰|A); M) → Ȟⁿ(X, A; M)` is onto for an open covering `𝒰` of `X`. Then there is no
effective action of a group `G` of order `p` on `X` leaving `A` invariant such that each orbit is
contained in some member of `𝒰`. -/
theorem false_of_forall_orbit_subset (hX : Finitistic X) (hAc : IsClosed A) {n : ℕ}
    (hvan : ∀ i, n < i → Subsingleton (cohomology PUnit.{1} X A M i))
    (htop : Nonempty (cohomology PUnit.{1} X A M n ≃ₗ[ZMod p] ZMod p))
    (hres : ∀ C : Set X, IsClosed C → C ≠ univ →
      cohomologyMap (G := PUnit.{1}) .rel M n
        (continuous_subtype_val : Continuous (Subtype.val : C → X)) (fun _ _ => rfl)
        (subset_rfl : (Subtype.val ⁻¹' A : Set C) ⊆ _) = 0)
    (𝒰 : Covering X) (h𝒰 : Function.Surjective (toCohomology .rel A M n 𝒰).hom)
    {G : Type*} [Group G] (hG : Nat.card G = p) [MulAction G X] [ContinuousConstSMul G X]
    [FaithfulSMul G X] (hA : ∀ g : G, g • A ⊆ A)
    (horb : ∀ x : X, ∃ U ∈ 𝒰.sets, orbit G x ⊆ U) : False := by
  have hp := (Fact.out : p.Prime)
  have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ hp.ne_zero)
  have : IsCyclic G := isCyclic_of_prime_card hG
  obtain ⟨g, hgen⟩ := IsCyclic.exists_generator (α := G)
  have hg : ∀ h : G, h ∈ Subgroup.zpowers g := hgen
  have hgp : g ^ p = 1 := hG ▸ pow_card_eq_one'
  have hp1 : 1 ≤ p - 1 := Smith.one_le_prime_sub_one p
  obtain ⟨e⟩ := htop
  let E := cohomologyIsoCovering (G := G) .rel A M n
  -- `Ȟⁿ(X, A; M)` has rank one, so `g^* = 1`
  have hrank : Module.rank (ZMod p) (cohomology G X A M n .rel) = 1 := by
    have h := (E.toLinearEquiv.trans e).lift_rank_eq
    rw [Module.rank_self, Cardinal.lift_one] at h
    exact Cardinal.lift_eq_one.mp h
  have htriv := cohomologySmul_eq_id_of_rank_eq_one hA .rel n M hgp hrank
  -- the action is effective, so `X^G ≠ X`
  have hF : fixedPoints G X ≠ univ := by
    intro hF
    have hg1 : g = 1 := FaithfulSMul.eq_of_smul_eq_smul fun x => by
      rw [one_smul]
      exact (hF ▸ mem_univ x : x ∈ fixedPoints G X) g
    have : Nat.card G = 1 := Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun a b => by
        obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg a)
        obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg b)
        rw [hg1, one_zpow, one_zpow]⟩, ⟨1⟩⟩
    exact hp.one_lt.ne' (hG ▸ this)
  have hFc : IsClosed (fixedPoints G X) := TauCeti.isClosed_fixedPoints_of_continuousConstSMul
  -- Theorem 7.9: `Ȟⁿ⁺¹_τ(X, A) = 0`
  have hτ := subsingleton_smithCohomology_of_finitistic hA .rel M hG hg hX
    (N := n + 1) (fun m hm => hvan m hm) (i := 1) le_rfl hp1 (n := n + 1) le_rfl
  -- the Smith sequence for `ρ = τ`: `i^* : Ȟⁿ(X, A) → Ȟⁿ_σ(X, A) × Ȟⁿ(X^G, A^G)` is onto
  have hI : Function.Surjective (smithCohomologyFixedInclusion G X hA p g M hAc (p - 1) n).hom :=
    fun w => (exact_smithCohomologyFixedInclusion_connecting X hA p M hAc hG hg le_rfl hp1 n
      w).mp (Subsingleton.elim _ _)
  -- `Ȟⁿ(X^G, A^G) = 0`, by the assumption on restrictions
  have hfix : Subsingleton (fixedPointsCohomology G X p M A n) := by
    refine ⟨fun a b => ?_⟩
    have h0 : ∀ c : fixedPointsCohomology G X p M A n, c = 0 := fun c => by
      obtain ⟨x, hx⟩ := hI (0, c)
      have h := smithCohomologyFixedInclusion_snd hA g M hAc (p - 1) n x
      rw [hx, hres _ hFc hF] at h
      exact h
    rw [h0 a, h0 b]
  -- Lemma 9.1: `π^* : Ȟⁿ(X*, A*) → Ȟⁿ(X, A)` is onto
  have hπ : Function.Surjective (quotientProjCohomologyMap G A M n).hom :=
    surjective_cohomologyMap_of_refines (R := ZMod p) continuous_quotient_mk'
      Quotient.mk_surjective (preimage_image_orbit_eq hA).symm M n 𝒰 h𝒰
      (saturatedCovering 𝒰 horb) (refines_comap_saturatedCovering 𝒰 horb)
  -- (7.8): `σ^* : Ȟⁿ_σ(X, A) → Ȟⁿ(X, A)` is onto
  have hσ : ∀ z : cohomology G X A M n .rel, ∃ s,
      (smithCohomologyProjection G X hA .rel p g M (p - 1) n).hom s = z := by
    intro z
    obtain ⟨w, hw⟩ := hπ (E.hom.hom z)
    obtain ⟨t, rfl⟩ : ∃ t, (orbitTripleProjection hA M n).hom t = w :=
      (exact_orbitTripleProjection_restriction hA M hAc n w).mp (Subsingleton.elim _ _)
    refine ⟨(smithSigmaOrbitCohomologyIso hA M hG hg n).inv.hom t, ?_⟩
    have e₁ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (orbitTripleProjection_comp_orbitProjectionCohomology hA M hG hg n)) t
    have e₂ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (orbitProjectionCohomology_comp_cohomologyIsoCovering_hom (G := G) (A := A) M n))
      ((orbitTripleProjection hA M n).hom t)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e₁ e₂
    rw [← e₁]
    apply E.toLinearEquiv.injective
    change E.hom.hom _ = E.hom.hom z
    rw [e₂, hw]
  -- `σ^* i^* = ∑ g^* = 0`, so `Ȟⁿ(X, A) = 0`
  have hzero : ∀ z : cohomology G X A M n .rel, z = 0 := by
    intro z
    obtain ⟨s, rfl⟩ := hσ z
    obtain ⟨x, hx⟩ := hI (s, 0)
    have h := smithCohomologyProjection_inclusion_eq_zero hA .rel g M n htriv hp1 x
    have hs : ((smithCohomologyInclusion G X hA .rel p g M (p - 1) n).hom x).1 = s :=
      congrArg Prod.fst hx
    rwa [hs] at h
  have h1 := congrArg (fun z => e (E.hom.hom z)) (hzero (E.inv.hom (e.symm 1)))
  simp only [map_zero] at h1
  rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply, LinearEquiv.apply_symm_apply]
    at h1
  exact one_ne_zero h1

end Newman

end TopComb.Cech
