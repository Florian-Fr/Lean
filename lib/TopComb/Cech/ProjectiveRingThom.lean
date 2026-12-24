module

public import TopComb.Cech.ProjectiveRingGysin
public import TopComb.Cech.QuaternionGysinUnit
public import TopComb.Cech.Transfer
public import TopComb.LieGroups.Finiteness.QuotientLieGroup

/-!
# Thom classes of the circle and of quotients of a group by a finite normal subgroup

The Gysin sequences of `TopComb.Cech.ProjectiveRingGysin` hold for the groups `G` with a Thom class
of the pair (cone over `G`, `G`) (`Cech.EvenThom.IsThomGroup`), such as the unit quaternions.

* `Cech.EvenThom.exists_isThomGroup_circle`: the circle, of degree `2`, over every coefficient
  ring.
* `Cech.bijective_cohomologyMap_of_quotient`: let a finite group `N` act on a paracompact Hausdorff
  space `X` by maps homotopic to the identity through maps of the pair `(X, A)`. If `|N|` is a unit
  of the coefficient ring, a quotient map `q : X → Y` with the orbits of `N` as fibres induces
  isomorphisms `Ȟⁿ(Y, B) ≅ Ȟⁿ(X, q⁻¹B)` (the transfer, Bredon, *Introduction to Compact
  Transformation Groups*, Theorem III.7.2, p. 119).
* `Cech.EvenThom.exists_isThomGroup_quotient`: if `G` is path connected and has a Thom class of
  degree `d` over a ring in which `|N|` is a unit, for a finite normal subgroup `N`, then so does
  `G/N`. With `G = S³` and `N = {±1}` this gives the rotation group `SO(3)` over `ℚ`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TauCeti TauCeti.MappingCylinder Pointwise

namespace TopComb.Cech

universe u v

section Quotient

variable {N : Type*} [Group N] [Finite N] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction N X] [ContinuousConstSMul N X] [ParacompactSpace X] [T2Space X] {R : Type v}
  [CommRing R] (M : ModuleCat.{max u v} R)

/-- **The transfer for actions homotopic to the identity.** Let `q : X → Y` be a quotient map whose
fibres are the orbits of a finite group `N`, and let `B ⊆ Y`. If every `x ↦ g x`, `g ∈ N`, induces
the identity on `Ȟⁿ(X, q⁻¹B; M)` and `|N|` is a unit of the coefficient ring, then
`q^* : Ȟⁿ(Y, B; M) → Ȟⁿ(X, q⁻¹B; M)` is bijective. -/
theorem bijective_cohomologyMap_of_quotient (hN : IsUnit (Nat.card N : R)) {q : X → Y}
    (hq : IsQuotientMap q) (hfib : ∀ x x', q x = q x' ↔ x ∈ orbit N x') {B : Set Y} (n : ℕ)
    (hA : ∀ g : N, g • (q ⁻¹' B) ⊆ q ⁻¹' B)
    (hid : ∀ (g : N) a, (smulCohomologyMap M n hA g).hom a = a) :
    Function.Bijective (cohomologyMap .rel M n hq.continuous (punit_equivariant _)
      (subset_rfl : q ⁻¹' B ⊆ _)).hom := by
  classical
  have := Fintype.ofFinite N
  rw [Nat.card_eq_fintype_card] at hN
  -- the homeomorphism of `X/N` with `Y`
  let f : orbitRel.Quotient N X → Y :=
    Quotient.lift q fun x x' h => (hfib x x').2 (orbitRel_apply.1 h)
  have hfc : Continuous f := hq.continuous.quotient_lift _
  have hfi : Function.Injective f := by
    rintro ⟨x⟩ ⟨x'⟩ h
    exact Quotient.sound (orbitRel_apply.2 ((hfib x x').1 h))
  have hfs : Function.Surjective f := fun y => by
    obtain ⟨x, rfl⟩ := hq.surjective y
    exact ⟨Quotient.mk _ x, rfl⟩
  have hfq : IsQuotientMap f := IsQuotientMap.of_comp continuous_quotient_mk' hfc hq
  let e : orbitRel.Quotient N X ≃ₜ Y :=
    (isHomeomorph_iff_isQuotientMap_injective.2 ⟨hfq, hfi⟩).homeomorph
  have hB : e ⁻¹' B = Quotient.mk (orbitRel N X) '' (q ⁻¹' B) := by
    ext z
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective z
    refine ⟨fun h => ⟨x, h, rfl⟩, ?_⟩
    rintro ⟨x', hx', h⟩
    rw [← h]
    exact hx'
  have h₁ := (cohomologyIsoOfHomeomorph .rel M n e hB).toLinearEquiv.bijective
  have h₂ : Function.Bijective (quotientProjCohomologyMap N (q ⁻¹' B) M n).hom := by
    have h := bijective_quotientProjCohomologyMap_invariants (M := M) (n := n) hA hN
    refine ⟨fun a b hab => h.1 (Subtype.ext hab), fun y => ?_⟩
    obtain ⟨a, ha⟩ := h.2 ⟨y, (mem_cohomologyRep_invariants_iff M n hA y).2 fun g => hid g y⟩
    exact ⟨a, congrArg Subtype.val ha⟩
  convert h₂.comp h₁ using 1
  funext a
  exact (cohomologyMap_cohomologyMap_apply M n continuous_quotient_mk' e.continuous hq.continuous
    (fun _ => rfl) (subset_preimage_image _ _) hB.ge subset_rfl a).symm

end Quotient

namespace EvenThom

section Descend

variable {R : Type v} [CommRing R] {D D₁ : Type} [TopologicalSpace D] [TopologicalSpace D₁]
  {S₀ : Set D} {S₁ : Set D₁} {d : ℕ}
  {V : cohomology PUnit.{1} (PUnit.{u + 1} × D) (Prod.snd ⁻¹' S₀) (Smith.fieldCoeff.{v, u} R) d}

/-- **Thom classes of the fibre along a cohomology isomorphism.** Let `φ : (D, S₀) → (D₁, S₁)` be a
map of pairs with `φ⁻¹ S₁ = S₀` such that `(id × φ)^*` is bijective on the cohomology of the pairs
`(C × D₁, C × S₁ ∪ K × D₁)`. If `(D, S₀)` has a Thom class, then so does `(D₁, S₁)`. -/
theorem IsThomFibre.exists_of_bijective (h : IsThomFibre V) {φ : D → D₁} (hφ : Continuous φ)
    (hS : φ ⁻¹' S₁ = S₀)
    (hbij : ∀ (C : Type u) [TopologicalSpace C] [ParacompactSpace C] [T2Space C] (K : Set C),
      IsClosed K → ∀ (M : ModuleCat.{max u v} R) (n : ℕ) (B : Set (C × D₁)) (A : Set (C × D))
        (hA : A ⊆ Prod.map id φ ⁻¹' B), B = Prod.snd ⁻¹' S₁ ∪ Prod.fst ⁻¹' K →
          A = Prod.snd ⁻¹' S₀ ∪ Prod.fst ⁻¹' K →
          Function.Bijective (cohomologyMap .rel M n (continuous_id.prodMap hφ)
            (punit_equivariant _) hA).hom) :
    ∃ V₁ : cohomology PUnit.{1} (PUnit.{u + 1} × D₁) (Prod.snd ⁻¹' S₁)
      (Smith.fieldCoeff.{v, u} R) d, IsThomFibre V₁ := by
  obtain ⟨V₁, hV₁⟩ := (hbij PUnit.{u + 1} ∅ isClosed_empty (Smith.fieldCoeff.{v, u} R) d
    (Prod.snd ⁻¹' S₁) (Prod.snd ⁻¹' S₀) (snd_preimage_subset hS.ge)
    (by rw [preimage_empty, union_empty]) (by rw [preimage_empty, union_empty])).2 V
  refine ⟨V₁, fun C _ _ _ K hK => ?_⟩
  -- the pullback of the product class
  have hu : (cohomologyMap .rel _ d (continuous_id.prodMap hφ) (punit_equivariant _)
      (snd_preimage_subset hS.ge)).hom (prodClass V₁ C) = prodClass V C := by
    refine (cohomologyMap_cohomologyMap_apply _ d (continuous_id.prodMap hφ)
      (continuous_pointMap C D₁) ((continuous_pointMap C D₁).comp (continuous_id.prodMap hφ))
      (fun _ => rfl) _ subset_rfl (snd_preimage_subset hS.ge) V₁).trans ?_
    rw [← hV₁]
    exact (cohomologyMap_cohomologyMap_apply _ d (continuous_pointMap C D)
      (continuous_id.prodMap hφ) _ (fun _ => rfl) _ _ _ V₁).symm
  have hAB : (Prod.snd ⁻¹' S₀ ∪ Prod.fst ⁻¹' K : Set (C × D)) ⊆
      Prod.map id φ ⁻¹' (Prod.snd ⁻¹' S₁ ∪ Prod.fst ⁻¹' K) := by
    rw [preimage_union]
    exact union_subset_union (snd_preimage_subset hS.ge) subset_rfl
  intro M
  have hb := fun n => hbij C K hK M n _ _ hAB rfl rfl
  have hT := h C K hK M
  refine ⟨fun i => ?_, fun j hj => ?_⟩
  · refine (Function.Bijective.of_comp_iff' (hb (d + i)) _).1 ?_
    convert hT.1 i using 1
    funext a
    refine (cohomologyMap_cup (continuous_id.prodMap hφ) (punit_equivariant _)
      (Smith.smulPairing R M) subset_rfl
      (subset_rfl : Prod.snd ⁻¹' S₀ ∪ Prod.fst ⁻¹' K ⊆ Prod.snd ⁻¹' S₀ ∪ Prod.fst ⁻¹' K)
      (snd_preimage_subset hS.ge) (subset_rfl : Prod.fst ⁻¹' K ⊆ _) hAB
      (Eq.refl (d + i)) (prodClass V₁ C) _).trans ?_
    rw [hu, thomMap_apply]
    congr 1
    exact cohomologyMap_cohomologyMap_apply M i (continuous_id.prodMap hφ) continuous_fst
      continuous_fst (fun _ => rfl) _ _ _ a
  · have := hT.2 j hj
    exact (hb j).1.subsingleton

end Descend

section Cone

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] (N : Subgroup G) [N.Normal]

/-- **The map of cones** `[t, g] ↦ [t, g N]` over `G → G/N`. -/
def coneQuotient : C(OrbitCyl G G, OrbitCyl (G ⧸ N) (G ⧸ N)) :=
  TopComb.MappingCylinder.cylMap ⟨fun g => (g : G ⧸ N), QuotientGroup.continuous_mk⟩
    ⟨fun _ => orbitMk (G ⧸ N) (G ⧸ N) 1, continuous_const⟩ fun g =>
      Quotient.sound (orbitRel_apply.2 ⟨(g : G ⧸ N), mul_one _⟩)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] in
theorem coneQuotient_mkCyl (q : unitInterval × G) : coneQuotient N (mkCyl (orbitMk G G) q) =
    mkCyl (orbitMk (G ⧸ N) (G ⧸ N)) (q.1, (q.2 : G ⧸ N)) :=
  TopComb.MappingCylinder.cylMap_mkCyl _ _ _ q

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] in
theorem coneQuotient_preimage : coneQuotient N ⁻¹' orbitCylBottom (G ⧸ N) (G ⧸ N) =
    orbitCylBottom G G := by
  ext z
  obtain ⟨q, rfl⟩ := exists_mkCyl_eq z
  rw [mem_preimage, coneQuotient_mkCyl, orbitCylBottom, orbitCylBottom, mkCyl_mem_range_incl_iff,
    mkCyl_mem_range_incl_iff]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] in
theorem surjective_coneQuotient : Function.Surjective (coneQuotient N) := by
  intro z
  obtain ⟨⟨t, y⟩, rfl⟩ := exists_mkCyl_eq z
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
  exact ⟨mkCyl (orbitMk G G) (t, g), coneQuotient_mkCyl N (t, g)⟩

omit [CompactSpace G] [T2Space G] in
/-- The fibres of the map of cones are the orbits of `N` under right translation. -/
theorem coneQuotient_eq_iff (z z' : OrbitCyl G G) :
    coneQuotient N z = coneQuotient N z' ↔ ∃ n ∈ N, coneMap n z' = z := by
  obtain ⟨⟨t, g⟩, rfl⟩ := exists_mkCyl_eq z
  obtain ⟨⟨t', g'⟩, rfl⟩ := exists_mkCyl_eq z'
  rw [coneQuotient_mkCyl, coneQuotient_mkCyl]
  constructor
  · intro h
    rcases mkCyl_eq_mkCyl_iff.1 h with ⟨rfl, hg⟩ | ⟨rfl, rfl, -⟩
    · refine ⟨g'⁻¹ * g, QuotientGroup.eq.1 hg.symm, ?_⟩
      rw [coneMap_mkCyl, smul_eq_mul, mul_inv_cancel_left]
    · refine ⟨1, N.one_mem, ?_⟩
      rw [coneMap_one, mkCyl_one, mkCyl_one]
      exact congrArg (mkBase (orbitMk G G)) (Quotient.sound
        (orbitRel_apply.2 (mem_orbit_iff.2 ⟨g' * g⁻¹, by rw [smul_eq_mul, inv_mul_cancel_right]⟩)))
  · rintro ⟨n, hn, h⟩
    rw [← coneQuotient_mkCyl N (t, g), ← h, coneMap_mkCyl, coneQuotient_mkCyl]
    refine congrArg (fun y => mkCyl (orbitMk (G ⧸ N) (G ⧸ N)) (t', y)) ?_
    refine QuotientGroup.eq.2 ?_
    change (g' * n)⁻¹ * g' ∈ N
    rw [mul_inv_rev, inv_mul_cancel_right]
    exact N.inv_mem hn

variable [PathConnectedSpace G] {R : Type v} [CommRing R] {d : ℕ}
  {V : cohomology PUnit.{1} (PUnit.{u + 1} × OrbitCyl G G)
    (Prod.snd ⁻¹' orbitCylBottom G G) (Smith.fieldCoeff.{v, u} R) d}

/-- **Thom classes of quotient groups.** Let `N` be a finite normal subgroup of a path connected
compact group `G` whose order is a unit of the coefficient ring. If `G` has a Thom class of degree
`d`, then so does `G/N`. -/
theorem exists_isThomGroup_quotient [Finite N] (hN : IsUnit (Nat.card N : R))
    (hT : IsThomGroup G V) :
    ∃ V₁ : cohomology PUnit.{1} (PUnit.{u + 1} × OrbitCyl (G ⧸ N) (G ⧸ N))
      (Prod.snd ⁻¹' orbitCylBottom (G ⧸ N) (G ⧸ N)) (Smith.fieldCoeff.{v, u} R) d,
      IsThomGroup (G ⧸ N) V₁ := by
  have hNc : IsClosed (N : Set G) := (N : Set G).toFinite.isClosed
  have : IsClosed (N : Set G) := hNc
  have : T2Space (G ⧸ N) := inferInstance
  obtain ⟨V₁, hV₁⟩ := hT.isThomFibre.exists_of_bijective (coneQuotient N).continuous
    (coneQuotient_preimage N) fun C _ _ _ K hK M n B A hA hB hAe => by
      -- right translations of the cone
      let _ : MulAction N (C × OrbitCyl G G) :=
        { smul := fun g x => (x.1, coneMap ((g⁻¹ : N) : G) x.2)
          one_smul := fun x => Prod.ext rfl (by
            change coneMap (((1 : N)⁻¹ : N) : G) x.2 = x.2
            rw [inv_one, Subgroup.coe_one, coneMap_one])
          mul_smul := fun g h x => Prod.ext rfl (by
            change coneMap (((g * h)⁻¹ : N) : G) x.2 =
              coneMap ((g⁻¹ : N) : G) (coneMap ((h⁻¹ : N) : G) x.2)
            rw [← coneMap_smul, mul_inv_rev, Subgroup.coe_mul, smul_eq_mul]) }
      have hsm : ∀ (g : N) (x : C × OrbitCyl G G),
          g • x = (x.1, coneMap ((g⁻¹ : N) : G) x.2) := fun _ _ => rfl
      have : ContinuousConstSMul N (C × OrbitCyl G G) :=
        ⟨fun g => continuous_id.prodMap (coneMap ((g⁻¹ : N) : G)).continuous⟩
      have hAB : A = Prod.map id (coneQuotient N) ⁻¹' B := by
        rw [hB, hAe, preimage_union, ← coneQuotient_preimage N]
        rfl
      subst hAB
      have hinv : ∀ (g : G) (x : C × OrbitCyl G G), x ∈ Prod.map id (coneQuotient N) ⁻¹' B →
          (x.1, coneMap g x.2) ∈ Prod.map id (coneQuotient N) ⁻¹' B := by
        rw [hAe]
        rintro g x (hx | hx)
        · exact Or.inl ((coneMap_mem_bottom g x.2).2 hx)
        · exact Or.inr hx
      have hqs : Function.Surjective (Prod.map (id : C → C) (coneQuotient N)) :=
        Function.surjective_id.prodMap (surjective_coneQuotient N)
      have hqc : Continuous (Prod.map (id : C → C) (coneQuotient N)) :=
        continuous_id.prodMap (coneQuotient N).continuous
      have hq : IsQuotientMap (Prod.map (id : C → C) (coneQuotient N)) :=
        ((isProperMap_id (X := C)).prodMap
          (coneQuotient N).continuous.isProperMap).isClosedMap.isQuotientMap hqc hqs
      have hA' : ∀ g : N, g • (Prod.map (id : C → C) (coneQuotient N) ⁻¹' B) ⊆
          Prod.map id (coneQuotient N) ⁻¹' B := by
        rintro g _ ⟨x, hx, rfl⟩
        exact hinv _ x hx
      refine bijective_cohomologyMap_of_quotient M hN hq (fun x x' => ?_) n hA' fun g a => ?_
      · rw [mem_orbit_iff]
        constructor
        · intro h
          obtain ⟨m, hm, h'⟩ := (coneQuotient_eq_iff N x.2 x'.2).1 (congrArg Prod.snd h)
          refine ⟨⟨m, hm⟩⁻¹, ?_⟩
          rw [hsm, inv_inv]
          exact Prod.ext (congrArg Prod.fst h).symm h'
        · rintro ⟨g, rfl⟩
          exact Prod.ext rfl ((coneQuotient_eq_iff N _ _).2 ⟨_, (g⁻¹).2, rfl⟩)
      · -- the translation by `g` is homotopic to the identity
        let γ : Path (1 : G) ((g⁻¹ : N) : G) := PathConnectedSpace.somePath 1 _
        let f₀ : C(C × OrbitCyl G G, C × OrbitCyl G G) := ContinuousMap.id _
        let f₁ : C(C × OrbitCyl G G, C × OrbitCyl G G) := ⟨fun x => g • x, continuous_const_smul g⟩
        let H : f₀.Homotopy f₁ :=
          { toFun := fun q => (q.2.1, coneMap (γ q.1) q.2.2)
            continuous_toFun := (continuous_fst.comp continuous_snd).prodMk
              (continuous_coneMap.comp ((γ.continuous.comp continuous_fst).prodMk
                (continuous_snd.comp continuous_snd)))
            map_zero_left := fun q => Prod.ext rfl (by
              change coneMap (γ 0) q.2 = q.2
              rw [γ.source, coneMap_one])
            map_one_left := fun q => Prod.ext rfl (by
              change coneMap (γ 1) q.2 = coneMap ((g⁻¹ : N) : G) q.2
              rw [γ.target]) }
        have e := cohomologyMap_eq_of_homotopy .rel M n H
          (A := Prod.map id (coneQuotient N) ⁻¹' B) (B := Prod.map id (coneQuotient N) ⁻¹' B)
          (fun t x hx => hinv (γ t) x hx) (fun _ hx => hx) (subset_preimage_smul hA' g)
        have e' := cohomologyMap_eq_id .rel M n continuous_id (punit_equivariant _) rfl
          (A := Prod.map (id : C → C) (coneQuotient N) ⁻¹' B) subset_rfl
        exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (e.symm.trans e')) a
  exact ⟨V₁, isFiniteDimRealLieGroup_quotient hT.isLie hNc, hV₁, hT.even, hT.pos⟩

end Cone

section Circle

variable (R : Type v) [CommRing R]

/-- **The circle has a Thom class** of degree `2`: the cone over `S¹` is the disk. -/
theorem exists_isThomGroup_circle :
    ∃ V : cohomology PUnit.{1} (PUnit.{u + 1} × OrbitCyl Circle Circle)
      (Prod.snd ⁻¹' orbitCylBottom Circle Circle) (Smith.fieldCoeff.{v, u} R) 2,
      IsThomGroup Circle V := by
  obtain ⟨V, hV⟩ := exists_isThomFibre_disk.{u, v} R
  let ι : Circle ≃ₜ Metric.sphere (0 : ℂ) 1 := Homeomorph.refl _
  exact ⟨_, TopologicalGroup.isFiniteDimRealLieGroup_circle,
    hV.of_homeomorph (coneHomeomorph ι) (coneHomeomorph_preimage ι), by decide, by norm_num⟩

end Circle

end EvenThom

end TopComb.Cech
