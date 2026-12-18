module

public import TopComb.Cech.FixedSetOrientation
public import TopComb.Cech.ClosedSubspace
public import TopComb.Cech.TopDegreeBalls
public import TopComb.Cech.FreeActions

@[expose] public section

/-!
# Fixed sets of maps of prime period are homologous to zero

Bredon, *Introduction to Compact Transformation Groups*, Theorem IV.2.2 (p. 177). For a cyclic
group `G` of prime order `p` acting nontrivially with linear fixed cells on a compact, connected,
`ℤ_p`-orientable `n`-manifold `M`, `Cech.exists_fixedPoints_homologous_zero` gives, for each `r`,
classes `λ_x ∈ Ȟʳ(M^G; ℤ_p)` attached to the components `F_x` of `M^G` of dimension `r`, nonzero
on `F_x` and zero on the other components, such that `∑ a_x λ_x` in the image of
`Ȟʳ(M*; ℤ_p)` forces `∑ a_x = 0`. The proof takes an invariant `n`-cell `U` at a fixed point and
the pair `(M, M − U)`: the map `θ` of `Cech.FixedSetSmith` sends `λ_x` to a fixed generator of the
top Smith group `≅ ℤ_p`, and kills the image of `Ȟʳ(M*; ℤ_p)` by the diagram III.(7.8).

Auxiliary results: a class vanishes if it vanishes on a clopen set and on its complement
(`Cech.eq_zero_of_cohomologyRestriction_eq_zero`); `Ȟⁿ(M, M − U; R) → Ȟⁿ(M; R)` is injective
for an open `n`-cell `U` of a compact orientable `M`
(`Cech.injective_restrictMap_compl_of_isOrientable`); the
components of `M^G` have dimension `< n`
(`Cech.exists_lt_isLocallyEuclidean_connectedComponent`).
-/

noncomputable section

open Set Topology CategoryTheory MulAction
open scoped OnePoint Pointwise

namespace TopComb.Cech

universe u v

section Clopen

variable {Y : Type u} [TopologicalSpace Y] [ParacompactSpace Y] [T2Space Y] {R : Type v}
  [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **Classes on a clopen decomposition**: a class of `Ȟⁿ(Y; M)` whose restrictions to a clopen
set `C` and to its complement vanish is zero (the exact sequence of the pair `(Y, Y − C)` and
the excision `Ȟⁿ(Y, Y − C; M) ≅ Ȟⁿ(C; M)`). -/
theorem eq_zero_of_cohomologyRestriction_eq_zero {C : Set Y} (hC : IsClopen C)
    {x : cohomology PUnit.{1} Y ∅ M n} (h₁ : (cohomologyRestriction C M n).hom x = 0)
    (h₂ : (cohomologyRestriction Cᶜ M n).hom x = 0) : x = 0 := by
  obtain ⟨z, rfl⟩ := (exact_closedPair₁ Cᶜ M n hC.isOpen.isClosed_compl x).1 h₂
  have hι : IsClosedEmbedding (Subtype.val : C → Y) := hC.isClosed.isClosedEmbedding_subtypeVal
  have hS : (Subtype.val : C → Y) ⁻¹' Cᶜ = ∅ := by
    ext z
    simp
  have hb := bijective_cohomologyMap_of_isClosedEmbedding M n hι hC.isOpen.isClosed_compl
    (by rw [Subtype.range_coe, union_compl_self]) hS
  have hz : (cohomologyMap .rel M n hι.continuous (punit_equivariant _) hS.ge).hom z = 0 :=
    (cohomologyMap_restrictMap_apply M n continuous_subtype_val (empty_subset _) _ hS.ge
      z).symm.trans h₁
  rw [hb.1 (hz.trans (map_zero _).symm), map_zero]

omit [ParacompactSpace Y] [T2Space Y] in
/-- **Restrictions away from the support**: if `x ∈ Ȟⁿ(Y; M)` is the image of a class of
`Ȟⁿ(Y, B; M)`, then its restriction to every set `T ⊆ B` vanishes. -/
theorem cohomologyRestriction_restrictMap_eq_zero {B T : Set Y} (hT : T ⊆ B)
    (x : cohomology PUnit.{1} Y B M n) :
    (cohomologyRestriction T M n).hom ((restrictMap M n (empty_subset B)).hom x) = 0 := by
  have hTB : (univ : Set T) ⊆ Subtype.val ⁻¹' B := fun t _ => hT t.2
  rw [cohomologyMap_restrictMap_apply M n continuous_subtype_val (empty_subset B) _
    ((empty_subset _).trans hTB), ← restrictMap_cohomologyMap_apply M n continuous_subtype_val
      (empty_subset _) hTB]
  have : Subsingleton (cohomology PUnit.{1} T univ M n) :=
    subsingleton_cohomology_of_eq_univ rfl .rel M n
  rw [Subsingleton.elim ((cohomologyMap .rel M n continuous_subtype_val _ hTB).hom x) 0, map_zero]

end Clopen

section Compact

variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] {R : Type v}
  [CommRing R] (M : ModuleCat.{max u v} R) (i : ℕ)

omit [TopologicalSpace X] [CompactSpace X] [T2Space X] in
theorem coe_preimage_onePointCompl (U : Set X) :
    ((↑) : X → OnePoint X) ⁻¹' onePointCompl U = Uᶜ := by
  ext x
  exact coe_mem_onePointCompl

/-- **Compactly supported cohomology of an open subset of a compact space**: for an open set `U`
of a compact Hausdorff space `X`, the restriction `Ȟⁱ(X⁺, X⁺ − U; M) → Ȟⁱ(X, X − U; M)` along
`X → X⁺` is bijective (`∞` is isolated; closed excision). -/
theorem bijective_cohomologyMap_coe_onePointCompl {U : Set X} (hU : IsOpen U) :
    Function.Bijective (cohomologyMap .rel M i OnePoint.continuous_coe (punit_equivariant _)
      (coe_preimage_onePointCompl U).ge).hom := by
  have hι : IsClosedEmbedding ((↑) : X → OnePoint X) :=
    ⟨OnePoint.isOpenEmbedding_coe.isEmbedding, (isCompact_range OnePoint.continuous_coe).isClosed⟩
  refine bijective_cohomologyMap_of_isClosedEmbedding M i hι (isClosed_onePointCompl hU) ?_
    (coe_preimage_onePointCompl U)
  refine eq_univ_of_forall fun z => ?_
  induction z using OnePoint.rec with
  | infty => exact Or.inr (infty_mem_onePointCompl U)
  | coe x => exact Or.inl ⟨x, rfl⟩

/-- **The top class of a compact orientable space comes from every cell**: for an open `n`-cell
`U` of a compact Hausdorff, second countable space `X` that is locally Euclidean of dimension `n`
and has an `R`-orientation, `Ȟⁿ(X, X − U; R) → Ȟⁿ(X; R)` is injective. -/
theorem injective_restrictMap_compl_of_isOrientable [SecondCountableTopology X] {n : ℕ}
    (hX : IsLocallyEuclidean n X) (ho : IsOrientable R n X) {U : Set X} (hU : IsOpenCell n U) :
    Function.Injective (restrictMap (Smith.fieldCoeff.{v, u} R) n (empty_subset Uᶜ)).hom := by
  set 𝔽 := Smith.fieldCoeff.{v, u} R
  obtain ⟨ε, hε⟩ := ho
  have hinj := hε.injective_toInftyMap hX hU
  have hb := bijective_cohomologyMap_coe_onePointCompl 𝔽 n hU.isOpen
  have hb₀ := bijective_cohomologyMap_coe_onePoint (X := X) 𝔽 n
  have key : ∀ a : compactCohomology X U 𝔽 n,
      (restrictMap 𝔽 n (empty_subset Uᶜ)).hom ((cohomologyMap .rel 𝔽 n OnePoint.continuous_coe
        (punit_equivariant _) (coe_preimage_onePointCompl U).ge).hom a) =
      (cohomologyMap .rel 𝔽 n OnePoint.continuous_coe (punit_equivariant _)
        (empty_subset _)).hom ((toInftyMap 𝔽 n U).hom a) := fun a =>
    (restrictMap_cohomologyMap_apply 𝔽 n OnePoint.continuous_coe _ _ (empty_subset _) a).trans
      (cohomologyMap_restrictMap_apply 𝔽 n OnePoint.continuous_coe _ _ _ a).symm
  intro a b hab
  obtain ⟨a, rfl⟩ := hb.2 a
  obtain ⟨b, rfl⟩ := hb.2 b
  rw [key, key] at hab
  exact congrArg _ (hinj (hb₀.1 hab))

end Compact

section OrbitRestriction

variable {G : Type*} [Group G] [Finite G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] [ParacompactSpace X] [T2Space X] {A : Set X}
  (hA : ∀ c : G, c • A ⊆ A) (hAc : IsClosed A) {p : ℕ} [Fact p.Prime]
  (M : ModuleCat.{u} (ZMod p))

/-- **The restriction of (7.8) is the map of the inclusion** `X^G → X*` (Bredon, (7.8),
p. 143): `r^* : Ȟⁿ(X*, A*; M) → Ȟⁿ(X^G, A^G; M)` is the map of `x ↦ π(x)` on `X^G`. -/
theorem orbitTripleRestriction_apply (n : ℕ)
    (x : cohomology PUnit.{1} (orbitRel.Quotient G X) (Quotient.mk (orbitRel G X) '' A) M n) :
    (orbitTripleRestriction hA M hAc n).hom x =
      (cohomologyMap (G := PUnit.{1}) .rel M n
        (continuous_quotient_mk'.comp continuous_subtype_val :
          Continuous fun z : fixedPoints G X => Quotient.mk (orbitRel G X) (z : X))
        (fun _ _ => rfl) (show Subtype.val ⁻¹' A ⊆ _ ⁻¹' (Quotient.mk (orbitRel G X) '' A) from
          fun (z : fixedPoints G X) (hz : (z : X) ∈ A) =>
            mem_image_of_mem (Quotient.mk (orbitRel G X)) hz)).hom x := by
  have e := congrArg (fun f => (f.hom x).2)
    (orbitTripleRestriction_comp_smithFixedInr (g := (1 : G)) hA M hAc n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e
  refine e.trans ?_
  have h₂ := congrArg (fun f => f.hom x)
    (orbitProjectionCohomology_comp_cohomologyIsoCovering_hom (G := G) (A := A) M n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h₂
  rw [smithCohomologyFixedInclusion_snd hA (1 : G) M hAc _ n, h₂]
  exact cohomologyMap_cohomologyMap_apply M n continuous_subtype_val continuous_quotient_mk' _
    (fun _ => rfl) _ _ _ x

end OrbitRestriction

section Homologous

variable {G : Type*} [Group G] [Finite G] {M : Type u} [TopologicalSpace M] [CompactSpace M]
  [T2Space M] [SecondCountableTopology M] [MulAction G M] [ContinuousConstSMul G M]

omit [Finite G] [CompactSpace M] [SecondCountableTopology M] in
/-- **The components of the fixed set have smaller dimension** than a connected manifold `M` on
which `G` acts nontrivially with linear fixed cells: every point of `M^G` has a neighborhood in
`M^G` that is an open `k`-cell, `k < n`, and its component in `M^G` is locally Euclidean of
dimension `k`. -/
theorem exists_lt_isLocallyEuclidean_connectedComponent [PreconnectedSpace M]
    (hY : HasLinearFixedCells G M) {n : ℕ} (hM : IsLocallyEuclidean n M)
    (hnt : fixedPoints G M ≠ univ) (x : fixedPoints G M) :
    ∃ k < n, IsLocallyEuclideanAt x k ∧ IsLocallyEuclidean k (connectedComponent x) := by
  have hcells : ∀ z : fixedPoints G M, ∃ k V, IsOpenCell k V ∧ z ∈ V := fun z => by
    obtain ⟨U, m, r, -, hzU, -, -, ho, ⟨f⟩, -⟩ := hY.exists_cell z.2
    exact ⟨r, _, ⟨ho, ⟨f⟩⟩, hzU⟩
  obtain ⟨U, m, r, hUo, hxU, -, ⟨eU⟩, hU'o, ⟨eU'⟩, hrm, -⟩ := hY.exists_cell x.2
  have hU'c : IsOpenCell r (Subtype.val ⁻¹' U : Set (fixedPoints G M)) := ⟨hU'o, ⟨eU'⟩⟩
  have hmn : m = n := IsLocallyEuclideanAt.eq
    ((show IsOpenCell m U from ⟨hUo, ⟨eU⟩⟩).isLocallyEuclideanAt hxU)
    (isLocallyEuclidean_iff.1 hM x)
  obtain ⟨-, hFe⟩ := isLocallyEuclidean_connectedComponent hcells hU'c
    (show x ∈ (Subtype.val ⁻¹' U : Set (fixedPoints G M)) from hxU)
  refine ⟨r, lt_of_le_of_ne (hmn ▸ hrm) fun hrn => hnt ?_, hU'c.isLocallyEuclideanAt hxU, hFe⟩
  subst hrn
  have h := range_connectedComponent_fixedPoints hY isClopen_univ isPreconnected_univ
    (hM.homeomorph (Homeomorph.Set.univ M).symm) x (mem_univ _) hFe
  refine eq_univ_of_forall fun y => ?_
  obtain ⟨z, hz⟩ := h.ge (mem_univ y)
  exact hz ▸ z.1.2

variable {p : ℕ} [Fact p.Prime] {g : G}

/-- **Theorem IV.2.2** (Bredon, *Introduction to Compact Transformation Groups*, Theorem IV.2.2,
p. 177): let `G` be cyclic of prime order `p`, generated by `g`, act nontrivially with linear
fixed cells on a compact, connected, Hausdorff, second countable space `M` that is locally
Euclidean of dimension `n` and `ℤ_p`-orientable. Then `M^G` is homologous to zero mod `p` in
`M* = M/G`: for every `r` there are classes `λ_x ∈ Ȟʳ(M^G; ℤ_p)`, one for each fixed point `x`
whose component `F_x` in `M^G` has dimension `r`, whose restriction to `F_x` is nonzero and whose
restriction to every other component vanishes, such that if `∑ a_x λ_x` lies in the image of
`Ȟʳ(M*; ℤ_p) → Ȟʳ(M^G; ℤ_p)`, then `∑ a_x = 0` in `ℤ_p`. -/
theorem exists_fixedPoints_homologous_zero (hG : Nat.card G = p)
    (hg : ∀ h : G, h ∈ Subgroup.zpowers g) [PreconnectedSpace M] (hY : HasLinearFixedCells G M)
    {n : ℕ} (hM : IsLocallyEuclidean n M) (ho : IsOrientable (ZMod p) n M)
    (hnt : fixedPoints G M ≠ univ) (r : ℕ) :
    ∃ l : fixedPoints G M →
        cohomology PUnit.{1} (fixedPoints G M) ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) r,
      (∀ x, IsLocallyEuclidean r (connectedComponent x) →
        (cohomologyRestriction (connectedComponent x) _ r).hom (l x) ≠ 0 ∧
        ∀ y, connectedComponent y ≠ connectedComponent x →
          (cohomologyRestriction (connectedComponent y) _ r).hom (l x) = 0) ∧
      ∀ (s : Finset (fixedPoints G M)) (a : fixedPoints G M → ZMod p),
        (∀ x ∈ s, IsLocallyEuclidean r (connectedComponent x)) →
        ∑ x ∈ s, a x • l x ∈ range (cohomologyMap (G := PUnit.{1}) .rel
          (Smith.fieldCoeff.{0, u} (ZMod p)) r
          (continuous_quotient_mk'.comp continuous_subtype_val :
            Continuous fun z : fixedPoints G M => Quotient.mk (orbitRel G M) (z : M))
          (fun _ _ => rfl) (empty_subset (_ ⁻¹' (∅ : Set (orbitRel.Quotient G M))))).hom →
        ∑ x ∈ s, a x = 0 := by
  classical
  set 𝔽 := Smith.fieldCoeff.{0, u} (ZMod p)
  have hlt := exists_lt_isLocallyEuclidean_connectedComponent hY hM hnt
  -- the dimension `r` of a component is that of its cells
  have hdim : ∀ x : fixedPoints G M, IsLocallyEuclidean r (connectedComponent x) → r < n :=
    fun x hx => by
      obtain ⟨k, hkn, -, hk⟩ := hlt x
      have : Nonempty (connectedComponent x) := ⟨⟨x, mem_connectedComponent⟩⟩
      exact (hx.eq hk) ▸ hkn
  by_cases hrn : r < n
  swap
  · exact ⟨0, fun x hx => absurd (hdim x hx) hrn, fun s a hs _ => by
      rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · exact Finset.sum_empty
      · exact absurd (hdim x (hs x hx)) hrn⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = r + 1 + k := ⟨n - (r + 1), by omega⟩
  have : Nonempty M := by
    by_contra h
    exact hnt (eq_univ_of_forall fun y => (h ⟨y⟩).elim)
  have hA : ∀ c : G, c • (∅ : Set M) ⊆ ∅ := fun c => (smul_set_empty).le
  have hAc : IsClosed (∅ : Set M) := isClosed_empty
  have hX : Finitistic M := finitistic_of_compactSpace
  have : CompactSpace (fixedPoints G M) := isCompact_iff_compactSpace.1
    (TauCeti.isClosed_fixedPoints_of_continuousConstSMul (M := G) (X := M)).isCompact
  -- the hypotheses of the Smith argument on `A = ∅`
  have hAvan : ∀ m, r + 1 + k < m → Subsingleton (cohomology PUnit.{1} M ∅ 𝔽 m) :=
    fun m hm => subsingleton_cohomology_of_coveringDimLE
      (coveringDimLE_iff_hasCoveringDimLE.2 (coveringDim_le_iff.1 hM.coveringDim_le)) ∅ 𝔽 hm
  have htop := IsOrientable.nonempty_linearEquiv_of_compactSpace ho hM
  have hres : cohomologyMap (G := PUnit.{1}) .rel 𝔽 (r + 1 + k)
      (continuous_subtype_val : Continuous (Subtype.val : fixedPoints G M → M)) (fun _ _ => rfl)
      (subset_rfl : (Subtype.val ⁻¹' (∅ : Set M) : Set (fixedPoints G M)) ⊆ _) = 0 := by
    have : TopologicalSpace.MetrizableSpace (fixedPoints G M) :=
      metrizableSpace_of_forall_isLocallyEuclideanAt fun x => (hlt x).imp fun _ h => h.2.1
    have hdimG : coveringDim (fixedPoints G M) ≤ r + k :=
      coveringDim_le_of_forall_isLocallyEuclideanAt fun x => (hlt x).imp fun j h =>
        ⟨show j ≤ r + k by have := h.1; omega, h.2.1⟩
    have : Subsingleton (cohomology PUnit.{1} (fixedPoints G M)
        (Subtype.val ⁻¹' (∅ : Set M)) 𝔽 (r + 1 + k)) :=
      subsingleton_cohomology_of_coveringDimLE
        (coveringDimLE_iff_hasCoveringDimLE.2 (coveringDim_le_iff.1 hdimG)) _ 𝔽
        (show r + k < r + 1 + k by omega)
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _)
  obtain ⟨-, ⟨eS⟩⟩ := bijective_smithInclusionFst_top hA hAc 𝔽 hG hg hX
    (smithChainIndex_mem p k).1 (smithChainIndex_mem p k).2 hAvan htop hres
  set Γ := smithChain hA hAc 𝔽 hG hg r k ∘ₗ
    smithConnectingInr hA hAc 𝔽 hG hg (Smith.one_le_prime_sub_one p) le_rfl r with hΓ
  -- the classes of the components of dimension `r`
  have key : ∀ x : fixedPoints G M, IsLocallyEuclidean r (connectedComponent x) →
      ∃ μ : cohomology PUnit.{1} (fixedPoints G M) ∅ 𝔽 r, Γ μ ≠ 0 ∧
        ∀ T : Set (fixedPoints G M), T ∩ connectedComponent x = ∅ →
          (cohomologyRestriction T 𝔽 r).hom μ = 0 := by
    intro x hFe
    obtain ⟨U, m, r', hUo, hxU, hUG, ⟨eU⟩, hU'o, ⟨eU'⟩, -, -⟩ := hY.exists_cell x.2
    have hUc : IsOpenCell m U := ⟨hUo, ⟨eU⟩⟩
    have hmn : m = r + 1 + k :=
      IsLocallyEuclideanAt.eq (hUc.isLocallyEuclideanAt hxU) (isLocallyEuclidean_iff.1 hM x)
    subst hmn
    set U' : Set (fixedPoints G M) := Subtype.val ⁻¹' U
    have hU'c : IsOpenCell r' U' := ⟨hU'o, ⟨eU'⟩⟩
    have hU'F : U' ⊆ connectedComponent x := hU'c.isPreconnected.subset_connectedComponent hxU
    have hr' : r' = r := IsLocallyEuclideanAt.eq
      ((hU'c.preimage_val hU'F).isLocallyEuclideanAt (x := ⟨x, mem_connectedComponent⟩) hxU)
      (isLocallyEuclidean_iff.1 hFe ⟨x, mem_connectedComponent⟩)
    subst hr'
    have hB : ∀ c : G, c • Uᶜ ⊆ Uᶜ := by
      rintro c _ ⟨z, hz, rfl⟩ hcz
      exact hz (by simpa using hUG c⁻¹ _ hcz)
    have hAB : (∅ : Set M) ⊆ Uᶜ := empty_subset _
    have hBvan : ∀ m, r' ≤ m → m ≠ r' + 1 + k → Subsingleton (cohomology PUnit.{1} M Uᶜ 𝔽 m) :=
      fun m _ hm =>
        have := subsingleton_compactCohomology 𝔽 hUc hm
        (bijective_cohomologyMap_coe_onePointCompl 𝔽 m hUo).2.subsingleton
    have he : Function.Injective (cohomologyMap (G := PUnit.{1}) .rel 𝔽 (r' + 1 + k) continuous_id
        (fun _ _ => rfl) (show (∅ : Set M) ⊆ id ⁻¹' Uᶜ from hAB)).hom := by
      rw [cohomologyMap_id_eq_restrict]
      exact injective_restrictMap_compl_of_isOrientable hM ho hUc
    have hinj := injective_smithChain_comp_fixedPointsCohomologyMap hA hB hAB hAc
      hUo.isClosed_compl 𝔽 hG hg hX r' k hBvan hAvan htop hres he
    -- a nonzero class of `Ȟʳ(M^G, M^G − U'; ℤ_p) ≅ ℤ_p`
    have : Nontrivial (compactCohomology (fixedPoints G M) U' 𝔽 r') :=
      (cellEquiv 𝔽 hU'c).symm.injective.nontrivial
    have : Nontrivial (cohomology PUnit.{1} (fixedPoints G M) U'ᶜ 𝔽 r') :=
      (bijective_cohomologyMap_coe_onePointCompl 𝔽 r' hU'o).1.nontrivial
    obtain ⟨b, hb⟩ := exists_ne (0 : cohomology PUnit.{1} (fixedPoints G M) U'ᶜ 𝔽 r')
    refine ⟨(cohomologyMap (G := PUnit.{1}) .rel 𝔽 r' continuous_id (fun _ _ => rfl)
      (fixedPoints_preimage_subset (G := G) hAB)).hom b, fun h0 => hb (hinj ?_), fun T hT => ?_⟩
    · rw [map_zero]
      exact h0
    · rw [cohomologyMap_id_eq_restrict]
      exact cohomologyRestriction_restrictMap_eq_zero 𝔽 r' (show T ⊆ U'ᶜ from
        fun t ht htU => (eq_empty_iff_forall_notMem.1 hT) t ⟨ht, hU'F htU⟩) b
  choose! μ hμΓ hμT using key
  -- the classes `λ_x`, normalized by `θ(λ_x) = 1`
  have hc : ∀ x, IsLocallyEuclidean r (connectedComponent x) → eS (Γ (μ x)) ≠ 0 :=
    fun x hx h => hμΓ x hx (eS.map_eq_zero_iff.1 h)
  have hl : ∀ x, IsLocallyEuclidean r (connectedComponent x) →
      eS (Γ ((eS (Γ (μ x)))⁻¹ • μ x)) = 1 := fun x hx => by
    rw [map_smul, map_smul, smul_eq_mul, inv_mul_cancel₀ (hc x hx)]
  -- `Γ` vanishes on the image of `Ȟʳ(M*; ℤ_p)`, by (7.8)
  have hΓ0 : ∀ β, Γ ((cohomologyMap (G := PUnit.{1}) .rel 𝔽 r
      (continuous_quotient_mk'.comp continuous_subtype_val :
        Continuous fun z : fixedPoints G M => Quotient.mk (orbitRel G M) (z : M))
      (fun _ _ => rfl) (empty_subset (_ ⁻¹' (∅ : Set (orbitRel.Quotient G M))))).hom β) = 0 := by
    intro β
    set α := (cohomologyMap (G := PUnit.{1}) .rel 𝔽 r
      (continuous_quotient_mk'.comp continuous_subtype_val :
        Continuous fun z : fixedPoints G M => Quotient.mk (orbitRel G M) (z : M))
      (fun _ _ => rfl) (empty_subset (_ ⁻¹' (∅ : Set (orbitRel.Quotient G M))))).hom β
    have hβ : (orbitTripleRestriction hA 𝔽 hAc r).hom
        ((cohomologyMap (G := PUnit.{1}) .rel 𝔽 r continuous_id (fun _ _ => rfl)
          (image_empty _).le).hom β) = α := by
      rw [orbitTripleRestriction_apply]
      exact cohomologyMap_cohomologyMap_apply 𝔽 r _ continuous_id _ (fun _ => rfl) _ _ _ β
    have h0 : (orbitTripleConnecting hA 𝔽 hAc r).hom α = 0 :=
      (exact_orbitTripleRestriction_connecting hA 𝔽 hAc r α).2 ⟨_, hβ⟩
    have h1 : smithConnectingInr hA hAc 𝔽 hG hg (Smith.one_le_prime_sub_one p) le_rfl r α = 0 := by
      change (smithFixedInr G M hA g 𝔽 (p - (p - 1)) r ≫ smithCohomologyFixedConnecting G M hA p g
        𝔽 hAc hG hg (Smith.one_le_prime_sub_one p) le_rfl r).hom α = 0
      rw [← orbitTripleConnecting_comp_smithSigmaOrbitCohomologyIso_inv, ModuleCat.comp_apply, h0,
        map_zero]
    rw [hΓ, LinearMap.comp_apply, h1, map_zero]
  refine ⟨fun x => (eS (Γ (μ x)))⁻¹ • μ x, fun x hx => ⟨?_, fun y hy => ?_⟩, ?_⟩
  · rw [map_smul]
    refine smul_ne_zero (inv_ne_zero (hc x hx)) fun h0 => hμΓ x hx ?_
    have hF : IsClopen (connectedComponent x) :=
      ⟨isClosed_connectedComponent, hY.isOpen_connectedComponent x⟩
    rw [eq_zero_of_cohomologyRestriction_eq_zero 𝔽 r hF h0 (hμT x hx _ (compl_inter_self _)),
      map_zero]
  · rw [map_smul, hμT x hx _ ((connectedComponent_disjoint hy).inter_eq), smul_zero]
  · rintro s a hs ⟨β, hβ⟩
    have h2 : eS (Γ (∑ x ∈ s, a x • (eS (Γ (μ x)))⁻¹ • μ x)) = ∑ x ∈ s, a x := by
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [map_smul, map_smul, hl x (hs x hx), smul_eq_mul, mul_one]
    rw [← h2, ← hβ, hΓ0, map_zero]

end Homologous

end TopComb.Cech
