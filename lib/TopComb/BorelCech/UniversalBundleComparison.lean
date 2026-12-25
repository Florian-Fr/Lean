module

public import TopComb.BorelCech.OrbitSpaceComparison

/-!
# Free `G`-spaces with the cohomology of a point and the Borel construction

Let `G` be a compact Hausdorff group and `E` a compact Hausdorff `G`-space such that the map of
`E` to a point induces isomorphisms `Ȟⁿ(pt; M) → Ȟⁿ(E; M)` for `n < N`.

* `BorelCech.isBijectiveOver_orbits_of_free`: if `G` acts freely on `Z`, the fibres of
  `E ×_G Z → Z/G` are homeomorphic to `E`, so they have the cohomology of a point in the degrees
  `< N`;
* `BorelCech.isIso_pointCohomologyMap_stage`: this condition holds for the join of `N + 1` copies
  of `G`;
* `BorelCech.bijective_fromOrbits_of_free`: for a free action of `G` on a paracompact Hausdorff
  space `Z`, `Ȟⁿ(Z/G, B/G; M) → Ȟⁿ_G(Z, B; M)` is bijective for all `n`;
* `BorelCech.bijective_mapOver_snd`: the projection `E × X → X` induces bijections
  `Ȟⁿ_G(X, A; M) → Ȟⁿ_G(E × X, E × A; M)` for `n < N`.

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972, Section
  VII.1, pp. 369–371.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TopComb.Cech TopComb.JoinStages Pointwise

universe v

namespace TopComb.BorelCech

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {R : Type v} [CommRing R] {M : ModuleCat.{v} R}

section Free

variable {E Z : Type} [TopologicalSpace E] [CompactSpace E] [T2Space E] [MulAction G E]
  [ContinuousSMul G E] [TopologicalSpace Z] [T2Space Z] [MulAction G Z] [ContinuousSMul G Z]
  (hfree : ∀ (g : G) (z : Z), g • z = z → g = 1)

omit [IsTopologicalGroup G] in
include hfree in
/-- **The fibres over free orbits**: if `G` acts freely on `Z`, the fibre of `E ×_G Z → Z/G` over
the orbit of `z` is homeomorphic to `E` by `e ↦ [e, z]`. If `E` has the cohomology of a point in
the degrees `< N`, so do the fibres. -/
theorem isBijectiveOver_orbits_of_free {N : ℕ}
    (hE : ∀ n < N, IsIso (pointCohomologyMap E M n)) (b : orbitRel.Quotient G Z) :
    IsBijectiveOver M (toOrbitsOver G E Z).continuous ∅ N {b} := by
  have : T2Space (AssocSpace G E Z) := t2Space_orbitRel_quotient
  induction b using Quotient.inductionOn with | h z
  rw [isBijectiveOver_singleton_iff]
  intro n hn
  let f : E → toOrbitsOver G E Z ⁻¹' {orbitMk G Z z} := fun e => ⟨orbitMk G (E × Z) (e, z), rfl⟩
  have hf : Continuous f :=
    ((orbitMk G (E × Z)).continuous.comp
      (by fun_prop : Continuous fun e : E => (e, z))).subtype_mk _
  have hinj : Function.Injective f := by
    intro e e' h
    obtain ⟨g, hg⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact (congrArg Subtype.val h)))
    have h₁ := hfree g z (congrArg Prod.snd hg)
    have h₂ : g • e' = e := congrArg Prod.fst hg
    rw [← h₂, h₁, one_smul]
  have hsurj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    induction y using Quotient.inductionOn with | h p
    obtain ⟨g, hg⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact hy))
    refine ⟨g⁻¹ • p.1, Subtype.ext (Quotient.sound ⟨g⁻¹, Prod.ext rfl ?_⟩)⟩
    change g⁻¹ • p.2 = z
    rw [← show g • z = p.2 from hg, inv_smul_smul]
  let e : E ≃ₜ toOrbitsOver G E Z ⁻¹' {orbitMk G Z z} :=
    hf.isClosedEmbedding hinj |>.isEmbedding.toHomeomorphOfSurjective hsurj
  rw [ConcreteCategory.isIso_iff_bijective]
  have := hE n hn
  exact bijective_cohomologyMap_of_comp M n e.symm.continuous continuous_const continuous_const
    (fun _ => rfl) (empty_subset _) (empty_subset _) (empty_subset _)
    (Cech.bijective_cohomologyMap_homeomorph M n e.symm (B := ∅) rfl)
    ((ConcreteCategory.isIso_iff_bijective _).1 this)

end Free

omit [CompactSpace G] in
/-- **The stages have the cohomology of a point**: the join `E_N` of `N + 1` copies of `G` has the
cohomology of a point in the degrees `< N`. -/
theorem isIso_pointCohomologyMap_stage {n N : ℕ} (hn : n < N) :
    IsIso (pointCohomologyMap (stage G N) M n) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  exact bijective_cohomologyMap_of_comp M n
    (Homeomorph.prodPUnit (stage G N)).symm.continuous continuous_snd continuous_const
    (fun _ => rfl) subset_rfl subset_rfl (empty_subset _)
    (Cech.bijective_cohomologyMap_homeomorph M n (Homeomorph.prodPUnit (stage G N)).symm rfl)
    (bijective_cohomologyMap_stage_snd_pair G isClosed_empty hn)

/-- **The orbit space of a free action** (Bredon, *Introduction to Compact Transformation Groups*,
Proposition VII.1.1, p. 371, for free actions of compact groups): if `G` acts freely on the
paracompact Hausdorff space `Z` and `B ⊆ Z` is closed and invariant, the projection
`EG ×_G Z → Z/G` induces a bijection `Ȟⁿ(Z/G, B/G; M) → Ȟⁿ_G(Z, B; M)` for every `n`. -/
theorem bijective_fromOrbits_of_free [T2Space G] {Z : Type} [TopologicalSpace Z] [T2Space Z]
    [ParacompactSpace Z] [MulAction G Z] [ContinuousSMul G Z]
    (hfree : ∀ (g : G) (z : Z), g • z = z → g = 1) {B : SubMulAction G Z}
    (hB : IsClosed (B : Set Z)) (n : ℕ) :
    Function.Bijective (fromOrbits G (B : Set Z) M n).hom := by
  have : CompactSpace (stage G (n + 1)) := isCompact_iff_compactSpace.1 (isCompact_stage _)
  exact bijective_fromOrbits_of_fibres M hB n fun z _ =>
    isBijectiveOver_orbits_of_free hfree (fun _ hk => isIso_pointCohomologyMap_stage hk) _

section Projection

variable {E X : Type} [TopologicalSpace E] [CompactSpace E] [T2Space E] [MulAction G E]
  [ContinuousSMul G E] [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction G X]
  [ContinuousSMul G X]

variable (G E X) in
/-- **The projection** `E × X → X`, as a map. -/
abbrev sndMap : C(E × X, X) := ⟨Prod.snd, continuous_snd⟩

/-- **Exchanging the factors** `E' × (E × X) ≅ E × (E' × X)` on orbit spaces. -/
def swapOrbits (E' E X : Type) [TopologicalSpace E'] [TopologicalSpace E] [TopologicalSpace X]
    [MulAction G E'] [MulAction G E] [MulAction G X] :
    AssocSpace G E' (E × X) ≃ₜ AssocSpace G E (E' × X) where
  toFun := EvenThom.orbitQuotientMap (f := fun p : E' × (E × X) => (p.2.1, (p.1, p.2.2)))
    (by fun_prop) fun _ _ => rfl
  invFun := EvenThom.orbitQuotientMap (f := fun p : E × (E' × X) => (p.2.1, (p.1, p.2.2)))
    (by fun_prop) fun _ _ => rfl
  left_inv z := Quotient.inductionOn z fun _ => rfl
  right_inv z := Quotient.inductionOn z fun _ => rfl
  continuous_toFun := ContinuousMap.continuous _
  continuous_invFun := ContinuousMap.continuous _

/-- **The projection `E × X → X` over a free compact space `E'`**: if `E` has the cohomology of a
point in the degrees `< N`, then `Ȟⁿ(E' ×_G X, E' ×_G A; M) → Ȟⁿ(E' ×_G (E × X), E' ×_G (E × A); M)`
is bijective for `n < N`. Up to exchanging `E` and `E'` this is the map of the projection of
`E ×_G (E' × X)` to the orbit space of the free `G`-space `E' × X`. -/
theorem bijective_mapOver_snd_of_free {E' : Type} [TopologicalSpace E'] [CompactSpace E']
    [T2Space E'] [MulAction G E'] [ContinuousSMul G E']
    (hE' : ∀ (g : G) (e : E'), g • e = e → g = 1) {n N : ℕ}
    (hE : ∀ n < N, IsIso (pointCohomologyMap E M n)) {A : Set X} (hA : IsClosed A)
    (hA' : ∀ g : G, g • A ⊆ A) (hn : n < N) :
    Function.Bijective (mapOver (MonoidHom.id G) (.id E') (sndMap E X) (fun _ _ => rfl)
      (fun _ _ => rfl) (A := Prod.snd ⁻¹' A) subset_rfl M n).hom := by
  have hfree : ∀ (g : G) (z : E' × X), g • z = z → g = 1 := fun g z h =>
    hE' g z.1 (congrArg Prod.fst h)
  have hL : IsClosed (orbitSet G E' A) := isClosed_orbitSet hA hA'
  have h₁ := bijective_toOrbitsOver_of_fibres (E := E) (X := E' × X) M hL hL subset_rfl
    (fun b _ => isBijectiveOver_orbits_of_free hfree hE b) hn
  have hS : swapOrbits (G := G) E' E X ⁻¹' (toOrbitsOver G E (E' × X) ⁻¹'
      orbitSet G E' A) = orbitSet G E' (Prod.snd ⁻¹' A : Set (E × X)) := by
    ext z
    induction z using Quotient.inductionOn with | h p
    refine (mk_mem_orbitSet hA').trans (Iff.symm (mk_mem_orbitSet fun g => ?_))
    rintro _ ⟨q, hq, rfl⟩
    exact hA' g ⟨_, hq, rfl⟩
  exact bijective_cohomologyMap_of_comp M n (swapOrbits (G := G) E' E X).continuous
    (toOrbitsOver G E (E' × X)).continuous (assocMap _ _ _ _ _).continuous
    (fun z => Quotient.inductionOn z fun _ => rfl) hS.ge subset_rfl _
    (Cech.bijective_cohomologyMap_homeomorph M n _ hS) h₁

end Projection

end TopComb.BorelCech
