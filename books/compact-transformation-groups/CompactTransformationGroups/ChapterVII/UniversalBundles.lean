module

public import TopComb.BorelCech.UniversalBundles

/-!
# Chapter VII, Section 1: independence of the universal bundle

Bredon, *Introduction to Compact Transformation Groups*, p. 370: the groups `Ȟⁿ(X_G, A_G)` do not
depend on the choice of the universal bundle `EG → BG`.

Conventions as in `CompactTransformationGroups.ChapterVII.BorelConstruction`: `Ȟⁿ_G(X, A; M)`,
`TopComb.BorelCech.cohomology G X A M n`, is the Čech cohomology of `(EG ×_G X, EG ×_G A)` for
Milnor's join `EG`, and it is the limit of the groups of its stages (`remark_VII_1_borel`). In place
of the preimage of the `N`-skeleton of the base of another universal bundle there is any compact
Hausdorff space `E` with a free action of `G` such that `Ȟⁿ(pt; M) → Ȟⁿ(E; M)` is an isomorphism for
`n < N`. For a compact Lie group `G` such a space is the total space of a principal `G`-bundle over
the compact space `E/G`.

* `remark_VII_1_universalBundle`: `Ȟⁿ(E ×_G X, E ×_G A; M) ≅ Ȟⁿ_G(X, A; M)` for `n < N`;
* `remark_VII_1_universalBundle_naturality`: naturality in `(X, A)` and in `E`;
* `remark_VII_1_universalBundle_map`: maps of universal bundles induce isomorphisms.

`G` is a compact Hausdorff group and `X` a paracompact Hausdorff `G`-space.
-/

@[expose] public section

noncomputable section

open Set MulAction TopComb TopComb.BorelCech
open TopComb.Cech (pointCohomologyMap)

namespace CompactTransformationGroups

universe v

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {R : Type v} [CommRing R] {M : ModuleCat.{v} R} {n N : ℕ}
  {E E' X Y : Type} [TopologicalSpace E] [CompactSpace E] [T2Space E] [MulAction G E]
  [ContinuousSMul G E] [TopologicalSpace E'] [CompactSpace E'] [T2Space E'] [MulAction G E']
  [ContinuousSMul G E'] [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction G X]
  [ContinuousSMul G X] [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] [MulAction G Y]
  [ContinuousSMul G Y] (hfree : ∀ (g : G) (e : E), g • e = e → g = 1)
  (hE : ∀ n < N, CategoryTheory.IsIso (pointCohomologyMap E M n))
  (hfree' : ∀ (g : G) (e : E'), g • e = e → g = 1)
  (hE' : ∀ n < N, CategoryTheory.IsIso (pointCohomologyMap E' M n))
  {A : SubMulAction G X} {B : SubMulAction G Y} (hA : IsClosed (A : Set X))
  (hB : IsClosed (B : Set Y)) (hn : n < N)

include hfree hE hA hn in
/-- **Independence of the universal bundle** (p. 370). Let `A ⊆ X` be closed and invariant. For
`n < N` there is an isomorphism `Φ : Ȟⁿ(E ×_G X, E ×_G A; M) ≅ Ȟⁿ_G(X, A; M)`, and only one, such
that `x` and `Φ x` have the same image in `Ȟⁿ_G(E × X, E × A; M)`, under the maps of the projections
`EG ×_G (E × X) → E ×_G X` and `EG ×_G (E × X) → EG ×_G X`. -/
theorem remark_VII_1_universalBundle :
    ∃! Φ : cohomologyOver G E X (A : Set X) M n ≃ₗ[R] cohomology G X (A : Set X) M n,
      ∀ x, (mapSnd G M n E (A : Set X)).hom (Φ x) =
        (fromOrbits G (Prod.snd ⁻¹' (A : Set X) : Set (E × X)) M n).hom x :=
  ⟨universalBundleEquiv hfree hE A hA hn, mapOver_universalBundleEquiv hfree hE A hA hn,
    fun _ hΨ => LinearEquiv.ext fun x => (bijective_mapSnd hE A hA hn).1
      ((hΨ x).trans (mapOver_universalBundleEquiv hfree hE A hA hn x).symm)⟩

/-- **Naturality of the isomorphism** (p. 370): for equivariant maps `i : E → E'` and
`f : (X, A) → (Y, B)` the isomorphisms `TopComb.BorelCech.universalBundleEquiv` of
`remark_VII_1_universalBundle` carry `(i ×_G f)^*` to `f^* : Ȟⁿ_G(Y, B; M) → Ȟⁿ_G(X, A; M)`. -/
theorem remark_VII_1_universalBundle_naturality (i : C(E, E')) (f : C(X, Y))
    (hi : ∀ (g : G) e, i (g • e) = g • i e) (hf : ∀ (g : G) x, f (g • x) = g • f x)
    (hAB : (A : Set X) ⊆ f ⁻¹' B) (y : cohomologyOver G E' Y (B : Set Y) M n) :
    universalBundleEquiv hfree hE A hA hn
        ((mapOver (MonoidHom.id G) i f hi hf hAB M n).hom y) =
      (mapOver (MonoidHom.id G) (.id (MilnorJoin G)) f (fun _ _ => rfl) hf hAB M n).hom
        (universalBundleEquiv hfree' hE' B hB hn y) :=
  universalBundleEquiv_naturality hfree hE hfree' hE' hA hB hn i f hi hf hAB y

include hfree hE hfree' hE' hA hn in
/-- **Maps of universal bundles** (p. 370): an equivariant map `i : E → E'` induces an isomorphism
`Ȟⁿ(E' ×_G X, E' ×_G A; M) → Ȟⁿ(E ×_G X, E ×_G A; M)` for `n < N`. -/
theorem remark_VII_1_universalBundle_map (i : C(E, E')) (hi : ∀ (g : G) e, i (g • e) = g • i e) :
    Function.Bijective (mapOver (MonoidHom.id G) i (.id X) hi (fun _ _ => rfl)
      (subset_refl (A : Set X)) M n).hom :=
  bijective_mapOver_of_free hfree hE hfree' hE' hA hn i hi

end CompactTransformationGroups
