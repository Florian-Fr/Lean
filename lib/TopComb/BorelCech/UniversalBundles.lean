module

public import TopComb.BorelCech.UniversalBundleComparison
public import TopComb.BorelCech.FiniteGroups

/-!
# Independence of the choice of the universal bundle

Let `G` be a compact Hausdorff group and `E` a compact Hausdorff space with a free action of `G`
and with the Čech cohomology of a point in the degrees `< N`. For a paracompact Hausdorff `G`-space
`X` and a closed invariant subset `A` there is a natural isomorphism

`Ȟⁿ(E ×_G X, E ×_G A; M) ≅ Ȟⁿ_G(X, A; M)` for `n < N`,

where the right side is formed with Milnor's join `EG`. So these groups do not depend on `E`
(Bredon, *Introduction to Compact Transformation Groups*, p. 370). Both sides are compared with
`Ȟⁿ_G(E × X, E × A; M)`: the map `φ^*` of the projection to the orbit space of the free `G`-space
`E × X` and the map of the projection `E × X → X` are isomorphisms.

* `BorelCech.universalBundleEquiv`: the isomorphism, with the characterization
  `BorelCech.mapOver_universalBundleEquiv`;
* `BorelCech.universalBundleEquiv_naturality`: naturality in `(X, A)` and in `E`;
* `BorelCech.bijective_mapOver_of_free`: an equivariant map `E → E'` of two such spaces induces
  bijections `Ȟⁿ(E' ×_G X, E' ×_G A; M) → Ȟⁿ(E ×_G X, E ×_G A; M)` for `n < N`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TopComb.Cech TopComb.JoinStages Pointwise

universe v

namespace TopComb.BorelCech

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {R : Type v} [CommRing R] {M : ModuleCat.{v} R} {n N : ℕ}

section Equiv

variable {E X : Type} [TopologicalSpace E] [CompactSpace E] [T2Space E] [MulAction G E]
  [ContinuousSMul G E] [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction G X]
  [ContinuousSMul G X]

variable (G M n E) in
/-- **The map of the projection** `E × X → X`: `Ȟⁿ_G(X, A; M) → Ȟⁿ_G(E × X, E × A; M)`. -/
abbrev mapSnd (A : Set X) :
    cohomology G X A M n ⟶ cohomology G (E × X) (Prod.snd ⁻¹' A) M n :=
  mapOver (MonoidHom.id G) (.id (MilnorJoin G)) (sndMap E X) (fun _ _ => rfl) (fun _ _ => rfl)
    subset_rfl M n

/-- The invariant subset `E × A` of `E × X`. -/
abbrev prodSubset (E : Type) [MulAction G E] (A : SubMulAction G X) : SubMulAction G (E × X) :=
  ⟨Prod.snd ⁻¹' (A : Set X), fun g _ h => A.smul_mem g h⟩

/-- **The projection `E × X → X` in equivariant cohomology**: if `E` has the cohomology of a point
in the degrees `< N`, then `Ȟⁿ_G(X, A; M) → Ȟⁿ_G(E × X, E × A; M)` is bijective for `n < N`. -/
theorem bijective_mapSnd (hE : ∀ n < N, IsIso (pointCohomologyMap E M n)) (A : SubMulAction G X)
    (hA : IsClosed (A : Set X)) (hn : n < N) :
    Function.Bijective (mapSnd G M n E (A : Set X)).hom := by
  have : CompactSpace (stage G (n + 1)) := isCompact_iff_compactSpace.1 (isCompact_stage _)
  have h₁ := bijective_toStage (M := M) A hA n.lt_succ_self
  have h₂ := bijective_toStage (M := M) (prodSubset E A) (hA.preimage continuous_snd)
    n.lt_succ_self
  have h₃ := bijective_mapOver_snd_of_free (E := E) (X := X) (E' := stage G (n + 1))
    (fun g e h => eq_one_of_smul_join g e (congrArg Subtype.val h)) hE hA (smul_coe_subset A) hn
  refine (Function.Bijective.of_comp_iff' h₂ _).1 ?_
  exact (congrArg Function.Bijective (funext fun x => toStage_naturality (n + 1) (sndMap E X)
    (fun _ _ => rfl) subset_rfl x)).mpr (h₃.comp h₁)

variable (hfree : ∀ (g : G) (e : E), g • e = e → g = 1)
  (hE : ∀ n < N, IsIso (pointCohomologyMap E M n)) (A : SubMulAction G X)
  (hA : IsClosed (A : Set X)) (hn : n < N)

include hfree hA in
/-- **The orbit space of `E × X`** for a free compact `G`-space `E`: the map
`Ȟⁿ(E ×_G X, E ×_G A; M) → Ȟⁿ_G(E × X, E × A; M)` is bijective for all `n`. -/
theorem bijective_fromOrbits_prod (n : ℕ) :
    Function.Bijective (fromOrbits G (Prod.snd ⁻¹' (A : Set X) : Set (E × X)) M n).hom :=
  bijective_fromOrbits_of_free (fun g z h => hfree g z.1 (congrArg Prod.fst h))
    (B := prodSubset E A) (hA.preimage continuous_snd) n

/-- **Independence of the universal bundle** (Bredon, *Introduction to Compact Transformation
Groups*, p. 370): for a compact Hausdorff free `G`-space `E` with the cohomology of a point in the
degrees `< N`, a paracompact Hausdorff `G`-space `X` and a closed invariant subset `A`, an
isomorphism `Ȟⁿ(E ×_G X, E ×_G A; M) ≅ Ȟⁿ_G(X, A; M)` for `n < N`. -/
def universalBundleEquiv :
    cohomologyOver G E X (A : Set X) M n ≃ₗ[R] cohomology G X (A : Set X) M n :=
  (LinearEquiv.ofBijective _ (bijective_fromOrbits_prod hfree A hA n)).trans
    (LinearEquiv.ofBijective _ (bijective_mapSnd hE A hA hn)).symm

/-- **The isomorphism and the group of `E × X`**: the classes `x` and `universalBundleEquiv x` have
the same image in `Ȟⁿ_G(E × X, E × A; M)`. This determines the isomorphism. -/
theorem mapOver_universalBundleEquiv (x : cohomologyOver G E X (A : Set X) M n) :
    (mapSnd G M n E (A : Set X)).hom (universalBundleEquiv hfree hE A hA hn x) =
      (fromOrbits G (Prod.snd ⁻¹' (A : Set X) : Set (E × X)) M n).hom x :=
  (LinearEquiv.ofBijective _ (bijective_mapSnd hE A hA hn)).apply_symm_apply _

end Equiv

section Naturality

variable {E E' X Y : Type} [TopologicalSpace E] [CompactSpace E] [T2Space E] [MulAction G E]
  [ContinuousSMul G E] [TopologicalSpace E'] [CompactSpace E'] [T2Space E'] [MulAction G E']
  [ContinuousSMul G E'] [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction G X]
  [ContinuousSMul G X] [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] [MulAction G Y]
  [ContinuousSMul G Y] (hfree : ∀ (g : G) (e : E), g • e = e → g = 1)
  (hE : ∀ n < N, IsIso (pointCohomologyMap E M n))
  (hfree' : ∀ (g : G) (e : E'), g • e = e → g = 1)
  (hE' : ∀ n < N, IsIso (pointCohomologyMap E' M n)) {A : SubMulAction G X} {B : SubMulAction G Y}
  (hA : IsClosed (A : Set X)) (hB : IsClosed (B : Set Y)) (hn : n < N)

/-- **Naturality**: for equivariant maps `i : E → E'` and `f : (X, A) → (Y, B)` the isomorphisms
carry `(i ×_G f)^*` to `f^* : Ȟⁿ_G(Y, B; M) → Ȟⁿ_G(X, A; M)`. -/
theorem universalBundleEquiv_naturality (i : C(E, E')) (f : C(X, Y))
    (hi : ∀ (g : G) e, i (g • e) = g • i e) (hf : ∀ (g : G) x, f (g • x) = g • f x)
    (hAB : (A : Set X) ⊆ f ⁻¹' B) (y : cohomologyOver G E' Y (B : Set Y) M n) :
    universalBundleEquiv hfree hE A hA hn
        ((mapOver (MonoidHom.id G) i f hi hf hAB M n).hom y) =
      (mapOver (MonoidHom.id G) (.id (MilnorJoin G)) f (fun _ _ => rfl) hf hAB M n).hom
        (universalBundleEquiv hfree' hE' B hB hn y) := by
  refine (bijective_mapSnd hE A hA hn).1
    ((mapOver_universalBundleEquiv hfree hE A hA hn _).trans ?_)
  have hif : ∀ (g : G) (z : E × X), i.prodMap f (g • z) = g • i.prodMap f z := fun g z =>
    Prod.ext (hi g z.1) (hf g z.2)
  let F := mapOver (MonoidHom.id G) (.id (MilnorJoin G)) (i.prodMap f) (fun _ _ => rfl) hif
    (A := Prod.snd ⁻¹' (A : Set X)) (B := Prod.snd ⁻¹' (B : Set Y)) (fun z hz => hAB hz) M n
  -- both sides are the image of `y` under `F`
  trans F.hom ((fromOrbits G (Prod.snd ⁻¹' (B : Set Y) : Set (E' × Y)) M n).hom y)
  · exact cohomologyMap_apply_eq_apply _ _ _ _
      (fun z => Quotient.inductionOn z fun _ => rfl) _ _ _ _ y
  · rw [← mapOver_universalBundleEquiv hfree' hE' B hB hn y]
    exact cohomologyMap_apply_eq_apply _ _ _ _
      (fun z => Quotient.inductionOn z fun _ => rfl) _ _ _ _ _

include hfree hE hfree' hE' hA hn in
/-- **Maps of universal bundles**: an equivariant map `i : E → E'` of compact Hausdorff free
`G`-spaces with the cohomology of a point in the degrees `< N` induces bijections
`Ȟⁿ(E' ×_G X, E' ×_G A; M) → Ȟⁿ(E ×_G X, E ×_G A; M)` for `n < N`. -/
theorem bijective_mapOver_of_free (i : C(E, E')) (hi : ∀ (g : G) e, i (g • e) = g • i e) :
    Function.Bijective (mapOver (MonoidHom.id G) i (.id X) hi (fun _ _ => rfl)
      (subset_refl (A : Set X)) M n).hom := by
  refine (Function.Bijective.of_comp_iff' (universalBundleEquiv hfree hE A hA hn).bijective _).1 ?_
  refine (congrArg Function.Bijective (funext fun y => ?_)).mpr
    (universalBundleEquiv hfree' hE' A hA hn).bijective
  refine (universalBundleEquiv_naturality hfree hE hfree' hE' hA hA hn i (.id X) hi
    (fun _ _ => rfl) subset_rfl y).trans ?_
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (mapOver_id _ _)) _

end Naturality

end TopComb.BorelCech
