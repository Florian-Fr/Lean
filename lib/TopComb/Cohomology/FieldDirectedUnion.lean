module

public import TauCeti.AlgebraicTopology.Cohomology.DirectedUnion

/-!
# Cohomology of directed unions with field coefficients

Singular homology has compact supports: for a filtered diagram of spaces, or of pairs, whose
cocone legs are embeddings and absorb every compact subset of the apex, the homology of the apex
is the colimit of the homology of the members (`TauCeti.isColimitMapCoconeSingularHomology`,
`TopPair.isColimitMapCoconeSingularHomology`). Over a field `k` every module is projective, so the
universal coefficient theorem identifies `Hⁿ(-; k, M)` with `Hom(Hₙ(-; k), M)` in every degree, and
`Hom(-, M)` turns the colimit into a limit. Hence:

* `TopComb.existsUnique_singularCohomology_of_directedUnion_field`: compatible relative classes on
  the members of such a diagram of pairs extend uniquely to the apex;
* `TopComb.existsUnique_singularCohomology_of_directedUnion_field'`: the same for spaces.

Over a general ring this holds only below the first degree in which the homology of the members
is not projective; TauCeti's `TopPair.existsUnique_singularCohomology_of_directedUnion` is the case
of vanishing homology below the degree. Over a field no hypothesis on the homology is needed. This
is the colimit argument by which the Thom isomorphism and the Leray–Hirsch theorem pass from finite
unions of trivializing sets to an arbitrary base (T. tom Dieck, *Transformation Groups*, de Gruyter
1987, III.1, p. 181, where `EG` with finite skeleta is used instead).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Topology

universe w

namespace TopComb

variable {k : Type w} [Field k]

/-- Over a field every module is projective. -/
theorem projective_moduleCat_of_field (V : ModuleCat.{w} k) : Projective V :=
  ModuleCat.projective_of_free (Module.Free.chooseBasis k V)

variable (M : ModuleCat.{w} k)

/-- **Compatible relative classes on a directed union extend uniquely, field coefficients.** Let
`c` be a cocone over a filtered diagram `D` of topological pairs whose legs are embeddings of the
ambient spaces, such that every compact subset of the ambient space and of the subspace of the apex
lies in the range of a leg. Then, with coefficients in a field `k` and values in a `k`-module `M`,
every family of classes `u j ∈ Hⁿ(D j; k, M)` compatible with the maps of the diagram is the
family of restrictions of a unique class of `Hⁿ(c.pt; k, M)`. -/
theorem existsUnique_singularCohomology_of_directedUnion_field {J : Type w} [SmallCategory J]
    [IsFiltered J] {D : J ⥤ TopPair.{w}} (c : Cocone D)
    (hfst : ∀ j, IsEmbedding (TopPair.Hom.fst (c.ι.app j)))
    (hfstK : ∀ K : Set c.pt.fst, IsCompact K → ∃ j, K ⊆ Set.range (TopPair.Hom.fst (c.ι.app j)))
    (hsndK : ∀ K : Set c.pt.snd, IsCompact K → ∃ j, K ⊆ Set.range (TopPair.Hom.snd (c.ι.app j)))
    (n : ℕ) (u : ∀ j, (D.obj j).singularCohomology (ModuleCat.of k k) k M n)
    (hu : ∀ {i j} (f : i ⟶ j), TopPair.singularCohomologyMap (D.map f) n (u j) = u i) :
    ∃! x : c.pt.singularCohomology (ModuleCat.of k k) k M n,
      ∀ j, TopPair.singularCohomologyMap (c.ι.app j) n x = u j := by
  let R := ModuleCat.of k k
  have hc := TopPair.isColimitMapCoconeSingularHomology R n c hfst hfstK hsndK
  have hbij (P : TopPair.{w}) : Function.Bijective (P.singularKronecker (R := R) (M := M) k n) :=
    P.singularKronecker_bijective_of_projective_homology_lt R M n
      fun _ _ ↦ projective_moduleCat_of_field _
  let s : Cocone (D ⋙ TopPair.singularHomologyFunctor R n) :=
    { pt := M
      ι :=
        { app j := eqToHom (TopPair.singularHomologyFunctor_obj (D.obj j) R n) ≫
            (D.obj j).singularKronecker k n (u j)
          naturality i j f := by
            simp only [Functor.comp_map, TopPair.singularHomologyFunctor_map, Category.assoc,
              eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
              ← TopPair.singularKronecker_naturality, Functor.const_obj_map,
              Functor.const_obj_obj]
            rw [hu f, Category.comp_id] } }
  let φ := eqToIso (TopPair.singularHomologyFunctor_obj c.pt R n)
  obtain ⟨x, hx⟩ := (hbij c.pt).2 (φ.inv ≫ hc.desc s)
  have hxj (j : J) : TopPair.singularCohomologyMap (c.ι.app j) n x = u j := by
    apply (hbij (D.obj j)).1
    rw [TopPair.singularKronecker_naturality]
    dsimp only [Functor.const_obj_obj]
    rw [hx]
    have hfac := hc.fac s j
    apply (cancel_epi (eqToHom (TopPair.singularHomologyFunctor_obj (D.obj j) R n))).1
    simpa only [Functor.mapCocone_ι_app, TopPair.singularHomologyFunctor_map, Category.assoc,
      s, φ, eqToIso.inv, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] using hfac
  refine ⟨x, hxj, fun y hy ↦ (hbij c.pt).1 ?_⟩
  apply (cancel_epi φ.hom).1
  refine hc.hom_ext fun j ↦ ?_
  simp only [Functor.mapCocone_ι_app, TopPair.singularHomologyFunctor_map, Category.assoc,
    φ, eqToIso.hom, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← TopPair.singularKronecker_naturality, ← TopPair.singularKronecker_naturality, hy j,
    hxj j]

/-- **Compatible classes on a directed union of spaces extend uniquely, field coefficients.** Let
`c` be a cocone over a filtered diagram `D` of spaces whose legs are embeddings, such that every
compact subset of the apex lies in the range of a leg. Then, with coefficients in a field `k` and
values in a `k`-module `M`, every family of classes `u j ∈ Hⁿ(D j; k, M)` compatible with the maps
of the diagram is the family of restrictions of a unique class of `Hⁿ(c.pt; k, M)`. -/
theorem existsUnique_singularCohomology_of_directedUnion_field' {J : Type w} [SmallCategory J]
    [IsFiltered J] {D : J ⥤ TopCat.{w}} (c : Cocone D)
    (hc : ∀ j, IsEmbedding (c.ι.app j))
    (hK : ∀ K : Set c.pt, IsCompact K → ∃ j, K ⊆ Set.range (c.ι.app j))
    (n : ℕ) (u : ∀ j, (D.obj j).singularCohomology (ModuleCat.of k k) k M n)
    (hu : ∀ {i j} (f : i ⟶ j), TopCat.singularCohomologyMap (D.map f) n (u j) = u i) :
    ∃! x : c.pt.singularCohomology (ModuleCat.of k k) k M n,
      ∀ j, TopCat.singularCohomologyMap (c.ι.app j) n x = u j := by
  let R := ModuleCat.of k k
  have hcol := TauCeti.isColimitMapCoconeSingularHomology R n c hc hK
  have hbij (X : TopCat.{w}) : Function.Bijective (X.singularKronecker (R := R) (M := M) k n) :=
    X.singularKronecker_bijective_of_projective_homology_lt M n
      fun _ _ ↦ projective_moduleCat_of_field _
  let s : Cocone (D ⋙ (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} k) n).obj R) :=
    { pt := M
      ι :=
        { app j := (D.obj j).singularKronecker k n (u j)
          naturality i j f := by
            simp only [Functor.comp_map, Functor.const_obj_map, Functor.const_obj_obj,
              Category.comp_id]
            rw [← TopCat.singularKronecker_naturality, hu f] } }
  obtain ⟨x, hx⟩ := (hbij c.pt).2 (hcol.desc s)
  have hxj (j : J) : TopCat.singularCohomologyMap (c.ι.app j) n x = u j := by
    apply (hbij (D.obj j)).1
    rw [TopCat.singularKronecker_naturality]
    dsimp only [Functor.const_obj_obj]
    rw [hx]
    exact hcol.fac s j
  refine ⟨x, hxj, fun y hy ↦ (hbij c.pt).1 (hcol.hom_ext fun j ↦ ?_)⟩
  simp only [Functor.mapCocone_ι_app]
  rw [← TopCat.singularKronecker_naturality, ← TopCat.singularKronecker_naturality, hy j, hxj j]

end TopComb
