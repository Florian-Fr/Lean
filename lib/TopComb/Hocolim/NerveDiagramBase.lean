module

public import TopComb.Hocolim.NerveDiagram

/-!
# The base projection of the nerve diagram

The homotopy colimit of a diagram of subspaces over a poset `P` is mapped to the order complex of
`P` by `TopComb.subspaceBase`. This map is the base projection of the homotopy colimit, followed by
the homeomorphism `TopComb.ArrowPicture.posetSpaceHomeomorph` between the space of the nerve of `P`
and the order complex (`TopComb.posetSpaceHomeomorph_baseProjection`). For the nerve diagram of a
covering the projection `TopComb.nerveBase` to the complex is the base projection, followed by the
homeomorphism between the barycentric subdivision of the complex and the complex
(`TopComb.nerveBase_eq`).

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Section 15.4.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Opposite Convexity Topology TauCeti TauCeti.SetLike Set
open TauCeti.AbstractSimplicialComplex AbstractSimplicialComplex

open scoped Simplicial

namespace TopComb

open GluingData ArrowPicture TrispDiagram

variable {P : Type u} [PartialOrder P]

private theorem topIso_symm_eqToIso_app {X : SSet.{u}} (A : X.Subcomplex) (h : A = ⊤) {n : ℕ}
    (x : X _⦋n⦌) :
    (((SSet.Subcomplex.topIso X).symm ≪≫
      eqToIso (congrArg (fun A : X.Subcomplex => (A : SSet.{u})) h.symm)).hom.app
        (op ⦋n⦌) x).1 = x := by
  subst h
  rfl

/-- The homeomorphism between the realization of the nerve of a poset and the realization of its
order complex preserves barycentric coordinates. -/
theorem posetNerveRealizationHomeomorph_point {n : ℕ} (y : (gluingData (nerve P)).Simplex n)
    (t : StdSimplex ℝ (Fin (n + 1))) :
    (posetNerveRealizationHomeomorph P (SSet.toTopObjMk (val y) t)).1 =
      (t.map (val y).obj).weights := by
  classical
  have hm : StrictMono (val y).obj :=
    (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).mp (val_mem_nonDegenerate y)
  let x : (orderedGluing (orderComplex P)).Simplex n := orderedOfVertices (val y).obj hm
    (s := Finset.univ.image (val y).obj) (mem_orderComplex_iff.mpr
      ⟨Finset.univ_nonempty.image _, by
        rw [Finset.coe_image, Finset.coe_univ, image_univ]
        exact hm.monotone.isChain_range⟩) fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hx : ((SSet.Subcomplex.topIso (nerve P)).symm ≪≫
      eqToIso (congrArg (fun A : (nerve P).Subcomplex => (A : SSet.{u}))
        (orderedSSet_orderComplex P).symm)).hom.app (op ⦋n⦌) (val y) = val x :=
    Subtype.ext ((topIso_symm_eqToIso_app _ (orderedSSet_orderComplex P) (val y)).trans
      (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _))
  refine Eq.trans ?_ (orderedRealizationHomeomorph_point (isOrderedComplex_orderComplex P) x t)
  refine congrArg (fun z => (orderedRealizationHomeomorph (isOrderedComplex_orderComplex P) z).1) ?_
  exact (SSet.toTop_map_toTopObjMk _ (val y) t).trans (congrArg (SSet.toTopObjMk · t) hx)

/-- **The homeomorphism between the nerve of the arrow picture of a poset and the order complex**
maps the point with coordinates `t` in a chain to the point with coordinates `t` of the simplex. -/
theorem posetSpaceHomeomorph_point [DecidableEq P] {n : ℕ} (s : (ofPoset P).nerve.Simplex n)
    (t : StdSimplex ℝ (Fin (n + 1))) :
    posetSpaceHomeomorph P (GluingData.point s t) = chainPoint s t := by
  refine (Nerve.orderComplexDualHomeomorph P).injective ?_
  refine ((Nerve.orderComplexDualHomeomorph P).apply_symm_apply _).trans ?_
  let s' := (nerveOfPosetIso P).hom.app (op ⦋n⦌ₛ) s
  have h₁ : GluingData.spaceHomeomorph (nerveOfPosetIso P) (GluingData.point s t) =
    GluingData.point s' t := GluingData.spaceMap_point _ s t
  refine (congrArg (fun z => posetNerveRealizationHomeomorph Pᵒᵈ
    (trispRealizationHomeomorph _ z)) h₁).trans ?_
  refine (congrArg (posetNerveRealizationHomeomorph Pᵒᵈ)
    (trispRealizationHomeomorph_point _ s' t)).trans ?_
  refine Subtype.ext ((posetNerveRealizationHomeomorph_point s' t).trans ?_)
  have h₂ : (val s').obj = OrderDual.toDual ∘ chainObj s :=
    congrArg (fun z => z.1) ((nondegenerateEquiv Pᵒᵈ n).apply_symm_apply (posetChainEquiv n s))
  rw [h₂]
  refine Eq.symm ((PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val
    (Nerve.orderComplexToDual P) _).trans ?_)
  rw [Nerve.coe_orderComplexToDual]
  exact Finsupp.mapDomain_comp.symm

/-- **The projection of the homotopy colimit of a diagram of subspaces to the order complex** is the
base projection. -/
theorem posetSpaceHomeomorph_baseProjection [DecidableEq P] {X : Type u} [TopologicalSpace X]
    {A : P → Set X} (hA : Antitone A) (z : hocolim (subspaceDiagram hA).toTrisp) :
    posetSpaceHomeomorph P (baseProjection _ z) = subspaceBase hA z := by
  obtain ⟨⟨⟨n, s⟩, t, x⟩, rfl⟩ :=
    (isQuotientMap_hocolimPoint (subspaceDiagram hA).toTrisp).surjective z
  refine (congrArg (posetSpaceHomeomorph P) (baseProjection_hocolimPoint _ s t x)).trans ?_
  exact (posetSpaceHomeomorph_point s t).trans (subspaceBase_hocolimPoint hA s t x).symm

/-- The homeomorphism between the space of the trisp of the barycentric subdivision of a complex and
the realization of the complex. -/
def subdivisionSpaceHomeomorph {ι : Type u} (K : AbstractSimplicialComplex ι) :
    (ofPoset (Face K)).nerve.Space ≃ₜ K.Realization :=
  letI := Classical.decEq (Face K)
  (posetSpaceHomeomorph (Face K)).trans (faceSubdivision K)

/-- **The projection of the homotopy colimit of the nerve diagram to the complex** is the base
projection. -/
theorem nerveBase_eq {ι X : Type u} [TopologicalSpace X] (K : AbstractSimplicialComplex ι)
    (U : ι → Set X) (z : hocolim (nerveDiagram K U)) :
    nerveBase K U z = subdivisionSpaceHomeomorph K (baseProjection _ z) :=
  letI := Classical.decEq (Face K)
  (congrArg (faceSubdivision K)
    (posetSpaceHomeomorph_baseProjection (antitone_faceInter K U) z)).symm

end TopComb
