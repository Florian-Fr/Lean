module

public import TopComb.BorelGeneralGroups.RelativeProducts
public import TauCeti.AlgebraicTopology.Cohomology.Excision

/-!
# Excision in the Borel cohomology of a topological group

Let `G` be a topological group and let `V` and `D` be invariant subsets of a `G`-space `X` whose
interiors cover `X`. Then the inclusion `(D, D ∩ V) → (X, V)` induces isomorphisms
`H*_G(X, V) ≅ H*_G(D, D ∩ V)` (T. tom Dieck, *Transformation Groups*, de Gruyter 1987, III.1,
p. 178).

* `TopComb.JoinBorel.excisionMap`: the map of Borel pairs;
* `TopComb.JoinBorel.isIso_excisionMap`: excision;
* `TopComb.JoinBorel.isIso_excisionMap_compl`: a closed invariant subset contained in an open
  invariant subset `V` can be removed from `X` and `V`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology MulAction TauCeti TopCat

namespace TopComb.JoinBorel

variable {G : Type} [Group G] [TopologicalSpace G] {X : Type} [TopologicalSpace X] [MulAction G X]

section Topology

variable [IsTopologicalGroup G] [ContinuousSMul G X] {A : SubMulAction G X}

/-- The Borel construction of a closed invariant subset is closed. -/
theorem isClosed_subspaceRange (hA : IsClosed (A : Set X)) : IsClosed (subspaceRange A) := by
  have hq : IsOpenQuotientMap (Quotient.mk (orbitRel G (MilnorJoin G × X))) :=
    isOpenQuotientMap_quotientMk
  refine hq.isQuotientMap.isClosed_preimage.1 ?_
  convert hA.preimage (continuous_snd (X := MilnorJoin G)) using 1
  ext z
  exact mk_mem_range_incl A z

/-- The Borel construction of an open invariant subset is open. -/
theorem isOpen_subspaceRange (hA : IsOpen (A : Set X)) : IsOpen (subspaceRange A) :=
  (isOpenEmbedding_incl A hA).isOpen_range

end Topology

section Excision

variable [IsTopologicalGroup G] [ContinuousSMul G X] (V D : SubMulAction G X)

/-- The interior of an invariant subset. -/
def interiorSub : SubMulAction G X where
  carrier := interior (V : Set X)
  smul_mem' g x hx := by
    have h : (g • · : X → X) ⁻¹' interior (V : Set X) = interior ((g • · : X → X) ⁻¹' V) :=
      (Homeomorph.smul g).preimage_interior _
    have hV : (g • · : X → X) ⁻¹' (V : Set X) = V := by
      ext y
      exact ⟨fun hy ↦ by simpa using V.smul_mem g⁻¹ hy, fun hy ↦ V.smul_mem g hy⟩
    exact (Set.ext_iff.1 (h.trans (congrArg interior hV)) x).2 hx

/-- The map of Borel pairs of the inclusion `(D, D ∩ V) → (X, V)`. -/
def excisionMap : pair (traceIn D V) ⟶ pair V :=
  inducedPair (traceIn D V) V (Volovikov.subMulActionIncl D) fun _ hx ↦ hx

variable {V D} {C : Type*} [Category C] [HasCoproducts.{0} C] [Abelian C] (R : C)
  (k : Type*) [Ring k] [Linear k C] (M : C)

/-- **Excision** (T. tom Dieck, *Transformation Groups*, III.1, p. 178): if the interiors of the
invariant subsets `V` and `D` cover `X`, then `H*_G(X, V) → H*_G(D, D ∩ V)` is an isomorphism. -/
theorem isIso_excisionMap (h : interior (V : Set X) ∪ interior (D : Set X) = univ) (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) (excisionMap V D) n) := by
  let F : Bool → SubMulAction G X := fun i ↦ if i then interiorSub V else interiorSub D
  have hfst : TopPair.Hom.fst (excisionMap V D) = ofHom (incl D) := inducedPair_fst _ _ _ _
  refine TopPair.isIso_singularCohomologyMap_of_open_cover (excisionMap V D) ?_ ?_
    (fun i ↦ subspaceRange (F i)) ?_ ?_ ?_ n
  · rw [hfst]
    exact isEmbedding_incl D
  · intro x hx
    rw [hfst] at hx
    exact (preimage_incl_subspaceRange D V).subset hx
  · intro i
    exact isOpen_subspaceRange (by cases i <;> exact isOpen_interior)
  · refine eq_univ_of_forall fun z ↦ ?_
    induction z using Quotient.inductionOn with | _ z
    rcases (Set.ext_iff.1 h z.2).2 (mem_univ _) with hz | hz
    · exact mem_iUnion.2 ⟨true, (mk_mem_range_incl (interiorSub V) z).2 hz⟩
    · exact mem_iUnion.2 ⟨false, (mk_mem_range_incl (interiorSub D) z).2 hz⟩
  · rintro (_ | _)
    · refine Or.inr ?_
      rw [hfst]
      exact subspaceRange_mono (A := interiorSub D) interior_subset
    · exact Or.inl (subspaceRange_mono (A := interiorSub V) interior_subset)

/-- Excision of a closed invariant subset `A` contained in an open invariant subset `V`:
`H*_G(X, V) ≅ H*_G(X ∖ A, V ∖ A)`. -/
theorem isIso_excisionMap_compl {A : SubMulAction G X} (hV : IsOpen (V : Set X))
    (hA : IsClosed (A : Set X)) (hAV : A ≤ V) (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (excisionMap V (subMulActionCompl A)) n) := by
  refine isIso_excisionMap R k M ?_ n
  have hA' : interior (subMulActionCompl A : Set X) = (A : Set X)ᶜ := hA.isOpen_compl.interior_eq
  rw [hV.interior_eq, hA']
  exact eq_univ_of_forall fun x ↦ (em (x ∈ A)).imp (fun hx ↦ hAV hx) id

end Excision

end TopComb.JoinBorel
