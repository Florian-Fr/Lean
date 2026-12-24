module

public import TopComb.Nerve.CategoricalProduct
public import TopComb.Nerve.FinitePosetCover
public import TopComb.Nerve.Generalized
public import TopComb.Nerve.OpenGluing
public import PaperLib.AlgebraicTopology.SimplicialComplex.HomotopyNerve

/-!
# Chapter 15, Section 4: nerves of coverings

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 15.4, pp. 267–271: paracompact spaces and
partitions of unity, the nerve lemma, the product and the categorical product of two simplicial
complexes, and the generalized nerve lemma.

A covering of a space `X` is a family `U : ι → Set X` of nonempty sets with `⋃ i, U i = univ`
(p. 266). Its nerve is `nerve U hU`, where `hU` states that the members are nonempty: the faces are
the nonempty finite sets `J` of indices with `⋂ i ∈ J, U i` nonempty. The realization of a complex
`K` is `K.Realization`, and `X ≃ₕ Y` is the type of homotopy equivalences.
-/

@[expose] public section

open AbstractSimplicialComplex Set TopComb Topology
open scoped ContinuousMap

namespace CombinatorialAlgebraicTopology

universe u v

/-! ### Partitions of unity -/

section Paracompact

variable {X : Type u} [TopologicalSpace X]

/-- **Definition 15.17** (p. 267). A space is paracompact if it is Hausdorff and every open covering
has a locally finite refinement. The refinement is an open covering, whose members lie in members of
the given covering. -/
def IsParacompact (X : Type u) [TopologicalSpace X] : Prop :=
  T2Space X ∧ ∀ (ι : Type u) (U : ι → Set X), (∀ i, (U i).Nonempty) → (∀ i, IsOpen (U i)) →
    ⋃ i, U i = univ → ∃ (κ : Type u) (V : κ → Set X), (∀ j, (V j).Nonempty) ∧ (∀ j, IsOpen (V j)) ∧
      ⋃ j, V j = univ ∧ LocallyFinite V ∧ ∀ j, ∃ i, V j ⊆ U i

/-- **Definition 15.17** (p. 267): paracompact spaces in the sense of the book are the Hausdorff
spaces that satisfy the condition `ParacompactSpace`. -/
theorem definition_15_17 : IsParacompact X ↔ T2Space X ∧ ParacompactSpace X := by
  refine and_congr_right fun _ => ⟨fun h => ⟨fun α s hs hc => ?_⟩, fun _ ι U _ hU hc => ?_⟩
  · obtain ⟨κ, V, -, hVo, hVc, hVf, hVs⟩ := h {a : α // (s a).Nonempty} (fun a => s a)
      (fun a => a.2) (fun a => hs a) (eq_univ_of_forall fun x => by
        obtain ⟨a, ha⟩ := mem_iUnion.1 (hc.symm ▸ mem_univ x)
        exact mem_iUnion.2 ⟨⟨a, x, ha⟩, ha⟩)
    exact ⟨κ, V, hVo, hVc, hVf, fun j => let ⟨a, ha⟩ := hVs j; ⟨a, ha⟩⟩
  · obtain ⟨κ, V, hVo, hVc, hVf, hVs⟩ := ParacompactSpace.locallyFinite_refinement ι U hU hc
    exact ⟨{j : κ // (V j).Nonempty}, fun j => V j, fun j => j.2, fun j => hVo j,
      eq_univ_of_forall fun x => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 (hVc.symm ▸ mem_univ x)
        exact mem_iUnion.2 ⟨⟨j, x, hj⟩, hj⟩,
      hVf.comp_injective Subtype.val_injective, fun j => hVs j⟩

/-- **Theorem 15.18** (existence of a partition of unity, p. 268), the second statement: a locally
finite open covering `U` of a paracompact space has a partition of unity, that is, a partition of
unity `φ` such that the closed support of `φ i` lies in `U i` for every `i`. -/
theorem theorem_15_18_locallyFinite [ParacompactSpace X] [T2Space X] {ι : Type v} (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : ⋃ i, U i = univ) (hf : LocallyFinite U) :
    ∃ φ : PartitionOfUnity ι X, φ.IsSubordinate U :=
  PartitionOfUnity.exists_isSubordinate_of_locallyFinite isClosed_univ U hU hf hcover.symm.subset

/-- **Theorem 15.18** (existence of a partition of unity, p. 268), the first statement: for every
open covering `U` of a paracompact space there is a partition of unity that is subordinate to `U`,
that is, a partition of unity for a locally finite open refinement `V` of `U`. -/
theorem theorem_15_18 [ParacompactSpace X] [T2Space X] {ι : Type v} (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : ⋃ i, U i = univ) :
    ∃ (V : ι → Set X), (∀ i, IsOpen (V i)) ∧ ⋃ i, V i = univ ∧ LocallyFinite V ∧
      (∀ i, V i ⊆ U i) ∧ ∃ φ : PartitionOfUnity ι X, φ.IsSubordinate V := by
  obtain ⟨V, hVo, hVc, hVf, hVU⟩ := precise_refinement U hU hcover
  exact ⟨V, hVo, hVc, hVf, hVU, theorem_15_18_locallyFinite V hVo hVc hVf⟩

end Paracompact

/-! ### Nerve lemmas -/

section NerveLemma

variable {X : Type u} [TopologicalSpace X] {ι : Type v}

/-- **Theorem 15.21** (nerve lemma, p. 269). If `U` is an open covering of the paracompact Hausdorff
space `X` such that every nonempty intersection of finitely many sets in `U` is contractible, then
`X` is homotopy equivalent to the nerve of `U`. The covering may be infinite. -/
theorem theorem_15_21 [ParacompactSpace X] [T2Space X] (U : ι → Set X) (hU : ∀ i, (U i).Nonempty)
    (hopen : ∀ i, IsOpen (U i)) (hcover : ⋃ i, U i = univ)
    (hcontr : ∀ J : Finset ι, J.Nonempty → (⋂ i ∈ J, U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ J, U i)) :
    Nonempty (X ≃ₕ (nerve U hU).Realization) :=
  nerveHomotopyEquiv_of_t2 U hopen hU hcover hcontr

/-- **Theorem 15.21** (nerve lemma, p. 269) for a finite open covering of a normal space. -/
theorem theorem_15_21_normal [NormalSpace X] [Finite ι] (U : ι → Set X)
    (hU : ∀ i, (U i).Nonempty) (hopen : ∀ i, IsOpen (U i)) (hcover : ⋃ i, U i = univ)
    (hcontr : ∀ J : Finset ι, J.Nonempty → (⋂ i ∈ J, U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ J, U i)) :
    Nonempty (X ≃ₕ (nerve U hU).Realization) :=
  Nerve.nonempty_homotopyEquiv_nerve_of_isOpen_cover hU hopen hcover hcontr

/-- An example for **Theorem 15.21** (p. 269) that shows why the space is assumed to be paracompact
and Hausdorff: a space with finitely many points and a covering of it by three open sets, all of
whose nonempty intersections are contractible, such that the space is not homotopy equivalent to the
nerve. -/
theorem theorem_15_21_example :
    ∃ (X : Type) (_ : TopologicalSpace X) (U : Fin 3 → Set X) (hU : ∀ i, (U i).Nonempty),
      Finite X ∧ (∀ i, IsOpen (U i)) ∧ ⋃ i, U i = univ ∧
        (∀ J : Finset (Fin 3), J.Nonempty → (⋂ i ∈ J, U i).Nonempty →
          ContractibleSpace ↥(⋂ i ∈ J, U i)) ∧
        IsEmpty (X ≃ₕ (nerve U hU).Realization) :=
  Nerve.exists_openCover_isEmpty_homotopyEquiv_nerve

/-- **Remark 15.22** (p. 269). The nerve lemma holds for finite covers of a CW complex by
subcomplexes. -/
theorem remark_15_22 [T2Space X] [CWComplex (univ : Set X)] [Finite ι]
    (A : ι → RelCWComplex.Subcomplex (univ : Set X)) (hA : ∀ i, (A i : Set X).Nonempty)
    (hcover : ⋃ i, (A i : Set X) = univ)
    (hcontr : ∀ J : Finset ι, J.Nonempty → (⋂ i ∈ J, (A i : Set X)).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ J, (A i : Set X))) :
    Nonempty (X ≃ₕ (nerve (fun i => (A i : Set X)) hA).Realization) :=
  Nerve.nonempty_homotopyEquiv_nerve_of_subcomplexes A hA hcover hcontr

end NerveLemma

/-! ### Products -/

section Product

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- **Proposition 15.23** (p. 269). For finite abstract simplicial complexes `K` and `L`, the direct
product `|K| × |L|` is homotopy equivalent to the categorical product `K ∏ L`. Only one of the
complexes has to be finite. -/
theorem proposition_15_23 (K : AbstractSimplicialComplex V) (L : AbstractSimplicialComplex W)
    (hK : K.faces.Finite) :
    Nonempty (K.Realization × L.Realization ≃ₕ (categoricalProduct K L).Realization) :=
  let ⟨e, _⟩ := exists_homotopyEquiv_categoricalProduct K L hK
  ⟨e.symm⟩

/-- **Proposition 15.23** (p. 269), with the map: the two projections of the categorical product
give a homotopy equivalence `|K ∏ L| → |K| × |L|`. -/
theorem proposition_15_23_map (K : AbstractSimplicialComplex V) (L : AbstractSimplicialComplex W)
    (hK : K.faces.Finite) :
    ∃ e : (categoricalProduct K L).Realization ≃ₕ K.Realization × L.Realization,
      e.toFun = prodProjMap K L :=
  exists_homotopyEquiv_categoricalProduct K L hK

end Product

/-! ### The generalized nerve lemma -/

section Generalized

variable {V : Type} [DecidableEq V]

/-- **Theorem 15.24** (generalized nerve lemma, p. 270). Let the simplicial complex `X` be covered
by nonempty subcomplexes `A₁, …, Aₙ`, and let the integer `k` be such that every intersection
`A_{i₁} ∩ ⋯ ∩ A_{iₜ}` of `t ≥ 1` of them is empty or `(k - t + 1)`-connected. Then `X` is
`k`-connected if and only if the nerve of the covering is `k`-connected. The complex may be
infinite; for `k < -1` the statement is trivial. -/
theorem theorem_15_24 {n : ℕ} (X : AbstractSimplicialComplex V)
    (A : Fin n → PreAbstractSimplicialComplex V) (hA : ∀ i, (A i).faces.Nonempty)
    (hX : ∀ σ, σ ∈ X ↔ ∃ i, σ ∈ A i) {k : ℤ}
    (h : ∀ J : Finset (Fin n), J.Nonempty → (⨅ i ∈ J, A i).faces = ∅ ∨
      ConnGE (Nerve.Poly (⨅ i ∈ J, A i)) (k - J.card + 1)) :
    ConnGE X.Realization k ↔ ConnGE (nerve (fun i => (A i).faces) hA).Realization k := by
  refine Nerve.connGE_realization_iff_nerve (fun i σ hσ => (hX σ).2 ⟨i, hσ⟩)
    (fun σ hσ => (hX σ).1 hσ) hA fun J hJ => ?_
  obtain ⟨hne, σ, hσ⟩ := mem_nerve_iff.1 hJ
  refine (h J hne).resolve_left fun h0 => ?_
  have hσ' : σ ∈ (⨅ i ∈ J, A i).faces := Nerve.mem_iInf_finset.2
    ⟨((A _).isRelLowerSet_faces (mem_iInter₂.1 hσ _ hne.choose_spec)).1, mem_iInter₂.1 hσ⟩
  rw [h0] at hσ'
  exact hσ'

end Generalized

end CombinatorialAlgebraicTopology
