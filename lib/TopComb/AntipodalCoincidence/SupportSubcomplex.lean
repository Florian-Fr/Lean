module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic
public import TopComb.Index.CarrierExtension
public import TauCeti.AlgebraicTopology.Cellular.Dimension
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
public import TauCeti.Topology.CWComplex.Classical.Subcomplex

@[expose] public section

/-!
# Subcomplexes of a realization given by a condition on supports

Let `P` be an abstract simplicial complex and `S` a condition on finite sets of vertices that
passes from a face of `P` to its nonempty subsets. The points of `|P|` whose support satisfies `S`
(`TopComb.AntipodalCoincidence.supportSet`) form a subcomplex of the CW structure of `|P|` (for
linearly ordered vertices, `supportSubcomplex`): its cells are the faces satisfying `S`. Two
homological consequences, with integer coefficients (the CW structure uses an order of the
vertices; the statements do not, and the `_of_linearOrder` forms are the ordered versions):

* `injective_singularHomologyMap_supportSet`: if every face of `P` that does not satisfy `S` has
  at most `d + 1` vertices, the inclusion of the subcomplex induces an injective map on `H_d`. The
  pair (`|P|`, subcomplex) has no relative cells above dimension `d`, so `H_{d+1}` of the pair
  vanishes and the long exact sequence of the pair gives injectivity.
* `singularHomologyMap_supportSet_eq_zero`: if every face satisfying `S` has at most `d + 1`
  vertices, every map into the subcomplex induces zero on `H_n` for `n > d`.
-/

noncomputable section

open Set Topology CategoryTheory Limits

namespace TopComb.AntipodalCoincidence

open AbstractSimplicialComplex

variable {V : Type} [LinearOrder V] (P : AbstractSimplicialComplex V)

/-- The points of `|P|` whose support satisfies `S`. -/
def supportSet (S : Finset V → Prop) : Set P.Realization := {x | S x.1.support}

/-- A condition on faces that passes from a face of `P` to its nonempty subsets. -/
def DownClosed (S : Finset V → Prop) : Prop :=
  ∀ σ ∈ P, S σ → ∀ τ : Finset V, τ ⊆ σ → τ.Nonempty → S τ

attribute [local instance] realizationCWComplex

/-- The subcomplex of the CW structure of `|P|` on the points whose support satisfies `S`. -/
def supportSubcomplex (S : Finset V → Prop) (hS : DownClosed P S) :
    CWComplex.Subcomplex (univ : Set P.Realization) :=
  CWComplex.Subcomplex.mk' _ (supportSet P S) (fun n => {c | S (realizationCellEquiv P n c).1.1})
    (fun n c => by
      intro x hx
      have h := closedCell_realizationCellEquiv_symm P (realizationCellEquiv P n c)
      rw [Equiv.symm_apply_apply] at h
      have hx' : x ∈ ({x : Realization P | x.1.support ⊆ (realizationCellEquiv P n c).1.1} :
          Set _) := h ▸ hx
      exact hS _ (realizationCellEquiv P n c).1.2 c.2 _ hx' (CarrierExtension.support_nonempty x))
    (by
      ext x
      simp only [mem_iUnion]
      constructor
      · rintro ⟨n, c, hx⟩
        have h := openCell_realizationCellEquiv_symm P (realizationCellEquiv P n c)
        rw [Equiv.symm_apply_apply] at h
        have hx' : x ∈ ({x : Realization P | x.1.support = (realizationCellEquiv P n c).1.1} :
            Set _) := h ▸ hx
        change S x.1.support
        rw [show x.1.support = _ from hx']
        exact c.2
      · intro hx
        have hface : x.1.support ∈ P := support_mem P x
        let n := x.1.support.card - 1
        have hcard : x.1.support.card = n + 1 :=
          (Nat.sub_add_cancel (Finset.card_pos.mpr (CarrierExtension.support_nonempty x))).symm
        let c : RealizationCell P n := ⟨⟨x.1.support, hface⟩, hcard⟩
        refine ⟨n, ⟨(realizationCellEquiv P n).symm c, by
          change S ((realizationCellEquiv P n) ((realizationCellEquiv P n).symm c)).1.1
          rw [Equiv.apply_symm_apply]
          exact hx⟩, ?_⟩
        have h := openCell_realizationCellEquiv_symm P c
        change x ∈ RelCWComplex.openCell n ((realizationCellEquiv P n).symm c)
        rw [h]
        rfl)

theorem coe_supportSubcomplex (S : Finset V → Prop) (hS : DownClosed P S) :
    ((supportSubcomplex P S hS : CWComplex.Subcomplex (univ : Set P.Realization)) :
      Set P.Realization) = supportSet P S := rfl

/-- The inclusion of `univ` into a space is a homeomorphism, so it induces a bijection on
singular homology. -/
theorem singularHomologyMap_subtypeVal_univ_bijective (X : Type) [TopologicalSpace X] (d : ℕ) :
    Function.Bijective (ContinuousMap.singularHomologyMap ℤ d
      (ContinuousMap.subtypeVal (univ : Set X))) := by
  let e := Homeomorph.Set.univ X
  have h1 : (ContinuousMap.subtypeVal (univ : Set X)) = (⟨e, e.continuous⟩ : C(univ, X)) := rfl
  have hinv : ∀ y, ContinuousMap.singularHomologyMap ℤ d (⟨e.symm, e.symm.continuous⟩ : C(X, univ))
      (ContinuousMap.singularHomologyMap ℤ d (⟨e, e.continuous⟩ : C(univ, X)) y) = y := by
    intro y
    rw [← ContinuousMap.singularHomologyMap_comp]
    have : (⟨e.symm, e.symm.continuous⟩ : C(X, univ)).comp (⟨e, e.continuous⟩ : C(univ, X)) =
        ContinuousMap.id _ := by
      ext x; simp
    rw [this, ContinuousMap.singularHomologyMap_id]
  have hinv' : ∀ y, ContinuousMap.singularHomologyMap ℤ d (⟨e, e.continuous⟩ : C(univ, X))
      (ContinuousMap.singularHomologyMap ℤ d (⟨e.symm, e.symm.continuous⟩ : C(X, univ)) y) = y := by
    intro y
    rw [← ContinuousMap.singularHomologyMap_comp]
    have : (⟨e, e.continuous⟩ : C(univ, X)).comp (⟨e.symm, e.symm.continuous⟩ : C(X, univ)) =
        ContinuousMap.id _ := by
      ext x; simp
    rw [this, ContinuousMap.singularHomologyMap_id]
  rw [h1]
  exact ⟨Function.LeftInverse.injective hinv, Function.RightInverse.surjective hinv'⟩

open TauCeti in
/-- If every face of `P` outside `S` has at most `d + 1` vertices, the inclusion of the support
subcomplex induces an injective map on `H_d(-; ℤ)`. -/
theorem injective_singularHomologyMap_supportSet_of_linearOrder (S : Finset V → Prop)
    (hS : DownClosed P S) {d : ℕ} (hdim : ∀ σ ∈ P, ¬ S σ → σ.card ≤ d + 1) :
    Function.Injective (ContinuousMap.singularHomologyMap ℤ d
      (ContinuousMap.subtypeVal (supportSet P S))) := by
  let E := supportSubcomplex P S hS
  have hcells : ∀ m, d < m →
      IsEmpty (@RelCWComplex.cell _ _ (univ : Set P.Realization) E E.relCWComplex m) := by
    intro m hm
    refine ⟨fun c₀ => ?_⟩
    let c : ↥(E.I m)ᶜ := E.relCWComplexCellEquiv m c₀
    have hnot : ¬ S (realizationCellEquiv P m c.1).1.1 := c.2
    have hc := (realizationCellEquiv P m c.1).2
    have := hdim _ (realizationCellEquiv P m c.1).1.2 hnot
    omega
  let hE : RelCWComplex (univ : Set P.Realization) (E : Set P.Realization) := E.relCWComplex
  have hzero := isZero_singularHomology_complexBasePair_of_isEmpty_cell_gt
    (univ : Set P.Realization) (ModuleCat.of ℤ ℤ) hcells (Nat.lt_succ_self d)
  have hmono := (complexBasePair (univ : Set P.Realization)).mono_homologyMap_map_of_isZero
    (ModuleCat.of ℤ ℤ) hzero
  rw [complexBasePair_eq_ofInclusion] at hmono
  have hinj : Function.Injective (ContinuousMap.singularHomologyMap ℤ d
      (ContinuousMap.inclusion (subset_univ (supportSet P S)))) :=
    (ModuleCat.mono_iff_injective _).1 hmono
  have hcomp : ContinuousMap.subtypeVal (supportSet P S) =
      (ContinuousMap.subtypeVal (univ : Set P.Realization)).comp
        (ContinuousMap.inclusion (subset_univ (supportSet P S))) := rfl
  rw [hcomp, ContinuousMap.singularHomologyMap_comp']
  exact (singularHomologyMap_subtypeVal_univ_bijective P.Realization d).1.comp hinj

open TauCeti in
/-- If every face of `P` satisfying `S` has at most `d + 1` vertices, every map into the support
subcomplex induces zero on `H_n(-; ℤ)` for `n > d`. -/
theorem singularHomologyMap_supportSet_eq_zero_of_linearOrder (S : Finset V → Prop)
    (hS : DownClosed P S)
    {d n : ℕ} (hdim : ∀ σ ∈ P, S σ → σ.card ≤ d + 1) (hn : d < n) {Y : Type}
    [TopologicalSpace Y] (g : C(Y, supportSet P S)) :
    ContinuousMap.singularHomologyMap ℤ n g = 0 := by
  let E := supportSubcomplex P S hS
  have hcells : ∀ m, d < m → IsEmpty (RelCWComplex.cell (E : Set P.Realization) m) := by
    intro m hm
    refine ⟨fun c₀ => ?_⟩
    rw [CWComplex.Subcomplex.cell_def] at c₀
    have hyes : S (realizationCellEquiv P m c₀.1).1.1 := c₀.2
    have hc := (realizationCellEquiv P m c₀.1).2
    have := hdim _ (realizationCellEquiv P m c₀.1).1.2 hyes
    omega
  have hzero := isZero_singularHomology_of_isEmpty_cell_gt (E : Set P.Realization)
    (ModuleCat.of ℤ ℤ) hcells hn
  have hsub : Subsingleton (((singularChains ℤ).obj
      (TopCat.of (supportSet P S))).homology n) :=
    (ModuleCat.subsingleton_of_isZero hzero)
  ext x
  exact Subsingleton.elim _ _

/-! ### Statements without a vertex order

The CW structure needs a linear order on the vertices; the conclusions do not depend on it, so any
order (here a well-order) can be used. -/

section Unordered

variable {W : Type} (Q : AbstractSimplicialComplex W)

/-- If every face of `Q` outside `S` has at most `d + 1` vertices, the inclusion of the support
subcomplex induces an injective map on `H_d(-; ℤ)`. -/
theorem injective_singularHomologyMap_supportSet (S : Finset W → Prop) (hS : DownClosed Q S)
    {d : ℕ} (hdim : ∀ σ ∈ Q, ¬ S σ → σ.card ≤ d + 1) :
    Function.Injective (ContinuousMap.singularHomologyMap ℤ d
      (ContinuousMap.subtypeVal (supportSet Q S))) :=
  letI : LinearOrder W := IsWellOrder.linearOrder WellOrderingRel
  injective_singularHomologyMap_supportSet_of_linearOrder Q S hS hdim

/-- If every face of `Q` satisfying `S` has at most `d + 1` vertices, every map into the support
subcomplex induces zero on `H_n(-; ℤ)` for `n > d`. -/
theorem singularHomologyMap_supportSet_eq_zero (S : Finset W → Prop) (hS : DownClosed Q S)
    {d n : ℕ} (hdim : ∀ σ ∈ Q, S σ → σ.card ≤ d + 1) (hn : d < n) {Y : Type}
    [TopologicalSpace Y] (g : C(Y, supportSet Q S)) :
    ContinuousMap.singularHomologyMap ℤ n g = 0 :=
  letI : LinearOrder W := IsWellOrder.linearOrder WellOrderingRel
  singularHomologyMap_supportSet_eq_zero_of_linearOrder Q S hS hdim hn g

end Unordered

end TopComb.AntipodalCoincidence
