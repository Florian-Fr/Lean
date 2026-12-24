module

public import TopComb.CechBorel.DualityComponents

/-!
# Components of spaces with finite dimensional cohomology in degree zero

`Cech.isClopen_connectedComponent_of_finiteDimensional`: if `Ȟ⁰(Y; k)` has finite dimension over a
field `k`, then the components of the paracompact Hausdorff space `Y` are open and closed. For
finite fields this is `Cech.isClopen_connectedComponent_of_finite`. It is used for the fixed point
sets of circle actions with rational coefficients.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Module

universe u

namespace TopComb.Cech

variable {k : Type} [Field k] {Y : Type u} [TopologicalSpace Y]

/-- The classes of degree zero that vanish outside of `U`. -/
def supportedClasses (k : Type) [Field k] (U : Set Y) : Submodule k (PairGroup k Y ∅ 0) :=
  LinearMap.ker (groupMap (R := k) (continuous_subtype_val : Continuous (Subtype.val : ↥Uᶜ → Y)) 0)

theorem supportedClasses_mono {U V : Set Y} (h : U ⊆ V) :
    supportedClasses k U ≤ supportedClasses k V := fun x hx => by
  have hc := continuous_inclusion (compl_subset_compl.2 h)
  refine (relMap_comp (k := k) (A := (∅ : Set ↥Vᶜ)) (B := (∅ : Set ↥Uᶜ)) (C := (∅ : Set Y)) hc
    continuous_subtype_val continuous_subtype_val (empty_subset _) (empty_subset _)
      (empty_subset _) x).trans ?_
  exact (congrArg _ hx).trans (map_zero _)

variable [T2Space Y] [ParacompactSpace Y]

/-- **The components are open and closed** if `Ȟ⁰(Y; k)` has finite dimension: an open and closed
set `U ∋ y` for which the space of the classes that vanish outside of `U` has least dimension is
the component of `y`. -/
theorem isClopen_connectedComponent_of_finiteDimensional
    [FiniteDimensional k (PairGroup k Y ∅ 0)] (y : Y) : IsClopen (connectedComponent y) := by
  obtain ⟨⟨Q, hQ, hy⟩, -, hmin⟩ := exists_minimalFor_of_wellFoundedLT (fun _ => True)
    (fun U : {U : Set Y // IsClopen U ∧ y ∈ U} => finrank k (supportedClasses k U.1))
      ⟨⟨univ, isClopen_univ, mem_univ y⟩, trivial⟩
  have hle : ∀ U : Set Y, IsClopen U → y ∈ U → Q ⊆ U := fun U hU hyU z hz => by
    by_contra hzU
    have h₁ := supportedClasses_mono (k := k) (inter_subset_left : Q ∩ U ⊆ Q)
    have h₂ := Submodule.eq_of_le_of_finrank_le h₁ (hmin (j := ⟨Q ∩ U, hQ.inter hU, hy, hyU⟩)
      trivial (Submodule.finrank_mono h₁))
    let W : {U : Set Y // IsClopen U} := ⟨Q ∩ Uᶜ, hQ.inter hU.compl⟩
    have h₃ : indicatorClass k W ∈ supportedClasses k (Q ∩ U) := h₂ ▸
      supportedClasses_mono (inter_subset_left : W.1 ⊆ Q)
        (restrict_compl_extendZero isClosed_empty W.2 _)
    have h₄ : groupMap (continuous_subtype_val : Continuous (Subtype.val : W.1 → Y)) 0
        (indicatorClass k W) = one PUnit.{1} W.1 k := restrict_extendZero isClosed_empty W.2 _
    have e₁ := groupMap_const_of_mem (show z ∈ W.1 from ⟨hz, hzU⟩) (indicatorClass k W)
    have e₂ := groupMap_const_of_mem (show z ∈ (Q ∩ U)ᶜ from fun h => hzU h.2)
      (indicatorClass k W)
    rw [h₄, groupMap_one] at e₁
    rw [LinearMap.mem_ker.1 h₃, map_zero, e₁] at e₂
    exact one_ne_zero_of_nonempty (k := k) (Y := PUnit.{u + 1}) e₂
  have hpre : PreconnectedSpace Q := preconnectedSpace_iff_clopen.2 fun s hs => by
    have key : ∀ s : Set Q, IsClopen s → (⟨y, hy⟩ : Q) ∈ s → s = univ := fun s hs hys => by
      have hs' : IsClopen (Subtype.val '' s) :=
        ⟨hQ.isClosed.isClosedMap_subtype_val _ hs.isClosed, hQ.isOpen.isOpenMap_subtype_val _
          hs.isOpen⟩
      refine eq_univ_of_forall fun z => ?_
      obtain ⟨z', hz', h⟩ := hle _ hs' ⟨_, hys, rfl⟩ z.2
      exact Subtype.ext h ▸ hz'
    by_cases hys : (⟨y, hy⟩ : Q) ∈ s
    · exact .inr (key s hs hys)
    · exact .inl (compl_univ_iff.1 (key sᶜ hs.compl hys))
  have h : connectedComponent y = Q := (hQ.connectedComponent_subset hy).antisymm
    ((isPreconnected_iff_preconnectedSpace.2 hpre).subset_connectedComponent hy)
  rwa [h]

end TopComb.Cech
