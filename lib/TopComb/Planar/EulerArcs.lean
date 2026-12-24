module

public import TopComb.EulerCharacteristic.Additivity
public import TopComb.Cech.FiniteDisjointUnion
public import TopComb.Cech.ProjectiveRingGysin
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-!
# The first cohomology group of a union of finitely many arcs

Let `K` be a compact Hausdorff space that is the union of a finite set `P` and of `n` arcs: a
continuous map `g : {1, …, n} × [0,1] → K` sends exactly the end points into `P`, is injective on
the remaining points, and `K = P ∪ im g`. If `K` has `c` components, then `Ȟ¹(K; ℤ)` is finitely
generated and

`rank Ȟ¹(K; ℤ) = n - |P| + c`

(`TopComb.finrank_cohomology_one_arcs`). No embedding of `K` and no regularity of the arcs is
assumed. The proof compares the Euler characteristics of `K`, of `P` and of the pair `(K, P)`, which
is relatively homeomorphic to `{1, …, n} × ([0,1], {0,1})`.

The auxiliary statement `TopComb.nonempty_cohomology_fibres_equiv` is the additivity of Čech
cohomology for the partition of a compact space into the fibres of a map to `{1, …, c}`.
-/

noncomputable section

open CategoryTheory Set Topology Module unitInterval

namespace TopComb

open Cech

section Fibres

-- products of modules over `ℤ` carry the product structure
attribute [-instance] AddCommGroup.toIntModule

/-- **Additivity for a finite partition into open and closed sets**: for a continuous map `f` from
a compact Hausdorff space `X` to `{1, …, c}`, the group `Ȟⁿ(X; ℤ)` is the product of the groups
`Ȟⁿ(f⁻¹(i); ℤ)`. -/
theorem nonempty_cohomology_fibres_equiv (n : ℕ) :
    ∀ (c : ℕ) {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {f : X → Fin c}
      (_ : Continuous f), Nonempty (cohomology PUnit.{1} X ∅ intCoeff.{0} n ≃ₗ[ℤ]
        ((i : Fin c) → cohomology PUnit.{1} (f ⁻¹' {i}) ∅ intCoeff.{0} n))
  | 0, X, _, _, _, f, _ => by
    have : IsEmpty X := ⟨fun x => (f x).elim0⟩
    have := subsingleton_cohomology_of_isEmpty (G := PUnit.{1}) (∅ : Set X) .rel intCoeff.{0} n
    exact ⟨{ toFun := 0, map_add' := by simp
             map_smul' := fun _ _ => (smul_zero _).symm
             invFun := 0
             left_inv := fun _ => Subsingleton.elim _ _
             right_inv := fun _ => funext fun i => i.elim0 }⟩
  | c + 1, X, _, _, _, f, hf => by
    have h₁ : IsClosed (f ⁻¹' {0}) := (isClosed_discrete _).preimage hf
    have h₂ : IsClosed (f ⁻¹' {0}ᶜ) := (isClosed_discrete _).preimage hf
    have : CompactSpace (f ⁻¹' {0}ᶜ) := isCompact_iff_compactSpace.1 h₂.isCompact
    let f' : (f ⁻¹' {0}ᶜ : Set X) → Fin c := fun x => (f x).pred x.2
    have hf' : Continuous f' := by
      have : Continuous fun a : ({0}ᶜ : Set (Fin (c + 1))) => a.1.pred a.2 :=
        continuous_of_discreteTopology
      exact this.comp ((hf.comp continuous_subtype_val).subtype_mk fun x => x.2)
    obtain ⟨e⟩ := nonempty_cohomology_fibres_equiv n c hf'
    let E := disjointUnionEquiv (A := (∅ : Set X)) isClosed_empty h₁ h₂
      (by rw [← preimage_union, union_compl_self, preimage_univ]) intCoeff.{0}
      (by rw [← preimage_inter, inter_compl_self, preimage_empty]) n
    have hψ (i : Fin c) : f ⁻¹' {i.succ} ⊆ f ⁻¹' {0}ᶜ := fun x hx h =>
      Fin.succ_ne_zero i (hx.symm.trans h)
    have hψ' (i : Fin c) : (Subtype.val ⁻¹' (f ⁻¹' {i.succ}) : Set (f ⁻¹' {0}ᶜ : Set X)) =
        f' ⁻¹' {i} := by
      ext x
      exact (Fin.pred_eq_iff_eq_succ (hi := x.2)).symm
    let ψ (i : Fin c) : (f' ⁻¹' {i} : Set _) ≃ₜ (f ⁻¹' {i.succ} : Set X) :=
      (Homeomorph.setCongr (hψ' i).symm).trans (preimageValHomeomorphOfSubset (hψ i))
    let e' := LinearEquiv.piCongrRight fun i =>
      (cohomologyIsoOfHomeomorph .rel intCoeff.{0} n (ψ i).symm
        (A := ∅) (B := ∅) rfl).toLinearEquiv
    exact ⟨E.trans (((LinearEquiv.refl ℤ _).prodCongr (e.trans e')).trans (Fin.consLinearEquiv ℤ
      fun i => cohomology PUnit.{1} (f ⁻¹' {i}) ∅ intCoeff.{0} n))⟩

/-- `Ȟ⁰(X; ℤ) ≅ ℤ` for a connected Hausdorff space `X`. -/
theorem nonempty_cohomology_zero_equiv_int (X : Type) [TopologicalSpace X] [T2Space X]
    [ConnectedSpace X] : Nonempty (cohomology PUnit.{1} X ∅ intCoeff.{0} 0 ≃ₗ[ℤ] ℤ) := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  have : Unique ({x₀} : Set X) := Set.uniqueSingleton x₀
  have hr := bijective_cohomologyRestriction_singleton_zero intCoeff.{0} x₀
    (subsingleton_cohomology_zero_of_preconnected (singleton_nonempty x₀) _)
  exact ⟨((LinearEquiv.ofBijective _ hr).trans ((LinearEquiv.ofBijective _
    (bijective_pointCohomologyMap (Y := ({x₀} : Set X)) intCoeff.{0} 0)).symm.trans
      (pointEquiv intCoeff.{0}))).trans ULift.moduleEquiv⟩

/-- **`Ȟ⁰` counts components**: if the fibres of a continuous map from a compact Hausdorff space `X`
to `{1, …, c}` are connected, then `Ȟ⁰(X; ℤ)` is finitely generated of rank `c`. -/
theorem finite_and_finrank_cohomology_zero {c : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {f : X → Fin c} (hf : Continuous f) (hc : ∀ i, IsConnected (f ⁻¹' {i})) :
    Module.Finite ℤ (cohomology PUnit.{1} X ∅ intCoeff.{0} 0) ∧
      finrank ℤ (cohomology PUnit.{1} X ∅ intCoeff.{0} 0) = c := by
  obtain ⟨e⟩ := nonempty_cohomology_fibres_equiv 0 c hf
  have e' (i : Fin c) :
      Nonempty (cohomology PUnit.{1} (f ⁻¹' {i}) ∅ intCoeff.{0} 0 ≃ₗ[ℤ] ℤ) :=
    have := isConnected_iff_connectedSpace.1 (hc i)
    nonempty_cohomology_zero_equiv_int _
  let E := e.trans (LinearEquiv.piCongrRight fun i => (e' i).some)
  exact ⟨.equiv E.symm, by rw [E.finrank_eq, finrank_fin_fun]⟩

end Fibres

/-- **Vanishing for finite partitions into contractible pieces**: if the fibres of a continuous map
from a compact Hausdorff space `X` to `{1, …, c}` are contractible, then `Ȟⁿ⁺¹(X; ℤ) = 0`. -/
theorem subsingleton_cohomology_succ_of_fibres {c : ℕ} {X : Type} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {f : X → Fin c} (hf : Continuous f)
    (hc : ∀ i, ContractibleSpace (f ⁻¹' {i})) (n : ℕ) :
    Subsingleton (cohomology PUnit.{1} X ∅ intCoeff.{0} (n + 1)) := by
  obtain ⟨e⟩ := nonempty_cohomology_fibres_equiv (n + 1) c hf
  have h (i : Fin c) : Subsingleton (cohomology PUnit.{1} (f ⁻¹' {i}) ∅ intCoeff.{0} (n + 1)) := by
    have := hc i
    have : CompactSpace (f ⁻¹' {i}) :=
      isCompact_iff_compactSpace.1 ((isClosed_discrete _).preimage hf).isCompact
    have := ModuleCat.subsingleton_of_isZero (isZero_cohomology_point intCoeff.{0} n)
    exact (cohomologyIsoOfHomotopyEquiv .rel intCoeff.{0} (n + 1)
      (ContractibleSpace.hequiv (f ⁻¹' {i}) PUnit.{1}).some).toLinearEquiv.symm.toEquiv.subsingleton
  exact e.toEquiv.subsingleton

/-- A finite Hausdorff space has no cohomology in positive degrees. -/
theorem subsingleton_cohomology_succ_of_finite (T : Type) [TopologicalSpace T] [T2Space T]
    [Finite T] (n : ℕ) : Subsingleton (cohomology PUnit.{1} T ∅ intCoeff.{0} (n + 1)) := by
  obtain ⟨c, ⟨e⟩⟩ := Finite.exists_equiv_fin T
  refine subsingleton_cohomology_succ_of_fibres (f := e) continuous_of_discreteTopology
    (fun i => ?_) n
  have : Unique (e ⁻¹' {i}) :=
    { default := ⟨e.symm i, e.apply_symm_apply i⟩
      uniq := fun x => Subtype.ext (e.injective (x.2.trans (e.apply_symm_apply i).symm)) }
  infer_instance

section Arcs

variable (n : ℕ)

/-- The end points of `n` disjoint copies of the unit interval. -/
def arcEnds : Set (Fin n × I) := univ ×ˢ {0, 1}

theorem isClosed_arcEnds : IsClosed (arcEnds n) :=
  isClosed_univ.prod (toFinite _).isClosed

theorem ncard_arcEnds : (arcEnds n).ncard = 2 * n := by
  rw [arcEnds, ncard_prod, ncard_univ, Nat.card_fin, ncard_pair zero_ne_one, mul_comm]

/-- The cohomology of `n` disjoint copies of the unit interval. -/
theorem arcs_cohomology : CohomologyFG (Fin n × I) ∅ intCoeff.{0} ∧ eulerChar (Fin n × I) ∅ = n ∧
    ∀ k, Subsingleton (cohomology PUnit.{1} (Fin n × I) ∅ intCoeff.{0} (k + 1)) := by
  have hφ (i : Fin n) : (Prod.fst ⁻¹' {i} : Set (Fin n × I)) = range fun t : I => (i, t) := by
    ext ⟨j, t⟩
    simp [eq_comm]
  have hc (i : Fin n) : ContractibleSpace (Prod.fst ⁻¹' {i} : Set (Fin n × I)) := by
    rw [hφ i]
    have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
    exact (isEmbedding_prodMkRight i).toHomeomorph.contractibleSpace_iff.1 inferInstance
  have hv := subsingleton_cohomology_succ_of_fibres
    (continuous_fst : Continuous (Prod.fst : Fin n × I → Fin n)) hc
  obtain ⟨h₁, h₂⟩ := finite_and_finrank_cohomology_zero
    (continuous_fst : Continuous (Prod.fst : Fin n × I → Fin n)) fun i =>
      isConnected_iff_connectedSpace.2 (have := hc i; inferInstance)
  refine ⟨⟨fun i => ?_, 0, fun i hi => ?_⟩, ?_, hv⟩
  · cases i with
    | zero => exact h₁
    | succ i => have := hv i; infer_instance
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact hv i
  · rw [eulerChar_eq_sum 1 fun j hj => by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hj)
      exact hv i, Finset.sum_range_one, h₂]
    simp

/-- The cohomology of the pair of `n` disjoint copies of the unit interval and their end points. -/
theorem arcs_pair_cohomology : CohomologyFG (Fin n × I) (arcEnds n) intCoeff.{0} ∧
    eulerChar (Fin n × I) (arcEnds n) = -n ∧
    ∀ k, Subsingleton (cohomology PUnit.{1} (Fin n × I) (arcEnds n) intCoeff.{0} (k + 2)) := by
  obtain ⟨h₁, h₂, h₃⟩ := arcs_cohomology n
  have hB := isClosed_arcEnds n
  have : Finite (arcEnds n) := toFinite (univ ×ˢ {0, 1})
  obtain ⟨h₄, h₅⟩ := eulerChar_of_finite (arcEnds n)
  have hfg := cohomologyFG_triple_quotient hB (empty_subset _) h₁ h₄
  refine ⟨hfg, ?_, fun k => ⟨fun x y => sub_eq_zero.1 ?_⟩⟩
  · have := eulerChar_triple hB (empty_subset _) hfg h₄
    rw [preimage_empty, h₂, h₅, Nat.card_coe_set_eq, ncard_arcEnds] at this
    push_cast at this
    lia
  · have := h₃ (k + 1)
    have := subsingleton_cohomology_succ_of_finite (arcEnds n) k
    obtain ⟨z, hz⟩ := (exact_closedPair₃ _ _ (k + 1) hB (x - y)).1 (Subsingleton.elim _ _)
    rw [← hz, Subsingleton.elim z 0, map_zero]

variable {n} {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K] {P : Set K}
  {g : Fin n × I → K} {c : ℕ} {f : K → Fin c}

/-- **The first cohomology group of a union of finitely many arcs.** Let the compact Hausdorff space
`K` be the union of a finite set `P` and of the image of a continuous map
`g : {1, …, n} × [0,1] → K` that sends exactly the end points into `P` and is injective on the
other points. If `K` has the `c` components `f⁻¹(i)`, then `Ȟ¹(K; ℤ)` is finitely generated, of
rank `n - |P| + c`. -/
theorem finrank_cohomology_one_arcs (hP : P.Finite) (hg : Continuous g)
    (hgP : g ⁻¹' P = arcEnds n) (hcov : range g ∪ P = univ) (hinj : InjOn g (arcEnds n)ᶜ)
    (hf : Continuous f) (hc : ∀ i, IsConnected (f ⁻¹' {i})) :
    Module.Finite ℤ (cohomology PUnit.{1} K ∅ intCoeff.{0} 1) ∧
      finrank ℤ (cohomology PUnit.{1} K ∅ intCoeff.{0} 1) + P.ncard = n + c := by
  obtain ⟨h₁, h₂, h₃⟩ := arcs_pair_cohomology n
  rw [← hgP] at h₁ h₂ h₃ hinj
  have hPc := hP.isClosed
  have : Finite P := hP
  obtain ⟨h₄, h₅⟩ := eulerChar_of_finite P
  have hKP := (cohomologyFG_iff_of_relHomeomorph hg hPc hcov hinj).1 h₁
  have hK := cohomologyFG_triple_middle hPc (empty_subset _) hKP h₄
  have hχ := eulerChar_triple hPc (empty_subset _) hKP h₄
  rw [← eulerChar_eq_of_relHomeomorph hg hPc hcov hinj, h₂, preimage_empty, h₅,
    Nat.card_coe_set_eq] at hχ
  have hv (k : ℕ) : Subsingleton (cohomology PUnit.{1} K ∅ intCoeff.{0} (k + 2)) := by
    have := h₃ k
    have := (relHomeomorphEquiv intCoeff.{0} (k + 2) hg hPc hcov hinj).toEquiv.subsingleton
    have := subsingleton_cohomology_succ_of_finite P (k + 1)
    refine ⟨fun x y => sub_eq_zero.1 ?_⟩
    obtain ⟨z, hz⟩ := (exact_closedPair₁ _ _ (k + 2) hPc (x - y)).1 (Subsingleton.elim _ _)
    rw [← hz, Subsingleton.elim z 0, map_zero]
  obtain ⟨-, h₀⟩ := finite_and_finrank_cohomology_zero hf hc
  rw [eulerChar_eq_sum 2 fun j hj => by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
    exact hv i, Finset.sum_range_succ, Finset.sum_range_one, h₀] at hχ
  refine ⟨hK.1 1, ?_⟩
  push_cast at hχ
  lia

end Arcs

end TopComb
