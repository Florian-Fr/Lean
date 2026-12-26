module

public import PaperLib.AlgebraicTopology.Sphere.MooreBouquet
public import TopComb.CohenMacaulay.Join
public import TopComb.Connectivity.Bridge
public import TopComb.Connectivity.Glue
public import TopComb.CW.MaximalTree
public import TopComb.FiniteSpaces.Examples
public import TopComb.Index.Conn
public import TopComb.SimplicialTopology.JoinConnectivity
public import TopComb.SimplicialTopology.JoinRealization
public import TopComb.SimplicialTopology.ReducedHomology

/-!
# Homology and homotopy type of simplicial complexes

Consequences of the theorems of Hurewicz and Whitehead for simplicial complexes `K`, finite or not,
in terms of the reduced simplicial homology with integer coefficients.

* `isConnBelow_iff_isAcyclicBelow_int`: for `m ≥ 2` the space of `K` is `(m - 1)`-connected if and
  only if it is simply connected and `H̃_i(K; ℤ) = 0` for `i < m`.
* `contractibleSpace_iff_isAcyclicBelow_int`: the space of `K` is contractible if and only if it is
  simply connected and `H̃_i(K; ℤ) = 0` for all `i`.
* `nonempty_homotopyEquiv_sphereWedge_of_reducedHomology`: if the space of `K` is simply connected
  and the reduced homology is concentrated in one degree `d ≥ 2` and free there, then the space is
  homotopy equivalent to a wedge of `d`-spheres.
* `connGE_join`: if `K` is `k`-connected and `L` is `l`-connected, then `K * L` is
  `(k + l + 2)`-connected.
* `exists_finite_connGE_not_homotopyEquiv_sphereWedge`: a finite `T₀` space that is `k`-connected
  for all `k` and that is not contractible and not homotopy equivalent to a wedge of spheres. So the
  first statements need spaces of the homotopy type of a complex.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti TopologicalSpace
open CategoryTheory
open scoped ContinuousMap

namespace TopComb.SimplicialTopology

section Homology

variable {α : Type} {K : AbstractSimplicialComplex α}

/-- The singular homology of the space of `K` in positive degrees is the reduced simplicial
homology. -/
theorem isZero_singularHomology_iff_subsingleton_reducedHomology [LinearOrder α] (i : ℕ) :
    Limits.IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (i + 1)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of K.Realization)) ↔
        Subsingleton (ReducedHomology ℤ K.toPreAbstractSimplicialComplex (i + 2)) := by
  obtain ⟨e⟩ := nonempty_homology_succ_equiv ℤ K i
  rw [ModuleCat.isZero_iff_subsingleton]
  exact ((orderedSimplicialHomologyIsoSingularHomology K ℤ (i + 1)).symm.toLinearEquiv.trans
    e).toEquiv.subsingleton_congr

/-- **The theorem of Hurewicz for complexes.** For `m ≥ 2` the space of `K` is `(m - 1)`-connected
if and only if it is simply connected and the reduced integral homology vanishes in the degrees
below `m`. -/
theorem isConnBelow_iff_isAcyclicBelow_int {m : ℕ} (hm : 2 ≤ m) :
    IsConnBelow m K.Realization ↔ IsAcyclicBelow ℤ K.toPreAbstractSimplicialComplex (m + 1) ∧
      SimplyConnectedSpace K.Realization := by
  let _ : LinearOrder α := IsWellOrder.linearOrder WellOrderingRel
  refine ⟨fun h => ⟨isAcyclicBelow_int_of_realization K h,
    isConnBelow_two_iff_simplyConnectedSpace.1 (h.mono hm)⟩, fun ⟨h, _⟩ => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  refine isConnBelow_add_two_of_homology fun j hj₂ hj => ?_
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  exact (isZero_singularHomology_iff_subsingleton_reducedHomology i).2
    (isAcyclicBelow_iff_subsingleton_reducedHomology.1 h _ (by omega))

/-- **The theorem of Whitehead for complexes.** The space of `K` is contractible if and only if it
is simply connected and the reduced integral homology vanishes. -/
theorem contractibleSpace_iff_isAcyclicBelow_int : ContractibleSpace K.Realization ↔
    (∀ m, IsAcyclicBelow ℤ K.toPreAbstractSimplicialComplex m) ∧
      SimplyConnectedSpace K.Realization := by
  let _ : LinearOrder α := IsWellOrder.linearOrder WellOrderingRel
  let _ := K.realizationCWComplex
  have : CWType K.Realization := inferInstance
  constructor
  · intro h
    have h' (m : ℕ) : IsConnBelow m K.Realization :=
      connGE_sub_one_iff.1 (contractibleSpace_iff_forall_connGE.1 h _)
    exact ⟨fun m => (isAcyclicBelow_int_of_realization K (h' m)).mono m.le_succ,
      isConnBelow_two_iff_simplyConnectedSpace.1 (h' 2)⟩
  · rintro ⟨h, hs⟩
    refine contractibleSpace_iff_forall_connGE.2 fun k => ?_
    refine (connGE_sub_one_iff.2 ((isConnBelow_iff_isAcyclicBelow_int
      (le_max_left 2 (k + 1).toNat)).2 ⟨h _, hs⟩)).mono ?_
    have := le_max_right 2 (k + 1).toNat
    have := Int.self_le_toNat (k + 1)
    omega

/-- **Moore spaces of free groups.** If the space of `K` is simply connected, `d ≥ 2`, the group
`H̃_i(K; ℤ)` vanishes for `i ≠ d`, and `H̃_d(K; ℤ)` is free on a set `J`, then the space of `K` is
homotopy equivalent to the wedge of the family of `d`-spheres indexed by `J`. -/
theorem nonempty_homotopyEquiv_sphereWedge_of_reducedHomology [LinearOrder α]
    [SimplyConnectedSpace K.Realization] {d : ℕ} (hd : 2 ≤ d) {J : Type}
    (h : ∀ j ≠ d + 1, Subsingleton (ReducedHomology ℤ K.toPreAbstractSimplicialComplex j))
    (e : ReducedHomology ℤ K.toPreAbstractSimplicialComplex (d + 1) ≃ₗ[ℤ] (J →₀ ℤ)) :
    Nonempty (K.Realization ≃ₕ TopCat.sphereWedge.{0} fun _ : J => d) := by
  let _ := K.realizationCWComplex
  have : CWType K.Realization := inferInstance
  obtain ⟨i, rfl⟩ : ∃ i, d = i + 1 := ⟨d - 1, by omega⟩
  obtain ⟨e'⟩ := nonempty_homology_succ_equiv ℤ K i
  refine TopCat.nonempty_homotopyEquiv_sphereWedge_of_homologyEquiv hd (fun k hk hkd => ?_)
    (((orderedSimplicialHomologyIsoSingularHomology K ℤ (i + 1)).symm.toLinearEquiv.trans
      e').trans e)
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact (isZero_singularHomology_iff_subsingleton_reducedHomology k).2 (h _ (by omega))

end Homology

/-! ### Joins -/

section Joins

variable {α β : Type} {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}

theorem connGE_join_of_le_neg_two {k l : ℤ} (hk : k ≤ -2) (hL : ConnGE L.Realization l) :
    ConnGE (K.join L).Realization (k + l + 2) := by
  classical
  rcases isEmpty_or_nonempty α with hα | hα
  · refine (hL.of_homeomorph (realizationHomeomorphOfEquiv (K := L) (K' := K.join L)
      (Equiv.emptySum α β).symm fun σ => ?_).symm).mono (by omega)
    have hl : (σ.map (Equiv.emptySum α β).symm.toEmbedding).toLeft = ∅ :=
      Finset.eq_empty_of_isEmpty _
    have hr : (σ.map (Equiv.emptySum α β).symm.toEmbedding).toRight = σ := by
      ext x
      simp
    rw [AbstractSimplicialComplex.mem_join_iff, hl, hr, Finset.map_nonempty]
    refine ⟨fun ⟨h1, _, h2⟩ => h2.resolve_left h1.ne_empty, fun h =>
      ⟨(L.isRelLowerSet_faces h).1, .inl rfl, .inr h⟩⟩
  · rcases le_or_gt l (-2) with hl | hl
    · exact connGE_of_le_neg_two (by omega)
    obtain ⟨b, rfl⟩ : ∃ b : ℕ, l = (b : ℤ) - 1 := ⟨(l + 1).toNat, by omega⟩
    have h0 : IsConnBelow 0 K.Realization :=
      (isConnBelow_zero _).2 ⟨K.vertex (Classical.arbitrary α)⟩
    exact (connGE_sub_one_iff.2 (isConnBelow_join_of_infinite h0
      (connGE_sub_one_iff.1 hL))).mono (by push_cast; omega)

/-- **Connectivity of joins.** If the space of `K` is `k`-connected and the space of `L` is
`l`-connected, then the space of `K * L` is `(k + l + 2)`-connected, for all integers `k` and `l`.
The complexes may be empty or infinite. -/
theorem connGE_join {k l : ℤ} (hK : ConnGE K.Realization k) (hL : ConnGE L.Realization l) :
    ConnGE (K.join L).Realization (k + l + 2) := by
  rcases le_or_gt k (-2) with hk | hk
  · exact connGE_join_of_le_neg_two hk hL
  rcases le_or_gt l (-2) with hl | hl
  · have h := (connGE_join_of_le_neg_two (L := K) (K := L) hl hK).of_homeomorph
      (joinCommHomeomorph K L)
    rwa [add_comm k l]
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, k = (a : ℤ) - 1 := ⟨(k + 1).toNat, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, l = (b : ℤ) - 1 := ⟨(l + 1).toNat, by omega⟩
  have h := connGE_sub_one_iff.2 (isConnBelow_join_of_infinite (connGE_sub_one_iff.1 hK)
    (connGE_sub_one_iff.1 hL))
  exact h.mono (by push_cast; omega)

end Joins

/-! ### Spaces that are not of the homotopy type of a complex -/

/-- There is a finite `T₀` space that is `k`-connected for all `k`, but not contractible, and not
homotopy equivalent to a wedge of spheres of the same dimension. -/
theorem exists_finite_connGE_not_homotopyEquiv_sphereWedge :
    ∃ (X : Type) (_ : TopologicalSpace X), Finite X ∧ T0Space X ∧ (∀ k, ConnGE X k) ∧
      ¬ ContractibleSpace X ∧
        ∀ (J : Type) (d : ℕ), IsEmpty (X ≃ₕ TopCat.sphereWedge.{0} fun _ : J => d) := by
  obtain ⟨X, _, hfin, hT0, hw, hc⟩ := FiniteSpaces.exists_not_contractibleSpace
  have hX (k : ℤ) : ConnGE X k := by
    refine ConnGE.mono (k := k.toNat) (connGE_natCast_iff.2 (hw.isNConnected_space_iff.2 ?_))
      (Int.self_le_toNat k)
    exact connGE_natCast_iff.1 (connGE_of_contractibleSpace _)
  refine ⟨X, _, hfin, hT0, hX, hc, fun J d => ⟨fun e => hc ?_⟩⟩
  have : CWType (TopCat.sphereWedge.{0} fun _ : J => d) := TopCat.cwType_sphereWedge _
  have := contractibleSpace_iff_forall_connGE.2 fun k => (hX k).of_homotopyEquiv e.symm
  exact e.contractibleSpace

end TopComb.SimplicialTopology
