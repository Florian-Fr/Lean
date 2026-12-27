module

public import TopComb.ConfigurationCategory.EuclideanConfigurations
public import TopComb.ConfigurationIndex.FreeOrbitVanishing
public import TopComb.ConfigurationIndex.IndexIdeal
public import TopComb.ConfigurationIndex.TupleAction
public import TopComb.ConvexEquipartitions.ModelMapDimension

/-!
# The index of a configuration space in high degrees

Let `V` be a real vector space of dimension `d ≥ 1` and let a finite group `G` act faithfully on a
finite set `ι` with `n` elements. The group acts freely on the configuration space `F(V, ι)`, and
there is a `G`-map from `F(V, ι)` to a finite simplicial complex of dimension `(d - 1)(n - 1)` with a
free action of `G`. Hence `H^m(BG; k) → H^m(F(V, ι)_G; k)` is zero for `m > (d - 1)(n - 1)` and every
field `k`:

* `exists_equivariantMap_realization`: the `G`-map to the realization of the complex of cells;
* `cohomologyMap_borelBaseProj_injTuple_eq_zero`: the homomorphism is zero in high degrees;
* `degreeIdeal_le_indexIdeal_injTuple`: the index of `F(V, ι)` contains
  `H^{≥ (d - 1)(n - 1) + 1}(BG; k)`.

References: P. V. M. Blagojević, W. Lück, G. M. Ziegler, *Equivariant topology of configuration
spaces*, J. Topology 8 (2015), 414–456, arXiv:1207.2852, Sections 3 and 6;
P. V. M. Blagojević, G. M. Ziegler, *Convex equipartitions via equivariant obstruction theory*,
Israel J. Math. 200 (2014), 49–77, for the complex of cells.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti AlgebraicTopology TopComb.ConfigurationCohomology
  TopComb.ConvexEquipartitions TopComb.ConfigurationCategory TopComb.InverseBundle

namespace TopComb.ConfigurationIndex

variable {G ι V : Type} [Group G] [MulAction G ι] [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ}

/-- **A free complex under the configuration space.** Let a finite group `G` act faithfully on a set
`ι` with `n ≥ 2` elements and let `V` be a real vector space of dimension `d ≥ 1`. There is a compact
`G`-space `X`, the realization of a finite simplicial complex of dimension at most
`(d - 1)(n - 1)`, with a free action of `G` and a `G`-map `F(V, ι) → X`. -/
theorem exists_equivariantMap_realization [Finite ι] [FaithfulSMul G ι] (hn : 2 ≤ Nat.card ι)
    (hd : 1 ≤ d) (hV : Module.finrank ℝ V = d) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : MulAction G X) (_ : ContinuousConstSMul G X)
      (_ : EquivariantMap G (InjTuple V ι) X), IsENR X ∧
        HasCoveringDimLE X ((d - 1) * (Nat.card ι - 1)) ∧
          ∀ (g : G) (x : X), g • x = x → g = 1 := by
  classical
  let f : ι ≃ Fin (Nat.card ι) := Finite.equivFin ι
  let ψ : G →* Equiv.Perm (Fin (Nat.card ι)) :=
    (Equiv.permCongrHom f).toMonoidHom.comp (MulAction.toPermHom G ι)
  have hψ (g : G) (i : ι) : ψ g (f i) = f (g • i) := by
    change f (g • f.symm (f i)) = _
    rw [f.symm_apply_apply]
  have hψinj (g : G) (h : ψ g = 1) : g = 1 := by
    refine FaithfulSMul.eq_of_smul_eq_smul (α := ι) fun i => f.injective ?_
    rw [← hψ, h, one_smul]
    rfl
  let A : MulAction (Equiv.Perm (Fin (Nat.card ι))) (Realization (cellComplex d (Nat.card ι))) :=
    cellComplexAction d (Nat.card ι)
  have hA (σ : Equiv.Perm (Fin (Nat.card ι))) (x : Realization (cellComplex d (Nat.card ι))) :
      (σ • x).1 = AKS.pAct σ x.1 := rfl
  obtain ⟨g, -, -, -⟩ := exists_equivariantMap_cellComplex (d := d) hn
  let B : MulAction G (Realization (cellComplex d (Nat.card ι))) := MulAction.compHom _ ψ
  have hB (a : G) (x : Realization (cellComplex d (Nat.card ι))) : a • x = ψ a • x := rfl
  let e : C(InjTuple V ι, OrderedConfiguration (EuclideanSpace ℝ (Fin d)) (Nat.card ι)) :=
    ⟨_, ((injTupleCongr (euclideanCoordinates hd hV).toHomeomorph).trans
      (injTupleReindex f.symm)).continuous⟩
  have he (a : G) (x : InjTuple V ι) : e (a • x) = ψ a • e x := by
    refine Subtype.ext (funext fun i => ?_)
    obtain ⟨j, rfl⟩ := f.surjective i
    change euclideanCoordinates hd hV (x.1 (a⁻¹ • f.symm (f j))) =
      euclideanCoordinates hd hV (x.1 (f.symm ((ψ a)⁻¹ (f j))))
    rw [← map_inv, hψ, f.symm_apply_apply, f.symm_apply_apply]
  refine ⟨Realization (cellComplex d (Nat.card ι)), inferInstance, B, ⟨fun a => ?_⟩,
    ⟨g.toContinuousMap.comp e, fun a x => ?_⟩, isENR_realization freeCx_cellComplex.down,
    hasCoveringDimLE_realization_of_card_le fun c hc => ?_, fun a x h => ?_⟩
  · refine Continuous.subtype_mk (continuous_pi fun u => ?_) _
    exact (continuous_apply ((ψ a)⁻¹ • u)).comp continuous_subtype_val
  · change g (e (a • x)) = ψ a • g (e x)
    rw [he, g.map_smul]
  · rw [mul_comm]
    exact card_le_of_mem_cellComplex hc
  · refine hψinj a (freeCx_cellComplex.free (ψ a) _ x.2.2.2 ?_)
    rw [← AKS.supp_pAct, ← hA, ← hB, h]

variable [Finite G] [Finite ι] [FaithfulSMul G ι]

/-- **The index in high degrees**: let a finite group `G` act faithfully on a finite set `ι` with `n`
elements and let `V` be a real vector space of dimension `d ≥ 1`. For every field `k` the
homomorphism `H^m(BG; k) → H^m(F(V, ι)_G; k)` is zero for `m > (d - 1)(n - 1)`. -/
theorem cohomologyMap_borelBaseProj_injTuple_eq_zero (hd : 1 ≤ d) (hV : Module.finrank ℝ V = d)
    (k : Type) [Field k] {m : ℕ} (hm : (d - 1) * (Nat.card ι - 1) < m)
    (a : CohomologyGroup k (TopCat.of (classifyingSpace G)) m) :
    cohomologyMap (TopCat.ofHom (borelBaseProj G (InjTuple V ι))) m a = 0 := by
  rcases Nat.lt_or_ge (Nat.card ι) 2 with hn | hn
  · have hι : Subsingleton ι := Finite.card_le_one_iff_subsingleton.1 (by omega)
    have hG (g : G) : g = 1 :=
      FaithfulSMul.eq_of_smul_eq_smul (α := ι) fun _ => Subsingleton.elim _ _
    -- the action on a point is free
    let _ : MulAction G (EuclideanSpace ℝ (Fin 0)) :=
      { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
    have : ContinuousConstSMul G (EuclideanSpace ℝ (Fin 0)) := ⟨fun _ => continuous_id⟩
    have hP := isENR_iUnion_of_convex (κ := Unit)
      (A := fun _ => (Set.univ : Set (EuclideanSpace ℝ (Fin 0)))) (fun _ => isClosed_univ)
      fun _ => convex_univ
    rw [Set.iUnion_const] at hP
    exact cohomologyMap_borelBaseProj_eq_zero_of_free
      (hP.of_homeomorph (Homeomorph.Set.univ _)) (hasCoveringDimLE_euclideanSpace 0)
      (fun g _ _ => hG g) k ⟨⟨fun _ => 0, continuous_const⟩, fun _ _ => rfl⟩ (by omega) a
  · obtain ⟨X, _, _, _, f, hX, hdim, hfree⟩ := exists_equivariantMap_realization (G := G) hn hd hV
    exact cohomologyMap_borelBaseProj_eq_zero_of_free hX hdim hfree k f hm a

/-- **The index of the configuration space contains all classes of high degree**: let a finite group
`G` act faithfully on a finite set `ι` with `n` elements and let `V` be a real vector space of
dimension `d ≥ 1`. For every field `k` the index of `F(V, ι)` contains
`H^{≥ (d - 1)(n - 1) + 1}(BG; k)`. -/
theorem degreeIdeal_le_indexIdeal_injTuple (hd : 1 ≤ d) (hV : Module.finrank ℝ V = d) (k : Type)
    [Field k] :
    degreeIdeal k (TopCat.of (classifyingSpace G)) ((d - 1) * (Nat.card ι - 1) + 1) ≤
      indexIdeal k G (InjTuple V ι) :=
  degreeIdeal_le_indexIdeal_iff.2 fun _ hj a =>
    cohomologyMap_borelBaseProj_injTuple_eq_zero hd hV k hj a

end TopComb.ConfigurationIndex
