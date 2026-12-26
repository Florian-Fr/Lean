module

public import TopComb.SimplicialTopology.HomologyAndConnectivity
public import TopComb.SimplicialTopology.SphereExtensions
public import TopologicalMethods.Section9.Homology

/-!
# Section 9: relations between homotopy properties and homology

A. Björner, *Topological methods*, items 9.16–9.20, pp. 1847–1848.

A simply connected space is nonempty and arcwise connected here (`SimplyConnectedSpace`). The wedge
of a family of `d`-spheres is `TopCat.sphereWedge`; the wedge of the empty family is a point. The
complexes may be infinite.
-/

@[expose] public section

open TopComb TopComb.SimplicialTopology
open scoped ContinuousMap

namespace TopologicalMethods

variable {V W : Type} [LinearOrder V] [LinearOrder W]

/-- **9.16** (p. 1847): for `k ≥ 1` the complex `Δ` is `k`-connected if and only if `Δ` is
`k`-acyclic over `ℤ` and simply connected. -/
theorem item_9_16 (K : AbstractSimplicialComplex V) {k : ℤ} (hk : 1 ≤ k) :
    ConnGE K.Realization k ↔
      IsKAcyclic ℤ K.toPreAbstractSimplicialComplex k ∧ SimplyConnectedSpace K.Realization := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) - 1 := ⟨(k + 1).toNat, by omega⟩
  rw [connGE_sub_one_iff, isConnBelow_iff_isAcyclicBelow_int (by omega),
    ← item_9_15_isAcyclicBelow ℤ _ (m + 1)]
  rw [show ((m + 1 : ℕ) : ℤ) - 2 = (m : ℤ) - 1 by push_cast; ring]

/-- **9.17** (p. 1848): `Δ` is contractible if and only if `Δ` is `ℤ`-acyclic and simply
connected. -/
theorem item_9_17 (K : AbstractSimplicialComplex V) : ContractibleSpace K.Realization ↔
    IsAcyclic ℤ K.toPreAbstractSimplicialComplex ∧ SimplyConnectedSpace K.Realization := by
  rw [contractibleSpace_iff_isAcyclicBelow_int]
  refine and_congr_left fun _ => ⟨fun h j => ?_, fun h m => ?_⟩
  · exact isAcyclicBelow_iff_subsingleton_reducedHomology.1 (h (j + 1)) j j.lt_succ_self
  · exact isAcyclicBelow_iff_subsingleton_reducedHomology.2 fun j _ => h j

/-- **9.18** (p. 1848): if `Δ` is simply connected, `H̃_i(Δ) = 0` for `i ≠ d`, where `d > 1`, and
`H̃_d(Δ) ≅ ℤ^k`, then `Δ` is homotopy equivalent to a wedge of `k` spheres of dimension `d`. -/
theorem item_9_18 (K : AbstractSimplicialComplex V) (hK : SimplyConnectedSpace K.Realization)
    {d k : ℕ} (hd : 1 < d)
    (h : ∀ j ≠ d + 1, Subsingleton (ReducedHomology ℤ K.toPreAbstractSimplicialComplex j))
    (e : ReducedHomology ℤ K.toPreAbstractSimplicialComplex (d + 1) ≃ₗ[ℤ] (Fin k → ℤ)) :
    Nonempty (K.Realization ≃ₕ TopCat.sphereWedge.{0} fun _ : Fin k => d) :=
  nonempty_homotopyEquiv_sphereWedge_of_reducedHomology hd h
    (e.trans (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin k)).symm)

omit [LinearOrder V] in
/-- **9.19** (p. 1848): let `dim Δ = d ≥ 0`. Then `Δ` is `(d - 1)`-connected if and only if `Δ` is
homotopy equivalent to a wedge of `d`-spheres. It is enough that the dimension is at most `d`. -/
theorem item_9_19 (K : AbstractSimplicialComplex V) {d : ℕ} (hd : ∀ σ ∈ K, σ.card ≤ d + 1) :
    ConnGE K.Realization ((d : ℤ) - 1) ↔
      ∃ J : Type, Nonempty (K.Realization ≃ₕ TopCat.sphereWedge.{0} fun _ : J => d) :=
  connGE_iff_homotopyEquiv_sphereWedge hd

/-- **The remark after 9.19** (p. 1848): the analogues of (9.17)–(9.19) may fail for spaces that
cannot be triangulated. There is a finite space `T` that is simply connected and `k`-connected for
all `k`, whose reduced singular homology is zero in all degrees, and that is neither contractible
nor homotopy equivalent to a wedge of `d`-spheres for any `d`. -/
theorem section_9_remark : ∃ (T : Type) (_ : TopologicalSpace T), Finite T ∧
    SimplyConnectedSpace T ∧ (∀ k, ConnGE T k) ∧
      (∀ i, CategoryTheory.Limits.IsZero
        ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) i).obj (TopCat.of T))) ∧
        ¬ ContractibleSpace T ∧
          ∀ (J : Type) (d : ℕ), IsEmpty (T ≃ₕ TopCat.sphereWedge.{0} fun _ : J => d) := by
  obtain ⟨T, _, hfin, -, hT, hc, hw⟩ := exists_finite_connGE_not_homotopyEquiv_sphereWedge
  have hT' (m : ℕ) := connGE_sub_one_iff.1 (hT ((m : ℤ) - 1))
  exact ⟨T, _, hfin, isConnBelow_two_iff_simplyConnectedSpace.1 (hT' 2), hT,
    fun i => IsConnBelow.isZero_reducedHomology (hT' (i + 1)) le_rfl, hc, hw⟩

/-- **9.20** (p. 1848): if `Δ₁` is `k₁`-acyclic and `Δ₂` is `k₂`-acyclic, then `Δ₁ * Δ₂` is
`(k₁ + k₂ + 2)`-acyclic, over any nonzero commutative ring. -/
theorem item_9_20_acyclic [LinearOrder (V ⊕ W)] (R : Type) [CommRing R] [Nontrivial R]
    {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W} {k₁ k₂ : ℤ}
    (hK : IsKAcyclic R K k₁) (hL : IsKAcyclic R L k₂) :
    IsKAcyclic R (K.join L) (k₁ + k₂ + 2) := by
  have hK' : IsAcyclicBelow R K (k₁ + 2).toNat :=
    isAcyclicBelow_iff_subsingleton_reducedHomology.2 fun j hj => hK j (by omega)
  have hL' : IsAcyclicBelow R L (k₂ + 2).toNat :=
    isAcyclicBelow_iff_subsingleton_reducedHomology.2 fun j hj => hL j (by omega)
  exact fun j hj => isAcyclicBelow_iff_subsingleton_reducedHomology.1 (hK'.join hL') j (by omega)

omit [LinearOrder V] [LinearOrder W] in
/-- **9.20** (p. 1848): if `Δ₁` is `k₁`-connected and `Δ₂` is `k₂`-connected, then `Δ₁ * Δ₂` is
`(k₁ + k₂ + 2)`-connected. -/
theorem item_9_20_connected {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    {k₁ k₂ : ℤ} (hK : ConnGE K.Realization k₁) (hL : ConnGE L.Realization k₂) :
    ConnGE (K.join L).Realization (k₁ + k₂ + 2) :=
  connGE_join hK hL

end TopologicalMethods
