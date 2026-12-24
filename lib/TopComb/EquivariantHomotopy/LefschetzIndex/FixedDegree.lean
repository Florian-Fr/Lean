module

public import TopComb.EquivariantHomotopy.LefschetzIndex.DegreeFormula
public import TopComb.EquivariantHomotopy.StableStem.FixedDegree

/-!
# Fixed point degrees of self-maps given by retractions

Let `V` be a real representation of a group `G`, `K ⊆ V` a compact subset, `U` an open neighbourhood
of `K` and `r : U → K` an equivariant retraction. Let `f : S^V → S^V` be a pointed `G`-map with
zeros in `K` which is given on `U` by a map `F : U → V`, such that no segment from `F u` to
`u - r u` contains `0`, for `u ∈ U ∖ K`.

* `TopComb.sphereFixedDegree_eq_eulerChar`: then `deg f^H = χ(K^H)` for all subgroups `H` with
  `dim V^H ≥ 2` (T. tom Dieck, *Transformation Groups*, p. 157).
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint unitInterval

namespace TopComb

open PairHomology

variable {G : Type} [Group G] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V]

/-- **The degrees on the fixed point sets** (tom Dieck, p. 157): the construction of the index is
compatible with the passage to the fixed points of `H`, and `deg f^H = χ(K^H)`. -/
theorem sphereFixedDegree_eq_eulerChar (f : SphereSelfMap G V) {K U : Set V} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) {r F : V → V} (hr : ContinuousOn r U) (hrK : ∀ u ∈ U, r u ∈ K)
    (hr₁ : ∀ u ∈ K, r u = u) (hrG : ∀ g : G, ∀ u ∈ U, g • u ∈ U → r (g • u) = g • r u)
    (hF : ContinuousOn F U) (hfF : ∀ u ∈ U, f.1 (u : OnePoint V) = (F u : OnePoint V))
    (hf : ∀ v : V, f.1 (v : OnePoint V) = ((0 : V) : OnePoint V) → v ∈ K)
    (h0 : ∀ u ∈ U, u ∉ K → ∀ t : I, (1 - (t : ℝ)) • F u + (t : ℝ) • (u - r u) ≠ 0)
    {H : Subgroup G} (hH : 2 ≤ finrank ℝ (repFixed V H)) :
    sphereFixedDegree f H = Cech.eulerChar {v : repFixed V H | (v : V) ∈ K} ∅ := by
  let E := repFixed V H
  let K' : Set E := {v | (v : V) ∈ K}
  let U' : Set E := {v | (v : V) ∈ U}
  let e : OnePoint E ≃ₜ MulAction.fixedPoints H (OnePoint V) := onePointFixedHomeomorph H
  let a : C(OnePoint E, MulAction.fixedPoints H (OnePoint V)) := e
  let b : C(MulAction.fixedPoints H (OnePoint V), OnePoint E) := e.symm
  let f' : C(OnePoint E, OnePoint E) := (b.comp (f.gMap.fixed H)).comp a
  have hf' (z) : e (f' z) = f.gMap.fixed H (e z) := e.apply_symm_apply _
  -- the maps on the fixed point sets
  have hFr (u : U') : r u ∈ E := fun h hh ↦ by
    have h1 : h • (u : V) = u := u.1.2 h hh
    have h2 := hrG h u u.2 (by rw [h1]; exact u.2)
    rw [h1] at h2
    exact h2.symm
  have hFF (u : U') : F u ∈ E := fun h hh ↦ by
    have h1 : h • (u : V) = u := u.1.2 h hh
    have h2 := f.1.map_smul h ((u : V) : OnePoint V)
    rw [show h • ((u : V) : OnePoint V) = ((h • (u : V) : V) : OnePoint V) from rfl, h1,
      hfF u u.2] at h2
    exact (OnePoint.coe_injective h2).symm
  have hsub : Continuous fun u : U' ↦ ((u : E) : V) :=
    continuous_subtype_val.comp continuous_subtype_val
  let r' : C(U', K') := ⟨fun u ↦ ⟨⟨r u, hFr u⟩, hrK u u.2⟩,
    ((hr.comp_continuous hsub fun u ↦ u.2).subtype_mk _).subtype_mk _⟩
  let F' : C(U', E) := ⟨fun u ↦ ⟨F u, hFF u⟩, (hF.comp_continuous hsub fun u ↦ u.2).subtype_mk _⟩
  have hK' : IsCompact K' :=
    (repFixed V H).isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal.isCompact_preimage hK
  have hU' : IsOpen U' := hU.preimage continuous_subtype_val
  have hff (u : U') : f' ((u : E) : OnePoint E) = (F' u : OnePoint E) := by
    refine e.injective ((hf' _).trans (Subtype.ext ?_))
    exact hfF u u.2
  have hz (z : OnePoint E) (h : f' z = ((0 : E) : OnePoint E)) :
      z ∈ ((↑) : E → OnePoint E) '' K' := by
    have h1 : f.1 (e z).1 = ((0 : V) : OnePoint V) :=
      (congrArg Subtype.val (hf' z)).symm.trans (congrArg (fun w ↦ (e w).1) h)
    cases z with
    | infty =>
      have h2 : f.1 ∞ = ((0 : V) : OnePoint V) := h1
      rw [f.2] at h2
      exact absurd h2.symm (OnePoint.coe_ne_infty _)
    | coe v => exact ⟨v, hf v h1, rfl⟩
  let L : F'.Homotopy (subRetraction r' (ContinuousMap.id K')) :=
    { toFun p := (1 - (p.1 : ℝ)) • F' p.2 + (p.1 : ℝ) • subRetraction r' (ContinuousMap.id K') p.2
      continuous_toFun := by fun_prop
      map_zero_left u := by simp
      map_one_left u := by simp }
  rw [sphereFixedDegree, ← selfMapDegree_eq_of_semiconj e hf']
  refine selfMapDegree_eq_eulerChar rfl hH hK' hU' (fun v hv ↦ hKU hv) r'
    (fun u hu ↦ Subtype.ext (Subtype.ext (hr₁ _ hu))) f' F' hff hz L fun t u hu h ↦ ?_
  exact h0 u u.2 hu t (congrArg Subtype.val h)

end TopComb
