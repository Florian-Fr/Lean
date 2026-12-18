module

public import TopComb.TransformationGroups.LocallySmoothFixed
public import TopComb.TransformationGroups.OrbitTypeBundle
public import TopComb.TransformationGroups.ToralOrbitTypes

/-!
# Fixed sets of locally smooth actions near a fixed point

The local structure of the fixed set used in Section IV.2 of G. E. Bredon, *Introduction to
Compact Transformation Groups* (Academic Press, 1972), p. 175: at a fixed point `x` of a locally
smooth action there is an invariant open cell `U ∋ x` on which `G` acts orthogonally, and
`U ∩ X^G` corresponds to the fixed subspace of the representation, a cell of `X^G`.

* `TopComb.IsSlice.isOpen_of_mem_fixedPoints`, `TopComb.IsSlice.smul_mem_of_mem_fixedPoints`: a
  slice at a fixed point is open and invariant;
* `TopComb.HasLinearFixedCells G X`: every fixed point has an invariant open neighborhood
  `U ≅ ℝᵐ` on which `G` acts through a representation, with `U ∩ X^G` corresponding to a linear
  subspace; it holds for locally smooth actions (`TopComb.IsLocallySmooth.hasLinearFixedCells`)
  and for the action of `G/H` on `X^H` (`TopComb.IsLocallySmooth.hasLinearFixedCells_quotient`);
* `TopComb.HasLinearFixedCells.exists_cell`: the fixed cell `U ∩ X^G ≅ ℝʳ`, `r ≤ m`, open in
  `X^G`;
* `TopComb.isOpen_connectedComponent_of_forall_exists`: in a space in which every point has a
  preconnected open neighborhood the connected components are open; in particular the
  connected components of the fixed set of a locally smooth action are open in the fixed set
  (`TopComb.IsLocallySmooth.isOpen_connectedComponent_fixedPoints`);
* `TopComb.exists_connectedComponentIn_fixedPoints_torsionByIn_eq`: for a locally smooth action
  of a torus `T` and a prime `q`, the component of `X^T` through `x` is the component of the
  fixed set of the finite subgroup `T[qᵏ]` for some `k`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function Pointwise

namespace TopComb

section Slice

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]

/-- **A slice at a fixed point is invariant.** -/
theorem IsSlice.smul_mem_of_mem_fixedPoints {x : X} (hx : x ∈ fixedPoints G X) {S : Set X}
    (hS : IsSlice G x S) (g : G) {s : X} (hs : s ∈ S) : g • s ∈ S :=
  hS.smul_mem (hx g) hs

/-- **A slice at a fixed point is open**: it is its own saturation, which is open. -/
theorem IsSlice.isOpen_of_mem_fixedPoints {x : X} (hx : x ∈ fixedPoints G X) {S : Set X}
    (hS : IsSlice G x S) : IsOpen S := by
  have h := isOpen_univ_smul_of_isSlice hS
  convert h using 1
  ext y
  constructor
  · intro hy
    exact ⟨1, mem_univ _, y, hy, one_smul _ _⟩
  · rintro ⟨g, -, s, hs, rfl⟩
    exact hS.smul_mem_of_mem_fixedPoints hx g hs

omit [TopologicalSpace G] in
/-- **Fixed sets of subgroups in a linear slice at a fixed point**: for a linear slice `S` at a
fixed point `x`, with `e : S ≃ₜ ℝᵐ` carrying the action to an orthogonal representation `ρ`, a
point `s ∈ S` is fixed by a subgroup `K` if and only if `e(s)` is fixed by `ρ(K)`. -/
theorem mem_fixedPoints_subgroup_iff_of_slice {x : X} (hx : x ∈ fixedPoints G X) {S : Set X}
    {m : ℕ} {ρ : stabilizer G x →* Matrix.orthogonalGroup (Fin m) ℝ}
    {e : S ≃ₜ EuclideanSpace ℝ (Fin m)}
    (he : ∀ (h : stabilizer G x) (v : EuclideanSpace ℝ (Fin m)),
      ((e.symm (orthogonalOp ρ h v) : S) : X) = (h : G) • (e.symm v : X))
    (K : Subgroup G) (s : S) : (s : X) ∈ fixedPoints K X ↔ e s ∈ chartFix ρ K := by
  constructor
  · intro hs h hK
    apply e.symm.injective
    apply Subtype.ext
    rw [he, e.symm_apply_apply]
    exact hs ⟨h, hK⟩
  · intro hs k
    have := he ⟨k, hx k⟩ (e s)
    rw [hs ⟨k, hx k⟩ k.2, e.symm_apply_apply] at this
    exact this.symm

end Slice

section Linear

variable (Γ Y : Type*) [Group Γ] [MulAction Γ Y] [TopologicalSpace Y]

/-- **Linear fixed cells** (Bredon, *Introduction to Compact Transformation Groups*, p. 175):
every fixed point `y` has an invariant open neighborhood `U` with a homeomorphism `U ≃ₜ ℝᵐ`
carrying `U ∩ Y^Γ` onto a linear subspace. Locally smooth actions have this property
(`TopComb.IsLocallySmooth.hasLinearFixedCells`), and so has the action of `G/H` on `Y^H` for a
normal subgroup `H` (`TopComb.IsLocallySmooth.hasLinearFixedCells_quotient`). -/
def HasLinearFixedCells : Prop :=
  ∀ y ∈ fixedPoints Γ Y, ∃ (U : Set Y) (m : ℕ) (e : U ≃ₜ EuclideanSpace ℝ (Fin m))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin m))), IsOpen U ∧ y ∈ U ∧
      (∀ c : Γ, ∀ z ∈ U, c • z ∈ U) ∧ ∀ z : U, (z : Y) ∈ fixedPoints Γ Y ↔ e z ∈ V

variable {Γ Y}

/-- **Linear fixed cells from embeddings of subspaces**: it suffices to give, at every fixed
point, an embedding `β` of a linear subspace `W` of some `ℝᵐ` onto an invariant open
neighborhood such that `β(w)` is fixed exactly when `w` lies in a subspace `V`. -/
theorem hasLinearFixedCells_of_embedding (h : ∀ y ∈ fixedPoints Γ Y, ∃ (m : ℕ)
    (W V : Submodule ℝ (EuclideanSpace ℝ (Fin m))) (β : W → Y), IsEmbedding β ∧
      IsOpen (range β) ∧ y ∈ range β ∧ (∀ c : Γ, ∀ z ∈ range β, c • z ∈ range β) ∧
      ∀ w, β w ∈ fixedPoints Γ Y ↔ (w : EuclideanSpace ℝ (Fin m)) ∈ V) :
    HasLinearFixedCells Γ Y := by
  intro y hy
  obtain ⟨m, W, V, β, hβ, ho, hyβ, hinv, hfix⟩ := h y hy
  let φ := (stdOrthonormalBasis ℝ W).repr
  refine ⟨range β, _, hβ.toHomeomorph.symm.trans φ.toHomeomorph,
    (V.comap W.subtype).map φ.toLinearEquiv.toLinearMap, ho, hyβ, hinv, fun z => ?_⟩
  obtain ⟨w, rfl⟩ := hβ.toHomeomorph.surjective z
  simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply,
    LinearIsometryEquiv.coe_toHomeomorph, IsEmbedding.toHomeomorph_apply_coe]
  rw [hfix, Submodule.mem_map_equiv (e := φ.toLinearEquiv)]
  simp

/-- **Locally smooth actions have linear fixed cells**: linear slices at fixed points. -/
theorem IsLocallySmooth.hasLinearFixedCells {G X : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [MulAction G X] (hX : IsLocallySmooth G X) :
    HasLinearFixedCells G X := by
  intro x hx
  obtain ⟨S, hS, m, ρ, e, -, he⟩ := hX x
  exact ⟨S, m, e, chartFix ρ ⊤, hS.isOpen_of_mem_fixedPoints hx, hS.mem,
    fun g _ hs => hS.smul_mem_of_mem_fixedPoints hx g hs, fun z =>
      (Set.ext_iff.1 fixedPoints_top_subgroup _).symm.trans
        (mem_fixedPoints_subgroup_iff_of_slice hx he ⊤ z)⟩

/-- **Fixed points of `G/H` on `X^H`**: a point of `X^H` is fixed by `G/H` exactly when it is
fixed by `G`. -/
theorem mem_fixedPoints_quotient_iff {G X : Type*} [Group G] [MulAction G X] (H : Subgroup G)
    [H.Normal] (z : fixedPoints H X) :
    z ∈ fixedPoints (G ⧸ H) (fixedPoints H X) ↔ (z : X) ∈ fixedPoints G X :=
  ⟨fun h => (Smith.fixedPointsQuotientEquiv H ⟨z, h⟩).2,
    fun h => ((Smith.fixedPointsQuotientEquiv H).symm ⟨z.1, h⟩).2⟩

/-- **The action of `G/H` on `X^H` has linear fixed cells** for a locally smooth action of `G`
and a normal subgroup `H`: in a linear slice `S ≅ ℝᵐ` at a point of `X^G`, `S ∩ X^H` is the
subspace fixed by `H`, and `S ∩ X^G` the subspace fixed by `G`. -/
theorem IsLocallySmooth.hasLinearFixedCells_quotient {G X : Type*} [Group G]
    [TopologicalSpace G] [TopologicalSpace X] [MulAction G X] (hX : IsLocallySmooth G X)
    (H : Subgroup G) [H.Normal] : HasLinearFixedCells (G ⧸ H) (fixedPoints H X) := by
  refine hasLinearFixedCells_of_embedding fun y hy => ?_
  have hyG := (mem_fixedPoints_quotient_iff H y).1 hy
  obtain ⟨S, hS, m, ρ, e, -, he⟩ := hX y
  have hH := mem_fixedPoints_subgroup_iff_of_slice hyG he H
  let β : chartFix ρ H → fixedPoints H X := fun w =>
    ⟨(e.symm w : X), (hH _).2 (by rw [e.apply_symm_apply]; exact w.2)⟩
  have hβ : IsEmbedding β := (IsEmbedding.subtypeVal.of_comp_iff).1
    ((IsEmbedding.subtypeVal.comp e.symm.isEmbedding).comp IsEmbedding.subtypeVal)
  have hrange : range β = (Subtype.val ⁻¹' S : Set (fixedPoints H X)) := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      exact (e.symm w).2
    · intro hz
      refine ⟨⟨e ⟨z, hz⟩, (hH ⟨z, hz⟩).1 z.2⟩, ?_⟩
      apply Subtype.ext
      change (e.symm (e ⟨z, hz⟩) : X) = z
      rw [e.symm_apply_apply]
  refine ⟨m, chartFix ρ H, chartFix ρ ⊤, β, hβ, ?_, ?_, ?_, fun w => ?_⟩
  · rw [hrange]
    exact (hS.isOpen_of_mem_fixedPoints hyG).preimage continuous_subtype_val
  · rw [hrange]
    exact hS.mem
  · rw [hrange]
    intro c z hz
    induction c using QuotientGroup.induction_on with | H g => ?_
    change (((g : G ⧸ H) • z : fixedPoints H X) : X) ∈ S
    rw [MulAction.coe_quotient_smul_fixedPoints]
    exact hS.smul_mem_of_mem_fixedPoints hyG g hz
  · rw [mem_fixedPoints_quotient_iff, ← fixedPoints_top_subgroup]
    change (((e.symm w : S)) : X) ∈ _ ↔ _
    rw [mem_fixedPoints_subgroup_iff_of_slice hyG he ⊤, e.apply_symm_apply]

/-- **Cells of the fixed set** (Bredon, *Introduction to Compact Transformation Groups*, p. 175):
for an action with linear fixed cells, every fixed point `y` has an invariant open neighborhood
`U ≅ ℝᵐ` such that `U ∩ Y^Γ` is open in `Y^Γ` and homeomorphic to some `ℝʳ`, `r ≤ m`, with
`U ⊆ Y^Γ` if `r = m`. -/
theorem HasLinearFixedCells.exists_cell (h : HasLinearFixedCells Γ Y) {y : Y}
    (hy : y ∈ fixedPoints Γ Y) : ∃ (U : Set Y) (m r : ℕ), IsOpen U ∧ y ∈ U ∧
      (∀ c : Γ, ∀ z ∈ U, c • z ∈ U) ∧ Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin m)) ∧
      IsOpen (Subtype.val ⁻¹' U : Set (fixedPoints Γ Y)) ∧
      Nonempty ((Subtype.val ⁻¹' U : Set (fixedPoints Γ Y)) ≃ₜ EuclideanSpace ℝ (Fin r)) ∧
      r ≤ m ∧ (r = m → U ⊆ fixedPoints Γ Y) := by
  obtain ⟨U, m, e, V, hU, hyU, hinv, hmem⟩ := h y hy
  let β : V → fixedPoints Γ Y := fun w =>
    ⟨(e.symm w : Y), (hmem _).2 (by rw [e.apply_symm_apply]; exact w.2)⟩
  have hβ : IsEmbedding β := (IsEmbedding.subtypeVal.of_comp_iff).1
    ((IsEmbedding.subtypeVal.comp e.symm.isEmbedding).comp IsEmbedding.subtypeVal)
  have hrange : range β = (Subtype.val ⁻¹' U : Set (fixedPoints Γ Y)) := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      exact (e.symm w).2
    · intro hz
      refine ⟨⟨e ⟨z, hz⟩, (hmem ⟨z, hz⟩).1 z.2⟩, ?_⟩
      apply Subtype.ext
      change (e.symm (e ⟨z, hz⟩) : Y) = z
      rw [e.symm_apply_apply]
  have hrm : Module.finrank ℝ V ≤ m := (Submodule.finrank_le V).trans (by simp)
  refine ⟨U, m, Module.finrank ℝ V, hU, hyU, hinv, ⟨e⟩,
    hU.preimage continuous_subtype_val,
    ⟨(hβ.toHomeomorph.trans (Homeomorph.setCongr hrange)).symm.trans
      (stdOrthonormalBasis ℝ V).repr.toHomeomorph⟩, hrm, fun hr z hz => ?_⟩
  have hV : V = ⊤ := Submodule.eq_top_of_finrank_eq (by simpa using hr)
  exact (hmem ⟨z, hz⟩).2 (hV ▸ Submodule.mem_top)

end Linear

section Components

/-- **Connected components are open** in a space in which every point has a preconnected open
neighborhood. -/
theorem isOpen_connectedComponent_of_forall_exists {Y : Type*} [TopologicalSpace Y]
    (h : ∀ y : Y, ∃ W : Set Y, IsOpen W ∧ y ∈ W ∧ IsPreconnected W) (y : Y) :
    IsOpen (connectedComponent y) := by
  refine isOpen_iff_forall_mem_open.mpr fun z hz => ?_
  obtain ⟨W, hWo, hzW, hWc⟩ := h z
  refine ⟨W, ?_, hWo, hzW⟩
  rw [connectedComponent_eq hz]
  exact hWc.subset_connectedComponent hzW

variable {Γ Y : Type*} [Group Γ] [MulAction Γ Y] [TopologicalSpace Y]

/-- **The components of the fixed set are open in the fixed set** for an action with linear fixed
cells (Bredon, p. 175): every fixed point has a neighborhood in `Y^Γ` homeomorphic to some
`ℝʳ`. -/
theorem HasLinearFixedCells.isOpen_connectedComponent (h : HasLinearFixedCells Γ Y)
    (x : fixedPoints Γ Y) : IsOpen (connectedComponent x) := by
  refine isOpen_connectedComponent_of_forall_exists (fun y => ?_) x
  obtain ⟨U, m, r, -, hyU, -, -, ho, ⟨f⟩, -⟩ := h.exists_cell y.2
  refine ⟨_, ho, hyU, ?_⟩
  have : ConnectedSpace (Subtype.val ⁻¹' U : Set (fixedPoints Γ Y)) :=
    f.symm.surjective.connectedSpace f.symm.continuous
  exact isPreconnected_iff_preconnectedSpace.mpr inferInstance

/-- **The components of the fixed set are open in the fixed set** for a locally smooth action
(Bredon, p. 175). -/
theorem IsLocallySmooth.isOpen_connectedComponent_fixedPoints {G X : Type*} [Group G]
    [TopologicalSpace G] [TopologicalSpace X] [MulAction G X] (hX : IsLocallySmooth G X)
    (x : fixedPoints G X) : IsOpen (connectedComponent x) :=
  hX.hasLinearFixedCells.isOpen_connectedComponent x

end Components

section Torus

variable {T : Type*} [CommGroup T] [TopologicalSpace T] [CompactSpace T] [ConnectedSpace T]
  {M : Type*} [TopologicalSpace M] [T2Space M] [MulAction T M] [ContinuousSMul T M]

/-- **The `p`-power torsion of a torus is dense**: the subgroups `T[pᵏ]` of elements of order
dividing `pᵏ` of a torus `T` accumulate at every point of `T` (Lemma III.10.1,
`Cech.dense_torus_orderOf_eq_prime_pow`). -/
theorem lowerConverges_torsionByIn (hT : TopologicalGroup.IsFiniteDimRealLieGroup T) {p : ℕ}
    (hp : p.Prime) :
    LowerConverges (fun k => torsionByIn (⊤ : Subgroup T) (p ^ k)) (⊤ : Subgroup T) := by
  obtain ⟨d, ⟨e⟩⟩ := exists_continuousMulEquiv_pi_circle hT
  have hD : Dense (e.symm '' {z : Fin d → Circle | ∃ m : ℕ, orderOf z = p ^ m}) :=
    e.symm.surjective.denseRange.dense_image e.symm.continuous
      (Cech.dense_torus_orderOf_eq_prime_pow d hp)
  intro g _ W hW
  obtain ⟨_, hgW, ⟨z, ⟨m, hm⟩, rfl⟩⟩ := hD.inter_open_nonempty (interior W) isOpen_interior
    ⟨g, mem_interior_iff_mem_nhds.2 hW⟩
  refine Filter.eventually_atTop.2 ⟨m, fun k hk => ⟨e.symm z, ⟨Subgroup.mem_top _, ?_⟩,
    interior_subset hgW⟩⟩
  have h1 : orderOf (e.symm z) = p ^ m := (MulEquiv.orderOf_eq e.toMulEquiv.symm z).trans hm
  exact orderOf_dvd_iff_pow_eq_one.1 (h1 ▸ pow_dvd_pow p hk)

/-- **The `p`-power torsion of a torus is finite.** -/
theorem finite_torsionByIn (hT : TopologicalGroup.IsFiniteDimRealLieGroup T) {N : ℕ}
    (hN : 0 < N) : Finite (torsionByIn (⊤ : Subgroup T) N) := by
  obtain ⟨d, ⟨e⟩⟩ := exists_continuousMulEquiv_pi_circle hT
  have : Finite {g : Fin d → Circle | g ^ N = 1} :=
    (finite_setOf_pow_eq_one_pi_circle (d := d) hN).to_subtype
  refine Finite.of_injective (fun g : torsionByIn (⊤ : Subgroup T) N =>
    (⟨e g, by rw [mem_ofPred_eq, ← map_pow, (mem_torsionByIn.1 g.2).2, map_one]⟩ :
      {g : Fin d → Circle | g ^ N = 1})) fun g g' h => ?_
  exact Subtype.ext (e.injective (congrArg Subtype.val h))

/-- **Components of the fixed set of a torus are components of the fixed set of a finite
`p`-group** (Bredon, *Introduction to Compact Transformation Groups*, proof of Theorem IV.2.1,
p. 176, with the argument of Lemma IV.1.4). Let a torus `T` act locally smoothly on `M` and let
`p` be a prime. For every `x ∈ M^T` there is `k` such that the component of `M^{T[pᵏ]}` through
`x` is the component of `M^T` through `x`, where `T[pᵏ]` is the finite `p`-group of elements of
order dividing `pᵏ`: near `x` the isotropy groups containing `T[pᵏ]` are `T` for large `k`, so the
component of `M^{T[pᵏ]}` stays in the set of points near which `M^{T[pᵏ]}` and `M^T` agree. -/
theorem exists_connectedComponentIn_fixedPoints_torsionByIn_eq
    (hT : TopologicalGroup.IsFiniteDimRealLieGroup T) (hM : IsLocallySmooth T M) {p : ℕ}
    (hp : p.Prime) {x : M} (hx : x ∈ fixedPoints T M) :
    ∃ k : ℕ, connectedComponentIn (fixedPoints (torsionByIn (⊤ : Subgroup T) (p ^ k)) M) x =
      connectedComponentIn (fixedPoints T M) x := by
  obtain ⟨U, hU, hev⟩ :=
    eventually_le_stabilizer_of_lowerConverges hT hM (lowerConverges_torsionByIn hT hp) x
  obtain ⟨k, hk⟩ := hev.exists
  refine ⟨k, ?_⟩
  rw [← fixedPoints_top_subgroup (G := T)]
  set A := fixedPoints ↥(⊤ : Subgroup T) M
  set B := fixedPoints (torsionByIn (⊤ : Subgroup T) (p ^ k)) M
  have hx' : x ∈ A := (Set.ext_iff.1 fixedPoints_top_subgroup x).2 hx
  have hAB : A ⊆ B := fixedPoints_subgroup_antitone le_top
  set O : Set M := {y | ∀ᶠ z in 𝓝 y, z ∈ B → z ∈ A}
  have hO : IsOpen O := isOpen_setOfPred_eventually_nhds
  have hxO : x ∈ O := by
    filter_upwards [hU] with z hz hzB
    exact mem_fixedPoints_subgroup_iff.2 (hk z hz (mem_fixedPoints_subgroup_iff.1 hzB))
  have hOA : ∀ z ∈ O, z ∈ B → z ∈ A := fun z hz hzB => hz.self_of_nhds hzB
  set O' : Set M := {y | ∀ᶠ w in 𝓝 y, w ∈ A → w ∉ O} ∪ Aᶜ
  have hO' : IsOpen O' := isOpen_setOfPred_eventually_nhds.union
    (isClosed_fixedPoints_subgroup (⊤ : Subgroup T)).isOpen_compl
  set C := connectedComponentIn B x
  have hcover : C ⊆ O ∪ O' := by
    intro z hz
    by_cases hzO : z ∈ O
    · exact Or.inl hzO
    by_cases hzA : z ∈ A
    · obtain ⟨V, hV, hV'⟩ := exists_nhds_fixedPoints_agree hT hM hAB hzA
      rcases hV' with hV' | hV'
      · exact absurd (Filter.mem_of_superset hV fun w hw => hV' w hw) hzO
      · exact Or.inr (Or.inl (Filter.mem_of_superset hV fun w hw hwA hwO => hV' w hw hwA hwO))
    · exact Or.inr (Or.inr hzA)
  have hdisj : (C ∩ (O ∩ O')).Nonempty → False := by
    rintro ⟨w, hwC, hwO, hwO'⟩
    have hwA := hOA w hwO (connectedComponentIn_subset B x hwC)
    rcases hwO' with hw | hw
    · exact hw.self_of_nhds hwA hwO
    · exact hw hwA
  have hCO : C ⊆ O := by
    rcases isPreconnected_iff_subset_of_disjoint.1 isPreconnected_connectedComponentIn O O' hO
      hO' hcover (not_nonempty_iff_eq_empty.1 hdisj) with h | h
    · exact h
    · exact (hdisj ⟨x, mem_connectedComponentIn (hAB hx'), hxO, h
        (mem_connectedComponentIn (hAB hx'))⟩).elim
  have hCA : C ⊆ A := fun z hz => hOA z (hCO hz) (connectedComponentIn_subset B x hz)
  exact le_antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn (hAB hx')) hCA) (connectedComponentIn_mono x hAB)

end Torus

end TopComb
