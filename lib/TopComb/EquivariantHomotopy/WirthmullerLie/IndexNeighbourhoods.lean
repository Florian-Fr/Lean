module

public import TopComb.EquivariantHomotopy.LefschetzIndex.RetractionData

/-!
# Self-maps of spheres which are index maps up to homotopy

Let `V` be a representation of a group `G`, `K ⊂ V` a compact subset with an open neighbourhood `U`
and an equivariant retraction `r : U → K`. The index of `K` is represented by a pointed `G`-map
`f : S^V → S^V` which is finite on `U`, has its zeros in `K`, and for which the segment between
`f(u)` and `u - r(u)` does not contain `0` for `u ∈ U ∖ K`. T. tom Dieck, *Transformation Groups*,
de Gruyter, 1987, pp. 156–157, uses `f(u) = ϱ(u) (u - r(u))` with a function `ϱ`. The degrees of all
such maps are `deg f^H = χ(K^H)`.

* `TopComb.IndexNeighbourhood f K`: the data `U` and `r` for a map `f`.
* `TopComb.IndexNeighbourhood.sphereFixedDegree_eq`: `deg f^H = χ(K^H)`.
* `TopComb.RetractionData.indexNeighbourhood`: the data for a suspension of the index map of
  `TopComb.RetractionData`.
* `TopComb.isOpen_image_and_continuousOn`: a criterion for continuity on the image of an open set
  under a closed map.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint unitInterval

namespace TopComb

/-! ### Closed maps -/

/-- Let `q : A → B` be a continuous closed map and `O ⊂ A` an open set which is a union of fibres of
`q`, such that `q(O)` is contained in an open subset `N` of `q(A)`. Then `q(O)` is open, and a
function on `q(O)` is continuous if its composite with `q` is continuous on `O`. -/
theorem isOpen_image_and_continuousOn {A B Z : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace Z] {q : A → B} (hqc : IsClosedMap q) {O : Set A}
    (hO : IsOpen O) (hsat : ∀ a ∈ O, ∀ a', q a = q a' → a' ∈ O) {N : Set B} (hN : IsOpen N)
    (hNq : N ⊆ range q) (hON : ∀ a ∈ O, q a ∈ N) :
    IsOpen (q '' O) ∧ ∀ f : B → Z, ContinuousOn (f ∘ q) O → ContinuousOn f (q '' O) := by
  constructor
  · have h1 : q '' O = N ∩ (q '' Oᶜ)ᶜ := by
      ext b
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨hON a ha, fun ⟨a', ha', h⟩ ↦ ha' (hsat a ha a' h.symm)⟩
      · rintro ⟨hb, h⟩
        obtain ⟨a, rfl⟩ := hNq hb
        by_contra h'
        exact h ⟨a, fun ha ↦ h' ⟨a, ha, rfl⟩, rfl⟩
    rw [h1]
    exact hN.inter (hqc _ hO.isClosed_compl).isOpen_compl
  · intro f hf
    refine continuousOn_iff_isClosed.2 fun C hC ↦ ?_
    obtain ⟨C', hC', h1⟩ := continuousOn_iff_isClosed.1 hf C hC
    refine ⟨q '' C', hqc _ hC', ?_⟩
    ext b
    constructor
    · rintro ⟨hb, a, ha, rfl⟩
      have h2 : a ∈ C' ∩ O := h1 ▸ ⟨hb, ha⟩
      exact ⟨⟨a, h2.1, rfl⟩, a, ha, rfl⟩
    · rintro ⟨⟨a, ha, rfl⟩, a', ha', h⟩
      have h2 : a ∈ f ∘ q ⁻¹' C ∩ O := h1 ▸ ⟨ha, hsat a' ha' a h⟩
      exact ⟨h2.1, a, h2.2, rfl⟩

/-! ### Index neighbourhoods -/

/-- **An index neighbourhood** of a subset `K` of a representation `V` for a pointed `G`-map
`f : S^V → S^V`: the set `K` is compact and is an equivariant retract, by `r`, of an open
`G`-invariant subset `U` of `V`; on `U` the map `f` has values in `V`; the zeros of `f` belong to
`K`; and for `u ∈ U ∖ K` the segment from `f(u)` to `u - r(u)` does not contain `0`. -/
structure IndexNeighbourhood {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [DistribMulAction G V] (f : SphereSelfMap G V) (K : Set V) where
  /-- The open set `U`. -/
  domain : Set V
  /-- The retraction `r`, as a function on `V`. -/
  retr : V → V
  /-- The map `f` on `U`, as a function on `V`. -/
  map : V → V
  isCompact : IsCompact K
  isOpen_domain : IsOpen domain
  subset_domain : K ⊆ domain
  smul_mem_domain : ∀ g : G, ∀ u ∈ domain, g • u ∈ domain
  continuousOn_retr : ContinuousOn retr domain
  retr_mem : ∀ u ∈ domain, retr u ∈ K
  retr_eq : ∀ u ∈ K, retr u = u
  retr_smul : ∀ g : G, ∀ u ∈ domain, retr (g • u) = g • retr u
  apply_eq : ∀ u ∈ domain, f.1 (u : OnePoint V) = (map u : OnePoint V)
  mem_of_apply_eq_zero : ∀ v : V, f.1 (v : OnePoint V) = ((0 : V) : OnePoint V) → v ∈ K
  segment_ne : ∀ u ∈ domain, u ∉ K → ∀ t : I, (1 - (t : ℝ)) • map u + (t : ℝ) • (u - retr u) ≠ 0

namespace IndexNeighbourhood

theorem continuousOn_map {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [DistribMulAction G V] {f : SphereSelfMap G V} {K : Set V} (d : IndexNeighbourhood f K) :
    ContinuousOn d.map d.domain :=
  isOpenEmbedding_coe.isInducing.continuousOn_iff.2 ((f.1.continuous.comp
    OnePoint.continuous_coe).continuousOn.congr fun u hu ↦ (d.apply_eq u hu).symm)

/-- **The degrees** `deg f^H = χ(K^H)` of a map with an index neighbourhood of `K`. -/
theorem sphereFixedDegree_eq {G V : Type} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V] {f : SphereSelfMap G V}
    {K : Set V} (d : IndexNeighbourhood f K) {H : Subgroup G} (hH : 2 ≤ finrank ℝ (repFixed V H)) :
    sphereFixedDegree f H = Cech.eulerChar {v : repFixed V H | (v : V) ∈ K} ∅ :=
  sphereFixedDegree_eq_eulerChar f d.isCompact d.isOpen_domain d.subset_domain d.continuousOn_retr
    d.retr_mem d.retr_eq (fun g u hu _ ↦ d.retr_smul g u hu) d.continuousOn_map d.apply_eq
    d.mem_of_apply_eq_zero d.segment_ne hH

/-- The degrees `deg f^H = χ(X^H)` for a map with an index neighbourhood of the image of an
equivariant embedding of the compact `G`-space `X`. -/
theorem sphereFixedDegree_eq_of_range {G V X : Type} [Group G] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V]
    [TopologicalSpace X] [MulAction G X] [CompactSpace X] {f : SphereSelfMap G V} {j : X → V}
    (d : IndexNeighbourhood f (range j)) (hj : Continuous j) (hj' : Function.Injective j)
    (hjG : ∀ (g : G) x, j (g • x) = g • j x) {H : Subgroup G}
    (hH : 2 ≤ finrank ℝ (repFixed V H)) :
    sphereFixedDegree f H = Cech.eulerChar (fixedSubMulAction H X) ∅ :=
  (d.sphereFixedDegree_eq hH).trans (RetractionData.eulerChar_range hj hj' hjG H)

end IndexNeighbourhood

/-! ### The index map of a retraction -/

/-- **The suspensions of the index map** (T. tom Dieck, *Transformation Groups*, p. 157): for data
`(U, i, r, ϱ)` for `X` in the representation `V`, and an isomorphism `e : A ⊕ V ≅ W`, the map
`id ∧ f` of `S^W` has the index neighbourhood `e(A ⊕ U)` of the image `e(0 ⊕ i X)` of `X`. -/
def RetractionData.indexNeighbourhood {G X V A W : Type} [Group G] [TopologicalSpace X]
    [MulAction G X] [CompactSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V] [NormedAddCommGroup A]
    [NormedSpace ℝ A] [FiniteDimensional ℝ A] [DistribMulAction G A] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] [DistribMulAction G W] (d : RetractionData G X V)
    (e : (A × V) ≃ₗ[ℝ] W) (he : ∀ (g : G) p, e (g • p) = g • e p) :
    IndexNeighbourhood (sphereSmash e he (.id G ∞) d.indexMap) (range fun x ↦ e (0, d.incl x)) :=
  have hec : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  have hec' : Continuous e.symm := e.symm.toLinearMap.continuous_of_finiteDimensional
  have he' : ∀ (g : G) w, e.symm (g • w) = g • e.symm w := fun g w ↦ by
    rw [e.symm_apply_eq, he, e.apply_symm_apply]
  have hval : ∀ w : W, (sphereSmash e he (.id G ∞) d.indexMap).1 (w : OnePoint W) =
      sphereAdd e (((e.symm w).1 : OnePoint A), d.indexFun ((e.symm w).2 : OnePoint V)) :=
    fun w ↦ by
      have h := sphereSmash_sphereAdd e he (.id G ∞) d.indexMap
        (((e.symm w).1 : OnePoint A), ((e.symm w).2 : OnePoint V))
      rw [sphereAdd_coe, Prod.mk.eta, e.apply_symm_apply] at h
      exact h
  { domain := {w | (e.symm w).2 ∈ d.domain}
    retr := fun w ↦ e (0, d.retrFun (e.symm w).2)
    map := fun w ↦ e ((e.symm w).1, d.shiftFun (e.symm w).2)
    isCompact := isCompact_range (hec.comp (continuous_const.prodMk d.continuous_incl))
    isOpen_domain := d.isOpen_domain.preimage (continuous_snd.comp hec')
    subset_domain := by
      rintro _ ⟨x, rfl⟩
      change (e.symm (e (0, d.incl x))).2 ∈ d.domain
      rw [e.symm_apply_apply]
      exact d.incl_mem x
    smul_mem_domain := fun g w hw ↦ by
      change (e.symm (g • w)).2 ∈ d.domain
      rw [he']
      exact d.smul_mem_domain g _ hw
    continuousOn_retr := hec.comp_continuousOn (continuousOn_const.prodMk
      (d.continuousOn_retrFun.comp (continuous_snd.comp hec').continuousOn fun _ h ↦ h))
    retr_mem := fun w hw ↦ ⟨d.retr ⟨_, hw⟩, by rw [d.retrFun_of_mem hw]⟩
    retr_eq := by
      rintro _ ⟨x, rfl⟩
      rw [e.symm_apply_apply, d.retrFun_incl]
    retr_smul := fun g w hw ↦ by
      rw [he', Prod.smul_snd, d.retrFun_smul g hw, ← he]
      exact congrArg e (Prod.ext (smul_zero g).symm rfl)
    apply_eq := fun w hw ↦ by
      rw [hval, d.indexFun_of_mem hw, sphereAdd_coe, d.shiftFun_of_mem hw]
    mem_of_apply_eq_zero := fun w h ↦ by
      rw [hval] at h
      cases hv : d.indexFun ((e.symm w).2 : OnePoint V) with
      | infty =>
        rw [hv, sphereAdd_infty_right] at h
        exact absurd h.symm (OnePoint.coe_ne_infty _)
      | coe v =>
        rw [hv, sphereAdd_coe] at h
        have h1 : ((e.symm w).1, v) = (0 : A × V) :=
          e.injective ((OnePoint.coe_injective h).trans (map_zero e).symm)
        obtain ⟨x, hx⟩ := d.mem_range_of_indexFun_eq_zero (hv.trans (congrArg _
          (congrArg Prod.snd h1)))
        have h2 : (e.symm w).1 = 0 := congrArg Prod.fst h1
        exact ⟨x, (e.symm_apply_eq.1 (Prod.ext h2 hx.symm)).symm⟩
    segment_ne := fun w hw hw' t h ↦ by
      have h0 : e ((1 - (t : ℝ)) • ((e.symm w).1, d.shiftFun (e.symm w).2) +
          (t : ℝ) • (e.symm w - (0, d.retrFun (e.symm w).2))) = e 0 := by
        rw [map_add, map_smul, map_smul, map_sub, e.apply_symm_apply, map_zero]
        exact h
      have h0' := e.injective h0
      have h1 : (1 - (t : ℝ)) • (e.symm w).1 + (t : ℝ) • ((e.symm w).1 - 0) = 0 :=
        congrArg Prod.fst h0'
      have h2 : (1 - (t : ℝ)) • d.shiftFun (e.symm w).2 +
          (t : ℝ) • ((e.symm w).2 - d.retrFun (e.symm w).2) = 0 := congrArg Prod.snd h0'
      rw [sub_zero, ← add_smul, sub_add_cancel, one_smul] at h1
      refine d.segment_ne_zero hw (fun hv ↦ hw' ?_) t h2
      obtain ⟨x, hx⟩ := hv
      exact ⟨x, (e.symm_apply_eq.1 (Prod.ext h1 hx.symm)).symm⟩ }

end TopComb
