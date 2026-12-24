module

public import TopComb.EquivariantHomotopy.AdmissibleStable.SuspensionMaps
public import TopComb.EquivariantHomotopy.LefschetzIndex.IndexClass
public import TopComb.EquivariantHomotopy.StableStemLie.DegreeHom
public import TopComb.EquivariantRetracts.StrataExtension.LinearSpheres

/-!
# Index maps of compact `G`-ENRs for compact groups

Let `G` be a compact group and `X` a compact `G`-ENR. T. tom Dieck, *Transformation Groups*,
de Gruyter, 1987, pp. 156–157, constructs a pointed `G`-map `f : S^V → S^V` from an embedding of `X`
in a complex representation `V` as a retract of an open `G`-subset `U`, and a proper invariant
function `ϱ : U → [1, ∞[` which is equal to `1` near `X`.

* `TopComb.boundaryFun_smul`: the function `(dist(v, V ∖ U))⁻¹ + ‖v‖` is invariant if `G` acts by
  isometries on `V` and `U` is invariant.
* `TopComb.exists_scale_of_norm_smul`: the function `ϱ` exists for every group which acts by
  isometries.
* `TopComb.exists_continuous_retractionData`: the data for the construction of the index map exist,
  with a continuous complex representation, for every compact `G`-ENR.
* `TopComb.RetractionData.stemDegreeAny_indexMap`: the degrees of the class of the index map in
  `ω₀ᴳ` are `(H) ↦ χ(X^H)`, for an arbitrary group `G`.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint Metric MulAction TauCeti

namespace TopComb

/-! ### The function `ϱ` -/

section Scale

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [DistribMulAction G V]

omit [NormedSpace ℝ V] in
/-- The function `(dist(v, V ∖ U))⁻¹ + ‖v‖` is invariant, if `G` acts by isometries and `U` is
invariant. -/
theorem boundaryFun_smul (hn : ∀ (g : G) (v : V), ‖g • v‖ = ‖v‖) {U : Set V}
    (hUG : ∀ (g : G), ∀ v ∈ U, g • v ∈ U) (g : G) (v : V) :
    boundaryFun U (g • v) = boundaryFun U v := by
  have hi : Isometry fun w : V ↦ g • w := Isometry.of_dist_eq fun u w ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, hn]
  have hU : (fun w : V ↦ g • w) '' Uᶜ = Uᶜ := by
    ext w
    refine ⟨?_, fun hw ↦ ⟨g⁻¹ • w, fun h ↦ hw ?_, smul_inv_smul g w⟩⟩
    · rintro ⟨u, hu, rfl⟩ h
      exact hu (by simpa using hUG g⁻¹ _ h)
    · simpa using hUG g _ h
  have h1 : infDist (g • v) Uᶜ = infDist v Uᶜ := by
    conv_lhs => rw [← hU]
    exact infDist_image hi
  rw [boundaryFun, boundaryFun, h1, hn]

variable [FiniteDimensional ℝ V]

/-- **The function `ϱ`** (tom Dieck, p. 156): let the group `G` act linearly and by isometries on
`V`. For a compact subset `K` of an open `G`-subset `U` of `V` there is a proper `G`-map
`ϱ : U → [1, ∞[` which is equal to `1` near `K`. -/
theorem exists_scale_of_norm_smul (hn : ∀ (g : G) (v : V), ‖g • v‖ = ‖v‖)
    {U K : Set V} (hU : IsOpen U)
    (hUG : ∀ (g : G), ∀ v ∈ U, g • v ∈ U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ ϱ : U → Ici (1 : ℝ), IsProperMap ϱ ∧
      (∀ (g : G) (u : U), ϱ ⟨g • (u : V), hUG g u u.2⟩ = ϱ u) ∧
      ∀ u : U, (u : V) ∈ K → ∀ᶠ v in 𝓝 u, (ϱ v : ℝ) = 1 := by
  have : ProperSpace V := FiniteDimensional.proper_real V
  let φ : U → ℝ := fun u ↦ boundaryFun U (u : V)
  have hφ : Continuous φ :=
    (continuousOn_boundaryFun hU).comp_continuous continuous_subtype_val fun u ↦ u.2
  have hφG (g : G) (u : U) : φ ⟨g • (u : V), hUG g u u.2⟩ = φ u :=
    boundaryFun_smul hn hUG g u
  -- a bound for `φ` near `K`
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨C, hC⟩ : ∃ C, ∀ u : U, (u : V) ∈ cthickening δ K → φ u ≤ C := by
    have h1 : IsCompact (Subtype.val ⁻¹' cthickening δ K : Set U) := by
      rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 hδU]
      exact hK.cthickening
    obtain ⟨C, hC⟩ := h1.bddAbove_image hφ.continuousOn
    exact ⟨C, fun u hu ↦ hC (mem_image_of_mem φ hu)⟩
  let ϱ : U → Ici (1 : ℝ) := fun u ↦ ⟨max 1 (φ u - C + 1), le_max_left _ _⟩
  have hϱ : Continuous ϱ := (continuous_const.max (by fun_prop)).subtype_mk _
  refine ⟨ϱ, isProperMap_iff_isCompact_preimage.2 ⟨hϱ, fun S hS ↦ ?_⟩, fun g u ↦ ?_,
    fun u hu ↦ ?_⟩
  · obtain ⟨b, hb⟩ := (hS.image continuous_subtype_val).bddAbove
    obtain ⟨L, hLU, hL, hL'⟩ := exists_isCompact_boundaryFun_le hU (b + C - 1)
    have h1 : IsCompact (Subtype.val ⁻¹' L : Set U) := by
      rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 hLU]
      exact hL
    refine h1.of_isClosed_subset (hS.isClosed.preimage hϱ) fun u hu ↦ hL' u u.2 ?_
    have h2 : max 1 (φ u - C + 1) ≤ b := hb ⟨ϱ u, hu, rfl⟩
    have h3 := (le_max_right 1 (φ u - C + 1)).trans h2
    change φ u ≤ b + C - 1
    linarith
  · exact Subtype.ext (congrArg (fun x ↦ max 1 (x - C + 1)) (hφG g u))
  · have h1 : ∀ᶠ v : U in 𝓝 u, (v : V) ∈ thickening δ K :=
      continuous_subtype_val.continuousAt.eventually
        (isOpen_thickening.mem_nhds (self_subset_thickening hδ K hu))
    filter_upwards [h1] with v hv
    have h2 := hC v (thickening_subset_cthickening δ K hv)
    exact max_eq_left (by linarith)

/-- The function `ϱ` exists for a representation `V` which is isomorphic to a representation `W` on
which `G` acts by isometries. -/
theorem exists_scale_of_equiv {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [DistribMulAction G W] (k : V ≃L[ℝ] W) (hk : ∀ (g : G) v, k (g • v) = g • k v)
    (hn : ∀ (g : G) (w : W), ‖g • w‖ = ‖w‖) {U K : Set V} (hU : IsOpen U)
    (hUG : ∀ (g : G), ∀ v ∈ U, g • v ∈ U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ ϱ : U → Ici (1 : ℝ), IsProperMap ϱ ∧
      (∀ (g : G) (u : U), ϱ ⟨g • (u : V), hUG g u u.2⟩ = ϱ u) ∧
      ∀ u : U, (u : V) ∈ K → ∀ᶠ v in 𝓝 u, (ϱ v : ℝ) = 1 := by
  have := k.toLinearEquiv.finiteDimensional
  have hk' (g : G) (w : W) : k.symm (g • w) = g • k.symm w := by
    rw [k.symm_apply_eq, hk, k.apply_symm_apply]
  obtain ⟨ϱ, h₁, h₂, h₃⟩ := exists_scale_of_norm_smul hn (hU.preimage k.symm.continuous)
    (fun g w hw ↦ (congrArg (· ∈ U) (hk' g w)).mpr (hUG g _ hw)) (hK.image k.continuous)
    (image_subset_iff.2 fun v hv ↦ (congrArg (· ∈ U) (k.symm_apply_apply v)).mpr (hKU hv))
  let e : U ≃ₜ (k.symm ⁻¹' U : Set W) := k.toHomeomorph.subtype fun v ↦
    (iff_of_eq (congrArg (· ∈ U) (k.symm_apply_apply v))).symm
  refine ⟨ϱ ∘ e, h₁.comp e.isProperMap, fun g u ↦ ?_, fun u hu ↦ ?_⟩
  · refine Eq.trans (congrArg ϱ ?_) (h₂ g (e u))
    exact Subtype.ext (hk g u)
  · exact e.continuous.continuousAt.eventually (h₃ (e u) (mem_image_of_mem k hu))

end Scale

/-! ### Existence of the data -/

section Existence

variable {G : Type} [Group G] [TopologicalSpace G]

/-- The data in a complex representation which are obtained from an equivariant retraction `r` of an
open `G`-subset `N` of a real representation `A` to `e(X)`, if `G` acts continuously and by
isometries on `A`: the complex representation is `A ⊗ ℂ`. -/
theorem exists_continuous_retractionData_of_real {X A : Type} [TopologicalSpace X] [MulAction G X]
    [CompactSpace X] [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [DistribMulAction G A] [SMulCommClass G ℝ A] [ContinuousSMul G A]
    (hn : ∀ (g : G) (a : A), ‖g • a‖ = ‖a‖) {e : X → A} (he : Continuous e)
    (heG : ∀ (g : G) x, e (g • x) = g • e x) {N : Set A} (hN : IsOpen N) (heN : ∀ x, e x ∈ N)
    (hNG : ∀ g : G, ∀ v ∈ N, g • v ∈ N) {r : A → X} (hr : ContinuousOn r N)
    (hre : ∀ x, r (e x) = x) (hrG : ∀ g : G, ∀ v ∈ N, r (g • v) = g • r v) :
    ∃ V ∈ AdmissibleReps.continuous G, Nonempty (RetractionData G X V) := by
  obtain ⟨V, hV, k, hk⟩ := AdmissibleReps.memReal_continuous (G := G) (A := A)
  let k' : V ≃L[ℝ] (A × A) := k.symm.toContinuousLinearEquiv
  have hk' (g : G) (v : V) : k' (g • v) = g • k' v := by
    change k.symm (g • v) = g • k.symm v
    rw [k.symm_apply_eq, hk, k.apply_symm_apply]
  have hkc : Continuous k := (k : (A × A) →ₗ[ℝ] V).continuous_of_finiteDimensional
  have hkc' : Continuous k.symm := k'.continuous
  have hnA (g : G) (p : A × A) : ‖g • p‖ = ‖p‖ := by
    rw [Prod.norm_def, Prod.norm_def, Prod.smul_fst, Prod.smul_snd, hn, hn]
  let p : V → A := fun v ↦ (k.symm v).1
  have hp : Continuous p := continuous_fst.comp hkc'
  have hpG (g : G) (v) : p (g • v) = g • p v := congrArg Prod.fst (hk' g v)
  let i : X → V := fun x ↦ k (e x, 0)
  have hi : Continuous i := hkc.comp (he.prodMk continuous_const)
  have hpi (x) : p (i x) = e x := congrArg Prod.fst (k.symm_apply_apply _)
  have hiU (x) : i x ∈ p ⁻¹' N := by
    rw [mem_preimage, hpi]
    exact heN x
  have hU : IsOpen (p ⁻¹' N) := hN.preimage hp
  have hUG (g : G) (v) (hv : v ∈ p ⁻¹' N) : g • v ∈ p ⁻¹' N := by
    rw [mem_preimage, hpG]
    exact hNG g _ hv
  obtain ⟨ϱ, h₁, h₂, h₃⟩ := exists_scale_of_equiv k' hk' hnA hU hUG
    (isCompact_range hi) (range_subset_iff.2 hiU)
  exact ⟨V, hV, ⟨{
    domain := p ⁻¹' N
    isOpen_domain := hU
    smul_mem_domain := hUG
    incl := i
    continuous_incl := hi
    incl_mem := hiU
    incl_smul := fun g x ↦ by
      change k (e (g • x), 0) = g • k (e x, 0)
      rw [← hk, Prod.smul_mk, smul_zero, heG]
    retr := fun u ↦ r (p u)
    continuous_retr := hr.comp_continuous (hp.comp continuous_subtype_val) fun u ↦ u.2
    retr_smul := fun g u ↦ (congrArg r (hpG g u)).trans (hrG g _ u.2)
    retr_incl := fun x ↦ (congrArg r (hpi x)).trans (hre x)
    scale := ϱ
    isProperMap_scale := h₁
    scale_smul := h₂
    scale_eq_one := fun x ↦ h₃ _ (mem_range_self x) }⟩⟩


/-- **The data for the construction of the index exist** for every compact `G`-ENR `X` (tom Dieck,
p. 156): `X` is an equivariant retract of an open `G`-subset of a continuous complex representation,
and a function `ϱ` exists. -/
theorem exists_continuous_retractionData {X : Type} [TopologicalSpace X] [MulAction G X]
    [CompactSpace X] (h : IsGENR G X) :
    ∃ V ∈ AdmissibleReps.continuous G, Nonempty (RetractionData G X V) := by
  rcases h with h | ⟨m, ρ, e, N, r, hρ, he, heG, hN, heN, hNG, hr, hre, hrG⟩
  · have hE : IsEmpty (∅ : Set (ComplexRep.line G)) := isEmpty_coe_sort.2 rfl
    exact ⟨ComplexRep.line G, AdmissibleReps.line_mem, ⟨{
      domain := ∅
      isOpen_domain := isOpen_empty
      smul_mem_domain := fun _ _ h ↦ h
      incl := fun x ↦ h.elim x
      continuous_incl := continuous_of_const fun x ↦ h.elim x
      incl_mem := fun x ↦ h.elim x
      incl_smul := fun _ x ↦ h.elim x
      retr := fun u ↦ hE.elim u
      continuous_retr := continuous_of_const fun u ↦ hE.elim u
      retr_smul := fun _ u ↦ hE.elim u
      retr_incl := fun x ↦ h.elim x
      scale := fun u ↦ hE.elim u
      isProperMap_scale := isProperMap_iff_isCompact_preimage.2
        ⟨continuous_of_const fun u ↦ hE.elim u, fun S _ ↦ (toFinite _).isCompact⟩
      scale_smul := fun _ u ↦ hE.elim u
      scale_eq_one := fun x ↦ h.elim x }⟩⟩
  · let _ : DistribMulAction G (EuclideanSpace ℝ (Fin m)) :=
      { orthogonalMulAction ρ with
        smul_zero := fun g ↦ map_zero (orthogonalOp ρ g)
        smul_add := fun g ↦ map_add (orthogonalOp ρ g) }
    have : SMulCommClass G ℝ (EuclideanSpace ℝ (Fin m)) :=
      ⟨fun g c v ↦ map_smul (orthogonalOp ρ g) c v⟩
    have hc : ContinuousSMul G (EuclideanSpace ℝ (Fin m)) :=
      continuousSMul_orthogonalMulAction ρ hρ
    exact exists_continuous_retractionData_of_real (norm_orthogonalOp ρ) he.continuous heG hN
      (range_subset_iff.1 heN) hNG hr hre hrG

end Existence

/-! ### The degrees of the class of the index map -/

namespace RetractionData

attribute [local instance] realSMulCommClass_of_complex

variable {G X V : Type} [Group G] [TopologicalSpace X] [MulAction G X] [CompactSpace X]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V]
    [SMulCommClass G ℂ V] (d : RetractionData G X V)

/-- **The degree function of the element of `ω₀ᴳ` represented by the index map** is
`(H) ↦ χ(X^H)` (tom Dieck, p. 157), for an arbitrary group `G`. The proof uses the suspension of `f`
by the trivial complex line. -/
theorem stemDegreeAny_indexMap (H : Subgroup G) :
    stemDegreeAny H (stemClass d.indexMap) =
      Cech.eulerChar (fixedSubMulAction H X) ∅ := by
  let L := TrivialLine G
  let j : X → L × V := fun x ↦ (0, d.incl x)
  have hj : Continuous j := continuous_const.prodMk d.continuous_incl
  have hj' : Function.Injective j := fun x y h ↦ d.injective_incl (congrArg Prod.snd h)
  have hjG (g : G) (x) : j (g • x) = g • j x :=
    Prod.ext (smul_zero g).symm (d.incl_smul g x)
  rw [← stemClass_id_smash (LinearEquiv.refl ℂ (L × V)) (fun (_ : G) _ ↦ rfl),
    ← eulerChar_range hj hj' hjG H]
  refine (stemDegreeFun_stemClass
    (zero_lt_two.trans_le (two_le_finrank_line (V := V) H)) _).trans ?_
  have hval (l : L) (v : V) : (sphereSmash ((LinearEquiv.refl ℂ (L × V)).restrictScalars ℝ)
      (fun (_ : G) _ ↦ rfl) (.id G ∞) d.indexMap).1 (((l, v) : L × V) : OnePoint (L × V)) =
        sphereAdd ((LinearEquiv.refl ℂ (L × V)).restrictScalars ℝ)
          ((l : OnePoint L), d.indexFun (v : OnePoint V)) :=
    sphereSmash_sphereAdd _ _ _ _ ((l : OnePoint L), (v : OnePoint V))
  refine sphereFixedDegree_eq_eulerChar _ (isCompact_range hj)
    (U := {p : L × V | p.2 ∈ d.domain}) (d.isOpen_domain.preimage continuous_snd)
    (range_subset_iff.2 d.incl_mem) (r := fun p ↦ (0, d.retrFun p.2))
    (F := fun p ↦ (p.1, d.shiftFun p.2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (two_le_finrank_line H)
  · exact continuousOn_const.prodMk (d.continuousOn_retrFun.comp continuousOn_snd fun _ h ↦ h)
  · intro u hu
    exact ⟨d.retr ⟨u.2, hu⟩, Prod.ext rfl (d.retrFun_of_mem hu).symm⟩
  · rintro _ ⟨x, rfl⟩
    exact Prod.ext rfl (d.retrFun_incl x)
  · intro g u hu _
    exact Prod.ext (smul_zero g).symm (d.retrFun_smul g hu)
  · exact continuousOn_fst.prodMk (d.continuousOn_shiftFun.comp continuousOn_snd fun _ h ↦ h)
  · rintro ⟨l, v⟩ hu
    rw [hval, d.indexFun_of_mem hu, d.shiftFun_of_mem hu]
    rfl
  · rintro ⟨l, v⟩ h
    rw [hval] at h
    cases hv : d.indexFun (v : OnePoint V) with
    | infty =>
      rw [hv, sphereAdd_infty_right] at h
      exact absurd h.symm (OnePoint.coe_ne_infty _)
    | coe w =>
      rw [hv, sphereAdd_coe] at h
      have h1 : (l, w) = (0 : L × V) := OnePoint.coe_injective h
      obtain ⟨x, hx⟩ := d.mem_range_of_indexFun_eq_zero (hv.trans (congrArg _
        (congrArg Prod.snd h1)))
      exact ⟨x, Prod.ext (congrArg Prod.fst h1).symm hx⟩
  · rintro ⟨l, v⟩ hu hv t h
    have h1 : (1 - (t : ℝ)) • l + (t : ℝ) • (l - 0) = 0 := congrArg Prod.fst h
    have h2 : (1 - (t : ℝ)) • d.shiftFun v + (t : ℝ) • (v - d.retrFun v) = 0 :=
      congrArg Prod.snd h
    have h3 : l = 0 := by
      rw [sub_zero, ← add_smul, sub_add_cancel, one_smul] at h1
      exact h1
    refine d.segment_ne_zero hu (fun hv' ↦ hv ?_) t h2
    obtain ⟨x, hx⟩ := hv'
    exact ⟨x, Prod.ext h3.symm hx⟩

end RetractionData

end TopComb
