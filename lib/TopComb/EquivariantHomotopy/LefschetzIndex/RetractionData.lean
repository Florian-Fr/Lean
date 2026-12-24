module

public import TopComb.EquivariantHomotopy.LefschetzIndex.FixedDegree
public import TopComb.EquivariantHomotopy.StableStem.DegreeHom
public import TopComb.EulerCharacteristic.RetractGroup

/-!
# The index map of an equivariant neighbourhood retract

Let `X` be a compact `G`-space, `V` a representation of `G`, `U ⊆ V` an open `G`-subset, and let
`i : X → U`, `r : U → X` be `G`-maps with `r i = id`. Let `ϱ : U → [1, ∞[` be a proper `G`-map which
is equal to `1` near `i X`. T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, pp. 156–157,
forms the pointed `G`-map

`f : S^V → V / (V ∖ U) ≅ U ∪ {∞} → S^V`, `f(u) = ϱ(u) (u - i r u)` for `u ∈ U`.

* `TopComb.RetractionData G X V`: the data `U`, `i`, `r`, `ϱ`;
* `TopComb.RetractionData.indexMap`: the map `f`;
* `TopComb.RetractionData.sphereFixedDegree_indexMap`: `deg f^H = χ(X^H)`, if `dim V^H ≥ 2`;
* `TopComb.RetractionData.stemDegree_indexMap`: for complex `V` the value at `H` of the degree
  function of the element of `ω₀ᴳ` represented by `f` is `χ(X^H)`, without a condition on `V`.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint unitInterval Metric MulAction

namespace TopComb

/-- **The data for the construction of the index map** (tom Dieck, p. 156): a `G`-space `X`, an open
`G`-subset `U` of a representation `V`, `G`-maps `i : X → U`, `r : U → X` with `r i = id`, and a
proper `G`-map `ϱ : U → [1, ∞[` which is equal to `1` near `i X`. -/
structure RetractionData (G X V : Type*) [Group G] [TopologicalSpace X] [MulAction G X]
    [NormedAddCommGroup V] [DistribMulAction G V] where
  /-- The open `G`-subset `U`. -/
  domain : Set V
  isOpen_domain : IsOpen domain
  smul_mem_domain : ∀ (g : G), ∀ v ∈ domain, g • v ∈ domain
  /-- The embedding `i`. -/
  incl : X → V
  continuous_incl : Continuous incl
  incl_mem : ∀ x, incl x ∈ domain
  incl_smul : ∀ (g : G) (x : X), incl (g • x) = g • incl x
  /-- The retraction `r`. -/
  retr : domain → X
  continuous_retr : Continuous retr
  retr_smul : ∀ (g : G) (u : domain), retr ⟨g • (u : V), smul_mem_domain g u u.2⟩ = g • retr u
  retr_incl : ∀ x, retr ⟨incl x, incl_mem x⟩ = x
  /-- The function `ϱ`. -/
  scale : domain → Ici (1 : ℝ)
  isProperMap_scale : IsProperMap scale
  scale_smul : ∀ (g : G) (u : domain), scale ⟨g • (u : V), smul_mem_domain g u u.2⟩ = scale u
  scale_eq_one : ∀ x, ∀ᶠ u in 𝓝 (⟨incl x, incl_mem x⟩ : domain), (scale u : ℝ) = 1

namespace RetractionData

section Map

variable {G X V : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
    [NormedAddCommGroup V] [DistribMulAction G V] (d : RetractionData G X V)

theorem injective_incl : Function.Injective d.incl := fun x y h ↦ by
  rw [← d.retr_incl x, ← d.retr_incl y]
  exact congrArg d.retr (Subtype.ext h)

variable [NormedSpace ℝ V]

/-- The map `u ↦ ϱ(u) (u - i r u)` on `U`. -/
def shift (u : d.domain) : V := (d.scale u : ℝ) • ((u : V) - d.incl (d.retr u))

theorem continuous_shift : Continuous d.shift := by
  have h1 := d.isProperMap_scale.continuous
  have h2 := d.continuous_incl
  have h3 := d.continuous_retr
  unfold shift
  fun_prop

theorem shift_smul [SMulCommClass G ℝ V] (g : G) (u : d.domain) :
    d.shift ⟨g • (u : V), d.smul_mem_domain g u u.2⟩ = g • d.shift u := by
  rw [shift, d.scale_smul, d.retr_smul, d.incl_smul, ← smul_sub, ← smul_comm g]
  rfl

/-- The map `u ↦ ϱ(u) (u - i r u)` on `U` is proper. -/
theorem isCompact_preimage_shift [CompactSpace X] [FiniteDimensional ℝ V] {C : Set V}
    (hC : IsCompact C) : IsCompact (d.shift ⁻¹' C) := by
  have : ProperSpace V := FiniteDimensional.proper_real V
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_range d.continuous_incl).exists_cthickening_subset_open
    d.isOpen_domain (range_subset_iff.2 d.incl_mem)
  obtain ⟨c, hc⟩ := hC.isBounded.subset_closedBall (0 : V)
  have h1 : IsCompact (Subtype.val ⁻¹' cthickening δ (range d.incl) : Set d.domain) := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 hδU]
    exact (isCompact_range d.continuous_incl).cthickening
  have h2 : IsCompact {x : Ici (1 : ℝ) | (x : ℝ) ≤ c / δ} := by
    rw [Subtype.isCompact_iff]
    convert isCompact_Icc (a := (1 : ℝ)) (b := c / δ) using 1
    ext x
    simp [and_comm]
  refine (h1.union (d.isProperMap_scale.isCompact_preimage h2)).of_isClosed_subset
    (hC.isClosed.preimage d.continuous_shift) fun u hu ↦ ?_
  by_cases h : (u : V) ∈ cthickening δ (range d.incl)
  · exact .inl h
  · refine .inr ?_
    have h3 : δ < ‖(u : V) - d.incl (d.retr u)‖ := by
      by_contra h4
      refine h (mem_cthickening_of_dist_le _ _ δ _ (mem_range_self (d.retr u)) ?_)
      rw [dist_eq_norm]
      exact not_lt.1 h4
    have h4 : ‖d.shift u‖ ≤ c := by simpa using hc hu
    have h5 : (1 : ℝ) ≤ d.scale u := (d.scale u).2
    rw [shift, norm_smul, Real.norm_of_nonneg (by linarith)] at h4
    change (d.scale u : ℝ) ≤ c / δ
    rw [le_div_iff₀ hδ]
    nlinarith

open Classical in
/-- The underlying function of the index map. -/
def indexFun (z : OnePoint V) : OnePoint V :=
  z.elim ∞ fun v ↦ if h : v ∈ d.domain then (d.shift ⟨v, h⟩ : OnePoint V) else ∞

theorem indexFun_of_mem {v : V} (h : v ∈ d.domain) :
    d.indexFun (v : OnePoint V) = (d.shift ⟨v, h⟩ : OnePoint V) := dite_eq_left h

theorem indexFun_of_notMem {v : V} (h : v ∉ d.domain) : d.indexFun (v : OnePoint V) = ∞ :=
  dite_eq_right h

theorem preimage_indexFun (W : Set V) : d.indexFun ⁻¹' ((↑) '' W) =
    ((↑) : V → OnePoint V) '' (Subtype.val '' (d.shift ⁻¹' W)) := by
  ext z
  constructor
  · rintro ⟨w, hw, h⟩
    cases z with
    | infty => exact absurd h (OnePoint.coe_ne_infty w)
    | coe v =>
      by_cases hv : v ∈ d.domain
      · rw [d.indexFun_of_mem hv] at h
        have h1 := OnePoint.coe_injective h
        subst h1
        exact ⟨v, ⟨⟨v, hv⟩, hw, rfl⟩, rfl⟩
      · rw [d.indexFun_of_notMem hv] at h
        exact absurd h (OnePoint.coe_ne_infty w)
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨_, hu, (d.indexFun_of_mem u.2).symm⟩

theorem continuous_indexFun [CompactSpace X] [FiniteDimensional ℝ V] : Continuous d.indexFun := by
  refine continuous_def.2 fun W hW ↦ ?_
  by_cases h : ∞ ∈ W
  · have h1 : ((↑) : V → OnePoint V) '' ((↑) ⁻¹' W)ᶜ = Wᶜ := by
      ext z
      cases z with
      | infty => simp [h]
      | coe v => simp
    have h2 : IsCompact ((↑) ⁻¹' W : Set V)ᶜ := ((OnePoint.isOpen_iff_of_mem h).1 hW).2
    have h3 := d.preimage_indexFun ((↑) ⁻¹' W : Set V)ᶜ
    rw [h1, preimage_compl] at h3
    rw [← isClosed_compl_iff, h3]
    exact (((d.isCompact_preimage_shift h2).image continuous_subtype_val).image
      continuous_coe).isClosed
  · have h1 : ((↑) : V → OnePoint V) '' ((↑) ⁻¹' W) = W := by
      ext z
      cases z with
      | infty => simp [h]
      | coe v => simp
    rw [← h1, d.preimage_indexFun]
    exact isOpenMap_coe _ (d.isOpen_domain.isOpenMap_subtype_val _
      ((hW.preimage continuous_coe).preimage d.continuous_shift))

theorem indexFun_smul [SMulCommClass G ℝ V] (g : G) (z : OnePoint V) :
    d.indexFun (g • z) = g • d.indexFun z := by
  cases z with
  | infty => rfl
  | coe v =>
    change d.indexFun ((g • v : V) : OnePoint V) = _
    by_cases h : v ∈ d.domain
    · rw [d.indexFun_of_mem h, d.indexFun_of_mem (d.smul_mem_domain g v h)]
      exact congrArg _ (d.shift_smul g ⟨v, h⟩)
    · rw [d.indexFun_of_notMem h, d.indexFun_of_notMem fun h' ↦ h ?_]
      · rfl
      · simpa using d.smul_mem_domain g⁻¹ _ h'

/-- **The index map** (tom Dieck, pp. 156–157): the pointed `G`-map `f : S^V → S^V` with
`f(u) = ϱ(u) (u - i r u)` for `u ∈ U` and `f(z) = ∞` for `z ∉ U`. -/
def indexMap [CompactSpace X] [FiniteDimensional ℝ V] [SMulCommClass G ℝ V] : SphereSelfMap G V :=
  ⟨⟨⟨d.indexFun, d.continuous_indexFun⟩, d.indexFun_smul⟩, rfl⟩

end Map

section Degree

variable {G X V : Type} [Group G] [TopologicalSpace X] [MulAction G X] [CompactSpace X]
    [NormedAddCommGroup V] [DistribMulAction G V] (d : RetractionData G X V)

/-- The fixed points of `H` in the image of an equivariant embedding of `X`. -/
theorem eulerChar_range {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [DistribMulAction G W] [SMulCommClass G ℝ W] {j : X → W}
    (hj : Continuous j) (hj' : Function.Injective j) (hjG : ∀ (g : G) x, j (g • x) = g • j x)
    (H : Subgroup G) :
    Cech.eulerChar {v : repFixed W H | (v : W) ∈ range j} ∅ =
      Cech.eulerChar (fixedSubMulAction H X) ∅ := by
  have hfix (x : X) : x ∈ fixedSubMulAction H X ↔ j x ∈ repFixed W H := by
    refine forall₂_congr fun h _ ↦ ?_
    rw [← hj'.eq_iff, hjG]
  have hc : IsClosed (fixedSubMulAction H X : Set X) := by
    have h1 : (fixedSubMulAction H X : Set X) = j ⁻¹' (repFixed W H) :=
      Set.ext hfix
    rw [h1]
    exact (repFixed W H).isClosed_of_finiteDimensional.preimage hj
  have : CompactSpace (fixedSubMulAction H X) :=
    isCompact_iff_compactSpace.1 hc.isCompact
  let e : fixedSubMulAction H X → {v : repFixed W H | (v : W) ∈ range j} :=
    fun x ↦ ⟨⟨j x, (hfix x).1 x.2⟩, mem_range_self _⟩
  have he : Continuous e :=
    ((hj.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  have he' : Function.Bijective e := by
    refine ⟨fun x y h ↦ Subtype.ext (hj' (congrArg (fun z ↦ (z.1 : W)) h)), ?_⟩
    rintro ⟨⟨w, h⟩, x, hx⟩
    exact ⟨⟨x, (hfix x).2 ((show j x = w from hx) ▸ h)⟩, Subtype.ext (Subtype.ext hx)⟩
  exact (Cech.eulerChar_eq_of_homeomorph (Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective e he') he) rfl).symm

open Classical in
/-- The map `i r`, extended by `0`. -/
def retrFun (v : V) : V := if h : v ∈ d.domain then d.incl (d.retr ⟨v, h⟩) else 0

omit [CompactSpace X] in
theorem retrFun_of_mem {v : V} (h : v ∈ d.domain) : d.retrFun v = d.incl (d.retr ⟨v, h⟩) :=
  dite_eq_left h

omit [CompactSpace X] in
theorem continuousOn_retrFun : ContinuousOn d.retrFun d.domain := by
  refine continuousOn_iff_continuous_domRestrict.2 ?_
  exact (d.continuous_incl.comp d.continuous_retr).congr fun u ↦ (d.retrFun_of_mem u.2).symm

omit [CompactSpace X] in
theorem retrFun_smul (g : G) {u : V} (h : u ∈ d.domain) :
    d.retrFun (g • u) = g • d.retrFun u := by
  rw [d.retrFun_of_mem h, d.retrFun_of_mem (d.smul_mem_domain g u h), ← d.incl_smul]
  exact congrArg d.incl (d.retr_smul g ⟨u, h⟩)

omit [CompactSpace X] in
theorem retrFun_incl (x : X) : d.retrFun (d.incl x) = d.incl x := by
  rw [d.retrFun_of_mem (d.incl_mem x), d.retr_incl]

variable [NormedSpace ℝ V]

open Classical in
/-- The map `u ↦ ϱ(u) (u - i r u)`, extended by `0`. -/
def shiftFun (v : V) : V := if h : v ∈ d.domain then d.shift ⟨v, h⟩ else 0

omit [CompactSpace X] in
theorem shiftFun_of_mem {v : V} (h : v ∈ d.domain) : d.shiftFun v = d.shift ⟨v, h⟩ :=
  dite_eq_left h

omit [CompactSpace X] in
theorem continuousOn_shiftFun : ContinuousOn d.shiftFun d.domain := by
  refine continuousOn_iff_continuous_domRestrict.2 ?_
  exact d.continuous_shift.congr fun u ↦ (d.shiftFun_of_mem u.2).symm

omit [CompactSpace X] [NormedSpace ℝ V] in
theorem mem_range_of_eq_retrFun {u : V} (h : u ∈ d.domain) (h' : u - d.retrFun u = 0) :
    u ∈ range d.incl := by
  rw [d.retrFun_of_mem h] at h'
  exact ⟨_, (sub_eq_zero.1 h').symm⟩

omit [CompactSpace X] in
/-- The segment from `ϱ(u) (u - i r u)` to `u - i r u` does not contain `0`, for `u ∉ i X`. -/
theorem segment_ne_zero {u : V} (h : u ∈ d.domain) (h' : u ∉ range d.incl) (t : I) :
    (1 - (t : ℝ)) • d.shiftFun u + (t : ℝ) • (u - d.retrFun u) ≠ 0 := by
  rw [d.shiftFun_of_mem h, shift, ← d.retrFun_of_mem h, smul_smul, ← add_smul, smul_ne_zero_iff]
  refine ⟨ne_of_gt ?_, fun h1 ↦ h' (d.mem_range_of_eq_retrFun h h1)⟩
  have h1 : (1 : ℝ) ≤ d.scale ⟨u, h⟩ := (d.scale ⟨u, h⟩).2
  nlinarith [t.2.1, t.2.2]

omit [CompactSpace X] in
theorem mem_range_of_indexFun_eq_zero {v : V}
    (h : d.indexFun (v : OnePoint V) = ((0 : V) : OnePoint V)) : v ∈ range d.incl := by
  by_cases hv : v ∈ d.domain
  · by_contra h1
    refine d.segment_ne_zero hv h1 0 ?_
    rw [d.indexFun_of_mem hv] at h
    rw [d.shiftFun_of_mem hv, OnePoint.coe_injective h]
    simp
  · rw [d.indexFun_of_notMem hv] at h
    exact absurd h.symm (OnePoint.coe_ne_infty _)

/-- **The degrees of the index map** (tom Dieck, p. 157): `deg f^H = χ(X^H)`. -/
theorem sphereFixedDegree_indexMap [FiniteDimensional ℝ V] [SMulCommClass G ℝ V] {H : Subgroup G}
    (hH : 2 ≤ finrank ℝ (repFixed V H)) :
    sphereFixedDegree d.indexMap H = Cech.eulerChar (fixedSubMulAction H X) ∅ := by
  rw [← eulerChar_range d.continuous_incl d.injective_incl d.incl_smul H]
  refine sphereFixedDegree_eq_eulerChar d.indexMap (isCompact_range d.continuous_incl)
    d.isOpen_domain (range_subset_iff.2 d.incl_mem) d.continuousOn_retrFun ?_ ?_
    (fun g u hu _ ↦ d.retrFun_smul g hu) d.continuousOn_shiftFun ?_
    (fun v ↦ d.mem_range_of_indexFun_eq_zero) (fun u hu ↦ d.segment_ne_zero hu) hH
  · intro u hu
    rw [d.retrFun_of_mem hu]
    exact mem_range_self _
  · rintro _ ⟨x, rfl⟩
    exact d.retrFun_incl x
  · intro u hu
    rw [d.shiftFun_of_mem hu]
    exact d.indexFun_of_mem hu

end Degree

section Stable

attribute [local instance] realSMulCommClass_of_complex

variable {G X V : Type} [Group G] [TopologicalSpace X] [MulAction G X] [CompactSpace X]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V]
    [SMulCommClass G ℂ V] (d : RetractionData G X V)

/-- **The degree function of the element of `ω₀ᴳ` represented by the index map** is
`(H) ↦ χ(X^H)` (tom Dieck, p. 157). The proof uses the suspension of `f` by the trivial complex
line. -/
theorem stemDegree_indexMap [Finite G] (H : Subgroup G) :
    stemDegree H (stemClass d.indexMap) =
      Cech.eulerChar (fixedSubMulAction H X) ∅ := by
  let L := TrivialLine G
  let j : X → L × V := fun x ↦ (0, d.incl x)
  have hj : Continuous j := continuous_const.prodMk d.continuous_incl
  have hj' : Function.Injective j := fun x y h ↦ d.injective_incl (congrArg Prod.snd h)
  have hjG (g : G) (x) : j (g • x) = g • j x :=
    Prod.ext (smul_zero g).symm (d.incl_smul g x)
  rw [← stemClass_id_smash (LinearEquiv.refl ℂ (L × V)) (fun (_ : G) _ ↦ rfl),
    stemDegree_stemClass_line, ← eulerChar_range hj hj' hjG H]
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

end Stable

end RetractionData

end TopComb
