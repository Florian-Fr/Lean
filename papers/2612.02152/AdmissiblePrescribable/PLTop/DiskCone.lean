module

public import AdmissiblePrescribable.PLTop.GenericCone

@[expose] public section

/-!
# The disk `D`: a cone from a generic apex (Thm 6.1)

Each step of the proof of Thm 6.1 takes `D` to be the cone from a generic apex `a` over the
closed curve `λ₊ ∪ λ₋`. This file proves what the construction needs about `D ∩ g(|K|)`;
`PLTop/Disk.lean` shows that `D` is a PL 2-ball. Generic points and cones are in
`PLTop/GenericCone.lean`.

* `eventually_generic_coneOver_inter_subset`: a generic cone over a set of dimension `≤ 1` meets
  a set of dimension `≤ d - 3` only in the base (the apex must lie in the join of the two sets).
* `eventually_generic_coneOver_inter_finite`: a generic cone over a set of dimension `≤ 1` meets
  an affine subspace of dimension `≤ d - 2` in finitely many points outside the base.
* `eventually_generic_coneOver_inter_space`: for `g` in strong general position on `|K|` (faces of
  dimension `≤ d - 2`), a generic cone over a set `Λ` of dimension `≤ 1` meets `g(|K|)` outside
  `Λ` in finitely many points, each with a single preimage `p`, in the open face of a
  `(d-2)`-face, near which `g` is injective on `|K|`. Proof: take a triangulation on whose
  simplices `s` the map `g` is an affine map `A_s`. The images under the `A_s` of the spans
  `aff ρ` of faces of `K` whose image has dimension `≤ d - 3`, of the proper loci in `aff ρ`
  where two of the `A_s` agree, and of the double points (dimension `≤ d - 4`) form a set of
  dimension `≤ d - 3`, which a generic cone meets only in `Λ`.
-/

noncomputable section

open Set Filter Topology Module

namespace AdmissiblePrescribable

/-! ### Cones -/

section Cone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A PL curve has dimension `≤ 1`. -/
theorem dimLE_image_Icc {ℓ : ℝ → E} (hℓ : TauCeti.IsPiecewiseAffineOn ℓ (Icc 0 1)) :
    DimLE (ℓ '' Icc 0 1) 1 := by
  obtain ⟨n, C, A, -, hcov, heq⟩ := TauCeti.isPiecewiseAffineOn_iff.1 hℓ
  have huniv : DimLE (univ : Set ℝ) 1 :=
    dimLE_of_subset (P := ⊤) (subset_univ _) (by
      rw [AffineSubspace.direction_top, finrank_top, finrank_self]; norm_num)
  refine (DimLE.biUnion (s := (univ : Set (Fin n))) finite_univ
    fun i _ => huniv.image (A i).toAffineMap).mono ?_ le_rfl
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hx)
  exact mem_biUnion (mem_univ i) ⟨x, mem_univ _, (heq i ⟨hx, hi⟩).symm⟩

/-- The join of two affine subspaces has dimension at most one more than the sum. -/
theorem finrank_direction_sup_le [FiniteDimensional ℝ E] (P Q : AffineSubspace ℝ E) :
    finrank ℝ (P ⊔ Q).direction ≤ finrank ℝ P.direction + finrank ℝ Q.direction + 1 := by
  rcases P.eq_bot_or_nonempty with rfl | ⟨p, hp⟩
  · rw [bot_sup_eq]
    omega
  rcases Q.eq_bot_or_nonempty with rfl | ⟨q, hq⟩
  · rw [sup_bot_eq]
    omega
  rw [AffineSubspace.direction_sup hp hq]
  refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_
  gcongr
  · exact Submodule.finrank_add_le_finrank_add_finrank _ _
  · exact (finrank_span_le_card _).trans (by simp)

/-- If a point of the segment from `a` to `z` other than `z` lies in an affine subspace containing
`z`, so does `a`. -/
theorem mem_of_lineMap_mem {a z : E} {t : ℝ} (ht : t ≠ 1) {X : AffineSubspace ℝ E}
    (hz : z ∈ X) (hw : AffineMap.lineMap a z t ∈ X) : a ∈ X := by
  have h1t : (1 - t) ≠ 0 := sub_ne_zero.2 (Ne.symm ht)
  convert AffineMap.lineMap_mem (1 - t)⁻¹ hz hw using 1
  rw [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module',
    show t • (z - a) + a - z = (1 - t) • (a - z) by module, smul_smul, inv_mul_cancel₀ h1t,
    one_smul, sub_add_cancel]

/-- A generic cone over a set of dimension `≤ 1` meets a set of dimension `≤ dim E - 3` only in
the base. -/
theorem eventually_generic_coneOver_inter_subset [FiniteDimensional ℝ E] {Λ S : Set E}
    (hΛ : DimLE Λ 1) (hS : DimLE S ((finrank ℝ E : ℤ) - 3)) :
    ∀ᶠ a in genericFilter E, coneOver a Λ ∩ S ⊆ Λ := by
  obtain ⟨n, P, hΛP, hP⟩ := hΛ
  obtain ⟨m, Q, hSQ, hQ⟩ := hS
  have h1 : ∀ᶠ a in genericFilter E, ∀ j, a ∉ Q j := by
    refine Filter.eventually_all.2 fun j => eventually_genericFilter_not_mem _ fun htop => ?_
    have := hQ j
    rw [htop, finrank_top] at this
    omega
  have h2 : ∀ᶠ a in genericFilter E, ∀ i j, a ∉ P i ⊔ Q j := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
      eventually_genericFilter_not_mem _ fun htop => ?_
    have h := finrank_direction_sup_le (P i) (Q j)
    rw [htop, finrank_top] at h
    have := hP i
    have := hQ j
    omega
  filter_upwards [h1, h2] with a ha1 ha2
  rintro w ⟨⟨z, hz, t, ht, rfl⟩, hwS⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hΛP hz)
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hSQ hwS)
  rcases ht.2.eq_or_lt with rfl | ht1
  · simpa using hz
  rcases ht.1.eq_or_lt with rfl | ht0
  · rw [AffineMap.lineMap_apply_zero] at hj
    exact absurd hj (ha1 j)
  exact absurd (mem_of_lineMap_mem ht1.ne (le_sup_left (a := P i) (b := Q j) hi)
    (le_sup_right (a := P i) (b := Q j) hj)) (ha2 i j)

/-- A generic cone over a set of dimension `≤ 1` meets an affine subspace of dimension
`≤ dim E - 2` in finitely many points outside the base. -/
theorem eventually_generic_coneOver_inter_finite [FiniteDimensional ℝ E] {Λ : Set E}
    (hΛ : DimLE Λ 1) (A : AffineSubspace ℝ E) (hA : finrank ℝ A.direction + 2 ≤ finrank ℝ E) :
    ∀ᶠ a in genericFilter E, ((coneOver a Λ ∩ A) \ Λ).Finite := by
  obtain ⟨n, P, hΛP, hP⟩ := hΛ
  have h1 : ∀ᶠ a in genericFilter E, a ∉ A := eventually_genericFilter_not_mem _ fun htop => by
    rw [htop, finrank_top] at hA
    omega
  have h2 : ∀ᶠ a in genericFilter E, ∀ i, (P i ⊔ A).direction ≠ ⊤ → a ∉ P i ⊔ A := by
    refine Filter.eventually_all.2 fun i => ?_
    by_cases h : (P i ⊔ A).direction = ⊤
    · exact Filter.Eventually.of_forall fun a h' => absurd h h'
    · exact (eventually_genericFilter_not_mem _ h).mono fun a ha _ => ha
  filter_upwards [h1, h2] with a ha1 ha2
  have hsub : (coneOver a Λ ∩ A) \ Λ ⊆ ⋃ i, {w | (P i ⊔ A).direction = ⊤ ∧
      w ∈ affineSpan ℝ (insert a (P i : Set E)) ∧ w ∈ A} := by
    rintro w ⟨⟨⟨z, hz, t, ht, rfl⟩, hwA⟩, hwΛ⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hΛP hz)
    have ht1 : t ≠ 1 := by
      rintro rfl
      rw [AffineMap.lineMap_apply_one] at hwΛ
      exact hwΛ hz
    refine mem_iUnion.2 ⟨i, ?_, AffineMap.lineMap_mem t
      (subset_affineSpan ℝ _ (mem_insert _ _))
      (subset_affineSpan ℝ _ (mem_insert_of_mem _ hi)), hwA⟩
    by_contra hne
    exact ha2 i hne (mem_of_lineMap_mem ht1 (le_sup_left (a := P i) (b := A) hi)
      (le_sup_right (a := P i) (b := A) hwA))
  refine (finite_iUnion fun i => Subsingleton.finite ?_).subset hsub
  rintro w₁ ⟨htop, hw₁, hw₁A⟩ w₂ ⟨-, hw₂, hw₂A⟩
  set Pa := affineSpan ℝ (insert a (P i : Set E))
  have hPPa : P i ≤ Pa := fun x hx => subset_affineSpan ℝ _ (mem_insert_of_mem _ hx)
  have hsup : Pa.direction ⊔ A.direction = ⊤ := by
    rw [← AffineSubspace.direction_sup_eq_sup_direction hw₁ hw₁A, eq_top_iff, ← htop]
    exact AffineSubspace.direction_le (sup_le_sup_right hPPa _)
  have hrank := Submodule.finrank_sup_add_finrank_inf_eq Pa.direction A.direction
  rw [hsup, finrank_top] at hrank
  have hPadim : finrank ℝ Pa.direction ≤ finrank ℝ (P i).direction + 1 :=
    finrank_direction_affineSpan_insert_le a (P i)
  have hPi := hP i
  have hinf : Pa.direction ⊓ A.direction = ⊥ := by
    rw [← Submodule.finrank_eq_zero]
    omega
  have hmem : w₂ -ᵥ w₁ ∈ Pa.direction ⊓ A.direction :=
    ⟨AffineSubspace.vsub_mem_direction hw₂ hw₁, AffineSubspace.vsub_mem_direction hw₂A hw₁A⟩
  rw [hinf, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hmem
  exact hmem.symm

end Cone

section Aux

/-- An affine map whose image of an affine subspace has full dimension is injective on it. -/
theorem injOn_of_finrank_le_finrank_map {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (f : E →ᵃ[ℝ] F) (H : AffineSubspace ℝ E)
    [FiniteDimensional ℝ H.direction]
    (h : finrank ℝ H.direction ≤ finrank ℝ (H.map f).direction) : Set.InjOn f H := by
  intro x hx y hy hxy
  rw [AffineSubspace.map_direction] at h
  have hrn := LinearMap.finrank_range_add_finrank_ker (f.linear.domRestrict H.direction)
  rw [LinearMap.range_domRestrict] at hrn
  have hker : LinearMap.ker (f.linear.domRestrict H.direction) = ⊥ := by
    rw [← Submodule.finrank_eq_zero]
    omega
  have hmem : (⟨x -ᵥ y, AffineSubspace.vsub_mem_direction hx hy⟩ : H.direction) ∈
      LinearMap.ker (f.linear.domRestrict H.direction) := by
    rw [LinearMap.mem_ker, LinearMap.domRestrict_apply]
    change f.linear (x -ᵥ y) = 0
    rw [AffineMap.linear_apply_vsub, hxy, vsub_self]
  rw [hker, Submodule.mem_bot] at hmem
  have : x -ᵥ y = 0 := congrArg Subtype.val hmem
  exact vsub_eq_zero_iff_eq.1 this

/-- The points of an affine subspace where two affine maps agree, if they do not agree everywhere
on it, form an affine subspace of smaller dimension. -/
theorem dimLE_image_eqLocus {E F : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] (H : AffineSubspace ℝ E) (f₁ f₂ : E →ᵃ[ℝ] F)
    (h : ¬ ∀ z ∈ H, f₁ z = f₂ z) :
    DimLE (f₁ '' {x | x ∈ H ∧ f₁ x = f₂ x}) ((finrank ℝ H.direction : ℤ) - 1) := by
  let Q : AffineSubspace ℝ E := H ⊓ (affineSpan ℝ {(0 : F)}).comap (f₁ - f₂)
  have hQ : (Q : Set E) = {x | x ∈ H ∧ f₁ x = f₂ x} := by
    ext x
    simp [Q, sub_eq_zero]
  rcases (Q : Set E).eq_empty_or_nonempty with he | hne
  · rw [← hQ, he, image_empty]
    exact dimLE_empty _
  · have hlt : Q < H := lt_of_le_of_ne inf_le_left fun heq => h fun z hz => by
      have : z ∈ (Q : Set E) := heq ▸ hz
      rw [hQ] at this
      exact this.2
    have hfin :=
      Submodule.finrank_lt_finrank_of_lt (AffineSubspace.direction_lt_of_nonempty hlt hne)
    rw [← hQ]
    refine ((dimLE_of_subset (P := Q) subset_rfl le_rfl).image f₁).mono subset_rfl ?_
    omega

/-- Local injectivity near a point with a single preimage gives a neighbourhood of points with a
single preimage. -/
theorem exists_forall_unique_preimage {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {S : Set X} (hS : IsCompact S) {g : X → Y} (hg : ContinuousOn g S) {p : X} (hp : p ∈ S)
    (huniq : ∀ q ∈ S, g q = g p → q = p) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hinj : ∀ x ∈ S, dist x p < ε₀ → ∀ y ∈ S, dist y p < ε₀ → g x = g y → x = y) :
    ∃ ε > 0, ∀ p' ∈ S, dist p' p < ε → ∀ q ∈ S, g q = g p' → q = p' := by
  have hC : IsCompact (S \ Metric.ball p ε₀) := hS.diff Metric.isOpen_ball
  have hgC : IsCompact (g '' (S \ Metric.ball p ε₀)) :=
    hC.image_of_continuousOn (hg.mono sdiff_subset)
  have hpC : g p ∉ g '' (S \ Metric.ball p ε₀) := by
    rintro ⟨q, ⟨hqS, hqb⟩, hq⟩
    rw [huniq q hqS hq] at hqb
    exact hqb (Metric.mem_ball_self hε₀)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hgC.isClosed.isOpen_compl.mem_nhds hpC)
  obtain ⟨ε₁, hε₁, hcont⟩ := Metric.continuousWithinAt_iff.1 (hg p hp) δ hδ
  refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun p' hp' hdist q hq hgq => ?_⟩
  have hq' : dist q p < ε₀ := by
    by_contra hcon
    refine hball ?_ ⟨q, ⟨hq, fun h => hcon (Metric.mem_ball.1 h)⟩, rfl⟩
    rw [Metric.mem_ball, hgq]
    exact hcont hp' (lt_of_lt_of_le hdist (min_le_right _ _))
  exact hinj q hq hq' p' hp' (lt_of_lt_of_le hdist (min_le_left _ _)) hgq

/-- Near `p`, a point in one of finitely many closed simplices forces `p` into it. -/
theorem eventually_mem_convexHull_imp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Finset (Finset E)) (p : E) :
    ∀ᶠ x in 𝓝 p, ∀ s ∈ T, x ∈ convexHull ℝ (s : Set E) → p ∈ convexHull ℝ (s : Set E) := by
  refine (Filter.eventually_all_finset T).2 fun s _ => ?_
  by_cases hp : p ∈ convexHull ℝ (s : Set E)
  · exact Filter.Eventually.of_forall fun _ _ => hp
  · have hcl : IsClosed (convexHull ℝ (s : Set E)) :=
      s.finite_toSet.isClosed_convexHull ℝ
    exact Filter.mem_of_superset (hcl.isOpen_compl.mem_nhds hp) fun x hx h => absurd h hx

end Aux

/-! ### The cone meets the image of `|K|` in finitely many good points -/

variable {N d : ℕ}

/-- The affine span of a face `σ` has dimension `≤ #σ - 1`. -/
theorem finrank_direction_affineSpan_face_le {σ : Finset (Fin (N + 1))} (hσ : σ.Nonempty) :
    finrank ℝ (affineSpan ℝ (face σ)).direction + 1 ≤ σ.card := by
  have h := (isPolytopeLE_face hσ).2.2
  rw [direction_affineSpan]
  have := hσ.card_pos
  omega

/-- If the support of `p ∈ |K|` has maximal size, the points of `|K|` near `p` lie in the face of
its support. -/
theorem eventually_mem_face_supp {K : Cx N} (hK : ∀ ρ ∈ K.faces, ρ.card + 1 ≤ d)
    {p : Fin (N + 1) → ℝ} (hp : p ∈ K.space) (hpd : (supp p).card + 1 = d) :
    ∀ᶠ x in 𝓝 p, x ∈ K.space → x ∈ face (supp p) := by
  have h : ∀ᶠ x in 𝓝 p, ∀ v ∈ supp p, 0 < x v := by
    refine (Filter.eventually_all_finset _).2 fun v hv => ?_
    have hpv : 0 < p v := lt_of_le_of_ne (hp.1 v) (Ne.symm (Finset.mem_filter.1 hv).2)
    exact continuousAt_const.eventually_lt (continuous_apply v).continuousAt hpv
  filter_upwards [h] with x hx hxK
  have hsub : supp p ⊆ supp x := fun v hv =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, (hx v hv).ne'⟩
  have hcard := hK _ hxK.2.2
  have heq : supp p = supp x := Finset.eq_of_subset_of_card_le hsub (by omega)
  exact ⟨⟨hxK.1, hxK.2.1⟩, heq ▸ subset_rfl⟩

/-- **`D ∩ g(|K|)`.** Let `g` be PL and in strong general position on `|K|`, with faces of
dimension `≤ d - 2`, and `Λ` of dimension `≤ 1`. For a generic apex `a`, the cone from `a` over
`Λ` meets `g(|K|)` outside `Λ` in finitely many points `w`, each the image of a single point
`p ∈ |K|`, which lies in the open face of a `(d-2)`-face; and `g` is injective on `|K|` near `p`
(every point of `|K|` near `p` is the only preimage of its image). -/
theorem eventually_generic_coneOver_inter_space {K : Cx N}
    {g : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hg : IsPLOn K g) (hgs : IsStrongGP K g)
    (hK : ∀ ρ ∈ K.faces, ρ.card + 1 ≤ d) {Λ : Set (Fin d → ℝ)} (hΛ : DimLE Λ 1) :
    ∀ᶠ a in genericFilter (Fin d → ℝ),
      ((coneOver a Λ ∩ g '' K.space) \ Λ).Finite ∧
      ∀ w ∈ (coneOver a Λ ∩ g '' K.space) \ Λ, ∃ p ∈ K.space, g p = w ∧
        (∃ ρ ∈ K.faces, ρ.card + 1 = d ∧ p ∈ openFace ρ) ∧
        (∀ q ∈ K.space, g q = w → q = p) ∧
        ∃ ε > 0, ∀ p' ∈ K.space, dist p' p < ε → ∀ q ∈ K.space, g q = g p' → q = p' := by
  classical
  have hcont : ContinuousOn g K.space := hg.isPiecewiseAffineOn.continuousOn
  obtain ⟨T, -, hTcov, hTaff⟩ := hg
  have : Nonempty ((Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) := ⟨AffineMap.const ℝ _ 0⟩
  choose! A hA using hTaff
  have hcov : ∀ x ∈ K.space, ∃ s ∈ T, x ∈ convexHull ℝ (s : Set (Fin (N + 1) → ℝ)) := by
    intro x hx
    rw [← hTcov] at hx
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
    exact ⟨s, hs, hxs⟩
  let H : Finset (Fin (N + 1)) → AffineSubspace ℝ (Fin (N + 1) → ℝ) :=
    fun ρ => affineSpan ℝ (face ρ)
  have hHle : ∀ ρ ∈ K.faces, finrank ℝ (H ρ).direction + 1 ≤ ρ.card := fun ρ hρ =>
    finrank_direction_affineSpan_face_le (K.nonempty_of_mem ρ hρ)
  have hHdim : ∀ ρ ∈ K.faces, finrank ℝ (H ρ).direction + 2 ≤ d := fun ρ hρ => by
    have h1 := hHle ρ hρ
    have h2 := hK ρ hρ
    omega
  have hmemH : ∀ x, x ∈ Simplex N → x ∈ H (supp x) := fun x hx =>
    subset_affineSpan ℝ _ (mem_face_supp hx)
  -- the bad set: images of low-dimensional pieces, of disagreement loci, and of double points
  let π₀ : (Fin 2 → Fin (N + 1) → ℝ) →ᵃ[ℝ] (Fin (N + 1) → ℝ) :=
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin (N + 1) → ℝ) 0).toAffineMap
  let B₁ : Set (Fin d → ℝ) := ⋃ s ∈ (T : Set (Finset (Fin (N + 1) → ℝ))),
    ⋃ ρ ∈ {ρ : Finset (Fin (N + 1)) |
      (finrank ℝ ((H ρ).map (A s)).direction : ℤ) ≤ (d : ℤ) - 3},
      ((H ρ).map (A s) : Set (Fin d → ℝ))
  let B₂ : Set (Fin d → ℝ) := ⋃ s₁ ∈ (T : Set (Finset (Fin (N + 1) → ℝ))),
    ⋃ s₂ ∈ (T : Set (Finset (Fin (N + 1) → ℝ))),
    ⋃ ρ ∈ {ρ : Finset (Fin (N + 1)) | ρ ∈ K.faces ∧ ¬ ∀ z ∈ H ρ, A s₁ z = A s₂ z},
      A s₁ '' {x | x ∈ H ρ ∧ A s₁ x = A s₂ x}
  let B₃ : Set (Fin d → ℝ) := ⋃ s ∈ (T : Set (Finset (Fin (N + 1) → ℝ))),
    ⋃ σ ∈ K.faces, ⋃ τ ∈ K.faces, ((A s).comp π₀) '' coinSet g ![σ, τ]
  have hB₁ : DimLE B₁ ((d : ℤ) - 3) :=
    DimLE.biUnion T.finite_toSet fun s _ => DimLE.biUnion (Set.toFinite _)
      fun ρ hρ => dimLE_of_subset subset_rfl hρ
  have hB₂ : DimLE B₂ ((d : ℤ) - 3) := by
    refine DimLE.biUnion T.finite_toSet fun s₁ _ => DimLE.biUnion T.finite_toSet
      fun s₂ _ => DimLE.biUnion (Set.toFinite _) fun ρ hρ =>
        (dimLE_image_eqLocus _ _ _ hρ.2).mono subset_rfl ?_
    have := hHdim ρ hρ.1
    omega
  have hB₃ : DimLE B₃ ((d : ℤ) - 3) := by
    refine DimLE.biUnion T.finite_toSet fun s _ => DimLE.biUnion (Set.toFinite _)
      fun σ hσ => DimLE.biUnion (Set.toFinite _) fun τ hτ => ?_
    have hρ : ∀ j, (![σ, τ] : Fin 2 → Finset (Fin (N + 1))) j ∈ K.faces := by
      intro j
      fin_cases j
      · exact hσ
      · exact hτ
    refine ((hgs 2 _ le_rfl hρ).image ((A s).comp π₀)).mono subset_rfl ?_
    have h1 : (σ.card : ℤ) + 1 ≤ d := by exact_mod_cast hK σ hσ
    have h2 : (τ.card : ℤ) + 1 ≤ d := by exact_mod_cast hK τ hτ
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    linarith
  have hB : DimLE (B₁ ∪ B₂ ∪ B₃) ((finrank ℝ (Fin d → ℝ) : ℤ) - 3) := by
    rw [Module.finrank_fin_fun]
    exact (hB₁.union hB₂).union hB₃
  have hG2 : ∀ᶠ a in genericFilter (Fin d → ℝ), ∀ s ∈ T, ∀ ρ ∈ K.faces,
      ((coneOver a Λ ∩ (H ρ).map (A s)) \ Λ).Finite := by
    refine (Filter.eventually_all_finset T).2 fun s _ =>
      (Filter.eventually_all_finite (Set.toFinite K.faces)).2 fun ρ hρ =>
        eventually_generic_coneOver_inter_finite hΛ _ ?_
    rw [Module.finrank_fin_fun, AffineSubspace.map_direction]
    have := hHdim ρ hρ
    have := Submodule.finrank_map_le (A s).linear (H ρ).direction
    omega
  filter_upwards [eventually_generic_coneOver_inter_subset hΛ hB, hG2] with a ha1 ha2
  refine ⟨?_, ?_⟩
  · -- finiteness
    refine (Set.Finite.biUnion T.finite_toSet fun s hs =>
      Set.Finite.biUnion (Set.toFinite K.faces) fun ρ hρ => ha2 s hs ρ hρ).subset ?_
    rintro w ⟨⟨hwc, p, hp, rfl⟩, hwΛ⟩
    obtain ⟨s, hs, hps⟩ := hcov p hp
    refine mem_iUnion₂.2 ⟨s, hs, mem_iUnion₂.2 ⟨supp p, hp.2.2, ⟨hwc, ?_⟩, hwΛ⟩⟩
    exact AffineSubspace.mem_map.2 ⟨p, hmemH p ⟨hp.1, hp.2.1⟩, (hA s hs hps).symm⟩
  rintro w ⟨⟨hwc, p, hp, rfl⟩, hwΛ⟩
  have hwB : g p ∉ B₁ ∪ B₂ ∪ B₃ := fun hB => hwΛ (ha1 ⟨hwc, hB⟩)
  have hpS : p ∈ Simplex N := ⟨hp.1, hp.2.1⟩
  set ρ := supp p
  have hρK : ρ ∈ K.faces := hp.2.2
  have hpH : p ∈ H ρ := hmemH p hpS
  obtain ⟨s₀, hs₀, hps₀⟩ := hcov p hp
  -- a single preimage: otherwise `g p` is the image of a double point
  have huniq : ∀ q ∈ K.space, g q = g p → q = p := by
    intro q hq hgq
    by_contra hqp
    refine hwB (Or.inr (mem_iUnion₂.2 ⟨s₀, hs₀, mem_iUnion₂.2 ⟨ρ, hρK,
      mem_iUnion₂.2 ⟨supp q, hq.2.2, ⟨![p, q], ⟨fun j => ?_, fun i j hij => ?_, fun i j => ?_⟩,
        ?_⟩⟩⟩⟩))
    · fin_cases j
      · exact mem_face_supp hpS
      · exact mem_face_supp ⟨hq.1, hq.2.1⟩
    · fin_cases i <;> fin_cases j
      · rfl
      · exact absurd hij.symm (by simpa using hqp)
      · exact absurd hij (by simpa using hqp)
      · rfl
    · fin_cases i <;> fin_cases j <;> simp [hgq]
    · simp [π₀, hA s₀ hs₀ hps₀]
  -- the image of `H ρ` under each piece through `p` has dimension `≥ d - 2`
  have hfull : ∀ s ∈ T, p ∈ convexHull ℝ (s : Set (Fin (N + 1) → ℝ)) →
      (d : ℤ) - 3 < finrank ℝ ((H ρ).map (A s)).direction := by
    intro s hs hps
    by_contra hle
    push Not at hle
    exact hwB (Or.inl (Or.inl (mem_iUnion₂.2 ⟨s, hs, mem_iUnion₂.2 ⟨ρ, hle,
      AffineSubspace.mem_map.2 ⟨p, hpH, (hA s hs hps).symm⟩⟩⟩)))
  have hρH := hHle ρ hρK
  have hmap := Submodule.finrank_map_le (A s₀).linear (H ρ).direction
  have h₀ := hfull s₀ hs₀ hps₀
  rw [AffineSubspace.map_direction] at h₀
  have hρd : ρ.card + 1 = d := by
    have := hK ρ hρK
    omega
  have hinj : Set.InjOn (A s₀) (H ρ) := by
    refine injOn_of_finrank_le_finrank_map _ _ ?_
    rw [AffineSubspace.map_direction]
    omega
  -- all pieces through `p` agree on `H ρ`
  have hagree : ∀ s ∈ T, p ∈ convexHull ℝ (s : Set (Fin (N + 1) → ℝ)) →
      ∀ z ∈ H ρ, A s z = A s₀ z := by
    intro s hs hps
    by_contra hne
    refine hwB (Or.inl (Or.inr (mem_iUnion₂.2 ⟨s, hs, mem_iUnion₂.2 ⟨s₀, hs₀,
      mem_iUnion₂.2 ⟨ρ, ⟨hρK, hne⟩, p, ⟨hpH, ?_⟩, (hA s hs hps).symm⟩⟩⟩)))
    rw [← hA s hs hps, ← hA s₀ hs₀ hps₀]
  -- near `p`, `|K|` lies in `H ρ`, where `g = A s₀`
  obtain ⟨ε₀, hε₀, hnear⟩ := Metric.eventually_nhds_iff.1
    ((eventually_mem_face_supp hK hp hρd).and (eventually_mem_convexHull_imp T p))
  have hloc : ∀ x ∈ K.space, dist x p < ε₀ → x ∈ H ρ ∧ g x = A s₀ x := by
    intro x hx hdist
    obtain ⟨hxρ, hxT⟩ := hnear hdist
    have hxH : x ∈ H ρ := subset_affineSpan ℝ _ (hxρ hx)
    obtain ⟨s, hs, hxs⟩ := hcov x hx
    exact ⟨hxH, by rw [hA s hs hxs, hagree s hs (hxT s hs hxs) x hxH]⟩
  refine ⟨p, hp, rfl, ⟨ρ, hρK, hρd, hpS, rfl⟩, huniq, ?_⟩
  refine exists_forall_unique_preimage K.isCompact_space hcont hp huniq hε₀ ?_
  intro x hx hxd y hy hyd hxy
  obtain ⟨hxH, hgx⟩ := hloc x hx hxd
  obtain ⟨hyH, hgy⟩ := hloc y hy hyd
  exact hinj hxH hyH (by rw [← hgx, ← hgy, hxy])

end AdmissiblePrescribable
