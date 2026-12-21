module

public import TopComb.Unknot.SublevelBall
public import TopComb.Unknot.LinkPair
public import TopComb.Unknot.Pair
public import TopComb.Unknot.ConeSetCollapse
public import TopComb.PL.StrongGP
public import TopComb.PLMfd.ConeGauge

@[expose] public section

/-!
# Signed cuts of a triangulated PL sphere or ball (Lemma 1 of the single-ball proof)

Let `M` be a triangulated PL `m`-sphere or `m`-ball, `C ⊆ M` an embedded cone (`IsPLCone`) of
dimension `< m` and `A` a subpolyhedron of its base, with `C` and `A` full subcomplexes
(`IsFullSub`). The **signed function** of `(C, A)` (`IsSignedFn`) is affine on the simplices, with
value `1` at the vertices in `C \ A`, `0` at those in `A` and `-1` at the others. Lemma 1 of the
single-ball proof of Step B of the Haefliger–Weber theorem says that `N = {h ≥ 0}` is a PL `m`-ball
with boundary `{h = 0}`, containing `C \ A` in its interior; for a ball `M` with `C ∩ ∂M ⊆ A`,
moreover `N ∩ ∂M = C ∩ ∂M`. `SignedCutSphereStmt m` and `SignedCutBallStmt` state it, with the
boundary sphere `{h = 0}` in the form `IsSublevelBall m M (-h) 0`.

This file has the definitions, the two statements and the facts that hold simplex by simplex:
* `IsSignedFn.pos_of_mem`: `h > 0` on `C \ A`;
* `IsSignedFn.inter_nonneg`: a subcomplex `Y` with `Y ∩ C ⊆ A` meets `{h ≥ 0}` exactly in `Y ∩ C`;
* `IsSignedFn.restrict`: the restriction to a subcomplex `P ⊇ A` is the signed function of
  `(C ∩ P, A)`, with `C ∩ P` and `A` full there;
* `IsSignedFn.eq_one_iff`: without zero vertices, `h = 1` exactly on `C`;
* `IsPLCone.exists_collapses`: an embedded cone collapses onto a point.
-/

noncomputable section

open Set Finset Geometry

namespace TopComb

/-! ### Embedded cones -/

section Cone

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- `(C, B)` is an **embedded cone** with base `B ⊆ C`: PL homeomorphic, as a pair, to a straight
injective cone `u * B'` with its base. A point is the cone on `∅`. -/
def IsPLCone (C B : Set E) : Prop :=
  B ⊆ C ∧ ∃ (s : ℕ) (u : Fin s → ℝ) (B' : Set (Fin s → ℝ)), IsCompactPolyhedron B' ∧ u ∉ B' ∧
    IsConeInjective u B' ∧ PairPLHomeomorphic (insert u (coneSet u B')) B' C B

theorem IsPLCone.subset {C B : Set E} (h : IsPLCone C B) : B ⊆ C := h.1

theorem IsPLCone.nonempty {C B : Set E} (h : IsPLCone C B) : C.Nonempty := by
  obtain ⟨-, s, u, B', -, -, -, e, -⟩ := h
  exact ⟨_, (e.toHomeomorph ⟨u, mem_insert u _⟩).2⟩

/-- Embedded cones are carried along PL homeomorphisms of pairs. -/
theorem IsPLCone.of_pairPLHomeomorphic {C B : Set E} {C' B' : Set F} (h : IsPLCone C B)
    (hBC : B' ⊆ C') (h' : PairPLHomeomorphic C B C' B') : IsPLCone C' B' := by
  obtain ⟨-, s, u, B₀, hB₀, hu, hi, he⟩ := h
  exact ⟨hBC, s, u, B₀, hB₀, hu, hi, he.trans h'⟩

/-- **An embedded cone collapses onto a point.** -/
theorem IsPLCone.exists_collapses [FiniteDimensional ℝ E] {C B : Set E} (h : IsPLCone C B) :
    ∃ x₀ ∈ C, Collapses C {x₀} := by
  obtain ⟨-, s, u, B', hB', -, hi, e, -⟩ := h
  obtain ⟨f, -, hf, -, hfe, -⟩ := e.exists_maps
  have himage : f '' insert u (coneSet u B') = C := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hfe ⟨x, hx⟩]
      exact (e.toHomeomorph ⟨x, hx⟩).2
    · intro hy
      refine ⟨_, (e.toHomeomorph.symm ⟨y, hy⟩).2, ?_⟩
      rw [hfe ⟨_, (e.toHomeomorph.symm ⟨y, hy⟩).2⟩]
      simp
  have hinj : InjOn f (insert u (coneSet u B')) := fun x hx x' hx' hxx' => by
    rw [hfe ⟨x, hx⟩, hfe ⟨x', hx'⟩] at hxx'
    exact congrArg Subtype.val (e.toHomeomorph.injective (Subtype.ext hxx'))
  have hfu : f u ∈ C := himage ▸ mem_image_of_mem f (mem_insert u _)
  rcases B'.eq_empty_or_nonempty with hB0 | hBne
  · have hC : C = {f u} := by
      rw [← himage, hB0]
      ext y
      simp [coneSet]
    exact ⟨f u, hfu, hC ▸ Collapses.refl _⟩
  · have hins : insert u (coneSet u B') = coneSet u B' := by
      obtain ⟨y, hy⟩ := hBne
      exact insert_eq_of_mem ⟨y, hy, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    rw [hins] at himage hinj hf
    have hcol := collapses_image_coneSet hB' hBne hi
      (hf.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional
        (isCompactPolyhedron_coneSet hB').isCompact) hinj
    rw [himage] at hcol
    exact ⟨f u, hfu, hcol⟩

end Cone

/-! ### Full subcomplexes and signed functions -/

variable {s : ℕ}

/-- `X` is a **full subcomplex** of `T`: it is triangulated by a full subcomplex of `T`. -/
def IsFullSub (X : Set (Fin s → ℝ)) (T : SimplicialComplex ℝ (Fin s → ℝ)) : Prop :=
  ∃ J, Triangulates J X ∧ IsFullIn J T

open Classical in
/-- The **signed function** of `(C, A)` on `T`: affine on every simplex, `1` at the vertices in
`C \ A`, `0` at the vertices in `A` and `-1` at the others. -/
def IsSignedFn (T : SimplicialComplex ℝ (Fin s → ℝ)) (C A : Set (Fin s → ℝ))
    (h : (Fin s → ℝ) → ℝ) : Prop :=
  (∀ t ∈ T.faces, ∃ g : (Fin s → ℝ) →ᵃ[ℝ] ℝ, EqOn h g (convexHull ℝ (t : Set (Fin s → ℝ)))) ∧
  ∀ v ∈ T.vertices, h v = if v ∈ A then 0 else if v ∈ C then 1 else -1

/-- **Lemma 1 for spheres.** For a triangulated PL `m`-sphere `M`, an embedded cone `C ⊆ M` of
dimension `< m`, `A` in its base, both full, the signed function `h` has `{h ≥ 0}` a PL `m`-ball
with boundary `{h = 0}`, and `h > 0` on `C \ A`. -/
def SignedCutSphereStmt (m : ℕ) : Prop :=
  ∀ (s : ℕ) (M C B A : Set (Fin s → ℝ)) (T : SimplicialComplex ℝ (Fin s → ℝ))
    (h : (Fin s → ℝ) → ℝ),
    IsPLSphere m M → Triangulates T M → IsPLCone C B → C ⊆ M → DimLE C ((m : ℤ) - 1) →
    A ⊆ B → IsFullSub C T → IsFullSub A T → IsSignedFn T C A h →
    IsSublevelBall m M (fun x => -h x) 0 ∧ C \ A ⊆ {x | 0 < h x}

/-- **Lemma 1 for balls.** As `SignedCutSphereStmt`, for a triangulated PL `m`-ball `M` whose
boundary is a subcomplex and with `C ∩ ∂M ⊆ A`; moreover `{h ≥ 0}` meets `∂M` exactly in
`C ∩ ∂M`. -/
def SignedCutBallStmt : Prop :=
  ∀ (m s : ℕ) (M C B A : Set (Fin s → ℝ)) (T : SimplicialComplex ℝ (Fin s → ℝ))
    (h : (Fin s → ℝ) → ℝ),
    IsPLBallE m M → Triangulates T M → (∃ J ≤ T, Triangulates J (plBoundary m M)) →
    IsPLCone C B → C ⊆ M → DimLE C ((m : ℤ) - 1) →
    A ⊆ B → IsFullSub C T → IsFullSub A T → C ∩ plBoundary m M ⊆ A → IsSignedFn T C A h →
    IsSublevelBall m M (fun x => -h x) 0 ∧ C \ A ⊆ {x | 0 < h x} ∧
      {x ∈ M | 0 ≤ h x} ∩ plBoundary m M = C ∩ plBoundary m M

variable {T : SimplicialComplex ℝ (Fin s → ℝ)} {X C A : Set (Fin s → ℝ)}
  {h : (Fin s → ℝ) → ℝ} {σ : Finset (Fin s → ℝ)} {x : Fin s → ℝ}

/-! #### Full subcomplexes -/

theorem IsFullSub.subset_space (hX : IsFullSub X T) : X ⊆ T.space := by
  obtain ⟨J, hJ, hJT⟩ := hX
  rw [← hJ.2]
  exact SimplicialComplex.space_mono hJT.1

/-- A face of a simplex of `T` with all vertices in a full subcomplex `X` lies in `X`. -/
theorem IsFullSub.convexHull_subset (hX : IsFullSub X T) (hσ : σ ∈ T.faces)
    {τ : Finset (Fin s → ℝ)} (hτσ : τ ⊆ σ) (hτX : ∀ v ∈ τ, v ∈ X) :
    convexHull ℝ (τ : Set (Fin s → ℝ)) ⊆ X := by
  obtain ⟨J, hJ, hJT⟩ := hX
  rcases τ.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · simp
  have hvX : v ∈ J.space := hJ.2 ▸ hτX v hv
  obtain ⟨ρ, hρJ, -, -, hρ⟩ := hJT.2 σ hσ v (subset_convexHull ℝ _ (hτσ hv)) hvX
  have hτρ : τ ⊆ ρ := fun w hw => hρ w (hτσ hw) (hJ.2 ▸ hτX w hw)
  rw [← hJ.2]
  exact (convexHull_mono (by exact_mod_cast hτρ)).trans (J.convexHull_subset_space hρJ)

/-- A point of a simplex of `T` in a full subcomplex `X` lies in the face spanned by the vertices
of the simplex in `X`. -/
theorem IsFullSub.exists_face (hX : IsFullSub X T) (hσ : σ ∈ T.faces)
    (hx : x ∈ convexHull ℝ (σ : Set (Fin s → ℝ))) (hxX : x ∈ X) :
    ∃ τ ⊆ σ, (∀ v ∈ τ, v ∈ X) ∧ x ∈ convexHull ℝ (τ : Set (Fin s → ℝ)) := by
  obtain ⟨J, hJ, hJT⟩ := hX
  obtain ⟨ρ, hρJ, hρσ, hxρ, -⟩ := hJT.2 σ hσ x hx (hJ.2 ▸ hxX)
  exact ⟨ρ, hρσ, fun v hv => hJ.2 ▸ J.subset_space hρJ hv, hxρ⟩

/-- **Restriction of a full subcomplex** to a subcomplex `P`. -/
theorem IsFullSub.restrict (hX : IsFullSub X T) {P : Set (Fin s → ℝ)}
    {TP : SimplicialComplex ℝ (Fin s → ℝ)} (hTP : TP ≤ T) (hTPP : Triangulates TP P) :
    IsFullSub (X ∩ P) TP := by
  let J : SimplicialComplex ℝ (Fin s → ℝ) := TP.restrict X
  have hJf : ∀ t ∈ J.faces, t ∈ TP.faces ∧ (t : Set (Fin s → ℝ)) ⊆ X := fun t ht =>
    SimplicialComplex.mem_restrict_faces.1 ht
  have hspace : J.space = X ∩ P := by
    ext y
    constructor
    · intro hy
      obtain ⟨t, ht, hyt⟩ := SimplicialComplex.mem_space_iff.1 hy
      obtain ⟨htP, htX⟩ := hJf t ht
      exact ⟨hX.convexHull_subset (hTP htP) subset_rfl htX hyt,
        hTPP.2 ▸ TP.convexHull_subset_space htP hyt⟩
    · rintro ⟨hyX, hyP⟩
      obtain ⟨σ, hσ, hyσ⟩ := SimplicialComplex.mem_space_iff.1 (hTPP.2 ▸ hyP)
      obtain ⟨τ, hτσ, hτX, hyτ⟩ := hX.exists_face (hTP hσ) hyσ hyX
      have hτne : τ.Nonempty := by
        rcases τ.eq_empty_or_nonempty with rfl | hne
        · simp at hyτ
        · exact hne
      exact SimplicialComplex.mem_space_iff.2 ⟨τ, SimplicialComplex.mem_restrict_faces.2
        ⟨TP.down_closed hσ hτσ hτne, hτX⟩, hyτ⟩
  refine ⟨J, ⟨hTPP.1.subset fun t ht => (hJf t ht).1, hspace⟩,
    fun t ht => (hJf t ht).1, fun σ hσ y hyσ hyJ => ?_⟩
  rw [hspace] at hyJ
  obtain ⟨J₀, hJ₀, hJ₀T⟩ := hX
  obtain ⟨ρ, hρJ, hρσ, hyρ, hρ⟩ := hJ₀T.2 σ (hTP hσ) y hyσ (hJ₀.2 ▸ hyJ.1)
  have hρX : (ρ : Set (Fin s → ℝ)) ⊆ X := fun v hv => hJ₀.2 ▸ J₀.subset_space hρJ hv
  refine ⟨ρ, SimplicialComplex.mem_restrict_faces.2
    ⟨TP.down_closed hσ hρσ (J₀.nonempty_of_mem_faces hρJ), hρX⟩, hρσ, hyρ, fun v hv hvJ => ?_⟩
  rw [hspace] at hvJ
  exact hρ v hv (hJ₀.2 ▸ hvJ.1)

/-! #### Values of a signed function -/

/-- A vertex of a simplex of `T` is a vertex of `T`. -/
theorem mem_vertices_of_mem_face (hσ : σ ∈ T.faces) {v : Fin s → ℝ} (hv : v ∈ σ) :
    v ∈ T.vertices :=
  T.down_closed hσ (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)

/-- **Barycentric form of `h`**: on a simplex, `h` is the weighted sum of its vertex values. -/
theorem IsSignedFn.exists_weights (hh : IsSignedFn T C A h) (hσ : σ ∈ T.faces)
    (hx : x ∈ convexHull ℝ (σ : Set (Fin s → ℝ))) :
    ∃ w : (Fin s → ℝ) → ℝ, (∀ v ∈ σ, 0 ≤ w v) ∧ ∑ v ∈ σ, w v = 1 ∧
      ∑ v ∈ σ, w v • v = x ∧ h x = ∑ v ∈ σ, w v * h v := by
  obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.1 hx
  obtain ⟨g, hg⟩ := hh.1 σ hσ
  refine ⟨w, hw0, hw1, hwx, ?_⟩
  rw [hg hx, ← hwx]
  have hsum : ∑ v ∈ σ, w v • v = σ.affineCombination ℝ id w := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1]
    rfl
  rw [hsum, Finset.map_affineCombination _ _ _ hw1,
    Finset.affineCombination_eq_linear_combination _ _ _ hw1]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [Function.comp_apply, id, smul_eq_mul, mul_comm, ← hg (subset_convexHull ℝ _ hv)]
  ring

/-- Weights vanishing off the vertices with a property `p` put the point in the face spanned by
those vertices. -/
theorem exists_face_of_weights {p : (Fin s → ℝ) → Prop} {w : (Fin s → ℝ) → ℝ}
    (hw0 : ∀ v ∈ σ, 0 ≤ w v) (hw1 : ∑ v ∈ σ, w v = 1) (hwx : ∑ v ∈ σ, w v • v = x)
    (hp : ∀ v ∈ σ, ¬ p v → w v = 0) :
    ∃ τ ⊆ σ, (∀ v ∈ τ, p v) ∧ x ∈ convexHull ℝ (τ : Set (Fin s → ℝ)) := by
  classical
  refine ⟨σ.filter p, Finset.filter_subset _ _, fun v hv => (Finset.mem_filter.1 hv).2,
    Finset.mem_convexHull'.2 ⟨w, fun v hv => hw0 v (Finset.mem_filter.1 hv).1, ?_, ?_⟩⟩
  · rw [Finset.sum_filter_of_ne fun v hv hne => by_contra fun hpv => hne (hp v hv hpv)]
    exact hw1
  · rw [Finset.sum_filter_of_ne fun v hv hne => by_contra fun hpv => hne (by
      rw [hp v hv hpv, zero_smul])]
    exact hwx

open Classical in
theorem IsSignedFn.apply_vertex (hh : IsSignedFn T C A h) {v : Fin s → ℝ} (hv : v ∈ T.vertices) :
    h v = if v ∈ A then 0 else if v ∈ C then 1 else -1 := by
  classical
  rw [hh.2 v hv]

theorem IsSignedFn.apply_vertex_cases (hh : IsSignedFn T C A h) {v : Fin s → ℝ}
    (hv : v ∈ T.vertices) :
    (v ∈ A ∧ h v = 0) ∨ (v ∉ A ∧ v ∈ C ∧ h v = 1) ∨ (v ∉ A ∧ v ∉ C ∧ h v = -1) := by
  classical
  rw [hh.apply_vertex hv]
  by_cases hA : v ∈ A
  · simp [hA]
  · by_cases hC : v ∈ C <;> simp [hA, hC]

/-- `-1 ≤ h ≤ 1` on `|T|`. -/
theorem IsSignedFn.mem_Icc (hh : IsSignedFn T C A h) (hx : x ∈ T.space) : h x ∈ Set.Icc (-1) 1 := by
  obtain ⟨σ, hσ, hxσ⟩ := SimplicialComplex.mem_space_iff.1 hx
  obtain ⟨w, hw0, hw1, -, hhx⟩ := hh.exists_weights hσ hxσ
  have hb : ∀ v ∈ σ, h v ∈ Set.Icc (-1 : ℝ) 1 := fun v hv => by
    rcases hh.apply_vertex_cases (mem_vertices_of_mem_face hσ hv) with
      ⟨-, h0⟩ | ⟨-, -, h0⟩ | ⟨-, -, h0⟩ <;> rw [h0] <;> norm_num
  rw [hhx]
  constructor
  · calc (-1 : ℝ) = ∑ v ∈ σ, w v * (-1) := by rw [← Finset.sum_mul, hw1]; ring
      _ ≤ _ := Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hb v hv).1 (hw0 v hv)
  · calc _ ≤ ∑ v ∈ σ, w v * 1 := Finset.sum_le_sum fun v hv =>
          mul_le_mul_of_nonneg_left (hb v hv).2 (hw0 v hv)
      _ = 1 := by rw [← Finset.sum_mul, hw1, one_mul]

/-- `h = 0` on `A`. -/
theorem IsSignedFn.eq_zero_of_mem (hh : IsSignedFn T C A h) (hA : IsFullSub A T) (hx : x ∈ A) :
    h x = 0 := by
  obtain ⟨σ, hσ, hxσ⟩ := SimplicialComplex.mem_space_iff.1 (hA.subset_space hx)
  obtain ⟨τ, hτσ, hτA, hxτ⟩ := hA.exists_face hσ hxσ hx
  have hτ : τ ∈ T.faces := T.down_closed hσ hτσ (by
    rcases τ.eq_empty_or_nonempty with rfl | hne
    · simp at hxτ
    · exact hne)
  obtain ⟨w, -, -, -, hhx⟩ := hh.exists_weights hτ hxτ
  rw [hhx]
  refine Finset.sum_eq_zero fun v hv => ?_
  rcases hh.apply_vertex_cases (mem_vertices_of_mem_face hτ hv) with
    ⟨-, h0⟩ | ⟨hvA, -⟩ | ⟨hvA, -⟩
  · rw [h0, mul_zero]
  all_goals exact absurd (hτA v hv) hvA

/-- **`h > 0` on `C \ A`.** -/
theorem IsSignedFn.pos_of_mem (hh : IsSignedFn T C A h) (hC : IsFullSub C T) (hA : IsFullSub A T)
    (hx : x ∈ C) (hxA : x ∉ A) : 0 < h x := by
  obtain ⟨σ, hσ, hxσ⟩ := SimplicialComplex.mem_space_iff.1 (hC.subset_space hx)
  obtain ⟨τ, hτσ, hτC, hxτ⟩ := hC.exists_face hσ hxσ hx
  have hτ : τ ∈ T.faces := T.down_closed hσ hτσ (by
    rcases τ.eq_empty_or_nonempty with rfl | hne
    · simp at hxτ
    · exact hne)
  obtain ⟨w, hw0, hw1, hwx, hhx⟩ := hh.exists_weights hτ hxτ
  have hval : ∀ v ∈ τ, (v ∈ A ∧ h v = 0) ∨ (v ∉ A ∧ h v = 1) := fun v hv => by
    rcases hh.apply_vertex_cases (mem_vertices_of_mem_face hτ hv) with
      h0 | ⟨hvA, -, h1⟩ | ⟨-, hvC, -⟩
    · exact Or.inl h0
    · exact Or.inr ⟨hvA, h1⟩
    · exact absurd (hτC v hv) hvC
  have hterm : ∀ v ∈ τ, 0 ≤ w v * h v := fun v hv => by
    rcases hval v hv with ⟨-, h0⟩ | ⟨-, h1⟩ <;> rw [‹h v = _›] <;> nlinarith [hw0 v hv]
  rw [hhx]
  refine lt_of_le_of_ne (Finset.sum_nonneg hterm) fun h0 => hxA ?_
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 h0.symm
  obtain ⟨ρ, hρτ, hρA, hxρ⟩ := exists_face_of_weights (p := (· ∈ A)) hw0 hw1 hwx
    fun v hv hvA => by
      rcases hval v hv with ⟨h', -⟩ | ⟨-, h1⟩
      · exact absurd h' hvA
      · simpa [h1] using hz v hv
  exact hA.convexHull_subset hτ hρτ hρA hxρ

/-- `h ≥ 0` on `C`. -/
theorem IsSignedFn.nonneg_of_mem (hh : IsSignedFn T C A h) (hC : IsFullSub C T)
    (hA : IsFullSub A T) (hx : x ∈ C) : 0 ≤ h x := by
  by_cases hxA : x ∈ A
  · exact (hh.eq_zero_of_mem hA hxA).ge
  · exact (hh.pos_of_mem hC hA hx hxA).le

/-- For `A ⊆ C`, a point of a simplex without vertices in `C \ A` and with `h ≥ 0` lies in
`C`. -/
theorem IsSignedFn.mem_of_nonneg (hh : IsSignedFn T C A h) (hC : IsFullSub C T) (hAC : A ⊆ C)
    (hσ : σ ∈ T.faces) (hσC : ∀ v ∈ σ, v ∈ C → v ∈ A)
    (hx : x ∈ convexHull ℝ (σ : Set (Fin s → ℝ))) (h0 : 0 ≤ h x) : x ∈ C := by
  obtain ⟨w, hw0, hw1, hwx, hhx⟩ := hh.exists_weights hσ hx
  have hval : ∀ v ∈ σ, (v ∈ C ∧ h v = 0) ∨ (v ∉ C ∧ h v = -1) := fun v hv => by
    rcases hh.apply_vertex_cases (mem_vertices_of_mem_face hσ hv) with
      ⟨hvA, h0⟩ | ⟨hvA, hvC, -⟩ | ⟨-, hvC, h1⟩
    · exact Or.inl ⟨hAC hvA, h0⟩
    · exact absurd (hσC v hv hvC) hvA
    · exact Or.inr ⟨hvC, h1⟩
  have hterm : ∀ v ∈ σ, w v * h v ≤ 0 := fun v hv => by
    rcases hval v hv with ⟨-, h'⟩ | ⟨-, h'⟩ <;> rw [h'] <;> nlinarith [hw0 v hv]
  have hle : ∑ v ∈ σ, w v * h v ≤ 0 := Finset.sum_nonpos hterm
  have hz : ∀ v ∈ σ, w v * h v = 0 := by
    have h' : ∑ v ∈ σ, -(w v * h v) = 0 := by
      rw [Finset.sum_neg_distrib]; linarith
    intro v hv
    have := (Finset.sum_eq_zero_iff_of_nonneg fun v hv => neg_nonneg.2 (hterm v hv)).1 h' v hv
    linarith
  obtain ⟨ρ, hρσ, hρC, hxρ⟩ := exists_face_of_weights (p := (· ∈ C)) hw0 hw1 hwx
    fun v hv hvC => by
      rcases hval v hv with ⟨h', -⟩ | ⟨-, h1⟩
      · exact absurd h' hvC
      · simpa [h1] using hz v hv
  exact hC.convexHull_subset hσ hρσ hρC hxρ

/-- **The intersection with a subcomplex** (the assertion on `Y` of Lemma 1): for `A ⊆ C`, a
subcomplex `Y` of `T` with `Y ∩ C ⊆ A` meets `{h ≥ 0}` exactly in `Y ∩ C`. -/
theorem IsSignedFn.inter_nonneg (hh : IsSignedFn T C A h) (hC : IsFullSub C T)
    (hA : IsFullSub A T) (hAC : A ⊆ C) {Y : Set (Fin s → ℝ)} (hY : ∃ J ≤ T, Triangulates J Y)
    (hYC : Y ∩ C ⊆ A) : {x ∈ T.space | 0 ≤ h x} ∩ Y = Y ∩ C := by
  obtain ⟨J, hJT, hJ⟩ := hY
  ext x
  constructor
  · rintro ⟨⟨-, h0⟩, hxY⟩
    obtain ⟨σ, hσ, hxσ⟩ := SimplicialComplex.mem_space_iff.1 (hJ.2 ▸ hxY)
    refine ⟨hxY, hh.mem_of_nonneg hC hAC (hJT hσ) (fun v hv hvC => hYC ⟨?_, hvC⟩) hxσ h0⟩
    exact hJ.2 ▸ J.subset_space hσ hv
  · rintro ⟨hxY, hxC⟩
    exact ⟨⟨hC.subset_space hxC, (hh.eq_zero_of_mem hA (hYC ⟨hxY, hxC⟩)).ge⟩, hxY⟩

/-- **Restriction** (simultaneous use of Lemma 1): on a subcomplex `P ⊇ A`, the restriction of
the signed function of `(C, A)` is the signed function of `(C ∩ P, A)`, with `C ∩ P` and `A` full
in the restricted triangulation. -/
theorem IsSignedFn.restrict (hh : IsSignedFn T C A h) {P : Set (Fin s → ℝ)}
    {TP : SimplicialComplex ℝ (Fin s → ℝ)} (hTP : TP ≤ T) (hTPP : Triangulates TP P)
    (hAP : A ⊆ P) :
    IsSignedFn TP (C ∩ P) A h ∧ (IsFullSub C T → IsFullSub (C ∩ P) TP) ∧
      (IsFullSub A T → IsFullSub A TP) := by
  classical
  refine ⟨⟨fun t ht => hh.1 t (hTP ht), fun v hv => ?_⟩, fun hC => hC.restrict hTP hTPP,
    fun hA' => inter_eq_left.2 hAP ▸ hA'.restrict hTP hTPP⟩
  have hvP : v ∈ P := hTPP.2 ▸ TP.vertices_subset_space hv
  rw [hh.2 v (hTP hv)]
  by_cases hvC : v ∈ C <;> simp [hvC, hvP]

/-- **Without zero vertices, `h = 1` exactly on `C`.** -/
theorem IsSignedFn.eq_one_iff (hh : IsSignedFn T C A h) (hC : IsFullSub C T)
    (hnz : ∀ v ∈ T.vertices, v ∉ A) (hx : x ∈ T.space) : h x = 1 ↔ x ∈ C := by
  obtain ⟨σ, hσ, hxσ⟩ := SimplicialComplex.mem_space_iff.1 hx
  have hval : ∀ v ∈ σ, (v ∈ C ∧ h v = 1) ∨ (v ∉ C ∧ h v = -1) := fun v hv => by
    have hvT := mem_vertices_of_mem_face hσ hv
    rcases hh.apply_vertex_cases hvT with ⟨hvA, -⟩ | ⟨-, hvC, h1⟩ | ⟨-, hvC, h1⟩
    · exact absurd hvA (hnz v hvT)
    · exact Or.inl ⟨hvC, h1⟩
    · exact Or.inr ⟨hvC, h1⟩
  constructor
  · intro h1
    obtain ⟨w, hw0, hw1, hwx, hhx⟩ := hh.exists_weights hσ hxσ
    have hterm : ∀ v ∈ σ, 0 ≤ w v * (1 - h v) := fun v hv => by
      rcases hval v hv with ⟨-, h'⟩ | ⟨-, h'⟩ <;> rw [h'] <;> nlinarith [hw0 v hv]
    have hsum : ∑ v ∈ σ, w v * (1 - h v) = 0 := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hw1, ← hhx, h1, sub_self]
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 hsum
    obtain ⟨ρ, hρσ, hρC, hxρ⟩ := exists_face_of_weights (p := (· ∈ C)) hw0 hw1 hwx
      fun v hv hvC => by
        rcases hval v hv with ⟨h', -⟩ | ⟨-, h'⟩
        · exact absurd h' hvC
        · have := hz v hv
          rw [h'] at this
          linarith
    exact hC.convexHull_subset hσ hρσ hρC hxρ
  · intro hxC
    obtain ⟨τ, hτσ, hτC, hxτ⟩ := hC.exists_face hσ hxσ hxC
    have hτ : τ ∈ T.faces := T.down_closed hσ hτσ (by
      rcases τ.eq_empty_or_nonempty with rfl | hne
      · simp at hxτ
      · exact hne)
    obtain ⟨w, -, hw1, -, hhx⟩ := hh.exists_weights hτ hxτ
    rw [hhx, ← hw1]
    refine Finset.sum_congr rfl fun v hv => ?_
    rcases hval v (hτσ hv) with ⟨-, h'⟩ | ⟨hvC, -⟩
    · rw [h', mul_one]
    · exact absurd (hτC v hv) hvC

end TopComb
