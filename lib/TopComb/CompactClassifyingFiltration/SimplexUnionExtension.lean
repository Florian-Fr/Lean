module

public import TopComb.CompactClassifyingFiltration.NullSpheres
public import TopComb.EquivariantRetracts.StrataExtension.PolyhedronBundles

/-!
# Extension of maps over simplicial complexes and their cones

The polyhedron `|S| = TopComb.simplexUnion S` of a finite simplicial complex `S` is the union of the
simplices `σ ∈ S`, in barycentric coordinates.

* `exists_homeomorph_simplexFace`: a simplex with `k + 1` vertices is homeomorphic to the cube
  `Dᵏ`, and the homeomorphism takes the boundary to the boundary.
* `exists_extension_simplexUnion`: a map on the polyhedron of a subcomplex `T` extends to `|S|` if
  it can be extended simplex by simplex.
* `exists_finite_obstruction_nullhomotopic`: let the simplices of `S` have at most `n` vertices and
  let the maps of the boundaries of the cubes of dimension less than `n` to `Z` be null-homotopic.
  For a map `r : |S| → Z` there are finitely many maps `ψ_j : S^{n-1} → Z` such that `i ∘ r` is
  null-homotopic for each map `i : Z → X` for which all `i ∘ ψ_j` are null-homotopic.
* `nullhomotopic_of_spheresNull`: a map from `|S|` to a space in which all maps of spheres are
  null-homotopic is null-homotopic.
-/

@[expose] public section

noncomputable section

open Set Topology Metric

local notation "I" => unitInterval

namespace TopComb

section Face

variable {ι : Type*}

/-- The boundary of the simplex with vertex set `τ`. -/
def simplexFaceBoundary (τ : Finset ι) : Set (ι → ℝ) := {w ∈ simplexFace τ | ∃ i ∈ τ, w i = 0}

/-- **A simplex with `k + 1` vertices is homeomorphic to the cube `Dᵏ`**, and the boundary
corresponds to the boundary. -/
theorem exists_homeomorph_simplexFace {k : ℕ} {τ : Finset ι} (hτ : τ.card = k + 1) :
    ∃ e : simplexFace τ ≃ₜ CubeDisk k,
      ∀ w, ‖(e w : Fin k → ℝ)‖ = 1 ↔ ∃ i ∈ τ, (w : ι → ℝ) i = 0 := by
  classical
  let e : Fin (k + 1) ≃ τ := (Fintype.equivFinOfCardEq (by simpa using hτ)).symm
  -- the projection onto the coordinate simplex and its inverse
  let p : (ι → ℝ) → Fin k → ℝ := fun w j ↦ w (e j.succ)
  let q : (Fin k → ℝ) → Fin (k + 1) → ℝ := fun x ↦ Fin.cons (1 - ∑ j, x j) x
  let s : (Fin k → ℝ) → ι → ℝ := fun x i ↦ if h : i ∈ τ then q x (e.symm ⟨i, h⟩) else 0
  have hq : Continuous q := continuous_pi fun m ↦ by
    refine Fin.cases ?_ (fun j ↦ ?_) m
    · change Continuous fun x : Fin k → ℝ ↦ 1 - ∑ j, x j
      fun_prop
    · change Continuous fun x : Fin k → ℝ ↦ x j
      fun_prop
  have hs : Continuous s := continuous_pi fun i ↦ by
    by_cases h : i ∈ τ
    · simpa only [s, h, dite_true, Function.comp_def] using (continuous_apply _).comp hq
    · simpa only [s, h, dite_false] using continuous_const
  have hsum : ∀ w : ι → ℝ, ∑ i ∈ τ, w i = w (e 0) + ∑ j, p w j := fun w ↦ by
    rw [← Finset.sum_coe_sort, ← e.sum_comp fun i : τ ↦ w i, Fin.sum_univ_succ]
  have hse : ∀ x m, s x (e m) = q x m := fun x m ↦ by simp [s]
  have hps : ∀ x, p (s x) = x := fun x ↦ funext fun j ↦ (hse x _).trans (Fin.cons_succ _ _ _)
  have hpmem : ∀ w ∈ simplexFace τ, p w ∈ TauCeti.coordinateSimplex (Fin k) := fun w hw ↦ by
    rw [TauCeti.mem_coordinateSimplex]
    have := hsum w
    rw [hw.2.2] at this
    exact ⟨fun j ↦ hw.1 _, by linarith [hw.1 (e 0)]⟩
  have hsp : ∀ w ∈ simplexFace τ, s (p w) = w := fun w hw ↦ funext fun i ↦ by
    by_cases h : i ∈ τ
    · obtain ⟨m, hm⟩ := e.surjective ⟨i, h⟩
      have hi : i = e m := by rw [hm]
      rw [hi, hse]
      refine Fin.cases ?_ (fun j ↦ Fin.cons_succ _ _ _) m
      have := hsum w
      rw [hw.2.2] at this
      change 1 - ∑ j, p w j = w (e 0)
      linarith
    · simp only [s, h, dite_false, hw.2.1 i h]
  have hsmem : ∀ x ∈ TauCeti.coordinateSimplex (Fin k), s x ∈ simplexFace τ := fun x hx ↦ by
    rw [TauCeti.mem_coordinateSimplex] at hx
    refine ⟨fun i ↦ ?_, fun i hi ↦ dite_eq_right_iff.2 fun h ↦ (hi h).elim, ?_⟩
    · by_cases h : i ∈ τ
      · obtain ⟨m, hm⟩ := e.surjective ⟨i, h⟩
        have hi : i = e m := by rw [hm]
        rw [hi, hse]
        refine Fin.cases ?_ (fun j ↦ ?_) m
        · change 0 ≤ 1 - ∑ j, x j
          linarith [hx.2]
        · exact (hx.1 j).trans_eq (Fin.cons_succ (α := fun _ ↦ ℝ) _ _ _).symm
      · simp only [s, h, dite_false, le_refl]
    · rw [hsum, hps, hse]
      change 1 - ∑ j, x j + ∑ j, x j = 1
      ring
  let E₁ : simplexFace τ ≃ₜ TauCeti.coordinateSimplex (Fin k) :=
    { toFun := fun w ↦ ⟨p w, hpmem w w.2⟩
      invFun := fun x ↦ ⟨s x, hsmem x x.2⟩
      left_inv := fun w ↦ Subtype.ext (hsp w w.2)
      right_inv := fun x ↦ Subtype.ext (hps x)
      continuous_toFun := by fun_prop
      continuous_invFun := (hs.comp continuous_subtype_val).subtype_mk _ }
  obtain ⟨H, hH, -, hHf⟩ := TauCeti.exists_homeomorph_coordinateSimplex (Fin k)
  obtain ⟨L, hL, hLs⟩ := exists_homeomorph_cube_ball k
  let M : (Fin k → ℝ) ≃ₜ (Fin k → ℝ) := H.trans L.symm
  have himage : ∀ {A : Set (Fin k → ℝ)} {B : Set (EuclideanSpace ℝ (Fin k))} {C : Set (Fin k → ℝ)},
      H '' A = B → L '' C = B → M '' A = C := fun {A B C} h h' ↦ by
    change (L.symm ∘ H) '' A = C
    rw [image_comp, h, ← h', ← image_comp]
    simp
  have hM : M '' TauCeti.coordinateSimplex (Fin k) = closedBall 0 1 := himage hH hL
  have hMs : M '' frontier (TauCeti.coordinateSimplex (Fin k)) = sphere 0 1 := himage hHf hLs
  refine ⟨E₁.trans ((M.image _).trans (Homeomorph.setCongr hM)), fun w ↦ ?_⟩
  change ‖M (p w)‖ = 1 ↔ _
  rw [← mem_sphere_zero_iff_norm, ← hMs, M.injective.mem_set_image,
    TauCeti.mem_frontier_coordinateSimplex, and_iff_right
      ((TauCeti.mem_coordinateSimplex _ _).1 (hpmem w w.2))]
  have hw := hsum w
  rw [w.2.2.2] at hw
  constructor
  · rintro (⟨j, hj⟩ | h)
    · exact ⟨e j.succ, (e j.succ).2, hj⟩
    · exact ⟨e 0, (e 0).2, by linarith⟩
  · rintro ⟨i, hi, hwi⟩
    obtain ⟨m, hm⟩ := e.surjective ⟨i, hi⟩
    have hi' : i = e m := by rw [hm]
    rw [hi'] at hwi
    revert hwi
    refine Fin.cases (fun hwi ↦ Or.inr ?_) (fun j hwi ↦ Or.inl ⟨j, hwi⟩) m
    linarith

/-- The map of the boundary of the cube `Dᵏ` onto the boundary of the simplex `τ` with `k + 1`
vertices. -/
def simplexBoundaryMap {k : ℕ} {τ : Finset ι} (hτ : τ.card = k + 1) :
    C(sphere (0 : Fin k → ℝ) 1, simplexFaceBoundary τ) where
  toFun y := ⟨(exists_homeomorph_simplexFace hτ).choose.symm ⟨y, sphere_subset_closedBall y.2⟩,
    Subtype.prop _, ((exists_homeomorph_simplexFace hτ).choose_spec _).1 (by
      rw [Homeomorph.apply_symm_apply]
      exact mem_sphere_zero_iff_norm.1 y.2)⟩
  continuous_toFun := by fun_prop

/-- **Extension over a simplex.** A map on the boundary of a simplex extends over the simplex if the
corresponding map of the boundary of the cube is null-homotopic. -/
theorem exists_extension_simplexFace_of_nullhomotopic {X : Type*} [TopologicalSpace X] {k : ℕ}
    {τ : Finset ι}
    (hτ : τ.card = k + 1) {g : (ι → ℝ) → X} (hg : ContinuousOn g (simplexFaceBoundary τ))
    (hnull : ((⟨(simplexFaceBoundary τ).domRestrict g, hg.domRestrict⟩ :
      C(simplexFaceBoundary τ, X)).comp (simplexBoundaryMap hτ)).Nullhomotopic) :
    ∃ h : (ι → ℝ) → X, ContinuousOn h (simplexFace τ) ∧ EqOn h g (simplexFaceBoundary τ) := by
  classical
  obtain ⟨F, hF⟩ := (ContinuousMap.nullhomotopic_iff_exists_extension_closedBall _).1 hnull
  let e := (exists_homeomorph_simplexFace hτ).choose
  have he := (exists_homeomorph_simplexFace hτ).choose_spec
  let h : (ι → ℝ) → X := fun w ↦ if hw : w ∈ simplexFace τ then F (e ⟨w, hw⟩) else g w
  have hh : ∀ w (hw : w ∈ simplexFace τ), h w = F (e ⟨w, hw⟩) := fun w hw ↦ dite_eq_left hw
  refine ⟨h, ?_, fun w hw ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (F.continuous.comp e.continuous).congr fun w ↦ (hh w w.2).symm
  · have hy : (e ⟨w, hw.1⟩ : Fin k → ℝ) ∈ sphere (0 : Fin k → ℝ) 1 :=
      mem_sphere_zero_iff_norm.2 ((he ⟨w, hw.1⟩).2 hw.2)
    rw [hh w hw.1]
    refine (hF ⟨_, hy⟩).trans ?_
    change g (e.symm (e ⟨w, hw.1⟩)) = g w
    rw [e.symm_apply_apply]

end Face

section Complex

variable {ι : Type*} [Finite ι] {X : Type*} [TopologicalSpace X]

/-- Gluing a map on a polyhedron with a map on one more simplex. -/
theorem exists_extension_insert {T : Set (Finset ι)} {σ : Finset ι} (hσ : ∀ τ ∈ T, ¬ σ ⊆ τ)
    {g h : (ι → ℝ) → X} (hg : ContinuousOn g (simplexUnion T)) (hh : ContinuousOn h (simplexFace σ))
    (hgh : EqOn h g (simplexFaceBoundary σ)) :
    ∃ g' : (ι → ℝ) → X, ContinuousOn g' (simplexUnion (insert σ T)) ∧
      EqOn g' g (simplexUnion T) := by
  classical
  let g' : (ι → ℝ) → X := fun w ↦ if w ∈ simplexFace σ then h w else g w
  have h1 : EqOn g' h (simplexFace σ) := fun w hw ↦ ite_eq_left hw
  have h2 : EqOn g' g (simplexUnion T) := fun w hw ↦ by
    by_cases hw' : w ∈ simplexFace σ
    · rw [h1 hw']
      obtain ⟨τ, hτ, hwτ⟩ := mem_simplexUnion.1 hw
      obtain ⟨i, hi, hiτ⟩ := Finset.not_subset.1 (hσ τ hτ)
      exact hgh ⟨hw', i, hi, hwτ.2.1 i hiτ⟩
    · exact ite_eq_right hw'
  refine ⟨g', ?_, h2⟩
  have : simplexUnion (insert σ T) = simplexFace σ ∪ simplexUnion T := biUnion_insert _ _ _
  rw [this]
  exact (hh.congr h1).union_of_isClosed (hg.congr h2) (isClosed_simplexFace σ)
    (isClosed_simplexUnion T)

/-- **Extension over a simplicial complex.** Let `S` be a finite simplicial complex, `T` a
subcomplex and `g` a map on `|T|`. Suppose that for each simplex `σ ∈ S ∖ T` every map on the
boundary of `σ` that agrees with `g` on `|T|` extends over `σ`. Then `g` extends to `|S|`. -/
theorem exists_extension_simplexUnion {S T : Set (Finset ι)} (hTS : T ⊆ S)
    (hS : ∀ σ ∈ S, ∀ τ ⊆ σ, τ.Nonempty → τ ∈ S) (hT : ∀ σ ∈ T, ∀ τ ⊆ σ, τ.Nonempty → τ ∈ T)
    (hne : ∀ σ ∈ S, σ.Nonempty) {g : (ι → ℝ) → X} (hg : ContinuousOn g (simplexUnion T))
    (hext : ∀ σ ∈ S, σ ∉ T → ∀ g' : (ι → ℝ) → X, ContinuousOn g' (simplexFaceBoundary σ) →
      EqOn g' g (simplexUnion T) →
        ∃ h : (ι → ℝ) → X, ContinuousOn h (simplexFace σ) ∧ EqOn h g' (simplexFaceBoundary σ)) :
    ∃ h : (ι → ℝ) → X, ContinuousOn h (simplexUnion S) ∧ EqOn h g (simplexUnion T) := by
  classical
  suffices H : ∀ (N : ℕ) (T' : Set (Finset ι)), T ⊆ T' → T' ⊆ S →
      (∀ σ ∈ T', ∀ τ ⊆ σ, τ.Nonempty → τ ∈ T') → (S \ T').ncard = N → ∀ g' : (ι → ℝ) → X,
        ContinuousOn g' (simplexUnion T') → EqOn g' g (simplexUnion T) →
          ∃ h : (ι → ℝ) → X, ContinuousOn h (simplexUnion S) ∧ EqOn h g (simplexUnion T) from
    H _ T subset_rfl hTS hT rfl g hg fun _ _ ↦ rfl
  intro N
  induction N with
  | zero =>
    intro T' _ hT'S _ hN g' hg' hgg'
    have : S ⊆ T' := sdiff_eq_empty.1 ((ncard_eq_zero (toFinite _)).1 hN)
    exact ⟨g', this.antisymm hT'S ▸ hg', hgg'⟩
  | succ N ih =>
    intro T' hTT' hT'S hT' hN g' hg' hgg'
    have hne' : (S \ T').Nonempty := nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨σ, hσ, hmin⟩ := (toFinite (S \ T')).exists_minimalFor Finset.card _ hne'
    -- the proper faces of `σ` lie in `T'`
    have hbd : simplexFaceBoundary σ ⊆ simplexUnion T' := by
      rintro w ⟨hw, i, hi, hwi⟩
      have hwe := mem_simplexFace_erase hw hwi
      refine mem_simplexUnion.2 ⟨_, ?_, hwe⟩
      by_contra hcon
      have h1 := hmin (⟨hS σ hσ.1 _ (Finset.erase_subset i σ) (simplexFace_nonempty_of_mem hwe),
        hcon⟩ : σ.erase i ∈ S \ T') (Finset.card_le_card (Finset.erase_subset i σ))
      exact absurd h1 (not_le.2 (Finset.card_erase_lt_of_mem hi))
    obtain ⟨h, hh, hhg⟩ := hext σ hσ.1 (fun h ↦ hσ.2 (hTT' h)) g' (hg'.mono hbd) hgg'
    obtain ⟨g'', hg'', hgg''⟩ := exists_extension_insert (T := T') (σ := σ)
      (fun τ hτ hστ ↦ hσ.2 (hT' τ hτ σ hστ (hne σ hσ.1))) hg' hh hhg
    refine ih (insert σ T') (hTT'.trans (subset_insert _ _)) (insert_subset hσ.1 hT'S) ?_ ?_
      g'' hg'' fun w hw ↦ (hgg'' (simplexUnion_mono hTT' hw)).trans (hgg' hw)
    · rintro ρ (rfl | hρ) τ hτ hτne
      · by_contra hcon
        have hcon' : τ ≠ ρ ∧ τ ∉ T' := by simpa [mem_insert_iff] using hcon
        have h1 := hmin (⟨hS ρ hσ.1 τ hτ hτne, hcon'.2⟩ : τ ∈ S \ T') (Finset.card_le_card hτ)
        exact hcon'.1 (Finset.eq_of_subset_of_card_le hτ h1)
      · exact mem_insert_of_mem _ (hT' ρ hρ τ hτ hτne)
    · have h1 : S \ insert σ T' = (S \ T') \ {σ} := by
        ext τ
        simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or]
        tauto
      rw [h1, ncard_sdiff_singleton_of_mem hσ, hN]
      rfl

end Complex

section Cone

variable {ι : Type*}

/-- The simplices of the cone on the simplicial complex `S`: the nonempty subsets `σ` of
`ι ∪ {∞}` such that the set of the vertices of `σ` in `ι` is empty or a simplex of `S`. -/
def coneComplex (S : Set (Finset ι)) : Set (Finset (Option ι)) :=
  {τ | τ.Nonempty ∧ (Finset.eraseNone τ ∈ S ∨ Finset.eraseNone τ = ∅)}

/-- A simplex with the vertex `∞` has one vertex more than its part in `ι`. -/
theorem card_eraseNone_add_one {τ : Finset (Option ι)} (h : none ∈ τ) :
    (Finset.eraseNone τ).card + 1 = τ.card := by
  classical
  rw [← Finset.card_erase_add_one h, ← Finset.map_some_eraseNone, Finset.card_map]

/-- The faces of a simplex of the cone are simplices of the cone. -/
theorem coneComplex_face {S : Set (Finset ι)} (hS : ∀ σ ∈ S, ∀ τ ⊆ σ, τ.Nonempty → τ ∈ S)
    {τ : Finset (Option ι)} (hτ : τ ∈ coneComplex S) {ρ : Finset (Option ι)} (hρ : ρ ⊆ τ)
    (hne : ρ.Nonempty) : ρ ∈ coneComplex S := by
  classical
  refine ⟨hne, ?_⟩
  have h : Finset.eraseNone ρ ⊆ Finset.eraseNone τ := Finset.eraseNone.monotone hρ
  rcases (Finset.eraseNone ρ).eq_empty_or_nonempty with h' | h'
  · exact .inr h'
  · rcases hτ.2 with h2 | h2
    · exact .inl (hS _ h2 _ h h')
    · exact .inr (Finset.subset_empty.1 (h2 ▸ h))

/-- The point `(1 - t) w + t ∞` of the cone. -/
def conePoint (t : ℝ) (w : ι → ℝ) : Option ι → ℝ := fun o ↦ o.elim t fun i ↦ (1 - t) * w i

/-- The point `(1 - t) w + t ∞` depends continuously on `(t, w)`. -/
theorem continuous_conePoint : Continuous fun p : ℝ × (ι → ℝ) ↦ conePoint p.1 p.2 :=
  continuous_pi fun o ↦ by
    cases o with
    | none => exact continuous_fst
    | some i =>
      change Continuous fun p : ℝ × (ι → ℝ) ↦ (1 - p.1) * p.2 i
      fun_prop

/-- The points `(1 - t) w + t ∞` with `w ∈ |S|` lie in the realization of the cone. -/
theorem conePoint_mem {S : Set (Finset ι)} {w : ι → ℝ} (hw : w ∈ simplexUnion S) {t : ℝ}
    (h0 : 0 ≤ t) (h1 : t ≤ 1) : conePoint t w ∈ simplexUnion (coneComplex S) := by
  classical
  obtain ⟨σ, hσ, hw⟩ := mem_simplexUnion.1 hw
  refine mem_simplexUnion.2 ⟨Finset.insertNone σ, ⟨⟨none, Finset.none_mem_insertNone⟩, .inl ?_⟩,
    fun o ↦ ?_, fun o ho ↦ ?_, ?_⟩
  · rwa [Finset.eraseNone_insertNone]
  · cases o with
    | none => exact h0
    | some i => exact mul_nonneg (by linarith) (hw.1 i)
  · cases o with
    | none => exact (ho Finset.none_mem_insertNone).elim
    | some i =>
      change (1 - t) * w i = 0
      rw [hw.2.1 i fun h ↦ ho (Finset.some_mem_insertNone.2 h), mul_zero]
  · rw [Finset.sum_insertNone]
    change t + ∑ i ∈ σ, (1 - t) * w i = 1
    rw [← Finset.mul_sum, hw.2.2]
    ring

/-- Points of a simplex of the cone without the vertex `∞` lie in the complex. -/
theorem comp_some_mem_simplexFace {τ : Finset (Option ι)} (h : none ∉ τ) {w : Option ι → ℝ}
    (hw : w ∈ simplexFace τ) : (fun i ↦ w (some i)) ∈ simplexFace (Finset.eraseNone τ) := by
  classical
  refine ⟨fun i ↦ hw.1 _, fun i hi ↦ hw.2.1 _ fun h ↦ hi (Finset.mem_eraseNone.2 h), ?_⟩
  have h1 : (Finset.eraseNone τ).map Function.Embedding.some = τ := by
    rw [Finset.map_some_eraseNone, Finset.erase_eq_of_notMem h]
  rw [← hw.2.2]
  conv_rhs => rw [← h1]
  rw [Finset.sum_map]
  rfl

/-- **Finitely many obstructions to a null-homotopy.** Let `S` be a finite simplicial complex whose
simplices have at most `n` vertices, and let the maps of the boundaries of the cubes of dimension
less than `n` to `Z` be null-homotopic. For each map `r : |S| → Z` there are finitely many maps
`ψ_j : S^{n-1} → Z` such that for every map `i : Z → X` for which all `i ∘ ψ_j` are
null-homotopic, `i ∘ r` is null-homotopic. -/
theorem exists_finite_obstruction_nullhomotopic {ι : Type*} [Finite ι] {Z : Type*}
    [TopologicalSpace Z] {n : ℕ} {S : Set (Finset ι)}
    (hS : ∀ σ ∈ S, ∀ τ ⊆ σ, τ.Nonempty → τ ∈ S) (hcard : ∀ σ ∈ S, σ.card ≤ n)
    (hZ : ∀ k < n, SpheresNull Z k) {r : (ι → ℝ) → Z} (hr : ContinuousOn r (simplexUnion S)) :
    ∃ (J : Set (Finset (Option ι))) (ψ : J → C(sphere (0 : Fin n → ℝ) 1, Z)),
      ∀ {X : Type*} [TopologicalSpace X] (i : C(Z, X)), (∀ j, (i.comp (ψ j)).Nullhomotopic) →
        (i.comp ⟨(simplexUnion S).domRestrict r, hr.domRestrict⟩).Nullhomotopic := by
  classical
  let S₁ : Set (Finset (Option ι)) := {τ ∈ coneComplex S | none ∉ τ}
  let T : Set (Finset (Option ι)) := {τ ∈ coneComplex S | none ∈ τ → τ.card ≤ n}
  have hne : ∀ τ ∈ coneComplex S, τ.Nonempty := fun τ h ↦ h.1
  have hS₁T : S₁ ⊆ T := fun τ h ↦ ⟨h.1, fun h' ↦ (h.2 h').elim⟩
  have hTC : T ⊆ coneComplex S := fun τ h ↦ h.1
  have hS₁ : ∀ σ ∈ S₁, ∀ τ ⊆ σ, τ.Nonempty → τ ∈ S₁ := fun σ hσ τ hτ h ↦
    ⟨coneComplex_face hS hσ.1 hτ h, fun h' ↦ hσ.2 (hτ h')⟩
  have hT : ∀ σ ∈ T, ∀ τ ⊆ σ, τ.Nonempty → τ ∈ T := fun σ hσ τ hτ h ↦
    ⟨coneComplex_face hS hσ.1 hτ h, fun h' ↦ (Finset.card_le_card hτ).trans (hσ.2 (hτ h'))⟩
  -- the map on the base of the cone
  let p : (Option ι → ℝ) → ι → ℝ := fun w i ↦ w (some i)
  have hp : MapsTo p (simplexUnion S₁) (simplexUnion S) := fun w hw ↦ by
    obtain ⟨τ, hτ, hw⟩ := mem_simplexUnion.1 hw
    have hw' := comp_some_mem_simplexFace hτ.2 hw
    exact mem_simplexUnion.2 ⟨_, hτ.1.2.resolve_right
      (simplexFace_nonempty_of_mem hw').ne_empty, hw'⟩
  have hg : ContinuousOn (r ∘ p) (simplexUnion S₁) := hr.comp (by fun_prop) hp
  -- the extension over the simplices with at most `n` vertices
  obtain ⟨r₁, hr₁, hr₁g⟩ := exists_extension_simplexUnion hS₁T hT hS₁ (fun τ h ↦ hne τ h.1) hg (by
    intro σ hσ hσ' g' hg' _
    have hnσ : none ∈ σ := by
      by_contra h
      exact hσ' ⟨hσ.1, h⟩
    have h1 := card_eraseNone_add_one hnσ
    exact exists_extension_simplexFace_of_nullhomotopic h1.symm hg'
      (hZ _ (Nat.lt_of_succ_le (h1.le.trans (hσ.2 hnσ))) _))
  -- the remaining simplices
  let J : Set (Finset (Option ι)) := {τ ∈ coneComplex S | none ∈ τ ∧ τ.card = n + 1}
  have hbd : ∀ σ ∈ J, simplexFaceBoundary σ ⊆ simplexUnion T := by
    rintro σ hσ w ⟨hw, i, hi, hwi⟩
    have hwe := mem_simplexFace_erase hw hwi
    refine mem_simplexUnion.2 ⟨_, ⟨coneComplex_face hS hσ.1 (Finset.erase_subset i σ)
      (simplexFace_nonempty_of_mem hwe), fun _ ↦ ?_⟩, hwe⟩
    rw [Finset.card_erase_of_mem hi, hσ.2.2]
    rfl
  refine ⟨J, fun j ↦
    (⟨(simplexFaceBoundary j.1).domRestrict r₁, (hr₁.mono (hbd j j.2)).domRestrict⟩ :
    C(simplexFaceBoundary j.1, Z)).comp (simplexBoundaryMap j.2.2.2), fun {X} _ i hi ↦ ?_⟩
  obtain ⟨R, hR, hRr⟩ := exists_extension_simplexUnion hTC (fun σ hσ τ hτ h ↦
    coneComplex_face hS hσ hτ h) hT hne (i.continuous.comp_continuousOn hr₁) (by
      intro σ hσ hσ' g' hg' hgg'
      have hnσ : none ∈ σ ∧ n < σ.card := by
        by_contra h
        exact hσ' ⟨hσ, fun h1 ↦ not_lt.1 fun h2 ↦ h ⟨h1, h2⟩⟩
      have h1 := card_eraseNone_add_one hnσ.1
      have h2 : (Finset.eraseNone σ).card ≤ n := by
        rcases hσ.2 with h | h
        · exact hcard _ h
        · rw [h]
          exact Nat.zero_le n
      have hσJ : σ ∈ J := ⟨hσ, hnσ.1, by omega⟩
      refine exists_extension_simplexFace_of_nullhomotopic hσJ.2.2 hg' ?_
      convert hi ⟨σ, hσJ⟩ using 1
      ext y
      exact hgg' (hbd σ hσJ (simplexBoundaryMap hσJ.2.2 y).2))
  -- the homotopy to the vertex of the cone
  have hc : ∀ q : I × simplexUnion S, conePoint q.1 q.2 ∈ simplexUnion (coneComplex S) :=
    fun q ↦ conePoint_mem q.2.2 q.1.2.1 q.1.2.2
  refine ⟨R (conePoint 1 0), ⟨⟨⟨fun q ↦ R (conePoint q.1 q.2), hR.comp_continuous
    (continuous_conePoint.comp (by fun_prop : Continuous fun q : I × simplexUnion S ↦
      ((q.1 : ℝ), (q.2 : ι → ℝ)))) hc⟩, fun w ↦ ?_, fun w ↦ ?_⟩⟩⟩
  · obtain ⟨σ, hσ, hw⟩ := mem_simplexUnion.1 w.2
    have hw0 : conePoint ((0 : I) : ℝ) (w : ι → ℝ) ∈ simplexUnion S₁ := by
      have h1 : Finset.eraseNone (σ.map Function.Embedding.some) = σ := Finset.eraseNone_map_some σ
      refine mem_simplexUnion.2 ⟨σ.map Function.Embedding.some, ⟨⟨?_, .inl (by rwa [h1])⟩,
        by simp⟩, fun o ↦ ?_, fun o ho ↦ ?_, ?_⟩
      · exact (simplexFace_nonempty_of_mem hw).map
      · cases o with
        | none => exact le_rfl
        | some i => exact mul_nonneg (by simp) (hw.1 i)
      · cases o with
        | none => rfl
        | some i =>
          change (1 - ((0 : I) : ℝ)) * _ = 0
          rw [hw.2.1 i fun h ↦ ho (Finset.mem_map_of_mem _ h), mul_zero]
      · rw [Finset.sum_map]
        change ∑ i ∈ σ, (1 - ((0 : I) : ℝ)) * (w : ι → ℝ) i = 1
        simpa using hw.2.2
    refine (hRr (simplexUnion_mono hS₁T hw0)).trans (congrArg i ((hr₁g hw0).trans ?_))
    refine congrArg r (funext fun i ↦ ?_)
    change (1 - ((0 : I) : ℝ)) * (w : ι → ℝ) i = _
    simp
  · refine congrArg R (funext fun o ↦ ?_)
    cases o with
    | none => rfl
    | some i =>
      change (1 - ((1 : I) : ℝ)) * _ = (1 - 1) * _
      simp

/-- A map from a finite polyhedron to a space in which all maps of spheres are null-homotopic is
null-homotopic. -/
theorem nullhomotopic_of_spheresNull {ι : Type*} [Finite ι] {Z : Type*} [TopologicalSpace Z]
    {S : Set (Finset ι)} (hS : ∀ σ ∈ S, ∀ τ ⊆ σ, τ.Nonempty → τ ∈ S)
    (hZ : ∀ k, SpheresNull Z k) (r : C(simplexUnion S, Z)) : r.Nullhomotopic := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨z⟩ := SpheresNull.zero_iff.1 (hZ 0)
  let r' : (ι → ℝ) → Z := fun w ↦ if hw : w ∈ simplexUnion S then r ⟨w, hw⟩ else z
  have h1 : ∀ w (hw : w ∈ simplexUnion S), r' w = r ⟨w, hw⟩ := fun w hw ↦ dite_eq_left hw
  have hr' : ContinuousOn r' (simplexUnion S) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact r.continuous.congr fun w ↦ (h1 w w.2).symm
  obtain ⟨J, ψ, h⟩ := exists_finite_obstruction_nullhomotopic (n := Fintype.card ι) hS
    (fun σ _ ↦ Finset.card_le_univ σ) (fun k _ ↦ hZ k) hr'
  convert h (.id Z) fun j ↦ hZ _ _ using 1
  ext w
  exact (h1 w w.2).symm

end Cone

end TopComb
