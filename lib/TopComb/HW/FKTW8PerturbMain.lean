module

public import TopComb.HW.FKTW8Perturb

@[expose] public section

/-!
# Step B of Weber's theorem: the perturbation restoring general position, assembled (W8.2)

The perturbation restoring general position after a move, from the pieces of
`HW/FKTW8Perturb.lean`.

* `exists_relGeneric_approx`: values at the vertices off `V₀` moved by less than `ε`,
  generically relative to the fixed values on `V₀` (`exists_relGeneric_vertexGeneric_approx`:
  also vertex generic among themselves).
* `exists_relGeneric_perturb`: such a move on a subdivision of `K` keeps injectivity on unions
  of two faces and disjoint images of faces (also for the open star of `σ`).
-/

noncomputable section

open Set Finset Module Geometry

namespace TopComb.HW

variable {N d : ℕ}

section Approx

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Relative genericity depends only on the values on `V₀ ∪ V₁` and passes to smaller sets. -/
theorem RelGeneric.mono {V₀ V₁ V₀' V₁' : Set E} {f g : E → Fin d → ℝ}
    (h : RelGeneric V₀' V₁' f) (h0 : V₀ ⊆ V₀') (h1 : V₁ ⊆ V₁')
    (hfg : ∀ e ∈ V₀ ∪ V₁, g e = f e) : RelGeneric V₀ V₁ g := by
  intro S₀ S₁ hS₀ hS₁ hdis hc w hw0 hw e he
  have hS : ∀ e ∈ S₀ ∪ S₁, g e = f e := fun e he => hfg e (by
    rcases Finset.mem_union.1 he with h | h
    exacts [Or.inl (hS₀ h), Or.inr (hS₁ h)])
  have himg : g '' (S₀ : Set E) = f '' (S₀ : Set E) :=
    Set.image_congr fun e he' => hS e (Finset.mem_union_left _ he')
  refine h S₀ S₁ (hS₀.trans h0) (hS₁.trans h1) hdis (himg ▸ hc) w hw0 ?_ e he
  rw [← hw]
  exact Finset.sum_congr rfl fun e he' => by rw [hS e he']

/-- **Relatively generic values near given ones, generic among themselves.** The values of a map
affine on a finite complex at the vertices off `V₀` can be moved by less than `ε`, generically
relative to the fixed values on `V₀` and among themselves; the interpolation moves by less than
`ε`. -/
theorem exists_relGeneric_vertexGeneric_approx [FiniteDimensional ℝ E]
    {L : SimplicialComplex ℝ E} (hL : L.faces.Finite)
    {f : E → Fin d → ℝ} (hf : AffOn L f) {V₀ : Set E} (hV₀ : V₀ ⊆ L.vertices) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ g : E → Fin d → ℝ, AffOn L g ∧ (∀ v ∈ V₀, g v = f v) ∧
      RelGeneric V₀ (L.vertices \ V₀) g ∧ VertexGeneric (L.vertices \ V₀) g ∧
      (∀ v ∈ L.vertices, ‖g v - f v‖ < ε) ∧ ∀ x ∈ L.space, dist (g x) (f x) < ε := by
  classical
  have hV := finite_vertices hL
  set Vf := hV.toFinset
  let Z₀ : Vf → Fin d → ℝ := fun v => f v
  obtain ⟨Z, ⟨hZg, hZv⟩, hZd⟩ := (dense_relGeneric_vertexGeneric (d := d) Vf V₀ f).exists_mem_open
    Metric.isOpen_ball ⟨Z₀, Metric.mem_ball_self hε⟩
  have hZε : dist Z Z₀ < ε := hZd
  have : Finite L.faces := hL.to_subtype
  obtain ⟨g, -, hgv, hgA⟩ := L.exists_continuousOn_simplexwise_affine
    (locallyFinite_of_finite _) (relVals Vf V₀ f Z)
  have hAff : AffOn L g := fun s hs => by
    obtain ⟨A, -, hA⟩ := hgA s hs
    exact ⟨A.toAffineMap, hA⟩
  have hVf : ∀ v, v ∈ Vf ↔ v ∈ L.vertices := fun v => hV.mem_toFinset
  have hfix : ∀ v ∈ V₀, g v = f v := fun v hv => by
    rw [hgv (hV₀ hv)]; simp [relVals, hv]
  have hvert : ∀ v ∈ L.vertices, ‖g v - f v‖ ≤ dist Z Z₀ := by
    intro v hv
    by_cases h0 : v ∈ V₀
    · rw [hfix v h0, sub_self, norm_zero]; exact dist_nonneg
    · have hvf : v ∈ Vf := (hVf v).2 hv
      rw [hgv hv]
      simp only [relVals, h0, ↓reduceIte, extV, hvf, ↓reduceDIte]
      rw [dist_eq_norm]
      exact norm_le_pi_norm (Z - Z₀) ⟨v, hvf⟩
  refine ⟨g, hAff, hfix, ?_, ?_, fun v hv => (hvert v hv).trans_lt hZε, fun x hx => ?_⟩
  · refine RelGeneric.mono (f := relVals Vf V₀ f Z) hZg
      (fun e he => ⟨(hVf e).2 (hV₀ he), he⟩) (fun e he => ⟨(hVf e).2 he.1, he.2⟩) ?_
    rintro e (he | he)
    · exact hgv (hV₀ he)
    · exact hgv he.1
  · intro S hS hc w hw0 hw e he
    refine hZv S (fun e he => ⟨(hVf e).2 (hS he).1, (hS he).2⟩) hc w hw0 ?_ e he
    rw [← hw]
    exact Finset.sum_congr rfl fun e he => by rw [hgv (hS he).1]
  · obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    rw [dist_eq_norm]
    exact (norm_sub_le_of_affOn hf hAff hs (fun v hv => hvert v (mem_vertices_of_mem hs hv))
      hxs).trans_lt hZε

/-- **Relatively generic values near given ones.** The values of a map affine on a finite complex
at the vertices off `V₀` can be moved by less than `ε`, generically relative to the fixed values
on `V₀`; the interpolation moves by less than `ε`. -/
theorem exists_relGeneric_approx [FiniteDimensional ℝ E] {L : SimplicialComplex ℝ E}
    (hL : L.faces.Finite)
    {f : E → Fin d → ℝ} (hf : AffOn L f) {V₀ : Set E} (hV₀ : V₀ ⊆ L.vertices) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ g : E → Fin d → ℝ, AffOn L g ∧ (∀ v ∈ V₀, g v = f v) ∧
      RelGeneric V₀ (L.vertices \ V₀) g ∧ (∀ v ∈ L.vertices, ‖g v - f v‖ < ε) ∧
      ∀ x ∈ L.space, dist (g x) (f x) < ε := by
  obtain ⟨g, hg, hfix, hrel, -, hv, hx⟩ := exists_relGeneric_vertexGeneric_approx hL hf hV₀ hε
  exact ⟨g, hg, hfix, hrel, hv, hx⟩

end Approx

/-- A uniform positive constant for finitely many conditions that pass to smaller constants. -/
theorem exists_pos_forall_of_finite {ι : Type*} [Finite ι] (P : ι → ℝ → Prop)
    (hmono : ∀ i δ δ', 0 < δ' → δ' ≤ δ → P i δ → P i δ') (h : ∀ i, ∃ δ > 0, P i δ) :
    ∃ δ > 0, ∀ i, P i δ := by
  classical
  choose δ hδ hP using h
  have : Fintype ι := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  have hpos : 0 < Finset.univ.inf' Finset.univ_nonempty δ :=
    (Finset.lt_inf'_iff _).2 fun i _ => hδ i
  exact ⟨_, hpos, fun i => hmono i _ _ hpos (Finset.inf'_le _ (Finset.mem_univ i)) (hP i)⟩

/-- General position on `(σ, T)` holds trivially when `σ` is a proper face of `T`. -/
theorem genPos_of_ssubset {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} {σ T : Finset (Fin (N + 1))}
    (hσT : σ ⊆ T) (hTσ : ¬ T ⊆ σ) : GenPos f σ T := by
  obtain ⟨i, hiT, hiσ⟩ := Finset.not_subset.1 hTσ
  refine ⟨∅, dimLE_empty _, fun y hy => Or.inl (mem_iUnion₂.2 ⟨i, hiT, ?_⟩)⟩
  obtain ⟨x, hx, rfl⟩ := hy.1
  exact ⟨x, face_subset_face_of_subset (fun j hj => Finset.mem_erase.2
    ⟨fun h => hiσ (by rw [← h]; exact hj), hσT hj⟩) hx, rfl⟩

/-- For `σ ⊄ T`, a point of `face T ∩ face σ` lies on a facet of `σ`. -/
theorem exists_facet_of_mem_face {σ T : Finset (Fin (N + 1))} (hσT : ¬ σ ⊆ T)
    {x : Fin (N + 1) → ℝ} (hxT : x ∈ face T) (hxσ : x ∈ face σ) :
    ∃ j ∈ σ, x ∈ face (σ.erase j) := by
  obtain ⟨j, hjσ, hjT⟩ := Finset.not_subset.1 hσT
  have hx2 : x ∈ face (T ∩ σ) := by rw [face_inter]; exact ⟨hxT, hxσ⟩
  refine ⟨j, hjσ, face_subset_face_of_subset (fun k hk => ?_) hx2⟩
  have hk' := Finset.mem_inter.1 hk
  exact Finset.mem_erase.2 ⟨fun h => hjT (by rw [← h]; exact hk'.1), hk'.2⟩

/-- `exists_relGeneric_perturb` keeping the injectivity on every union `S` of closed simplices of
`L` (so a set that is a subcomplex, such as the preimage of a tube, keeps it). -/
theorem exists_relGeneric_perturb_union {K : Cx N} {L : SimplicialComplex ℝ (Fin (N + 1) → ℝ)}
    (hL : IsSubdiv K L) {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hfL : AffOn L f)
    {V₀ : Set (Fin (N + 1) → ℝ)} (hV₀ : V₀ ⊆ L.vertices) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : (Fin (N + 1) → ℝ) → Fin d → ℝ, AffOn L g ∧ (∀ v ∈ V₀, g v = f v) ∧
      RelGeneric V₀ (L.vertices \ V₀) g ∧ VertexGeneric (L.vertices \ V₀) g ∧
      (∀ x ∈ K.space, dist (g x) (f x) < ε) ∧
      (∀ S : Set (Fin (N + 1) → ℝ), (∀ x ∈ S, ∃ α ∈ L.faces,
        x ∈ convexHull ℝ (α : Set (Fin (N + 1) → ℝ)) ∧
          convexHull ℝ (α : Set (Fin (N + 1) → ℝ)) ⊆ S) → InjOn f S → InjOn g S) ∧
      ∀ T ∈ K.faces, ∀ T' ∈ K.faces, Disjoint (f '' face T) (f '' face T') →
        Disjoint (g '' face T) (g '' face T') := by
  classical
  -- the constants for the pairs of simplices of `L`
  have : Finite L.faces := hL.finite.to_subtype
  let IP : ((Fin (N + 1) → ℝ) → Fin d → ℝ) → Finset (Fin (N + 1) → ℝ) →
      Finset (Fin (N + 1) → ℝ) → Prop := fun h α β =>
    ∀ x ∈ convexHull ℝ (α : Set (Fin (N + 1) → ℝ)),
      ∀ y ∈ convexHull ℝ (β : Set (Fin (N + 1) → ℝ)), h x = h y → x = y
  let DP : ((Fin (N + 1) → ℝ) → Fin d → ℝ) → Finset (Fin (N + 1) → ℝ) →
      Finset (Fin (N + 1) → ℝ) → Prop := fun h α β =>
    Disjoint (h '' convexHull ℝ (α : Set (Fin (N + 1) → ℝ)))
      (h '' convexHull ℝ (β : Set (Fin (N + 1) → ℝ)))
  let P : L.faces × L.faces → ℝ → Prop := fun p δ =>
    (IP f p.1.1 p.2.1 → ∀ g, AffOn L g → (∀ v ∈ p.1.1 ∪ p.2.1, ‖g v - f v‖ ≤ δ) →
      IP g p.1.1 p.2.1) ∧
    (DP f p.1.1 p.2.1 → ∀ g, AffOn L g → (∀ v ∈ p.1.1 ∪ p.2.1, ‖g v - f v‖ ≤ δ) →
      DP g p.1.1 p.2.1)
  obtain ⟨δ, hδ, hδP⟩ := exists_pos_forall_of_finite P
    (fun p δ δ' _ hδ' hP => ⟨fun h g hg hv => hP.1 h g hg fun v hw => (hv v hw).trans hδ',
      fun h g hg hv => hP.2 h g hg fun v hw => (hv v hw).trans hδ'⟩)
    (fun p => by
      obtain ⟨δ₁, hδ₁, h₁⟩ : ∃ δ₁ > 0, IP f p.1.1 p.2.1 → ∀ g, AffOn L g →
          (∀ v ∈ p.1.1 ∪ p.2.1, ‖g v - f v‖ ≤ δ₁) → IP g p.1.1 p.2.1 := by
        by_cases hp : IP f p.1.1 p.2.1
        · obtain ⟨δ₁, hδ₁, h⟩ := eventually_injPair hfL p.1.2 p.2.2 hp
          exact ⟨δ₁, hδ₁, fun _ => h⟩
        · exact ⟨1, one_pos, fun h => absurd h hp⟩
      obtain ⟨δ₂, hδ₂, h₂⟩ : ∃ δ₂ > 0, DP f p.1.1 p.2.1 → ∀ g, AffOn L g →
          (∀ v ∈ p.1.1 ∪ p.2.1, ‖g v - f v‖ ≤ δ₂) → DP g p.1.1 p.2.1 := by
        by_cases hp : DP f p.1.1 p.2.1
        · obtain ⟨δ₂, hδ₂, h⟩ := eventually_disjoint_image hfL p.1.2 p.2.2 hp
          exact ⟨δ₂, hδ₂, fun _ => h⟩
        · exact ⟨1, one_pos, fun h => absurd h hp⟩
      exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun h g hg hv => h₁ h g hg fun v hw =>
        (hv v hw).trans (min_le_left _ _), fun h g hg hv => h₂ h g hg fun v hw =>
        (hv v hw).trans (min_le_right _ _)⟩)
  obtain ⟨g, hgL, hgfix, hgen, hgvg, hgv, hgd⟩ :=
    exists_relGeneric_vertexGeneric_approx hL.finite hfL hV₀ (lt_min hδ hε)
  have hpair : ∀ α ∈ L.faces, ∀ β ∈ L.faces, ∀ v ∈ α ∪ β, ‖g v - f v‖ ≤ δ := by
    intro α hα β hβ v hv
    have hvL : v ∈ L.vertices := by
      rcases Finset.mem_union.1 hv with h | h
      exacts [mem_vertices_of_mem hα h, mem_vertices_of_mem hβ h]
    exact (hgv v hvL).le.trans (min_le_left _ _)
  refine ⟨g, hgL, hgfix, hgen, hgvg,
    fun x hx => (hgd x (hL.space_eq ▸ hx)).trans_le (min_le_right _ _), ?_, ?_⟩
  · -- injectivity on unions of closed simplices
    intro S hS hinj x hx y hy hxy
    obtain ⟨α, hα, hxα, hαS⟩ := hS x hx
    obtain ⟨β, hβ, hyβ, hβS⟩ := hS y hy
    exact (hδP (⟨α, hα⟩, ⟨β, hβ⟩)).1 (fun x' hx' y' hy' h => hinj (hαS hx') (hβS hy') h) g hgL
      (hpair α hα β hβ) x hxα y hyβ hxy
  · -- disjointness of the images of two faces
    intro T hT T' hT' hdis
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    obtain ⟨α, hα, hxα, hαT⟩ := hL.exists_carrier hT hx
    obtain ⟨β, hβ, hyβ, hβT⟩ := hL.exists_carrier hT' hy
    have hd : DP f α β := hdis.mono (Set.image_mono hαT) (Set.image_mono hβT)
    exact Set.disjoint_left.1 ((hδP (⟨α, hα⟩, ⟨β, hβ⟩)).2 hd g hgL (hpair α hα β hβ))
      ⟨x, hxα, rfl⟩ ⟨y, hyβ, hxy⟩

/-- **The relatively generic perturbation on a subdivision.** Let `f` be affine on a subdivision
`L` of `K` and `V₀` a set of vertices of `L`. The values at the other vertices can be moved,
generically relative to those on `V₀` and among themselves, so that the map stays as close to `f`
as wished, keeps injectivity on every union of two faces of `K` and the disjointness of the
images of any two faces of `K`. -/
theorem exists_relGeneric_perturb {K : Cx N} {L : SimplicialComplex ℝ (Fin (N + 1) → ℝ)}
    (hL : IsSubdiv K L) {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hfL : AffOn L f)
    {V₀ : Set (Fin (N + 1) → ℝ)} (hV₀ : V₀ ⊆ L.vertices) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : (Fin (N + 1) → ℝ) → Fin d → ℝ, AffOn L g ∧ (∀ v ∈ V₀, g v = f v) ∧
      RelGeneric V₀ (L.vertices \ V₀) g ∧ VertexGeneric (L.vertices \ V₀) g ∧
      (∀ x ∈ K.space, dist (g x) (f x) < ε) ∧
      (∀ T ∈ K.faces, ∀ T' ∈ K.faces, InjOn f (face T ∪ face T') →
        InjOn g (face T ∪ face T')) ∧
      ∀ T ∈ K.faces, ∀ T' ∈ K.faces, Disjoint (f '' face T) (f '' face T') →
        Disjoint (g '' face T) (g '' face T') := by
  obtain ⟨g, hgL, hgfix, hgen, hgvg, hgd, hinj, hdis⟩ :=
    exists_relGeneric_perturb_union hL hfL hV₀ hε
  refine ⟨g, hgL, hgfix, hgen, hgvg, hgd, fun T hT T' hT' => hinj _ fun x hx => ?_, hdis⟩
  rcases hx with hx | hx
  · obtain ⟨α, hα, hxα, hαT⟩ := hL.exists_carrier hT hx
    exact ⟨α, hα, hxα, hαT.trans subset_union_left⟩
  · obtain ⟨α, hα, hxα, hαT⟩ := hL.exists_carrier hT' hx
    exact ⟨α, hα, hxα, hαT.trans subset_union_right⟩

end TopComb.HW
