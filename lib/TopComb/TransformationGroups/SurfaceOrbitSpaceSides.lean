module

public import TopComb.TransformationGroups.CodimensionOneSection
public import TopComb.TransformationGroups.CoveringHomotopy
public import TopComb.TransformationGroups.SliceRestrict
public import TopComb.TransformationGroups.SurfaceOrbitSpaceSeparation

@[expose] public section

/-!
# Separation of orbit spaces of acyclic manifolds

The orbit space `M/G` of a compact Lie group acting locally smoothly on an acyclic space `M` is
labelled by the orbit types. The result of
`TopComb.TransformationGroups.SurfaceOrbitSpaceSeparation` is translated to the labelled space
`M/G`.

* `TopComb.HasNoSeparation`: a labelled space `X` is not covered by two closed sets `F₁` and `F₂`
  such that `F₁ ∩ F₂` contracts to a point `q` with constant labels and such that both contain
  paths from `q` to a point of another label.
* `TopComb.exists_continuousOn_quotient_stabilizer`: a contraction of a subset of `M/G` to `G(c)`
  with constant orbit types gives an equivariant map to `G/G_c`, by the covering homotopy theorem.
* `TopComb.exists_lift_path_stabilizer_eq`, `TopComb.exists_isSidePath`: lifts of paths in `M/G`.
* `TopComb.hasNoSeparation_orbitStructure`: orbit spaces of acyclic spaces have no separation.
-/

noncomputable section

open Set Filter Topology MulAction Function Module
open scoped unitInterval

namespace TopComb

universe u

/-! ### Labelled spaces -/

section Labels

variable {X α : Type*} [TopologicalSpace X] (τ : X → α)

/-- **Paths in a set `F` to points of another label**: a path in `F` from `q` along which the label
is constant before the end and different at the end, which is an interior point of `F`. -/
def HasSidePath (F : Set X) (q : X) : Prop :=
  ∃ f : C(I, X), f 0 = q ∧ (∀ t, t ≠ 1 → τ (f t) = τ q) ∧ τ (f 1) ≠ τ q ∧ (∀ t, f t ∈ F) ∧
    F ∈ 𝓝 (f 1)

/-- **Sets that contract to a point with constant labels**: the set `T ∋ q` can be deformed into
every neighbourhood of `q`, with constant labels along the deformation and with `q` fixed. -/
def ContractsWithLabels (T : Set X) (q : X) : Prop :=
  ∃ hq : q ∈ T, ∀ W ∈ 𝓝 q, ∃ h : C(T × I, X), (∀ x : T, h (x, 0) = x) ∧
    (∀ x t, τ (h (x, t)) = τ (x : X)) ∧ (∀ x, h (x, 1) ∈ W) ∧ ∀ t, h (⟨q, hq⟩, t) = q

/-- **Labels without separation**: there are no two closed sets that cover `X`, whose intersection
contracts to a point `q` with constant labels, and both of which contain a path from `q` to a point
of another label. -/
def HasNoSeparation : Prop :=
  ∀ F₁ F₂ : Set X, IsClosed F₁ → IsClosed F₂ → F₁ ∪ F₂ = univ → ∀ q, HasSidePath τ F₁ q →
    HasSidePath τ F₂ q → ¬ContractsWithLabels τ (F₁ ∩ F₂) q

end Labels

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {M : Type u} [TopologicalSpace M] [T2Space M]
  [MulAction G M] [ContinuousSMul G M]
include hG

/-- **Equivariant maps to an orbit.** Let `S` be a slice at `c`, and let `T ⊆ M/G` be deformed
in `M/G`, with constant orbit types along the deformation and with `G(c) ∈ T` fixed, into the set of
the orbits that meet `S`. Then the part of `M` over `T` has an equivariant map to `G/G_c` that takes
`c` to the identity coset, by the covering homotopy theorem. -/
theorem exists_continuousOn_quotient_stabilizer
    [TopologicalSpace.MetrizableSpace (orbitRel.Quotient G M)] {c : M} {S : Set M}
    (hS : IsSlice G c S) {T : Set (orbitRel.Quotient G M)} (hcT : Quotient.mk _ c ∈ T)
    (h : C(T × I, orbitRel.Quotient G M)) (h0 : ∀ q : T, h (q, 0) = q)
    (htype : ∀ q t, orbitStructure G (h (q, t)) = orbitStructure G (q : orbitRel.Quotient G M))
    (h1 : ∀ q, h (q, 1) ∈ Quotient.mk (orbitRel G M) '' S)
    (hc : ∀ t, h (⟨_, hcT⟩, t) = Quotient.mk _ c) :
    ∃ ρ : M → G ⧸ stabilizer G c, ContinuousOn ρ (Quotient.mk (orbitRel G M) ⁻¹' T) ∧
      ∀ g : G, ρ (g • c) = g := by
  classical
  have := hG.isTopologicalGroup
  let ι : C(T, orbitRel.Quotient G M) := ⟨Subtype.val, continuous_subtype_val⟩
  let e := Pullback.orbitHomeomorph (G := G) ι
  have : TopologicalSpace.MetrizableSpace (orbitRel.Quotient G (Pullback (G := G) ι)) :=
    e.isEmbedding.metrizableSpace
  obtain ⟨F, hFG, hFq, hF0⟩ := exists_covering_homotopy hG
    HereditarilyParacompact.of_metrizableSpace (Pullback.sndEquivariantMap (G := G) ι)
    (h.comp ((⟨e, e.continuous⟩ : C(_, T)).prodMap (ContinuousMap.id I))) (fun q t => by
      induction q using Quotient.inductionOn with | h p => ?_
      change orbitStructure G (h (e (Quotient.mk _ p), t)) = _
      rw [htype]
      change orbitStructure G (ι (Pullback.fst ι p)) = _
      rw [Pullback.apply_fst, orbitStructure_mk, orbitStructure_mk, orbitTypeOf, orbitTypeOf,
        Pullback.stabilizer_eq]) fun q => by
      induction q using Quotient.inductionOn with | h p => ?_
      exact (h0 _).trans (Pullback.apply_fst p)
  let j : ∀ x : M, Quotient.mk (orbitRel G M) x ∈ T → Pullback (G := G) ι := fun x hx =>
    Pullback.mk ⟨_, hx⟩ x rfl
  -- the end of the homotopy at `c`
  obtain ⟨g₁, hg₁⟩ : ∃ g₁ : G, g₁ • c = F (j c hcT, 1) := by
    have h2 : Quotient.mk (orbitRel G M) (F (j c hcT, 1)) = Quotient.mk _ c :=
      (hFq _ _).trans (hc 1)
    exact mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact h2))
  set c' := g₁ • c with hc'
  have hst : stabilizer G c' = stabilizer G c := by
    refine eq_of_le_of_map_conj_eq (isClosed_stabilizer_of_continuousSMul c) (fun g hg => ?_)
      (a := g₁⁻¹) ?_
    · have h3 : g • j c hcT = j c hcT := Pullback.ext rfl hg
      rw [mem_stabilizer_iff, hg₁, ← hFG, h3]
    · rw [← stabilizer_smul_eq_stabilizer_map_conj, hc', inv_smul_smul]
  obtain ⟨r, hrG, hr, -⟩ := hS.exists_retraction
  have hsat : ∀ p, F (p, 1) ∈ saturation G S := fun p => by
    obtain ⟨s, hs, hsF⟩ := (hFq p 1) ▸ h1 (e (Quotient.mk _ p))
    obtain ⟨g, hg⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact hsF.symm))
    exact mem_univ_smul_iff.2 ⟨g, by rw [← hg, inv_smul_smul]; exact hs⟩
  have horb : orbit G c = orbit G c' := (orbit_smul g₁ c).symm
  let θ : orbit G c → G ⧸ stabilizer G c' :=
    (quotientStabilizerHomeomorphOrbit c').symm ∘ Homeomorph.setCongr horb
  have hθ : ∀ (g : G) (hg : g • c' ∈ orbit G c), θ ⟨g • c', hg⟩ = g := fun g hg => by
    change (quotientStabilizerHomeomorphOrbit c').symm _ = _
    rw [Homeomorph.symm_apply_eq]
    rfl
  let ρ : M → G ⧸ stabilizer G c' := fun x =>
    if hx : Quotient.mk (orbitRel G M) x ∈ T then θ (r ⟨F (j x hx, 1), hsat _⟩)
    else ((1 : G) : G ⧸ _)
  suffices H : ContinuousOn ρ (Quotient.mk (orbitRel G M) ⁻¹' T) ∧ ∀ g : G, ρ (g • c) = g by
    rw [← hst]
    exact ⟨ρ, H⟩
  constructor
  · rw [continuousOn_iff_continuous_domRestrict]
    have h4 : Continuous fun x : (Quotient.mk (orbitRel G M) ⁻¹' T : Set M) =>
        θ (r ⟨F (j x x.2, 1), hsat _⟩) := by
      have h5 : Continuous θ := (Homeomorph.continuous _).comp (Homeomorph.continuous _)
      refine h5.comp (r.continuous.comp (Continuous.subtype_mk (F.continuous.comp
        (Continuous.prodMk ?_ continuous_const)) _))
      exact Continuous.subtype_mk (((continuous_quotient_mk'.comp continuous_subtype_val).subtype_mk
        _).prodMk continuous_subtype_val) _
    refine h4.congr fun x => ?_
    have hx : Quotient.mk (orbitRel G M) (x : M) ∈ T := x.2
    have h5 : ρ x = θ (r ⟨F (j x hx, 1), hsat _⟩) := by simp only [ρ, dite_eq_left hx]
    exact h5.symm
  · intro g
    have hx : Quotient.mk (orbitRel G M) (g • c) ∈ T := by rwa [quotient_mk_orbitRel_smul]
    have h6 : F (j (g • c) hx, 1) = g • c' := by
      rw [hg₁, ← hFG]
      exact congrArg (fun p => F (p, 1)) (Pullback.ext (Subtype.ext
        (quotient_mk_orbitRel_smul g c)) rfl)
    have h7 : g • c' ∈ orbit G c := horb ▸ mem_orbit c' g
    refine (dite_eq_left hx).trans ((congrArg θ ?_).trans (hθ g h7))
    exact (hr _ (h6.symm ▸ h7 : F (j (g • c) hx, 1) ∈ orbit G c)).trans (Subtype.ext h6)

/-- **Lifts of paths with constant isotropy group.** Let `f` be a path in `M/G` along which the
orbit type is constant and which starts at `G(c)`. Then `f` has a lift that starts at `c` and along
which the isotropy groups are equal to `G_c`. -/
theorem exists_lift_path_stabilizer_eq [CompletelyRegularSpace M] (f : C(I, orbitRel.Quotient G M))
    {c : M} (hc : Quotient.mk _ c = f 0) (hf : ∀ t, orbitStructure G (f t) = orbitTypeOf G c) :
    ∃ s : C(I, M), (∀ t, Quotient.mk (orbitRel G M) (s t) = f t) ∧
      (∀ t, stabilizer G (s t) = stabilizer G c) ∧ s 0 = c := by
  have : CompletelyRegularSpace (Pullback (G := G) f) :=
    inferInstanceAs (CompletelyRegularSpace {p : I × M // f p.1 = Quotient.mk (orbitRel G M) p.2})
  let x₀ : Pullback (G := G) f := Pullback.mk 0 c hc.symm
  let e := Pullback.orbitHomeomorph (G := G) f
  obtain ⟨s, hs, hss, hs0⟩ := exists_section_stabilizer_eq hG (X := Pullback (G := G) f)
    (H := stabilizer G c) (fun p => by
      rw [← orbitTypeOf_eq_mk_iff_isOrbitOfType, orbitTypeOf, Pullback.stabilizer_eq]
      change orbitStructure G (Quotient.mk _ (Pullback.snd f p)) = _
      rw [← Pullback.apply_fst, hf]
      rfl) (ordConnected_Icc : (Icc (0 : ℝ) 1).OrdConnected) e (x₀ := x₀)
      (Pullback.stabilizer_eq x₀)
  have he : ∀ t, Pullback.fst f (s (e.symm t)) = t := fun t => by
    have h1 : e (Quotient.mk _ (s (e.symm t))) = t := by rw [hs, e.apply_symm_apply]
    exact h1
  refine ⟨⟨fun t => Pullback.snd f (s (e.symm t)), (Pullback.snd f).continuous.comp
    (s.continuous.comp e.symm.continuous)⟩, fun t => ?_, fun t => ?_, ?_⟩
  · change Quotient.mk _ (Pullback.snd f (s (e.symm t))) = f t
    rw [← Pullback.apply_fst, he]
  · exact (Pullback.stabilizer_eq _).symm.trans (hss _)
  · have h2 : e.symm 0 = Quotient.mk _ x₀ := e.symm_apply_eq.2 rfl
    change Pullback.snd f (s (e.symm 0)) = c
    rw [h2, hs0]
    rfl

/-- **Paths to points of larger isotropy.** Let `f` be a path in `M/G` from `G(c)` to a point of
another orbit type, with constant orbit type before its end, and let `F` be a set that contains the
path and is a neighbourhood of its end. Then the part of `M` over `F` contains a path from `c` as in
`TopComb.IsSidePath`: a lift of an initial part of `f`, followed by a segment in a linear slice at a
point over the end of `f`. -/
theorem exists_isSidePath [CompletelyRegularSpace M] (hM : IsLocallySmooth G M)
    (hloc : ∀ z : M, ∀ᶠ y in 𝓝 z, stabilizer G y ≤ stabilizer G z →
      coveringDim (G ⧸ stabilizer G z) < coveringDim (G ⧸ stabilizer G y) ∨
        ∀ g ∈ connectedComponent (1 : G), g • z = z → g • y = y)
    {F : Set (orbitRel.Quotient G M)} (f : C(I, orbitRel.Quotient G M)) {c : M}
    (hc : Quotient.mk _ c = f 0) (hf : ∀ t, t ≠ 1 → orbitStructure G (f t) = orbitTypeOf G c)
    (hf1 : orbitStructure G (f 1) ≠ orbitTypeOf G c) (hfF : ∀ t, f t ∈ F) (hF : F ∈ 𝓝 (f 1)) :
    ∃ γ : I → M, IsSidePath G (Quotient.mk (orbitRel G M) ⁻¹' F) c γ := by
  have := hG.isTopologicalGroup
  obtain ⟨z, hz⟩ := Quotient.exists_rep (f 1)
  obtain ⟨S, hS⟩ := hM z
  obtain ⟨m, ρ, e, hρ, he, hez⟩ := hS.exists_zero
  let _ := orthogonalMulAction ρ
  have := compactSpace_stabilizer (G := G) z
  let η : EuclideanSpace ℝ (Fin m) → M := fun v => (e.symm v : M)
  have hη : Continuous η := continuous_subtype_val.comp e.symm.continuous
  have hη0 : η 0 = z := by simp only [η, ← hez, e.symm_apply_apply]
  have hsm : ∀ g : G, g ∈ connectedComponent (1 : G) → ∀ g' : G,
      g'⁻¹ * g * g' ∈ connectedComponent (1 : G) := fun g hg g' => by
    have h : (Subgroup.connectedComponentOfOne G).Normal := inferInstance
    simpa using h.conj_mem g hg g'⁻¹
  -- a small ball in the slice
  have hπF : ∀ᶠ y in 𝓝 z, Quotient.mk (orbitRel G M) y ∈ F :=
    (continuous_quotient_mk' : Continuous (Quotient.mk (orbitRel G M))).continuousAt
      (show F ∈ 𝓝 (Quotient.mk _ z) by rwa [hz])
  have hN : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin m)), _ :=
    (hη0 ▸ hη.tendsto 0).eventually ((hloc z).and hπF)
  obtain ⟨ε, hε, hεN⟩ := Metric.eventually_nhds_iff_ball.1 hN
  obtain ⟨φ, hφ, hφe⟩ := hS.1.exists_isOpenEmbedding_orbitSpace e he
  have hφη : ∀ v, φ (Quotient.mk _ v) = Quotient.mk (orbitRel G M) (η v) := fun v => by
    rw [← e.apply_symm_apply v, hφe, e.apply_symm_apply]
  have hW : φ '' (Quotient.mk (orbitRel (stabilizer G z) _) '' Metric.ball 0 ε) ∈ 𝓝 (f 1) := by
    have := continuousSMul_orthogonalMulAction ρ hρ
    refine (hφ.isOpenMap _ (isOpenMap_quotient_mk'_mul _ Metric.isOpen_ball)).mem_nhds
      ⟨_, ⟨0, Metric.mem_ball_self hε, rfl⟩, ?_⟩
    exact (hφη 0).trans (by rw [hη0, hz])
  obtain ⟨s₀, ⟨_, ⟨v, hv, rfl⟩, hvs⟩, hs₀⟩ : ∃ s₀ : I, f s₀ ∈ φ ''
      (Quotient.mk (orbitRel (stabilizer G z) _) '' Metric.ball 0 ε) ∧ s₀ ≠ 1 :=
    ((f.continuous.continuousAt.eventually hW).filter_mono nhdsWithin_le_nhds |>.and
      self_mem_nhdsWithin : ∀ᶠ s₀ in 𝓝[≠] (1 : I), _).exists
  rw [hφη] at hvs
  -- the lift of the initial part
  obtain ⟨s, hs, hss, hs0⟩ := exists_lift_path_stabilizer_eq hG
    (f.comp ⟨fun t : I => t * s₀, by fun_prop⟩) (c := c)
    (by simpa using hc) fun t => hf _ fun h => hs₀ (le_antisymm s₀.2.2 (h.symm.le.trans (by
      exact mul_le_of_le_one_left s₀.2.1 t.2.2)))
  obtain ⟨g, hg⟩ : ∃ g : G, g • η v = s 1 := by
    refine mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact ((hs 1).trans ?_)))
    rw [hvs]
    simp
  -- isotropy groups in the slice
  have hηst : ∀ (v : EuclideanSpace ℝ (Fin m)) (a : ℝ),
      stabilizer G (η v) ≤ stabilizer G (η (a • v)) :=
    fun v a h hh => by
      have h1 : h ∈ stabilizer G z := hS.1.mem_stabilizer (e.symm v).2 (by
        rw [mem_stabilizer_iff.1 hh]
        exact (e.symm v).2)
      have h2 : orthogonalOp ρ ⟨h, h1⟩ v = v :=
        e.symm.injective (Subtype.ext ((he ⟨h, h1⟩ v).trans hh))
      refine (he ⟨h, h1⟩ (a • v)).symm.trans ?_
      rw [map_smul, h2]
  have hsc : stabilizer G (g • η v) = stabilizer G c := by rw [hg, hss]
  have hgst : ∀ x y : M, stabilizer G x ≤ stabilizer G y →
      stabilizer G (g • x) ≤ stabilizer G (g • y) := fun x y h => by
    rw [stabilizer_smul_eq_stabilizer_map_conj, stabilizer_smul_eq_stabilizer_map_conj]
    exact Subgroup.map_mono h
  let p : Path c (s 1) := ⟨s, hs0, rfl⟩
  let q : Path (s 1) (g • z) := ⟨⟨fun τ => g • η ((1 - (τ : ℝ)) • v),
    (hη.comp (by fun_prop)).const_smul g⟩, by simpa using hg, by simp [hη0]⟩
  have key : ∀ t, stabilizer G c ≤ stabilizer G (p.trans q t) ∧
      Quotient.mk (orbitRel G M) (p.trans q t) ∈ F := fun t => by
    have h1 : p.trans q t ∈ range p ∪ range q := by
      rw [← Path.trans_range]
      exact mem_range_self t
    rcases h1 with ⟨τ, h1⟩ | ⟨τ, h1⟩
    · rw [← h1]
      exact ⟨(hss τ).ge, (hs τ) ▸ hfF _⟩
    · rw [← h1]
      refine ⟨hsc ▸ hgst _ _ (hηst v _), ?_⟩
      change Quotient.mk (orbitRel G M) (g • η ((1 - (τ : ℝ)) • v)) ∈ F
      rw [quotient_mk_orbitRel_smul]
      refine (hεN _ ?_).2
      rw [mem_ball_zero_iff] at hv ⊢
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 τ.2.2)]
      exact (mul_le_of_le_one_left (norm_nonneg v) (by linarith [τ.2.1])).trans_lt hv
  have h1 : p.trans q 1 = g • z := (p.trans q).target
  have hvz : stabilizer G (η v) ≤ stabilizer G z := by simpa [hη0] using hηst v 0
  refine ⟨p.trans q, (p.trans q).continuous, (p.trans q).source, fun g' t => ?_,
    fun t => (key t).1, fun hle => hf1 ?_, ?_⟩
  · rw [mem_preimage, quotient_mk_orbitRel_smul]
    exact (key t).2
  · rw [← hz, orbitStructure_mk, ← orbitTypeOf_smul G g z, orbitTypeOf, orbitTypeOf, ← h1,
      le_antisymm hle (key 1).1]
  · rw [h1, ← hsc, ← coveringDim_orbit, ← coveringDim_orbit, orbit_smul, orbit_smul,
      coveringDim_orbit, coveringDim_orbit]
    refine ((hεN v hv).1 hvz).imp id fun h g' hg' hgz => ?_
    have h2 := h _ (hsm g' hg' g) (by rw [mul_smul, mul_smul, hgz, inv_smul_smul])
    have h3 : g' • g • η v = g • η v := by
      rwa [mul_smul, mul_smul, inv_smul_eq_iff] at h2
    rwa [hg, ← mem_stabilizer_iff, hss] at h3

/-- **No separation in orbit spaces of acyclic manifolds.** The orbit structure of a locally smooth
action of a compact Lie group on a space `M` with trivial mod `2` Čech cohomology has no separation,
if near every point `z` a point `y` with `G_y ⊆ G_z` and an orbit of the same dimension has the same
isotropy group in the identity component. -/
theorem hasNoSeparation_orbitStructure [ParacompactSpace M]
    [TopologicalSpace.MetrizableSpace (orbitRel.Quotient G M)] (hM : IsLocallySmooth G M)
    (hacyc : Cech.IsModCohomologyDisk 2 M ∅ 0)
    (hloc : ∀ z : M, ∀ᶠ y in 𝓝 z, stabilizer G y ≤ stabilizer G z →
      coveringDim (G ⧸ stabilizer G z) < coveringDim (G ⧸ stabilizer G y) ∨
        ∀ g ∈ connectedComponent (1 : G), g • z = z → g • y = y) :
    HasNoSeparation (orbitStructure G : orbitRel.Quotient G M → OrbitType G) := by
  have := hG.isTopologicalGroup
  rintro F₁ F₂ h₁ h₂ hu q ⟨f₁, hf₁0, hf₁, hf₁1, hf₁F, hF₁⟩ ⟨f₂, hf₂0, hf₂, hf₂1, hf₂F, hF₂⟩ ⟨hq, hT⟩
  obtain ⟨c, rfl⟩ := Quotient.exists_rep q
  have hπ : Continuous (Quotient.mk (orbitRel G M)) := continuous_quotient_mk'
  obtain ⟨γ₁, hγ₁⟩ := exists_isSidePath hG hM hloc f₁ hf₁0.symm hf₁ hf₁1 hf₁F hF₁
  obtain ⟨γ₂, hγ₂⟩ := exists_isSidePath hG hM hloc f₂ hf₂0.symm hf₂ hf₂1 hf₂F hF₂
  obtain ⟨S, hS, -⟩ := hM c
  obtain ⟨h, h0, htype, h1, hc⟩ := hT _ (hS.isOpen_image_quotient_mk.mem_nhds ⟨c, hS.1, rfl⟩)
  obtain ⟨ρ, hρ, hρc⟩ := exists_continuousOn_quotient_stabilizer hG hS hq h h0 htype h1 hc
  exact false_of_isSidePath hG hacyc (h₁.preimage hπ) (h₂.preimage hπ)
    (by rw [← preimage_union, hu, preimage_univ]) hγ₁ hγ₂ hρ hρc

end TopComb
