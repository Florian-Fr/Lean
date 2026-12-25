module

public import TopComb.TransformationGroups.KnotOrientations.EquivariantIsotopies
public import TopComb.TransformationGroups.KnotOrientations.OrientedCorrespondence

/-!
# The oriented pair of an oriented `O(n)`-knot manifold

G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972, pp. 334-337.

* `TopComb.KnotOrientation.IsEquivalent.isPairEquivalent`: equivalent oriented `O(n)`-knot manifolds
  have equivalent oriented pairs;
* `TopComb.KnotOrientation.isEquivalent_iff`: oriented knot manifolds are equivalent if and only if
  their oriented pairs are.
-/

@[expose] public section

noncomputable section

open Set Filter Function Matrix MulAction Manifold Topology Module TauCeti TopologicalSpace

open scoped ContDiff Manifold ComplexConjugate

namespace TopComb

/-- Vectors with linearly independent images are linearly independent. -/
theorem linearIndependent_of_apply_eq {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {v : ι → E} {b : ι → F}
    (h : ∀ i, L (v i) = b i) (hb : LinearIndependent ℝ b) : LinearIndependent ℝ v :=
  LinearIndependent.of_comp L.toLinearMap ((funext h : L ∘ v = b) ▸ hb)

variable {n k : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) X] [IsManifold (𝓡∂ (k + 2 + 1)) ∞ X]
  {X' : Type} [TopologicalSpace X']
  [ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) X'] [IsManifold (𝓡∂ (k + 2 + 1)) ∞ X']
  {Z : Set ((𝓡∂ (k + 2 + 1)).boundary X)} {Z' : Set ((𝓡∂ (k + 2 + 1)).boundary X')}
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + k))) M] [IsManifold (𝓡 (2 * n + k)) ∞ M]
  [MulAction (orthogonalGroup (Fin n) ℝ) M] {φ : M → X} {φ' : M → X'}

omit [T2Space X] [CompactSpace X] [T2Space M] [CompactSpace M] [IsManifold (𝓡 (2 * n + k)) ∞ M] in
/-- **Smoothness off `Σ`** of an orbit map `φ` and of the comparison `h`, `h φ = φ'`, with another
orbit map. -/
theorem IsKnotOrbitMap.contMDiffAt_of_notMem (hφ : IsKnotOrbitMap n Z φ)
    (hφ' : IsKnotOrbitMap n Z' φ') (hn : 2 ≤ n) (hZ : IsClosed (Subtype.val '' Z : Set X))
    (hZ' : IsClosed (Subtype.val '' Z' : Set X')) {h : X → X'} (hh : ∀ p, h (φ p) = φ' p) :
    (∀ x ∉ (Subtype.val '' Z : Set X), ContMDiffAt (𝓡∂ (k + 2 + 1)) (𝓡∂ (k + 2 + 1)) ∞ h x) ∧
      ∀ p, φ p ∉ (Subtype.val '' Z : Set X) →
        ContMDiffAt (𝓡 (2 * n + k)) (𝓡∂ (k + 2 + 1)) ∞ φ p := by
  let W : Opens X := ⟨(Subtype.val '' Z)ᶜ, hZ.isOpen_compl⟩
  let W' : Opens X' := ⟨(Subtype.val '' Z')ᶜ, hZ'.isOpen_compl⟩
  let O : Opens M := ⟨φ ⁻¹' W, W.2.preimage hφ.toIsOrbitMap.continuous⟩
  let _ := opensMulAction (G := orthogonalGroup (Fin n) ℝ) O fun g p hp ↦ by
    change φ (g • p) ∈ W
    rw [hφ.toIsOrbitMap.map_smul]
    exact hp
  have hOO : ∀ p, p ∈ O ↔ φ' p ∈ W' := fun p ↦
    not_congr ((hφ.mem_fixedPoints_iff hn p).symm.trans (hφ'.mem_fixedPoints_iff hn p))
  have hψ := hφ.toIsSmoothOrbitMapOff.isSmoothOrbitMap_restrict (W := W) disjoint_compl_left
    (O := O) fun p ↦ Iff.rfl
  have hψ' := hφ'.toIsSmoothOrbitMapOff.isSmoothOrbitMap_restrict (W := W') disjoint_compl_left
    (O := O) hOO
  have hhW : ∀ w : W, h w ∈ W' := fun w ↦ by
    obtain ⟨p, hp⟩ := hφ.toIsOrbitMap.surjective w.1
    rw [← hp, hh, ← hOO]
    change φ p ∈ W
    rw [hp]
    exact w.2
  have h1 := hψ.contMDiff_of_comp_eq hψ' (j := fun w : W ↦ (⟨h w, hhW w⟩ : W'))
    fun p ↦ Subtype.ext (hh p)
  refine ⟨fun x hx ↦ ?_, fun p hp ↦ ?_⟩
  · have h2 : ContMDiffAt (𝓡∂ (k + 2 + 1)) (𝓡∂ (k + 2 + 1)) ∞ (fun w : W ↦ h w) ⟨x, hx⟩ :=
      contMDiff_subtype_val.contMDiffAt.comp _ (h1 ⟨x, hx⟩)
    exact contMDiffAt_subtype_iff.1 h2
  · have h2 : ContMDiffAt (𝓡 (2 * n + k)) (𝓡∂ (k + 2 + 1)) ∞ (fun p : O ↦ φ p) ⟨p, hp⟩ :=
      contMDiff_subtype_val.contMDiffAt.comp _ (hψ.contMDiff ⟨p, hp⟩)
    exact contMDiffAt_subtype_iff.1 h2

omit [T2Space X] [CompactSpace X] [T2Space M] [CompactSpace M] [IsManifold (𝓡 (2 * n + k)) ∞ M] in
/-- **The orbit map of a knot manifold is smooth.** -/
theorem IsKnotOrbitMap.contMDiff (hφ : IsKnotOrbitMap n Z φ) (hn : 2 ≤ n)
    (hZ : IsClosed (Subtype.val '' Z : Set X)) :
    ContMDiff (𝓡 (2 * n + k)) (𝓡∂ (k + 2 + 1)) ∞ φ := fun p ↦ by
  by_cases hp : φ p ∈ (Subtype.val '' Z : Set X)
  · obtain ⟨N, _, _, _, τ, κ, hτ⟩ := hφ.exists_tube
    have h1 := (hφ.mem_fixedPoints_iff hn p).2 hp
    rw [← hτ.range_zero_section hφ hn] at h1
    obtain ⟨y, rfl⟩ := h1
    have : Nonempty (FramePair n × N) := ⟨(0, y)⟩
    obtain ⟨τi, hττ, hτi⟩ := hτ.isLocalDiffeomorph.exists_leftInverse hτ.injective
    have h2 : ContMDiffOn (𝓡 (2 * n + k)) (𝓡∂ (k + 2 + 1)) ∞
        (fun x ↦ κ (gramTheta (τi x).1, (τi x).2)) (range τ) :=
      hτ.contMDiffOn_base.comp ((contDiff_gramTheta.contMDiff.comp_contMDiffOn
        (contMDiff_fst.comp_contMDiffOn hτi)).prodMk (contMDiff_snd.comp_contMDiffOn hτi))
        fun _ _ ↦ gramTheta_nonneg _
    refine (h2.congr ?_).contMDiffAt (hτ.isLocalDiffeomorph.isOpen_range.mem_nhds ⟨(0, y), rfl⟩)
    rintro _ ⟨q, rfl⟩
    rw [hττ, ← hτ.proj_eq]
  · exact (hφ.contMDiffAt_of_notMem hφ hn hZ hZ (h := id) fun _ ↦ rfl).2 p hp

omit [CompactSpace X] [IsManifold (𝓡∂ (k + 2 + 1)) ∞ X] [T2Space M] [CompactSpace M]
  [IsManifold (𝓡 (2 * n + k)) ∞ M] in
/-- There is a point at which the orbit map is a submersion. -/
theorem IsKnotOrbitMap.exists_linearIndependent (hφ : IsKnotOrbitMap n Z φ) (h : IsKnotPair Z)
    (hn : 2 ≤ n) (hφs : ContMDiff (𝓡 (2 * n + k)) (𝓡∂ (k + 2 + 1)) ∞ φ) :
    ∃ p, φ p ∉ (Subtype.val '' Z : Set X) ∧ ∃ v : Fin (3 + k) → TangentSpace (𝓡 (2 * n + k)) p,
      LinearIndependent (M := EuclideanSpace ℝ (Fin (k + 2 + 1))) ℝ
        fun i ↦ mfderiv (𝓡 (2 * n + k)) (𝓡∂ (k + 2 + 1)) φ p (v i) := by
  obtain ⟨t⟩ := hφ.nonempty_tubePoint h
  have hτ := t.isKnotTube
  obtain ⟨κi, hκi, hκκ⟩ := hτ.exists_base_inverse
  obtain ⟨z, hz⟩ := exists_gramTheta_eq hn (p := (1, 0)) zero_le_one
  have hz1 : 0 < (gramTheta z).1 := hz ▸ one_pos
  have hi : ∀ q : FramePair n × t.Base, κi (φ (t.tube q)) = (gramTheta q.1, q.2) := fun q ↦ by
    rw [hτ.proj_eq q.1 q.2, hκκ _ (gramTheta_nonneg _)]
  refine ⟨t.tube (z, t.pt), fun h1 ↦ ?_, ?_⟩
  · rw [← hτ.range_zero] at h1
    obtain ⟨y, hy⟩ := h1
    have h2 := congrArg (fun q ↦ q.1.1) ((hκκ (0, y) (le_refl (0 : ℝ))).symm.trans
      ((congrArg κi hy).trans (hi _)))
    exact hz1.ne h2
  have hd : MDifferentiableAt (𝓘(ℝ, FramePair n).prod (𝓡 k)) (𝓡∂ (k + 2 + 1))
      (φ ∘ t.tube) (z, t.pt) :=
    (hφs.comp hτ.isLocalDiffeomorph.contMDiff).mdifferentiableAt (by simp)
  have hκd : MDifferentiableAt (𝓡∂ (k + 2 + 1)) (𝓘(ℝ, ℝ × ℂ).prod (𝓡 k)) κi
      (φ (t.tube (z, t.pt))) :=
    (hκi.contMDiffAt (hτ.isOpen_base.mem_nhds ⟨_, gramTheta_nonneg z,
      (hτ.proj_eq z t.pt).symm⟩)).mdifferentiableAt (by simp)
  let L : FramePair n × EuclideanSpace ℝ (Fin k) →L[ℝ] (ℝ × ℂ) × EuclideanSpace ℝ (Fin k) :=
    mfderiv (𝓘(ℝ, FramePair n).prod (𝓡 k)) (𝓘(ℝ, ℝ × ℂ).prod (𝓡 k))
      (Prod.map (gramTheta (n := n)) (id : t.Base → t.Base)) (z, t.pt)
  have hL : L = (fderiv ℝ gramTheta z).prodMap (.id ℝ _) := by
    refine (mfderiv_prodMap (p := (z, t.pt)) (contDiff_gramTheta.differentiable (by simp)
      z).mdifferentiableAt (mdifferentiableAt_id (I := 𝓡 k) (x := t.pt))).trans ?_
    rw [mfderiv_id, mfderiv_eq_fderiv]
    rfl
  let B := finBasisOfFinrankEq ℝ ((ℝ × ℂ) × EuclideanSpace ℝ (Fin k)) (n := 3 + k)
    (by simp [Complex.finrank_real_complex])
  choose w hw using fun i ↦ surjective_fderiv_gramTheta hz1 (B i).1
  have hB : ∀ i, L (w i, (B i).2) = B i := fun i ↦ by
    rw [hL]
    exact Prod.ext (hw i) rfl
  refine ⟨fun i ↦ mfderiv (𝓘(ℝ, FramePair n).prod (𝓡 k)) (𝓡 (2 * n + k)) t.tube (z, t.pt)
    (w i, (B i).2), linearIndependent_of_apply_eq (mfderiv (𝓡∂ (k + 2 + 1))
      (𝓘(ℝ, ℝ × ℂ).prod (𝓡 k)) κi (φ (t.tube (z, t.pt)))) (fun i ↦ ?_) B.linearIndependent⟩
  have h2 := mfderiv_apply_of_eventually (g := φ ∘ t.tube) (a := (z, t.pt))
    ((hτ.isLocalDiffeomorph.contMDiff _).mdifferentiableAt (by simp))
    ((hφs _).mdifferentiableAt (by simp)) rfl (.of_forall fun _ ↦ rfl) (w i, (B i).2)
  have h3 := mfderiv_apply_of_eventually hd hκd rfl (.of_forall fun q ↦ (hi q).symm) (w i, (B i).2)
  exact (congrArg _ h2.symm).trans (h3.symm.trans (hB i))

/-- **The pair is well defined up to an isotopy** (compare Bredon, *Introduction to Compact
Transformation Groups*, p. 334). In addition to `TopComb.IsKnotOrbitMap.exists_diffeomorph_pair`,
the diffeomorphism `e` is induced by the end of an equivariant isotopy that fixes `M^G`. -/
theorem IsKnotOrbitMap.exists_diffeotopy_pair
    {EG : Type} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
    {HG : Type} [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG)
    [ChartedSpace HG (orthogonalGroup (Fin n) ℝ)] [LieGroup I ∞ (orthogonalGroup (Fin n) ℝ)]
    [ContMDiffSMul I (𝓡 (2 * n + k)) ∞ (orthogonalGroup (Fin n) ℝ) M]
    (hM : IsKnotManifold n k M) (hn : 2 ≤ n)
    (hφ : IsKnotOrbitMap n Z φ) (hφ' : IsKnotOrbitMap n Z' φ') (hZ : IsClosed Z)
    (hZ' : IsClosed Z') :
    ∃ (Ψ : Diffeotopy (𝓡 (2 * n + k)) ∞ M) (e : X ≃ₘ⟮𝓡∂ (k + 2 + 1), 𝓡∂ (k + 2 + 1)⟯ X'),
      (∀ (t : unitInterval) (g : orthogonalGroup (Fin n) ℝ) p, Ψ (t, g • p) = g • Ψ (t, p)) ∧
        e '' (Subtype.val '' Z) = Subtype.val '' Z' ∧ (∀ p, e (φ (Ψ.final p)) = φ' p) ∧
          ∀ p ∈ fixedPoints (orthogonalGroup (Fin n) ℝ) M, Ψ.final p = p := by
  obtain ⟨N, _, _, _, τ, κ, hτ⟩ := hφ.exists_tube
  obtain ⟨N', _, _, _, τ', κ', hτ'⟩ := hφ'.exists_tube
  have hZc : IsClosed (Subtype.val '' Z : Set X) :=
    ((𝓡∂ (k + 2 + 1)).isClosed_boundary_of_finiteDimensional
      (M := X)).isClosedEmbedding_subtypeVal.isClosedMap _ hZ
  have hZc' : IsClosed (Subtype.val '' Z' : Set X') :=
    ((𝓡∂ (k + 2 + 1)).isClosed_boundary_of_finiteDimensional
      (M := X')).isClosedEmbedding_subtypeVal.isClosedMap _ hZ'
  have hb := hτ.isBaseTube hφ hn
  have := hb.compactSpace hZc.isCompact
  have := hb.t2Space
  have hr := hτ.range_zero_section hφ hn
  have hr' := hτ'.range_zero_section hφ' hn
  obtain ⟨p₀, hp₀⟩ := hM.connected.nonempty
  have : Nonempty N := (range_nonempty_iff_nonempty.1 ⟨p₀, hr.symm ▸ hp₀⟩)
  have : Nonempty N' := (range_nonempty_iff_nonempty.1 ⟨p₀, hr'.symm ▸ hp₀⟩)
  obtain ⟨j, hj⟩ := hτ.exists_param hτ' (hr.trans hr'.symm)
  have hτj := hτ'.reparam j
  obtain ⟨Ψ, a, b, hΨ, ha, hb, hab, hab', hDτ⟩ := hM.exists_diffeotopy_tube I hn
    hτ.isLocalDiffeomorph hτ.injective hτ.map_smul hτj.isLocalDiffeomorph hτj.injective
    hτj.map_smul hj hr
  let D := Ψ.final
  have hD : ∀ (g : orthogonalGroup (Fin n) ℝ) x, D (g • x) = g • D x := fun g x ↦ by
    rw [Ψ.final_apply, Ψ.final_apply, hΨ]
  have hDs : ∀ (g : orthogonalGroup (Fin n) ℝ) x, D.symm (g • x) = g • D.symm x := fun g x ↦ by
    refine D.injective ?_
    change D _ = D _
    rw [hD, D.apply_symm_apply, D.apply_symm_apply]
  -- The orbit map `φ' ∘ D⁻¹` and its tube.
  have hφ₁ := hφ'.comp_equivariant D.symm hDs
  have hτ₁ := hτj.comp_equivariant D.symm hDs
  obtain ⟨e, he⟩ := hφ.toIsOrbitMap.exists_homeomorph
  obtain ⟨e₁, he₁⟩ := hφ₁.toIsOrbitMap.exists_homeomorph
  have hh : ∀ p, (e.symm.trans e₁) (φ p) = φ' (D.symm p) := fun p ↦ by
    rw [Homeomorph.trans_apply, ← he, e.symm_apply_apply, he₁]
    rfl
  have hh' : ∀ p, (e₁.symm.trans e) (φ' (D.symm p)) = φ p := fun p ↦ by
    rw [Homeomorph.trans_apply, ← he]
    refine congrArg e (e₁.symm_apply_eq.2 ?_)
    rw [he₁]
    rfl
  have h1 := hφ.contMDiff_of_comp_eq hφ₁ hn hZc hZc' hτ hτ₁ ha hb hab hab'
    (fun z y hz ↦ (hDτ z y hz).symm) hh
  have hinv : ∀ (z : FramePair n) y,
      frameRight (a y) (b y) (frameRight (conj (a y)) (b y) z) = z := fun z y ↦ by
    have h2 : conj (a y) * b y = 0 := by
      rcases mul_eq_zero.1 (hab' y) with h | h <;> simp [h]
    have h3 : conj (a y) * a y + b y * conj (b y) = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add, hab,
        Complex.ofReal_one]
    rw [frameRight_frameRight, h3, mul_comm (b y), h2, add_zero, frameRight_one]
  have h2 := hφ₁.contMDiff_of_comp_eq hφ hn hZc' hZc hτ₁ hτ
    (Complex.conjCLE.contDiff.contMDiff.comp ha) hb
    (fun y ↦ by rw [Function.comp_apply, Complex.conjCLE_apply, Complex.normSq_conj, hab])
    (fun y ↦ by
      rw [Function.comp_apply, Complex.conjCLE_apply]
      rcases mul_eq_zero.1 (hab' y) with h | h <;> simp [h])
    (fun z y hz ↦ by
      have h3 := hDτ (frameRight (conj (a y)) (b y) z) y (by
        rw [gramTheta_frameRight_of_isometry (by rw [Complex.normSq_conj, hab]) (by
          rcases mul_eq_zero.1 (hab' y) with h | h <;> simp [h]),
          norm_planeTurn (by rw [Complex.normSq_conj, hab]) (by
            rcases mul_eq_zero.1 (hab' y) with h | h <;> simp [h])]
        exact hz)
      rw [hinv] at h3
      exact h3) hh'
  refine ⟨Ψ, { toEquiv := (e.symm.trans e₁).toEquiv
               contMDiff_toFun := h1
               contMDiff_invFun := h2 }, hΨ, ?_, fun p ↦ ?_, fun p hp ↦ ?_⟩
  rotate_left
  · exact (hh _).trans (congrArg φ' (D.symm_apply_apply p))
  · obtain ⟨y, rfl⟩ : p ∈ range fun y ↦ τ (0, y) := hr ▸ hp
    have h3 := hDτ 0 y (by simp [gramTheta_eq_zero_iff.2 rfl])
    rwa [show frameRight (a y) (b y) (0 : FramePair n) = 0 by simp [frameRight], hj] at h3
  ext x
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨p, rfl⟩ := hφ.toIsOrbitMap.surjective x
    change (e.symm.trans e₁) (φ p) ∈ _
    rw [hh]
    exact (hφ₁.mem_fixedPoints_iff hn p).1 ((hφ.mem_fixedPoints_iff hn p).2 hx)
  · intro hx
    obtain ⟨p, rfl⟩ := hφ₁.toIsOrbitMap.surjective x
    exact ⟨φ p, (hφ.mem_fixedPoints_iff hn p).1 ((hφ₁.mem_fixedPoints_iff hn p).2 hx), hh p⟩

omit [CompactSpace X] [T2Space M] [CompactSpace M] in
/-- A diffeomorphism `e` of the pairs that is induced by the end of an equivariant isotopy preserves
the orientation if the orientations of `X` and `X'` agree at the points of `M` at which `φ` is a
submersion. -/
theorem IsKnotOrbitMap.preservesOrientation_of_diffeotopy (hφ : IsKnotOrbitMap n Z φ)
    (h : IsKnotPair Z) (hn : 2 ≤ n) {o : OrbitOrientation k X}
    {o' : OrbitOrientation k X'} (H : ∀ (p : M) (v : Fin (3 + k) → TangentSpace (𝓡 (2 * n + k)) p),
      LinearIndependent (M := EuclideanSpace ℝ (Fin (k + 2 + 1))) ℝ
        (fun i ↦ mfderiv (𝓡 (2 * n + k)) (𝓡∂ (k + 2 + 1)) φ p (v i)) →
      (o.Positive (φ p) (fun i ↦ mfderiv (𝓡 (2 * n + k)) (𝓡∂ (k + 2 + 1)) φ p (v i)) ↔
        o'.Positive (φ' p) fun i ↦ mfderiv (𝓡 (2 * n + k)) (𝓡∂ (k + 2 + 1)) φ' p (v i)))
    (Ψ : Diffeotopy (𝓡 (2 * n + k)) ∞ M) (e : X ≃ₘ⟮𝓡∂ (k + 2 + 1), 𝓡∂ (k + 2 + 1)⟯ X')
    (hΨ : ∀ (t : unitInterval) (g : orthogonalGroup (Fin n) ℝ) p, Ψ (t, g • p) = g • Ψ (t, p))
    (he : ∀ p, e (φ (Ψ.final p)) = φ' p) : PreservesOrientation e o o' := by
  have hZ : IsClosed (Subtype.val '' Z : Set X) := ((𝓡∂ (k + 2 + 1)
    ).isClosed_boundary_of_finiteDimensional (M := X)).isClosedEmbedding_subtypeVal.isClosedMap _
      h.isClosed
  have := h.contractible
  have : NeZero (3 + k) := ⟨by omega⟩
  have hφs := hφ.contMDiff hn hZ
  obtain ⟨p, hp, v, hv⟩ := hφ.exists_linearIndependent h hn hφs
  have hsm : ContMDiff ((𝓡∂ 1).prod (𝓡 (2 * n + k))) (𝓡∂ (k + 2 + 1)) ∞ (φ ∘ Ψ) :=
    hφs.comp Ψ.contMDiff
  have hst : ∀ t, ContMDiff (𝓡 (2 * n + k)) (𝓡∂ (k + 2 + 1)) ∞ fun q ↦ φ (Ψ (t, q)) := fun t ↦
    hsm.comp (contMDiff_const.prodMk contMDiff_id)
  -- The frames `d(φ Ψ_t)(v)` along the path `t ↦ φ(Ψ_t(p))`.
  have hf : ∀ t : unitInterval, IsFixedFrame (𝓡∂ (k + 2 + 1)) (id : X → X) (φ (Ψ (t, p))) fun i ↦
      mfderiv (𝓡 (2 * n + k)) (𝓡∂ (k + 2 + 1)) (fun q ↦ φ (Ψ (t, q))) p (v i) := fun t ↦ by
    have hφt := hφ.comp_equivariant (Ψ.timeSlice t) fun g q ↦ by
      rw [Ψ.timeSlice_apply, Ψ.timeSlice_apply, hΨ]
    let u : X → X := φ ∘ surjInv hφt.toIsOrbitMap.surjective
    have hu : ∀ q, u ((φ ∘ Ψ.timeSlice t) q) = φ q := fun q ↦ by
      obtain ⟨g, hg⟩ := (hφt.eq_iff _ _).1 (surjInv_eq hφt.toIsOrbitMap.surjective
        ((φ ∘ Ψ.timeSlice t) q))
      exact (congrArg φ hg.symm).trans (hφ.toIsOrbitMap.map_smul g q)
    have hpt : φ (Ψ.timeSlice t p) ∉ (Subtype.val '' Z : Set X) := fun h1 ↦
      hp ((hφ.mem_fixedPoints_iff hn p).1 ((hφt.mem_fixedPoints_iff hn p).2 h1))
    refine (isFixedFrame_id_iff (by simp; omega)).2 (linearIndependent_of_apply_eq
      (mfderiv (𝓡∂ (k + 2 + 1)) (𝓡∂ (k + 2 + 1)) u (φ (Ψ (t, p)))) (fun i ↦ ?_) hv)
    rw [Ψ.timeSlice_apply] at hpt
    exact (mfderiv_apply_of_eventually ((hst t).mdifferentiable (by simp) p)
      (((hφt.contMDiffAt_of_notMem hφ hn hZ hZ hu).1 _ hpt).mdifferentiableAt (by simp)) rfl
      (.of_forall fun q ↦ by rw [← Ψ.timeSlice_apply]; exact (hu q).symm) (v i)).symm
  have key := o.positive_iff_of_preconnected (Z := unitInterval) (γ := fun t ↦ φ (Ψ (t, p)))
    (hsm.continuous.comp (Continuous.prodMk_left p))
    (fun i ↦ continuous_mfderiv_family hsm (c := fun _ ↦ v i) continuous_id continuous_const)
    (fun _ ↦ rfl) hf 1 0
  have h0 : (fun q ↦ φ (Ψ (0, q))) = φ := funext fun q ↦ congrArg φ (Ψ.apply_zero q)
  have hd : ∀ i, (mfderiv (𝓡 (2 * n + k)) (𝓡∂ (k + 2 + 1)) (fun q ↦ φ (Ψ (0, q))) p (v i) :
      EuclideanSpace ℝ (Fin (k + 2 + 1))) = mfderiv (𝓡 (2 * n + k)) (𝓡∂ (k + 2 + 1)) φ p (v i) :=
    fun i ↦ congrArg (fun F : M → X ↦ (mfderiv (𝓡 (2 * n + k)) (𝓡∂ (k + 2 + 1)) F p (v i) :
      EuclideanSpace ℝ (Fin (k + 2 + 1)))) h0
  have he' : ∀ q, φ' q = e (φ (Ψ (1, q))) := fun q ↦ by rw [← he, Ψ.final_apply]
  have hd' : ∀ i, (mfderiv (𝓡 (2 * n + k)) (𝓡∂ (k + 2 + 1)) φ' p (v i) :
      EuclideanSpace ℝ (Fin (k + 2 + 1))) = mfderiv (𝓡∂ (k + 2 + 1)) (𝓡∂ (k + 2 + 1)) e
        (φ (Ψ (1, p))) (mfderiv (𝓡 (2 * n + k)) (𝓡∂ (k + 2 + 1)) (fun q ↦ φ (Ψ (1, q))) p (v i)) :=
    fun i ↦ mfderiv_apply_of_eventually ((hst 1).mdifferentiable (by simp) p)
      (e.contMDiff.mdifferentiableAt (by simp)) rfl (.of_forall he') (v i)
  have hp0 : φ (Ψ (0, p)) = φ p := congrArg φ (Ψ.apply_zero p)
  exact preservesOrientation_of_positive_iff e (hf 1) (key.trans (Iff.trans
    ⟨fun h1 ↦ h1.congr_point hp0 fun i ↦ (hd i).symm, fun h1 ↦ h1.congr_point hp0.symm hd⟩
    ((H p v hv).trans ⟨fun h1 ↦ h1.congr_point (he' p) fun i ↦ (hd' i).symm,
      fun h1 ↦ h1.congr_point (he' p).symm hd'⟩)))

variable {M' : Type} [TopologicalSpace M'] [T2Space M'] [CompactSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + k))) M'] [IsManifold (𝓡 (2 * n + k)) ∞ M']
  [MulAction (orthogonalGroup (Fin n) ℝ) M'] {ψ : M' → X'}

omit [T2Space M'] [CompactSpace M'] [IsManifold (𝓡 (2 * n + k)) ∞ M']
  [MulAction (orthogonalGroup (Fin n) ℝ) M'] in
/-- The frame `c` of `M^G` in terms of the map `u ↦ τ(0, u)`. -/
theorem zeroFrame_eq {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
    {τ : FramePair n × N → M'}
    (hτ : ContMDiff (𝓘(ℝ, FramePair n).prod (𝓡 k)) (𝓡 (2 * n + k)) ∞ τ) (y : N)
    (c : Fin k → TangentSpace (𝓡 k) y) (i : Fin k) :
    (zeroFrame τ y c i : EuclideanSpace ℝ (Fin (2 * n + k))) =
      mfderiv (𝓡 k) (𝓡 (2 * n + k)) (fun u ↦ τ (0, u)) y (c i) := by
  have h2 := mfderiv_apply_of_eventually (I := 𝓡 k) (g := fun u ↦ τ (0, u))
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id) (hτ.mdifferentiable (by simp) (0, y)) rfl
    (.of_forall fun _ ↦ rfl) (c i)
  exact (h2.trans (congrArg (fun L : EuclideanSpace ℝ (Fin k) →L[ℝ] FramePair n ×
    EuclideanSpace ℝ (Fin k) ↦ (mfderiv (𝓘(ℝ, FramePair n).prod (𝓡 k)) (𝓡 (2 * n + k)) τ (0, y)
      (L (c i)) : EuclideanSpace ℝ (Fin (2 * n + k)))) mfderiv_prod_right)).symm

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡∂ (k + 2 + 1)) ∞ X]
  [IsManifold (𝓡∂ (k + 2 + 1)) ∞ X'] [T2Space M] [CompactSpace M] [IsManifold (𝓡 (2 * n + k)) ∞ M]
  [T2Space M'] [CompactSpace M'] [IsManifold (𝓡 (2 * n + k)) ∞ M'] in
/-- The orientations of `Σ` and `M^G` correspond: let `f : M → M'` be an equivariant diffeomorphism
and let `e` be a diffeomorphism of the pairs with `e φ = ψ f` on `M^G`. If `e` carries the frame of
`Σ` given by the tube `t` to the one given by `t'`, then `f` carries the frame of `M^G` given by `t`
to the one given by `t'`. -/
theorem KnotTubePoint.fixedFrame_eq (hφ : IsKnotOrbitMap n Z φ) (hψ : IsKnotOrbitMap n Z' ψ)
    (hn : 2 ≤ n) (f : M ≃ₘ⟮𝓡 (2 * n + k), 𝓡 (2 * n + k)⟯ M')
    (hf : ∀ (g : orthogonalGroup (Fin n) ℝ) p, f (g • p) = g • f p)
    (e : X ≃ₘ⟮𝓡∂ (k + 2 + 1), 𝓡∂ (k + 2 + 1)⟯ X')
    (hfe : ∀ p ∈ fixedPoints (orthogonalGroup (Fin n) ℝ) M, ψ (f p) = e (φ p))
    (t : KnotTubePoint n Z φ) (t' : KnotTubePoint n Z' ψ) (hb : t'.basePoint = e t.basePoint)
    (hs : ∀ i, (t'.submanifoldFrame i : EuclideanSpace ℝ (Fin (k + 2 + 1))) = mfderiv
      (𝓡∂ (k + 2 + 1)) (𝓡∂ (k + 2 + 1)) e t.basePoint (t.submanifoldFrame i)) :
    f t.point = t'.point ∧ ∀ i, (t'.fixedFrame i : EuclideanSpace ℝ (Fin (2 * n + k))) =
      mfderiv (𝓡 (2 * n + k)) (𝓡 (2 * n + k)) f t.point (t.fixedFrame i) := by
  have hτ := t.isKnotTube
  have hτ' := t'.isKnotTube
  have : Nonempty t.Base := ⟨t.pt⟩
  have : Nonempty t'.Base := ⟨t'.pt⟩
  have hr := hτ.range_zero_section hφ hn
  obtain ⟨j, hj⟩ := hτ.exists_param (hτ'.comp_equivariant f hf) (hr.trans
    ((hτ'.comp_equivariant f hf).range_zero_section (hψ.comp_equivariant f hf) hn).symm)
  replace hj : ∀ y, f (t.tube (0, y)) = t'.tube (0, j y) := fun y ↦
    (congrArg f (hj y).symm).trans (f.apply_symm_apply _)
  have h0 : gramTheta (0 : FramePair n) = 0 := gramTheta_eq_zero_iff.2 rfl
  have hκ : ∀ y, e (t.baseTube (0, y)) = t'.baseTube (0, j y) := fun y ↦ by
    have h1 := hfe _ (hr ▸ mem_range_self y : t.tube (0, y) ∈ _)
    rwa [hj, hτ'.proj_eq, hτ.proj_eq, h0, eq_comm] at h1
  obtain ⟨κi, -, hκκ⟩ := hτ'.exists_base_inverse
  have hpt : j t.pt = t'.pt := congrArg Prod.snd ((hκκ (0, j t.pt) (le_refl (0 : ℝ))).symm.trans
    ((congrArg κi ((hκ t.pt).symm.trans hb.symm)).trans (hκκ (0, t'.pt) (le_refl (0 : ℝ)))))
  have hjd : MDifferentiableAt (𝓡 k) (𝓡 k) j t.pt := j.contMDiff.mdifferentiableAt (by simp)
  have hbd : ∀ {A : Type} [TopologicalSpace A] [ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) A]
      {S : Set ((𝓡∂ (k + 2 + 1)).boundary A)} {N : Type} [TopologicalSpace N]
      [ChartedSpace (EuclideanSpace ℝ (Fin k)) N] {κ : (ℝ × ℂ) × N → A},
      IsBaseTube S κ → ∀ y,
        MDifferentiableAt (𝓡 k) (𝓡∂ (k + 2 + 1)) (fun u ↦ κ (0, u)) y := fun hκ y ↦
    (contMDiffOn_univ.1 (hκ.contMDiffOn.comp (f := fun u ↦ ((0 : ℝ × ℂ), u))
      (contMDiff_const.prodMk contMDiff_id).contMDiffOn
        fun u _ ↦ le_refl (0 : ℝ))).mdifferentiableAt (by simp)
  have hbt := hτ.isBaseTube hφ hn
  have hbt' := hτ'.isBaseTube hψ hn
  have hc : ∀ i, (mfderiv (𝓡 k) (𝓡 k) j t.pt (t.frame i) : EuclideanSpace ℝ (Fin k)) =
      t'.frame i := fun i ↦ by
    have h1 := mfderiv_apply_of_eventually hjd (hbd hbt' t'.pt) hpt (.of_forall hκ) (t.frame i)
    have h2 := mfderiv_apply_of_eventually (hbd hbt t.pt) (e.contMDiff.mdifferentiableAt
      (by simp)) rfl (.of_forall fun _ ↦ rfl) (t.frame i)
    have h3 := (hbt'.baseZeroFrame_eq t'.pt (fun i ↦ mfderiv (𝓡 k) (𝓡 k) j t.pt (t.frame i))
      i).trans (h1.symm.trans (h2.trans ((congrArg _ (hbt.baseZeroFrame_eq _ _ i).symm).trans
        (hs i).symm)))
    exact congrArg Prod.snd (hτ'.injective_mfderivWithin t'.pt h3)
  have hs := hτ.isLocalDiffeomorph.contMDiff
  have hs' := hτ'.isLocalDiffeomorph.contMDiff
  refine ⟨(hj t.pt).trans (congrArg (fun y ↦ t'.tube (0, y)) hpt), fun i ↦ ?_⟩
  have h1 := mfderiv_apply_of_eventually (f := fun y ↦ t'.tube (0, y)) hjd ((hs'.comp
    (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) t'.pt) hpt
    (.of_forall hj) (t.frame i)
  have h2 := mfderiv_apply_of_eventually (ψ := fun y ↦ t.tube (0, y)) ((hs.comp
    (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) t.pt)
    (f.contMDiff.mdifferentiableAt (by simp)) rfl (.of_forall fun _ ↦ rfl) (t.frame i)
  exact (zeroFrame_eq hs' _ _ i).trans ((congrArg _ (hc i).symm).trans (h1.symm.trans (h2.trans
    (congrArg _ (zeroFrame_eq hs _ _ i).symm))))

section Main

variable {EG : Type} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type} [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG)
  [ChartedSpace HG (orthogonalGroup (Fin n) ℝ)] [LieGroup I ∞ (orthogonalGroup (Fin n) ℝ)]
  [ContMDiffSMul I (𝓡 (2 * n + k)) ∞ (orthogonalGroup (Fin n) ℝ) M]
  [T2Space X'] {o : KnotOrientation n Z φ} {o' : KnotOrientation n Z' ψ}

include I

omit [T2Space M'] [CompactSpace M'] in
/-- **Equivalent oriented knot manifolds have equivalent oriented pairs** (Bredon, *Introduction to
Compact Transformation Groups*, p. 337). -/
theorem KnotOrientation.IsEquivalent.isPairEquivalent (H : o.IsEquivalent o')
    (hφ : IsKnotOrbitMap n Z φ) (hψ : IsKnotOrbitMap n Z' ψ) (h : IsKnotPair Z)
    (h' : IsKnotPair Z') (hn : 2 ≤ n) : o.IsPairEquivalent o' := by
  obtain ⟨f, hf, -, hfF, hfX⟩ := H
  have hψ₁ := hψ.comp_equivariant f hf
  obtain ⟨Ψ, e, hΨ, he, heφ, hΨF⟩ := hφ.exists_diffeotopy_pair I (hφ.isKnotManifold h hn) hn hψ₁
    h.isClosed h'.isClosed
  refine ⟨e, he, hφ.preservesOrientation_of_diffeotopy h hn (fun p v hv ↦ ?_) Ψ e hΨ heφ,
    fun t t' hb hs ↦ ?_⟩
  · have hψs := hψ.contMDiff hn (((𝓡∂ (k + 2 + 1)).isClosed_boundary_of_finiteDimensional
      (M := X')).isClosedEmbedding_subtypeVal.isClosedMap _ h'.isClosed)
    have h1 := mfderiv_apply_of_eventually (g := ψ ∘ f) (f.contMDiff.mdifferentiableAt (by simp)
      (x := p)) (hψs.mdifferentiable (by simp) (f p)) rfl (.of_forall fun _ ↦ rfl)
    exact (hfX p v hv).trans ⟨fun h2 ↦ h2.congr_point rfl fun i ↦ h1 (v i),
      fun h2 ↦ h2.congr_point rfl fun i ↦ (h1 (v i)).symm⟩
  · obtain ⟨h1, h2⟩ := t.fixedFrame_eq hφ hψ hn f hf e
      (fun p hp ↦ (heφ p).symm.trans (congrArg (e ∘ φ) (hΨF p hp))) t' hb hs
    exact (hfF t.point t.fixedFrame t.isFixedFrame_fixedFrame).trans
      ⟨fun h3 ↦ h3.congr_point h1 h2, fun h3 ↦ h3.congr_point h1.symm fun i ↦ (h2 i).symm⟩

/-- **Oriented knot manifolds correspond to oriented pairs** (Bredon, *Introduction to Compact
Transformation Groups*, p. 337): two oriented `O(n)`-knot manifolds are equivalent if and only if
their oriented pairs are. The equivalences of the manifolds preserve the orientations of `M`, `M^G`
and `M/G`, those of the pairs the orientations of `X` and `Σ`. -/
theorem KnotOrientation.isEquivalent_iff [I.Boundaryless]
    [ContMDiffSMul I (𝓡 (2 * n + k)) ∞ (orthogonalGroup (Fin n) ℝ) M']
    (hφ : IsKnotOrbitMap n Z φ) (hψ : IsKnotOrbitMap n Z' ψ) (h : IsKnotPair Z)
    (h' : IsKnotPair Z') (hk : k ≠ 0) (hn : 2 ≤ n) : o.IsEquivalent o' ↔ o.IsPairEquivalent o' :=
  ⟨fun H ↦ H.isPairEquivalent I hφ hψ h h' hn, fun H ↦ H.isEquivalent I hφ hψ h hk hn⟩

end Main

end TopComb
