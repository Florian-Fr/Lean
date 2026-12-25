module

public import TopComb.TransformationGroups.KnotOrientations.OrientedUniqueness

/-!
# Oriented `O(n)`-knot manifolds and oriented pairs, up to equivalence

G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972, p. 337.

* `TopComb.KnotOrientation.IsEquivalent`: equivariant diffeomorphisms that preserve the
  orientations of `M`, `M^G` and `M/G`;
* `TopComb.KnotOrientation.IsPairEquivalent`: diffeomorphisms of the pairs `(X, Σ)` that preserve
  the orientations of `X` and `Σ`, where `Σ` has the orientation of `M^G` (`φ` maps `M^G`
  diffeomorphically onto `Σ`);
* `TopComb.KnotOrientation.IsPairEquivalent.isEquivalent`: if the oriented pairs are equivalent, so
  are the oriented knot manifolds.
-/

@[expose] public section

noncomputable section

open Set Filter Function Matrix MulAction Manifold Topology Module

open scoped ContDiff Manifold

namespace TopComb

variable {n k : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) X] [IsManifold (𝓡∂ (k + 2 + 1)) ∞ X]
  {X' : Type} [TopologicalSpace X'] [T2Space X'] [CompactSpace X']
  [ChartedSpace (EuclideanHalfSpace (k + 2 + 1)) X'] [IsManifold (𝓡∂ (k + 2 + 1)) ∞ X']
  {Z : Set ((𝓡∂ (k + 2 + 1)).boundary X)} {Z' : Set ((𝓡∂ (k + 2 + 1)).boundary X')}
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + k))) M] [IsManifold (𝓡 (2 * n + k)) ∞ M]
  [MulAction (orthogonalGroup (Fin n) ℝ) M] {φ : M → X}
  {M' : Type} [TopologicalSpace M'] [T2Space M'] [CompactSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n + k))) M'] [IsManifold (𝓡 (2 * n + k)) ∞ M']
  [MulAction (orthogonalGroup (Fin n) ℝ) M'] {φ' : M' → X'}

/-- The frame `c` of `Σ` given by a tube with a frame. -/
def KnotTubePoint.submanifoldFrame (t : KnotTubePoint n Z φ) :
    Fin k → TangentSpace (𝓡∂ (k + 2 + 1)) t.basePoint := baseZeroFrame t.baseTube t.pt t.frame

variable (n) in
/-- **Maps that preserve the orientations of the orbit spaces.** The map induced by `f : M → M'` on
the orbit spaces carries the positive frames `dφ(v)` of `X` to the positive frames
`dφ'(df(v))` of `X'`. The condition concerns the points at which `φ` is a submersion: the induced
map of the orbit spaces is smooth off `Σ`, but need not be smooth at the points of `Σ`. -/
def PreservesOrbitOrientation (φ : M → X) (φ' : M' → X') (f : M → M') (o : OrbitOrientation k X)
    (o' : OrbitOrientation k X') : Prop :=
  ∀ (x : M) (v : Fin (3 + k) → TangentSpace (𝓡 (2 * n + k)) x),
    LinearIndependent (M := EuclideanSpace ℝ (Fin (k + 2 + 1))) ℝ
      (fun i ↦ mfderiv (𝓡 (2 * n + k)) (𝓡∂ (k + 2 + 1)) φ x (v i)) →
    (o.Positive (φ x) (fun i ↦ mfderiv (𝓡 (2 * n + k)) (𝓡∂ (k + 2 + 1)) φ x (v i)) ↔
      o'.Positive (φ' (f x)) fun i ↦ mfderiv (𝓡 (2 * n + k)) (𝓡∂ (k + 2 + 1)) φ' (f x)
        (mfderiv (𝓡 (2 * n + k)) (𝓡 (2 * n + k)) f x (v i)))

namespace KnotOrientation

/-- **Equivalence of oriented `O(n)`-knot manifolds** (Bredon, *Introduction to Compact
Transformation Groups*, p. 337): an equivariant diffeomorphism that preserves the orientations of
the manifolds, of the fixed point sets and of the orbit spaces. -/
def IsEquivalent (o : KnotOrientation n Z φ) (o' : KnotOrientation n Z' φ') : Prop :=
  ∃ f : M ≃ₘ⟮𝓡 (2 * n + k), 𝓡 (2 * n + k)⟯ M',
    (∀ (g : orthogonalGroup (Fin n) ℝ) p, f (g • p) = g • f p) ∧
      PreservesOrientation f o.total o'.total ∧ PreservesOrientation f o.fixedSet o'.fixedSet ∧
        PreservesOrbitOrientation n φ φ' f o.orbit o'.orbit

/-- **Equivalence of oriented pairs** (Bredon, *Introduction to Compact Transformation Groups*,
p. 337): a diffeomorphism `e : X ≅ X'` with `e(Σ) = Σ'` that preserves the orientations of `X` and
of `Σ`. The orientation of `Σ` is the one that corresponds to that of `M^G` under the map `φ`, which
is a diffeomorphism `M^G ≅ Σ`: a frame `c` of `Σ` given by a tube `(τ, κ)` is positive if the frame
of `M^G` given by `c` and `τ` is. -/
def IsPairEquivalent (o : KnotOrientation n Z φ) (o' : KnotOrientation n Z' φ') : Prop :=
  ∃ e : X ≃ₘ⟮𝓡∂ (k + 2 + 1), 𝓡∂ (k + 2 + 1)⟯ X',
    e '' (Subtype.val '' Z) = Subtype.val '' Z' ∧ PreservesOrientation e o.orbit o'.orbit ∧
      ∀ (t : KnotTubePoint n Z φ) (t' : KnotTubePoint n Z' φ'), t'.basePoint = e t.basePoint →
        (∀ i, (t'.submanifoldFrame i : EuclideanSpace ℝ (Fin (k + 2 + 1))) = mfderiv
          (𝓡∂ (k + 2 + 1)) (𝓡∂ (k + 2 + 1)) e t.basePoint (t.submanifoldFrame i)) →
        (o.fixedSet.Positive t.point t.fixedFrame ↔ o'.fixedSet.Positive t'.point t'.fixedFrame)

end KnotOrientation

omit [CompactSpace X] [IsManifold (𝓡∂ (k + 2 + 1)) ∞ X] [T2Space M] [CompactSpace M]
  [IsManifold (𝓡 (2 * n + k)) ∞ M] in
/-- The frames of `M^G` at a point are the frames given by the tubes. -/
theorem IsKnotOrbitMap.exists_fixedFrame_eq (hφ : IsKnotOrbitMap n Z φ) (h : IsKnotPair Z)
    (hn : 2 ≤ n) {x : M} {b : Fin k → TangentSpace (𝓡 (2 * n + k)) x}
    (hx : (-1 : orthogonalGroup (Fin n) ℝ) • x = x) (hb : IsFixedFrame (𝓡 (2 * n + k))
      (fun x : M ↦ (-1 : orthogonalGroup (Fin n) ℝ) • x) x b) :
    ∃ t : KnotTubePoint n Z φ, t.point = x ∧ ∀ i,
      (t.fixedFrame i : EuclideanSpace ℝ (Fin (2 * n + k))) = b i := by
  obtain ⟨t⟩ := hφ.nonempty_tubePoint h
  obtain ⟨y, rfl⟩ : x ∈ range fun y ↦ t.tube (0, y) := by
    rw [t.isKnotTube.range_zero_section hφ hn]
    exact (hφ.neg_smul_eq_iff hn).1 hx
  have hd := t.isKnotTube.isLocalDiffeomorph (0, y)
  let L := hd.mfderivToContinuousLinearEquiv (by simp)
  have hL : ∀ v, L v = mfderiv (𝓘(ℝ, FramePair n).prod (𝓡 k)) (𝓡 (2 * n + k)) t.tube (0, y) v :=
    fun v ↦ DFunLike.congr_fun (hd.mfderivToContinuousLinearEquiv_coe (by simp)) v
  let b' : Fin k → FramePair n × EuclideanSpace ℝ (Fin k) := fun i ↦ L.symm (b i)
  have hb' : ∀ i, mfderiv (𝓘(ℝ, FramePair n).prod (𝓡 k)) (𝓡 (2 * n + k)) t.tube (0, y) (b' i) =
      b i := fun i ↦ (hL _).symm.trans (L.apply_symm_apply (b i))
  have h1 : IsFixedFrame (𝓘(ℝ, FramePair n).prod (𝓡 k)) (fun q : FramePair n × t.Base ↦
      ((-1 : orthogonalGroup (Fin n) ℝ) • q.1, q.2)) (0, y) b' := by
    refine (isFixedFrame_map_iff hd (mdifferentiableAt_smul_prod _ _) (t.mdifferentiableAt_neg _)
      (by simp) (.of_forall fun _ ↦ t.isKnotTube.map_smul _ _ _)).1 ?_
    rwa [show (fun i ↦ mfderiv (𝓘(ℝ, FramePair n).prod (𝓡 k)) (𝓡 (2 * n + k)) t.tube (0, y)
      (b' i)) = b from funext hb']
  have h2 : ∀ i, b' i = (0, (b' i).2) := fun i ↦ by
    have h3 := (h1.2 (b' i)).1 (Submodule.subset_span ⟨i, rfl⟩)
    replace h3 := (mfderiv_smul_prod (-1 : orthogonalGroup (Fin n) ℝ) y (b' i)).symm.trans h3
    exact Prod.ext (framePair_eq_zero_of_neg (congrArg Prod.fst h3)) rfl
  have h3 : LinearIndependent ℝ fun i ↦ (b' i).2 := by
    have h4 : LinearIndependent ℝ b' := h1.1
    rw [show b' = LinearMap.inr ℝ (FramePair n) (EuclideanSpace ℝ (Fin k)) ∘ fun i ↦ (b' i).2 from
      funext h2] at h4
    exact h4.of_comp _
  refine ⟨t.move y (fun i ↦ (b' i).2) h3, rfl, fun i ↦ ?_⟩
  exact (congrArg _ (h2 i).symm).trans (hb' i)

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ EG HG) [I.Boundaryless]
  [ChartedSpace HG (orthogonalGroup (Fin n) ℝ)] [LieGroup I ∞ (orthogonalGroup (Fin n) ℝ)]
  [ContMDiffSMul I (𝓡 (2 * n + k)) ∞ (orthogonalGroup (Fin n) ℝ) M]
  [ContMDiffSMul I (𝓡 (2 * n + k)) ∞ (orthogonalGroup (Fin n) ℝ) M']

include I

omit [I.Boundaryless] [ContMDiffSMul I (𝓡 (2 * n + k)) ∞ (orthogonalGroup (Fin n) ℝ) M']
  [T2Space X'] [CompactSpace X'] [T2Space M'] [CompactSpace M'] in
/-- An equivariant diffeomorphism that covers a diffeomorphism of the pairs is an equivalence of the
oriented knot manifolds if it preserves the orientations of `X` and, for the frames given by the
tubes, those of `M^G`. -/
theorem KnotOrientation.isEquivalent_of_covers {o : KnotOrientation n Z φ}
    {o' : KnotOrientation n Z' φ'} (hφ : IsKnotOrbitMap n Z φ) (h : IsKnotPair Z) (hk : k ≠ 0)
    (hn : 2 ≤ n) (f : M ≃ₘ⟮𝓡 (2 * n + k), 𝓡 (2 * n + k)⟯ M')
    (hf : ∀ (g : orthogonalGroup (Fin n) ℝ) p, f (g • p) = g • f p)
    (e : X ≃ₘ⟮𝓡∂ (k + 2 + 1), 𝓡∂ (k + 2 + 1)⟯ X')
    (he : e '' (Subtype.val '' Z) = Subtype.val '' Z') (hfe : ∀ p, φ' (f p) = e (φ p))
    (heX : PreservesOrientation e o.orbit o'.orbit)
    (hF : ∀ t : KnotTubePoint n Z φ, o.fixedSet.Positive t.point t.fixedFrame ↔
      o'.fixedSet.Positive (t.map f hf e he hfe).point (t.map f hf e he hfe).fixedFrame) :
    o.IsEquivalent o' := by
  have : NeZero (2 * n + k) := ⟨by omega⟩
  have hsc := hφ.simplyConnectedSpace I h hk hn
  refine ⟨f, hf, ?_, fun x b hb ↦ ?_, fun x v hv ↦ ?_⟩
  · obtain ⟨t⟩ := hφ.nonempty_tubePoint h
    refine preservesOrientation_of_positive_iff f t.isFixedFrame_totalFrame ?_
    rw [← t.totalFrame_map f hf e he hfe]
    rcases Nat.even_or_odd n with h1 | h1
    · exact (o.total_iff_of_even h1 t).trans ((hF t).trans (o'.total_iff_of_even h1 _).symm)
    · refine (o.total_iff_of_odd h1 t).trans (Iff.trans ?_ (o'.total_iff_of_odd h1
        (t.map f hf e he hfe)).symm)
      rw [t.orbitFrame_map f hf e he hfe]
      exact heX _ _ t.isFixedFrame_orbitFrame
  · by_cases hx : (-1 : orthogonalGroup (Fin n) ℝ) • x = x
    · obtain ⟨t, rfl, ht⟩ := hφ.exists_fixedFrame_eq h hn hx hb
      obtain rfl : t.fixedFrame = b := funext ht
      rw [← t.fixedFrame_map f hf e he hfe]
      exact hF t
    · refine iff_of_false (fun h1 ↦ hx (o.fixedSet.apply_eq_of_positive h1)) fun h1 ↦ hx ?_
      exact f.injective ((hf _ x).trans (o'.fixedSet.apply_eq_of_positive h1))
  · -- The maps `φ` and `φ'` are differentiable at the points in question.
    have hx : MDifferentiableAt (𝓡 (2 * n + k)) (𝓡∂ (k + 2 + 1)) φ x := by
      by_contra h1
      refine hv.ne_zero (0 : Fin (3 + k)) ?_
      rw [mfderiv_zero_of_not_mdifferentiableAt h1]
      rfl
    have hx' : MDifferentiableAt (𝓡 (2 * n + k)) (𝓡∂ (k + 2 + 1)) φ' (f x) := by
      have h1 : φ' = e ∘ φ ∘ f.symm := funext fun p ↦ by
        rw [Function.comp_apply, Function.comp_apply, ← hfe, f.apply_symm_apply]
      rw [h1]
      refine (e.contMDiff.mdifferentiableAt (by simp)).comp (f x) (MDifferentiableAt.comp (f x) ?_
        (f.symm.contMDiff.mdifferentiableAt (by simp)))
      rwa [f.symm_apply_apply]
    have h1 := mfderiv_apply_of_eventually (g := φ' ∘ f) (f.contMDiff.mdifferentiableAt (by simp))
      hx' rfl (.of_forall fun _ ↦ rfl)
    have h2 := mfderiv_apply_of_eventually (g := φ' ∘ f) hx
      (e.contMDiff.mdifferentiableAt (by simp)) rfl (.of_forall hfe)
    have h3 := heX (φ x) _ ((isFixedFrame_id_iff (by simp; omega)).2 hv)
    refine h3.trans ⟨fun h4 ↦ h4.congr_point (hfe x).symm fun i ↦ (h1 _).symm.trans (h2 _),
      fun h4 ↦ h4.congr_point (hfe x) fun i ↦ (h2 _).symm.trans (h1 _)⟩

omit [T2Space X'] [CompactSpace X'] in
/-- **Oriented knot manifolds over equivalent oriented pairs are equivalent** (Bredon, *Introduction
to Compact Transformation Groups*, Theorem VI.7.2 (p. 335) and p. 337). -/
theorem KnotOrientation.IsPairEquivalent.isEquivalent {o : KnotOrientation n Z φ}
    {o' : KnotOrientation n Z' φ'} (H : o.IsPairEquivalent o') (hφ : IsKnotOrbitMap n Z φ)
    (hφ' : IsKnotOrbitMap n Z' φ') (h : IsKnotPair Z) (hk : k ≠ 0) (hn : 2 ≤ n) :
    o.IsEquivalent o' := by
  obtain ⟨e, he, heX, heF⟩ := H
  have he' : e.symm '' (Subtype.val '' Z') = Subtype.val '' Z := by
    rw [← he, ← image_comp]
    exact (image_congr fun x _ ↦ e.symm_apply_apply x).trans (image_id' _)
  obtain ⟨f, hf, g, hgZ, hfg, hg⟩ :=
    hφ.exists_diffeomorph_preserving I (hφ'.comp_diffeomorph e.symm he') h hk hn o.orbit
  have hfe : ∀ p, φ' (f p) = (g.trans e) (φ p) := fun p ↦
    (e.apply_symm_apply _).symm.trans (congrArg e (hfg p))
  have he₁ : g.trans e '' (Subtype.val '' Z) = Subtype.val '' Z' := by
    rw [← he]
    exact image_congr fun x hx ↦ congrArg e (hgZ x hx)
  refine isEquivalent_of_covers I hφ h hk hn f hf (g.trans e) he₁ hfe
    (g.coe_trans e ▸ hg.comp (by simp; omega) (by simp; omega) heX) fun t ↦ ?_
  -- The diffeomorphisms `e g` and `e` agree on `Σ`.
  have hb := t.isKnotTube.isBaseTube hφ hn
  have hge : ∀ u, g (t.baseTube (0, u)) = t.baseTube (0, u) := fun u ↦ hgZ _ (hb.mem_zero u)
  refine heF t _ (congrArg e (hge t.pt)) fun i ↦ ?_
  have h1 : MDifferentiableAt (𝓡 k) (𝓡∂ (k + 2 + 1)) (fun u ↦ t.baseTube (0, u)) t.pt :=
    (contMDiffOn_univ.1 (hb.contMDiffOn.comp (f := fun u ↦ ((0 : ℝ × ℂ), u))
      (contMDiff_const.prodMk contMDiff_id).contMDiffOn
        fun u _ ↦ le_refl (0 : ℝ))).mdifferentiableAt (by simp)
  have h2 := mfderiv_apply_of_eventually h1 (e.contMDiff.mdifferentiableAt (by simp)) rfl
    (.of_forall fun u ↦ congrArg e (hge u)) (t.frame i)
  exact (((t.map f hf (g.trans e) he₁ hfe).isKnotTube.isBaseTube hφ' hn).baseZeroFrame_eq _ _
    i).trans (h2.trans (congrArg _ (hb.baseZeroFrame_eq _ _ i).symm))

end TopComb
