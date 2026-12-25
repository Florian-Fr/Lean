module

public import TopComb.TransformationGroups.SphereInvolutions.Orientation
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Orientations of fixed sets and local diffeomorphisms

* `TopComb.isFixedFrame_map_iff`: the differential of a local diffeomorphism that commutes with the
  given maps near a fixed point carries frames of the fixed set to frames of the fixed set;
* `TopComb.OrientsNear.map`: it carries local orientations to local orientations;
* `TopComb.FixedOrientation.Preserves`: a map preserves the orientations of the fixed sets;
* `TopComb.OrientsNear.comap`, `TopComb.FixedOrientation.comap`: the orientation induced by an
  equivariant local diffeomorphism.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Module Bundle

open scoped Manifold ContDiff

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] {k : ℕ}
  {T : M → M} {T' : M' → M'} {ψ : M' → M}

/-- The differentials of maps that commute near a fixed point. -/
theorem mfderiv_mfderiv_of_commute {y : M'} (hψ : MDifferentiableAt I' I ψ y)
    (hT' : MDifferentiableAt I' I' T' y) (hT : MDifferentiableAt I I T (ψ y)) (hy : T' y = y)
    (hc : ∀ᶠ z in 𝓝 y, ψ (T' z) = T (ψ z)) (v : TangentSpace I' y) :
    (mfderiv I I T (ψ y) (mfderiv I' I ψ y v) : E) =
      mfderiv I' I ψ y (mfderiv I' I' T' y v : E') := by
  have h1 : mfderiv I' I (ψ ∘ T') y = mfderiv I' I (T ∘ ψ) y :=
    Filter.EventuallyEq.mfderiv_eq hc
  have h2 : mfderiv I' I (ψ ∘ T') y v = mfderiv I' I ψ (T' y) (mfderiv I' I' T' y v) :=
    mfderiv_comp_apply y (hy.symm ▸ hψ) hT' v
  have h3 : mfderiv I' I (T ∘ ψ) y v = mfderiv I I T (ψ y) (mfderiv I' I ψ y v) :=
    mfderiv_comp_apply y hT hψ v
  have h4 : (mfderiv I' I (ψ ∘ T') y v : E) = mfderiv I' I (T ∘ ψ) y v := by rw [h1]; rfl
  exact (h3.symm.trans (h4.symm.trans h2)).trans (mfderiv_apply_congr_point ψ hy _)

/-- Frames of the fixed set are mapped to frames of the fixed set by a differential that is a linear
equivalence. -/
theorem isFixedFrame_map_iff_of_equiv {y : M'} (hψ : MDifferentiableAt I' I ψ y)
    (L : TangentSpace I' y ≃L[ℝ] TangentSpace I (ψ y)) (hL : ∀ v, L v = mfderiv I' I ψ y v)
    (hT' : MDifferentiableAt I' I' T' y) (hT : MDifferentiableAt I I T (ψ y)) (hy : T' y = y)
    (hc : ∀ᶠ z in 𝓝 y, ψ (T' z) = T (ψ z)) {b : Fin k → TangentSpace I' y} :
    IsFixedFrame I T (ψ y) (fun i => mfderiv I' I ψ y (b i)) ↔ IsFixedFrame I' T' y b := by
  have hcomm := mfderiv_mfderiv_of_commute hψ hT' hT hy hc
  have hspan : ∀ v : TangentSpace I' y,
      L v ∈ Submodule.span ℝ (range fun i => L (b i)) ↔
        v ∈ Submodule.span ℝ (range b) := fun v => by
    have : Submodule.span ℝ (range fun i => L (b i)) =
        (Submodule.span ℝ (range b)).map L.toLinearEquiv.toLinearMap := by
      rw [Submodule.map_span, ← range_comp]
      rfl
    rw [this]
    refine ⟨fun ⟨u, hu, h⟩ => ?_, fun h => ⟨v, h, rfl⟩⟩
    rwa [← L.injective h]
  have hfix : ∀ v : TangentSpace I' y, ((mfderiv I I T (ψ y) (L v) : E) = (L v : E)) ↔
      ((mfderiv I' I' T' y v : E') = (v : E')) := fun v => by
    have h1 : (mfderiv I I T (ψ y) (L v) : E) = L (mfderiv I' I' T' y v : E') := by
      rw [hL]
      exact (hcomm v).trans (hL _).symm
    rw [h1]
    exact L.injective.eq_iff
  simp only [← hL, IsFixedFrame]
  refine and_congr ⟨fun h => ?_, fun h => ?_⟩ ⟨fun h v => ?_, fun h w => ?_⟩
  · exact h.of_comp L.toLinearEquiv.toLinearMap
  · exact h.map' L.toLinearEquiv.toLinearMap (LinearEquiv.ker _)
  · rw [← hspan, h, hfix]
  · obtain ⟨v, rfl⟩ := L.surjective w
    rw [hspan, h, hfix]

/-- Frames of the fixed set are mapped to frames of the fixed set. -/
theorem isFixedFrame_map_iff {y : M'} (hψ : IsLocalDiffeomorphAt I' I ∞ ψ y)
    (hT' : MDifferentiableAt I' I' T' y) (hT : MDifferentiableAt I I T (ψ y)) (hy : T' y = y)
    (hc : ∀ᶠ z in 𝓝 y, ψ (T' z) = T (ψ z)) {b : Fin k → TangentSpace I' y} :
    IsFixedFrame I T (ψ y) (fun i => mfderiv I' I ψ y (b i)) ↔ IsFixedFrame I' T' y b :=
  isFixedFrame_map_iff_of_equiv (hψ.mdifferentiableAt (by simp))
    (hψ.mfderivToContinuousLinearEquiv (by simp)) (fun v => by
      rw [← hψ.mfderivToContinuousLinearEquiv_coe (by simp)]
      rfl) hT' hT hy hc

/-- **Local orientations are mapped to local orientations** by a local diffeomorphism that commutes
with the given maps near a fixed point. -/
theorem OrientsNear.map [IsManifold I 1 M] [IsManifold I' 1 M'] {x : M'}
    {P : ∀ y : M, (Fin k → TangentSpace I y) → Prop}
    {P' : ∀ y : M', (Fin k → TangentSpace I' y) → Prop} (h : OrientsNear I' T' P' x)
    (hx : T' x = x) (hψ : IsLocalDiffeomorphAt I' I ∞ ψ x)
    (hT' : ∀ᶠ y in 𝓝 x, MDifferentiableAt I' I' T' y)
    (hT : ∀ᶠ y in 𝓝 x, MDifferentiableAt I I T (ψ y))
    (hc : ∀ᶠ y in 𝓝 x, ψ (T' y) = T (ψ y))
    (hP : ∀ᶠ y in 𝓝 x, T' y = y → ∀ b, P' y b ↔ P (ψ y) fun i => mfderiv I' I ψ y (b i)) :
    OrientsNear I T P (ψ x) := by
  obtain ⟨V, hV, h⟩ := h
  obtain ⟨g, hsymm, hcont, hr⟩ : ∃ g : M → M', g (ψ x) = x ∧ ContinuousAt g (ψ x) ∧
      ∀ᶠ y in 𝓝 (ψ x), ψ (g y) = y :=
    ⟨hψ.localInverse, hψ.localInverse_left_inv hψ.localInverse_mem_target,
      hψ.continuousAt_localInverse, hψ.localInverse_eventuallyEq_right⟩
  have htend : Tendsto g (𝓝 (ψ x)) (𝓝 x) := by simpa only [ContinuousAt, hsymm] using hcont
  obtain ⟨U, hU, hinj⟩ := hψ.exists_mem_nhds_injOn
  have hTc : ContinuousAt T' x := hT'.self_of_nhds.continuousAt
  have hTx : ∀ᶠ y in 𝓝 x, T' y ∈ U := hTc.preimage_mem_nhds (by rwa [hx])
  refine ⟨fun y i => (mfderiv I' I ψ (g y) (V (g y) i) : E), fun i => ?_, ?_⟩
  · -- Continuity: the tangent map of `ψ` applied to a continuous section.
    have h1 : ContinuousAt (fun y => (⟨g y, V (g y) i⟩ : TangentBundle I' M')) (ψ x) := by
      refine ContinuousAt.comp (g := fun y => (⟨y, V y i⟩ : TangentBundle I' M')) ?_ hcont
      rw [hsymm]
      exact hV i
    have h2 : ContinuousAt (tangentMap I' I ψ) (⟨g (ψ x), V (g (ψ x)) i⟩ :
        TangentBundle I' M') :=
      ContMDiffAt.continuousAt_tangentMap (n := ∞) (by
        change ContMDiffAt I' I ∞ ψ (g (ψ x))
        rw [hsymm]
        exact hψ.contMDiffAt) (by simp)
    refine (ContinuousAt.comp (g := tangentMap I' I ψ)
      (f := fun y => (⟨g y, V (g y) i⟩ : TangentBundle I' M')) h2 h1).congr ?_
    filter_upwards [hr] with y hy
    exact tangentBundle_mk_congr hy _
  · have hev := ((h.and (hT'.and hT)).and ((hc.and hP).and
      (hTx.and (eventually_mem_set.2 hU)))).and (hc.eventually_nhds.and hψ.eventually)
    filter_upwards [htend.eventually hev, hr] with y hy hry hTy
    obtain ⟨⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6, h7⟩, h8, h11⟩ := hy
    set z := g y with hz
    have hTz : T' z = z := by
      refine hinj h6 h7 ?_
      rw [h4, hry, hTy]
    obtain ⟨h9, h10⟩ := h1 hTz
    have key : ∀ (w : M) (hw : ψ z = w), T w = w → IsFixedFrame I T w (fun i =>
        (mfderiv I' I ψ z (V z i) : E)) ∧ ∀ b : Fin k → TangentSpace I w, P w b ↔
          SameSide b fun i => (mfderiv I' I ψ z (V z i) : E) := by
      rintro w rfl _
      refine ⟨(isFixedFrame_map_iff h11 h2 h3 hTz h8).2 h9, fun b => ?_⟩
      let L := h11.mfderivToContinuousLinearEquiv (by simp)
      have hL : ∀ v, L v = mfderiv I' I ψ z v := fun v => by
        rw [← h11.mfderivToContinuousLinearEquiv_coe (by simp)]
        rfl
      have hb : b = fun i => mfderiv I' I ψ z (L.symm (b i)) := funext fun i => by
        rw [← hL]
        exact (L.apply_symm_apply _).symm
      rw [hb, ← h5 hTz, h10]
      simp only [← hL]
      exact (sameSide_map_iff (L := L.toLinearEquiv.toLinearMap) L.injective).symm
    exact key y hry hTy

/-- The differential of a local diffeomorphism as a linear equivalence. -/
theorem exists_continuousLinearEquiv_mfderiv {y : M'} (hψ : IsLocalDiffeomorphAt I' I ∞ ψ y) :
    ∃ L : TangentSpace I' y ≃L[ℝ] TangentSpace I (ψ y), ∀ v, L v = mfderiv I' I ψ y v :=
  ⟨hψ.mfderivToContinuousLinearEquiv (by simp), fun v => by
    rw [← hψ.mfderivToContinuousLinearEquiv_coe (by simp)]
    rfl⟩

theorem sameSide_mfderiv_iff {y : M'} (hψ : IsLocalDiffeomorphAt I' I ∞ ψ y)
    {b b' : Fin k → TangentSpace I' y} :
    SameSide (fun i => mfderiv I' I ψ y (b i)) (fun i => mfderiv I' I ψ y (b' i)) ↔
      SameSide b b' := by
  obtain ⟨L, hL⟩ := exists_continuousLinearEquiv_mfderiv hψ
  simp only [← hL]
  exact sameSide_map_iff (L := L.toLinearEquiv.toLinearMap) L.injective

/-- **Local orientations are pulled back to local orientations** by a local diffeomorphism that
commutes with the given maps near a fixed point. -/
theorem OrientsNear.comap [IsManifold I 1 M] [IsManifold I' 1 M'] {x : M'}
    {P : ∀ y : M, (Fin k → TangentSpace I y) → Prop}
    {P' : ∀ y : M', (Fin k → TangentSpace I' y) → Prop} (h : OrientsNear I T P (ψ x))
    (hx : T' x = x) (hψ : IsLocalDiffeomorphAt I' I ∞ ψ x)
    (hT' : ∀ᶠ y in 𝓝 x, MDifferentiableAt I' I' T' y)
    (hT : ∀ᶠ y in 𝓝 x, MDifferentiableAt I I T (ψ y))
    (hc : ∀ᶠ y in 𝓝 x, ψ (T' y) = T (ψ y))
    (hP : ∀ᶠ y in 𝓝 x, T' y = y → ∀ b, P' y b ↔ P (ψ y) fun i => mfderiv I' I ψ y (b i)) :
    OrientsNear I' T' P' x := by
  obtain ⟨g, hsymm, hg, hr, hl⟩ : ∃ g : M → M', g (ψ x) = x ∧ IsLocalDiffeomorphAt I I' ∞ g (ψ x) ∧
      (∀ᶠ y in 𝓝 (ψ x), ψ (g y) = y) ∧ ∀ᶠ y in 𝓝 x, g (ψ y) = y :=
    ⟨hψ.localInverse, hψ.localInverse_left_inv hψ.localInverse_mem_target,
      hψ.localInverse_isLocalDiffeomorphAt, hψ.localInverse_eventuallyEq_right,
      hψ.localInverse_eventuallyEq_left⟩
  have hgx : Tendsto g (𝓝 (ψ x)) (𝓝 x) := by
    simpa only [ContinuousAt, hsymm] using hg.contMDiffAt.continuousAt
  have hTx : Tendsto T' (𝓝 x) (𝓝 x) := by
    simpa only [ContinuousAt, hx] using hT'.self_of_nhds.continuousAt
  have key := h.map (T' := T) (T := T') (ψ := g) (P := P') (by rw [← hc.self_of_nhds, hx]) hg
    (by
      filter_upwards [hr, hgx.eventually hT] with z hz h1
      rwa [hz] at h1)
    (hgx.eventually hT') (by
      filter_upwards [hr, hgx.eventually hc, hgx.eventually (hTx.eventually hl)] with z hz h1 h2
      rw [← h2, h1, hz])
    (by
      filter_upwards [hr.eventually_nhds, hg.eventually, hgx.eventually hψ.eventually,
        hgx.eventually hP, hgx.eventually hc, hgx.eventually (hTx.eventually hl)]
        with z hz h1 h2 h3 h4 h5 hTz b
      have hz' := hz.self_of_nhds
      rw [h3 (by rw [← h5, h4, hz', hTz])]
      have hid : ∀ v : TangentSpace I z,
          (mfderiv I' I ψ (g z) (mfderiv I I' g z v) : E) = v := fun v => by
        have h6 := mfderiv_comp_apply (I'' := I) z (h2.mdifferentiableAt (by simp))
          (h1.mdifferentiableAt (by simp)) v
        refine h6.symm.trans ?_
        have h7 : mfderiv I I (ψ ∘ g) z = mfderiv I I (id : M → M) z :=
          Filter.EventuallyEq.mfderiv_eq hz
        refine (?_ : (mfderiv I I (ψ ∘ g) z v : E) = mfderiv I I (id : M → M) z v).trans ?_
        · rw [h7]
          rfl
        · rw [mfderiv_id]
          rfl
      have key : ∀ (w : M) (hw : z = w) (c : Fin k → E), (∀ i, c i = (b i : E)) →
          (P z b ↔ P w c) := by
        rintro w rfl c hc
        rw [show c = b from funext hc]
      exact key _ hz'.symm _ fun i => hid (b i))
  rwa [hsymm] at key

namespace FixedOrientation

variable [IsManifold I 1 M] [IsManifold I' 1 M']

/-- **Orientation-preserving maps** on the fixed sets: the differential of `ψ` maps positive frames
to positive frames. -/
def Preserves (o' : FixedOrientation I' T' k) (o : FixedOrientation I T k) (ψ : M' → M) : Prop :=
  ∀ x b, o'.Positive x b → o.Positive (ψ x) fun i => mfderiv I' I ψ x (b i)

theorem Preserves.positive_iff {o' : FixedOrientation I' T' k} {o : FixedOrientation I T k}
    (h : o'.Preserves o ψ) {x : M'} (hx : T' x = x) (hψ : IsLocalDiffeomorphAt I' I ∞ ψ x)
    (b : Fin k → TangentSpace I' x) :
    o.Positive (ψ x) (fun i => mfderiv I' I ψ x (b i)) ↔ o'.Positive x b := by
  obtain ⟨c, hc⟩ := o'.exists_positive hx
  rw [(h x c hc).iff_sameSide, hc.iff_sameSide, sameSide_mfderiv_iff hψ]

theorem Preserves.id (o : FixedOrientation I T k) : o.Preserves o id := fun x b hb => by
  simp only [mfderiv_id]
  exact hb

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M''] [IsManifold I'' 1 M'']
  {T'' : M'' → M''}

theorem Preserves.comp {o'' : FixedOrientation I'' T'' k} {o' : FixedOrientation I' T' k}
    {o : FixedOrientation I T k} {φ : M'' → M'} (hψ : o'.Preserves o ψ) (hφ : o''.Preserves o' φ)
    (hd : MDifferentiable I' I ψ) (hd' : MDifferentiable I'' I' φ) :
    o''.Preserves o (ψ ∘ φ) := fun x b hb => by
  have h1 := hψ _ _ (hφ x b hb)
  have h2 : (fun i => mfderiv I'' I (ψ ∘ φ) x (b i)) =
      fun i => mfderiv I' I ψ (φ x) (mfderiv I'' I' φ x (b i)) :=
    funext fun i => mfderiv_comp_apply x (hd _) (hd' x) (b i)
  rw [h2]
  exact h1

/-- **The induced orientation** under an equivariant local diffeomorphism. -/
def comap (o : FixedOrientation I T k)
    (hψ : IsLocalDiffeomorph I' I ∞ ψ) (hT' : MDifferentiable I' I' T')
    (hT : MDifferentiable I I T) (hc : ∀ x, ψ (T' x) = T (ψ x)) : FixedOrientation I' T' k where
  Positive x b := T' x = x ∧ o.Positive (ψ x) fun i => mfderiv I' I ψ x (b i)
  apply_eq_of_positive h := h.1
  orientsNear x hx := (o.orientsNear (ψ x) (by rw [← hc, hx])).comap hx (hψ x)
    (.of_forall hT') (.of_forall fun y => hT _) (.of_forall hc)
    (.of_forall fun y hy b => and_iff_right hy)

theorem comap_preserves (o : FixedOrientation I T k)
    (hψ : IsLocalDiffeomorph I' I ∞ ψ) (hT' : MDifferentiable I' I' T')
    (hT : MDifferentiable I I T) (hc : ∀ x, ψ (T' x) = T (ψ x)) :
    (o.comap hψ hT' hT hc).Preserves o ψ := fun _ _ h => h.2

/-- An equivariant local diffeomorphism with connected fixed set in the source that maps one
positive frame to a positive frame preserves the orientations. -/
theorem preserves_of_isPreconnected [FiniteDimensional ℝ E']
    {o' : FixedOrientation I' T' k} {o : FixedOrientation I T k}
    (hψ : IsLocalDiffeomorph I' I ∞ ψ) (hT' : MDifferentiable I' I' T')
    (hT : MDifferentiable I I T) (hc : ∀ x, ψ (T' x) = T (ψ x))
    (hF : IsPreconnected {x | T' x = x}) {x : M'} {b : Fin k → TangentSpace I' x}
    (h' : o'.Positive x b) (h : o.Positive (ψ x) fun i => mfderiv I' I ψ x (b i)) :
    o'.Preserves o ψ := by
  have : o' = o.comap hψ hT' hT hc :=
    eq_of_isPreconnected hF h' ⟨o'.apply_eq_of_positive h', h⟩
  rw [this]
  exact comap_preserves o hψ hT' hT hc

theorem Preserves.reverse [NeZero k] {o' : FixedOrientation I' T' k} {o : FixedOrientation I T k}
    (h : o'.Preserves o ψ) : o'.reverse.Preserves o.reverse ψ := fun x b hb => by
  have := h x _ hb
  rw [reverse_positive]
  have h1 := flipFrame_map (mfderiv I' I ψ x).toLinearMap b
  exact (congrArg (o.Positive (ψ x)) h1).mpr this

theorem Preserves.symm {o' : FixedOrientation I' T' k} {o : FixedOrientation I T k}
    (h : M' ≃ₘ^∞⟮I', I⟯ M) (hc : ∀ x, h (T' x) = T (h x)) (ho : o'.Preserves o h) :
    o.Preserves o' h.symm := fun y b hb => by
  have hy := o.apply_eq_of_positive hb
  have hx : T' (h.symm y) = h.symm y := by
    refine h.injective ((hc _).trans ?_)
    rw [h.apply_symm_apply, hy]
    exact (h.apply_symm_apply y).symm
  rw [← ho.positive_iff hx (h.isLocalDiffeomorph _)]
  have hid : ∀ v : TangentSpace I y,
      (mfderiv I' I h (h.symm y) (mfderiv I I' h.symm y v) : E) = v := fun v => by
    refine (mfderiv_comp_apply (I'' := I) y (h.mdifferentiable (by simp) _)
      (h.symm.mdifferentiable (by simp) y) v).symm.trans ?_
    have h7 : mfderiv I I (h ∘ h.symm) y = mfderiv I I (_root_.id : M → M) y :=
      Filter.EventuallyEq.mfderiv_eq (.of_forall h.apply_symm_apply)
    refine (?_ : (mfderiv I I (h ∘ h.symm) y v : E) = mfderiv I I (_root_.id : M → M) y v).trans ?_
    · rw [h7]
      rfl
    · rw [mfderiv_id]
      rfl
  have key : ∀ (w : M) (hw : y = w) (c : Fin k → E), (∀ i, c i = (b i : E)) →
      o.Positive w c := by
    rintro w rfl c hc
    rwa [show c = b from funext hc]
  exact key _ (h.apply_symm_apply y).symm _ fun i => hid (b i)

end FixedOrientation

end TopComb
