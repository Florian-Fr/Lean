module

public import TopComb.Manifold.OrientationCover
public import TopComb.Index.OrientationCalculus
public import TopComb.TransformationGroups.KnotSpaceFlat

/-!
# Orientations of manifolds with a reflection

Let `N` be a topological manifold with an involution `σ`, and let `U` be an open subset of `N` with
`U ∩ σ(U) = ∅` and `U ∪ σ(U)` dense, such that `σ` is a linear reflection in charts at the other
points. If `U` is orientable, then so is `N`
(`TopComb.OrientationCover.nonempty_homologicalOrientation_of_reflection`): the orientation of `U`
and the reversed image orientation of `σ(U)` extend over the other points. So the double of an
orientable manifold with boundary is orientable.

This is used for the doubles of the submanifolds of a half sphere in Section VI.7 of G. E. Bredon,
*Introduction to Compact Transformation Groups* (Academic Press, 1972), pp. 336–337.
-/

@[expose] public section

noncomputable section

open Filter Set Topology TauCeti

namespace TopComb.OrientationCover

variable {N E : Type} [TopologicalSpace N] [T2Space N] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E N] {d : ℕ}

/-- The lift of an open embedding `j` carries the section of the pullback `j^* o` to the section
of `o`. -/
theorem lift_mk_comap {U : Type} [TopologicalSpace U] [T2Space U] [ChartedSpace E U] {j : U → N}
    (hj : IsOpenEmbedding j) (o : HomologicalOrientation N E d) (u : U) :
    lift hj (⟨u, o.comap hj u⟩ : OrientationCover U E d) = ⟨j u, o (j u)⟩ :=
  congrArg (OrientationCover.mk (E := E) (j u)) (o.localOrientationEquiv_comap_apply hj u)

/-- **Extension of orientations over the complement of a dense set**: let `T` be a set of local
orientations of `N` with at most one element over every point, and let `V` be dense in `N`. If
every point of `N` lies in a chart with an orientation whose values over `V` belong to `T`, then
`N` is orientable. -/
theorem nonempty_homologicalOrientation_of_dense {T : Set (OrientationCover N E d)}
    (hT : InjOn proj T) {V : Set N} (hV : Dense V)
    (h : ∀ x, ∃ (f : E → N) (hf : IsOpenEmbedding f) (o : HomologicalOrientation E E d),
      x ∈ range f ∧ ∀ p, f p ∈ V → lift hf (⟨p, o p⟩ : OrientationCover E E d) ∈ T) :
    Nonempty (HomologicalOrientation N E d) := by
  choose f hf o hx hfV using h
  let H (x : N) := (hf x).toOpenPartialHomeomorph (f x)
  let G (x y : N) : OrientationCover N E d := lift (hf x) ⟨(H x).symm y, o x ((H x).symm y)⟩
  have hproj {x y : N} (hy : y ∈ range (f x)) : (G x y).proj = y :=
    (H x).right_inv (by simpa [H] using hy)
  have hG {x y : N} (hy : y ∈ range (f x)) : ContinuousAt (G x) y := by
    have h₁ : ContinuousAt (H x).symm y := (H x).continuousAt_symm (by simpa [H] using hy)
    exact ((continuous_lift (hf x)).comp
      (continuous_mk_homologicalOrientation (o x))).continuousAt.comp h₁
  have hGT {x y : N} (hy : y ∈ range (f x)) (hyV : y ∈ V) : G x y ∈ T :=
    hfV x _ (by rwa [show f x ((H x).symm y) = y from hproj hy])
  have heq {x x' y : N} (hy : y ∈ range (f x)) (hy' : y ∈ range (f x')) : G x y = G x' y := by
    refine tendsto_nhds_unique_of_frequently_eq (hG hy) (hG hy') ?_
    have h₁ : ∀ᶠ z in 𝓝 y, z ∈ range (f x) := (hf x).isOpen_range.mem_nhds hy
    have h₂ : ∀ᶠ z in 𝓝 y, z ∈ range (f x') := (hf x').isOpen_range.mem_nhds hy'
    refine ((mem_closure_iff_frequently.1 (hV y)).and_eventually (h₁.and h₂)).mono ?_
    rintro z ⟨hz, hz₁, hz₂⟩
    exact hT (hGT hz₁ hz) (hGT hz₂ hz) ((hproj hz₁).trans (hproj hz₂).symm)
  have hz (x : N) : ∃ z : LocalOrientation N x d, (⟨x, z⟩ : OrientationCover N E d) = G x x := by
    have := hproj (hx x)
    generalize G x x = q at this
    subst this
    exact ⟨q.orientation, rfl⟩
  choose z hz using hz
  refine ⟨homologicalOrientationOfContinuous z (continuous_iff_continuousAt.2 fun x => ?_)⟩
  refine (hG (hx x)).congr ?_
  filter_upwards [(hf x).isOpen_range.mem_nhds (hx x)] with y hy
  exact (heq hy (hx y)).trans (hz y).symm

/-- **Orientations of manifolds with a reflection**: let `σ` be an involution of `N` and
`j : U → N` an open embedding of an oriented manifold with `j(U) ∩ σ(j(U)) = ∅` and
`j(U) ∪ σ(j(U))` dense. Suppose that every point outside this set lies in a chart `f` in which `σ`
is a linear map of negative determinant and `f⁻¹(j(U))` is connected. Then `N` is orientable. -/
theorem nonempty_homologicalOrientation_of_reflection (hd : Module.finrank ℝ E = d) (σ : N ≃ₜ N)
    (hσ : ∀ x, σ (σ x) = x) {U : Type} [TopologicalSpace U] [T2Space U] [ChartedSpace E U]
    (oU : HomologicalOrientation U E d) {j : U → N} (hj : IsOpenEmbedding j)
    (hdisj : ∀ u u', σ (j u) ≠ j u') (hV : Dense {x | x ∈ range j ∨ σ x ∈ range j})
    (hcov : ∀ x, x ∉ range j → σ x ∉ range j → ∃ (f : E → N) (L : E ≃L[ℝ] E),
      IsOpenEmbedding f ∧ (L : E →L[ℝ] E).det < 0 ∧ (∀ p, σ (f p) = f (L p)) ∧
        IsPreconnected {p | f p ∈ range j} ∧ x ∈ range f) :
    Nonempty (HomologicalOrientation N E d) := by
  let s (u : U) : OrientationCover N E d := lift hj ⟨u, oU u⟩
  have hs : Continuous s := (continuous_lift hj).comp (continuous_mk_homologicalOrientation oU)
  let s' (u : U) : OrientationCover N E d := deck (lift σ.isOpenEmbedding (s u))
  have hch (u : U) : ∃ φ : E → U, IsOpenEmbedding φ ∧ u ∈ range φ := by
    obtain ⟨φ, hφ, h⟩ := exists_chart_at (E := E) (F := E) rfl u 0
    exact ⟨φ, hφ, 0, h⟩
  refine nonempty_homologicalOrientation_of_dense (T := range s ∪ range s') ?_ hV fun x => ?_
  · rintro _ (⟨u, rfl⟩ | ⟨u, rfl⟩) _ (⟨u', rfl⟩ | ⟨u', rfl⟩) h
    · exact congrArg s (hj.injective h)
    · exact (hdisj _ _ h.symm).elim
    · exact (hdisj _ _ h).elim
    · exact congrArg s' (hj.injective (σ.injective h))
  by_cases h₁ : x ∈ range j
  · obtain ⟨u, rfl⟩ := h₁
    obtain ⟨φ, hφ, p, rfl⟩ := hch u
    refine ⟨j ∘ φ, hj.comp hφ, oU.comap hφ, ⟨p, rfl⟩, fun q _ => .inl ⟨φ q, ?_⟩⟩
    rw [lift_comp hj hφ, lift_mk_comap]
  by_cases h₂ : σ x ∈ range j
  · obtain ⟨u, hu⟩ := h₂
    obtain ⟨φ, hφ, p, rfl⟩ := hch u
    refine ⟨σ ∘ (j ∘ φ), σ.isOpenEmbedding.comp (hj.comp hφ), -oU.comap hφ,
      ⟨p, (congrArg σ hu).trans (hσ x)⟩, fun q _ => .inr ⟨φ q, ?_⟩⟩
    change _ = lift _ (deck (⟨q, oU.comap hφ q⟩ : OrientationCover E E d))
    rw [lift_deck, lift_comp σ.isOpenEmbedding (hj.comp hφ), lift_comp hj hφ, lift_mk_comap]
  obtain ⟨f, L, hf, hL, hσf, hH, hx⟩ := hcov x h₁ h₂
  obtain ⟨O⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := E) hd
  have hLL (p : E) : L (L p) = p := hf.injective (by rw [← hσf, ← hσf, hσ])
  -- On the connected set `f⁻¹(j(U))` the given orientation is one of the two constant ones.
  have hO : ∃ O' : HomologicalOrientation E E d, ∀ u p, f p = j u →
      lift hf (⟨p, O' p⟩ : OrientationCover E E d) = s u := by
    have : PreconnectedSpace {p | f p ∈ range j} := isPreconnected_iff_preconnectedSpace.1 hH
    let u : {p | f p ∈ range j} → U := fun p => hj.isEmbedding.toHomeomorph.symm ⟨f p, p.2⟩
    have hu (p) : j (u p) = f p :=
      congrArg Subtype.val (hj.isEmbedding.toHomeomorph.apply_symm_apply ⟨f p, p.2⟩)
    have huc : Continuous u := by
      exact hj.isEmbedding.toHomeomorph.symm.continuous.comp
        ((hf.continuous.comp continuous_subtype_val).subtype_mk _)
    rcases isEmpty_or_nonempty {p | f p ∈ range j} with he | ⟨⟨p₀⟩⟩
    · exact ⟨O, fun v p h => (he.false ⟨p, v, h.symm⟩).elim⟩
    have key (O' : HomologicalOrientation E E d)
        (h : lift hf (⟨p₀, O' p₀⟩ : OrientationCover E E d) = s (u p₀)) :
        ∀ v p, f p = j v → lift hf (⟨p, O' p⟩ : OrientationCover E E d) = s v := by
      intro v p hp
      have hc := (isCoveringMap_proj (E := E) (M := N) (d := d)).eq_of_comp_eq
        (g₁ := fun q : {p | f p ∈ range j} => lift hf (⟨q, O' q⟩ : OrientationCover E E d))
        (g₂ := s ∘ u) (((continuous_lift hf).comp
          (continuous_mk_homologicalOrientation O')).comp continuous_subtype_val) (hs.comp huc)
        (funext fun q => (hu q).symm) p₀ h
      have hv : u ⟨p, v, hp.symm⟩ = v := hj.injective ((hu _).trans hp)
      exact (congrFun hc ⟨p, v, hp.symm⟩).trans (congrArg s hv)
    rcases eq_or_eq_deck hd (p := s (u p₀)) (q := lift hf ⟨p₀, O p₀⟩) (hu p₀).symm with h | h
    · exact ⟨O, key O h⟩
    · refine ⟨-O, key (-O) ?_⟩
      change lift hf (deck (⟨p₀, O p₀⟩ : OrientationCover E E d)) = _
      rw [lift_deck, h, deck_deck]
  obtain ⟨O', hO'⟩ := hO
  refine ⟨f, hf, O', hx, ?_⟩
  rintro p (⟨u, hu⟩ | ⟨u, hu⟩)
  · exact .inl ⟨u, (hO' u p hu.symm).symm⟩
  · refine .inr ⟨u, ?_⟩
    have h₁ := hO' u (L p) (by rw [← hσf, hu])
    have h₂ := lift_mk_comap L.toHomeomorph.isOpenEmbedding O' (L p)
    rw [OrientationCalculus.comap_continuousLinearEquiv_of_det_neg O' hd L hL] at h₂
    have h₃ : (⟨L (L p), O' (L (L p))⟩ : OrientationCover E E d) = ⟨p, O' p⟩ := by rw [hLL]
    change deck (lift σ.isOpenEmbedding (s u)) = _
    rw [← h₁, ← lift_comp, ← lift_deck, ← h₃]
    refine Eq.trans ?_ (congrArg (lift hf) h₂)
    rw [← lift_comp]
    exact lift_congr _ _ (funext hσf) _

end TopComb.OrientationCover
