module

public import PaperLib.AlgebraicTopology.SimplicialComplex.NerveTheorem
public import TopComb.GromovHausdorff.CechInterleaving
public import TopComb.GromovHausdorff.Hausdorff
public import TopComb.Manifold.OpenSubset
public import TopComb.Manifold.FundamentalClassModTwo
public import TopComb.Riemannian.ConvexContractible
public import HausdorffGH.Interleaving

/-!
# Riemannian manifolds: Corollary 2.4, Theorem 1, Remark 5.2, Corollary 5.3

Theorem 1 of arXiv:2309.16648 (H. Adams, F. Frick, S. Majhi, N. McBride) for a connected closed
Riemannian manifold `M` of dimension `n`: Mathlib's `IsRiemannianManifold`, whose distance is the
Riemannian distance, compact and connected, modelled through a boundaryless model with corners on
a real normed space `E` of dimension `n`. Homology has coefficients in `ℤ/2`. The convexity radius
`ρ(M)` is `TopComb.convexityRadius M ∈ [0, ∞]` (Definition 2.2).

**Corollary 2.4 (homological form).** For `0 < t ≤ t' < ρ(M)` and `A ⊆ M` whose balls of radius `t`
cover `M`, the balls of radius `t` and `t'` around `A` are good covers of `M` (a nonempty finite
intersection is geodesically convex, hence contractible), so by the natural homological nerve
theorem `Hₙ(Č(A; t)) ≅ Hₙ(M) ≅ ℤ/2` and the inclusion `Č(A; t) ⊆ Č(A; t')` induces an isomorphism
in every degree (`corollary_2_4`, `corollary_2_4_inclusion`). If the balls around `A` miss a point,
their union is a proper open subset and `Hₙ(Č(A; t)) = 0` (Lemma 2.5).

**Theorem 1 (a)** is proved as printed, with the Čech interleaving of Lemma 2.1.

**Theorem 1 (b)** follows the printed chain of Vietoris–Rips complexes
`VR(M; ε) → VR(Y; δ + ε) → VR(X; r + δ + ε) ⊆ Č(X; r + δ + ε) ⊆ VR(X; 2r + 2δ + 2ε) →
VR(Y; 3r + 2δ + 2ε) ⊆ VR(M; 3r + 2δ + 2ε)` (Lemmas 4.1, 4.3), whose composite induces the map of
the inclusion `VR(M; ε) ⊆ VR(M; R)` in homology. Instead of Hausmann's theorem (Theorem 5.1), the
nonvanishing of this map on `Hₙ` for `R < ρ(M)` comes from the inclusions
`Č(M; ε/2) ⊆ VR(M; ε)` and `VR(M; R) ⊆ Č(M; R)`, whose composite with it is the inclusion of
Čech complexes, an isomorphism between copies of `Hₙ(M) ≠ 0`
(`map_vietorisRipsInclusion_ne_zero`).

## Main results

* `HausdorffGH.corollary_2_4`, `HausdorffGH.corollary_2_4_inclusion`: Corollary 2.4, homology.
* `HausdorffGH.theorem_1_a`, `HausdorffGH.theorem_1_b`, with `…_toReal` forms.
* `HausdorffGH.remark_5_2`, `HausdorffGH.remark_5_2_singleton`: Remark 5.2.
* `HausdorffGH.corollary_5_3`: Corollary 5.3.
-/

@[expose] public section

open Metric ENNReal AbstractSimplicialComplex CategoryTheory Limits AlgebraicTopology Module
  TopComb
open PreAbstractSimplicialComplex (SimplicialMap AreContiguous)
open scoped ContDiff Manifold
open Bundle

namespace HausdorffGH

/-- Singular homology with coefficients in `ℤ/2`, in degree `n`. -/
noncomputable abbrev Hz2 (n : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} (ZMod 2) :=
  (singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj (ModuleCat.of (ZMod 2) (ZMod 2))

/-- The map induced on `Hₙ(·; ℤ/2)` by a simplicial map. -/
noncomputable abbrev hmap (n : ℕ) {α β : Type} [DecidableEq β] {K : AbstractSimplicialComplex α}
    {L : AbstractSimplicialComplex β}
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex) :
    (Hz2 n).obj (TopCat.of (Realization K)) ⟶ (Hz2 n).obj (TopCat.of (Realization L)) :=
  (Hz2 n).map (TopCat.ofHom f.realizationMap)

lemma hmap_comp (n : ℕ) {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    {P : AbstractSimplicialComplex γ}
    (g : SimplicialMap L.toPreAbstractSimplicialComplex P.toPreAbstractSimplicialComplex)
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex) :
    hmap n (g.comp f) = hmap n f ≫ hmap n g := by
  simp only [hmap, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp,
    TopCat.ofHom_comp, Functor.map_comp]

lemma hmap_eq_of_areContiguous (n : ℕ) {α β : Type} [DecidableEq β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    {f g : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex}
    (h : AreContiguous f g) : hmap n f = hmap n g :=
  singularHomologyMap_realizationMap_eq_of_areContiguous (ModuleCat.{0} (ZMod 2))
    (ModuleCat.of (ZMod 2) (ZMod 2)) n h

/-- The open balls of radius `t` around the points of `A ⊆ M`. -/
noncomputable def ballsAround {M : Type} [MetricSpace M] (A : Set M) (t : ℝ) : A → Set M :=
  fun x ↦ ball (x : M) t

lemma ballsAround_nonempty {M : Type} [MetricSpace M] (A : Set M) {t : ℝ} (ht : 0 < t) :
    ∀ x, (ballsAround A t x).Nonempty := fun _ ↦ nonempty_ball.mpr ht

lemma ballsAround_isOpen {M : Type} [MetricSpace M] (A : Set M) (t : ℝ) :
    ∀ x, IsOpen (ballsAround A t x) := fun _ ↦ isOpen_ball

/-- The ambient Čech complex `Č(A; t)` is the nerve of the balls of radius `t` around `A`. -/
lemma cechComplex_eq_nerve_ballsAround {M : Type} [MetricSpace M] (A : Set M) {t : ℝ}
    (ht : 0 < t) : cechComplex A t ht = nerve (ballsAround A t) (ballsAround_nonempty A ht) :=
  cechComplex_eq_nerve A t ht

/-- `M` and `Set.univ : Set M` are at correspondence Gromov–Hausdorff distance `0`. -/
lemma correspondenceEGHDist_univ' {Z : Type} [MetricSpace Z] (X : Set Z) :
    correspondenceEGHDist X (Set.univ : Set Z) = correspondenceEGHDist X Z := by
  have h0 : correspondenceEGHDist Z (Set.univ : Set Z) = 0 := by
    have h := TopComb.correspondenceEGHDist_le_hausdorffEDist_range
      (isometry_id (α := Z)) (isometry_subtype_coe (s := (Set.univ : Set Z)))
    rwa [Subtype.range_coe, Set.range_id, hausdorffEDist_self, nonpos_iff_eq_zero] at h
  refine le_antisymm ?_ ?_
  · calc correspondenceEGHDist X (Set.univ : Set Z)
        ≤ correspondenceEGHDist X Z + correspondenceEGHDist Z (Set.univ : Set Z) :=
          correspondenceEGHDist_triangle _ _ _
      _ = correspondenceEGHDist X Z := by rw [h0, add_zero]
  · calc correspondenceEGHDist X Z
        ≤ correspondenceEGHDist X (Set.univ : Set Z) +
            correspondenceEGHDist (Set.univ : Set Z) Z :=
          correspondenceEGHDist_triangle _ _ _
      _ = correspondenceEGHDist X (Set.univ : Set Z) := by
          rw [correspondenceEGHDist_comm (↥(Set.univ : Set Z)) Z, h0, add_zero]

/-- If `ofReal a < x`, there is room for a positive increment. -/
lemma exists_pos_ofReal_add_lt {a : ℝ} {x : ℝ≥0∞} (h : ENNReal.ofReal a < x) :
    ∃ η > 0, ENNReal.ofReal (a + η) < x := by
  obtain ⟨c, hac, hcx⟩ := exists_between h
  have hct : c ≠ ⊤ := hcx.ne_top
  have hac' : a < c.toReal := by
    rw [← ofReal_toReal hct, ENNReal.ofReal_lt_ofReal_iff'] at hac
    exact hac.1
  refine ⟨c.toReal - a, by linarith, ?_⟩
  rwa [add_sub_cancel, ofReal_toReal hct]

/-- `x + x/2 = 3/2 · x` in `[0, ∞]`. -/
lemma add_half_eq_three_halves_mul (x : ℝ≥0∞) : x + x / 2 = 3 / 2 * x := by
  rcases eq_or_ne x ⊤ with rfl | hx
  · simp [ENNReal.top_div, ENNReal.mul_top]
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
    ENNReal.toReal_add hx (by finiteness)]
  simp [ENNReal.toReal_div, ENNReal.toReal_mul]
  ring

/-- `(2/3) · 6 = 4` in `[0, ∞]`. -/
lemma two_thirds_mul_six : (2 / 3 : ℝ≥0∞) * 6 = 4 := by
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
  simp [ENNReal.toReal_div]
  norm_num

/-- Isometric spaces are at correspondence Gromov–Hausdorff distance `0`. -/
lemma correspondenceEGHDist_eq_zero_of_isometryEquiv {X Y : Type} [MetricSpace X]
    [MetricSpace Y] (e : X ≃ᵢ Y) : correspondenceEGHDist X Y = 0 := by
  have h := TopComb.correspondenceEGHDist_le_hausdorffEDist_range e.isometry
    (isometry_id (α := Y))
  rwa [e.surjective.range_eq, Set.range_id, hausdorffEDist_self, nonpos_iff_eq_zero] at h

/-- A real lower bound for a finite extended real `G`, from an extended lower bound. -/
lemma le_toReal_of_ofReal_le {G X : ℝ≥0∞} (hG : G ≠ ⊤) {x : ℝ} (hx : ENNReal.ofReal x ≤ X)
    (h : X ≤ G) : x ≤ G.toReal := by
  rcases le_or_gt x 0 with h0 | h0
  · exact h0.trans toReal_nonneg
  · exact (ENNReal.ofReal_le_iff_le_toReal hG).mp (hx.trans h)

/-- `ofReal (a/2) = A/2` for `A = ofReal a`, `a ≥ 0`... in the form used for Hausdorff
distances: if `A ≠ ⊤`, then `ofReal (A.toReal / k) = A / k` for `k > 0`. -/
lemma ofReal_toReal_div {A : ℝ≥0∞} (hA : A ≠ ⊤) {k : ℝ} (hk : 0 < k) :
    ENNReal.ofReal (A.toReal / k) = A / ENNReal.ofReal k := by
  rw [ENNReal.ofReal_div_of_pos hk, ofReal_toReal hA]

/-! ### The Čech bypass: simplicial maps between Čech and Vietoris–Rips complexes -/

/-- The simplicial map `VR(M; t) → Č(M; t)`, the identity on vertices. -/
def vietorisRipsToCech (M : Type) [MetricSpace M] [DecidableEq M] {t : ℝ} (ht : 0 < t) :
    SimplicialMap (vietorisRipsComplex M t ht).toPreAbstractSimplicialComplex
      (cechComplex (Set.univ : Set M) t ht).toPreAbstractSimplicialComplex where
  toFun x := ⟨x, Set.mem_univ x⟩
  map_face' σ hσ := by
    refine ⟨hσ.1.image _, ?_⟩
    obtain ⟨x₀, hx₀⟩ := hσ.1
    refine ⟨x₀, fun y hy ↦ ?_⟩
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
    exact hσ.2 x₀ hx₀ y' hy'

/-- The simplicial map `Č(M; t/2) → VR(M; t)`, the identity on vertices. -/
noncomputable def cechToVietorisRips (M : Type) [MetricSpace M] [DecidableEq M] {t : ℝ}
    (ht : 0 < t) :
    SimplicialMap
      (cechComplex (Set.univ : Set M) (t / 2) (half_pos ht)).toPreAbstractSimplicialComplex
      (vietorisRipsComplex M t ht).toPreAbstractSimplicialComplex :=
  (vietorisRipsSubtypeInclusion (Set.univ : Set M) t ht).comp
    (SimplicialMap.inclusion ((cechComplex_le_vietorisRipsComplex _ _ _).trans
      (vietorisRipsComplex_mono _ _ ht (by linarith))))

lemma vietorisRipsToCech_comp {M : Type} [MetricSpace M] [DecidableEq M] {ε R : ℝ} (hε : 0 < ε)
    (hR : 0 < R) (h : ε ≤ R) :
    (vietorisRipsToCech M hR).comp ((vietorisRipsInclusion M hε hR h).comp
      (cechToVietorisRips M hε)) =
      cechComplexInclusion (Set.univ : Set M) (half_pos hε) hR (by linarith) :=
  DFunLike.coe_injective (funext fun _ ↦ by
    simp [vietorisRipsToCech, cechToVietorisRips, vietorisRipsInclusion, cechComplexInclusion,
      vietorisRipsSubtypeInclusion]
    rfl)

section Riemannian

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M]

include I

/-- Balls of radius `0 < t < ρ(M)` around the points of any `A ⊆ M` form a good family:
nonempty finite intersections are contractible. -/
lemma ballsAround_good (A : Set M) {t : ℝ} (ht : 0 < t)
    (htρ : ENNReal.ofReal t < convexityRadius M) :
    ∀ s : Finset A, s.Nonempty → (⋂ i ∈ s, ballsAround A t i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ s, ballsAround A t i) := fun s hs hne ↦
  contractibleSpace_biInter_ball I (fun x : A ↦ (x : M)) ht htρ s hs hne

/-- If the balls of radius `0 < t < ρ(M)` around `A` cover `M`, the nerve has
`Hₙ ≅ Hₙ(M) ≠ 0` (Corollary 2.4). -/
noncomputable def nerveIsoOfCover (A : Set M) {t : ℝ} (ht : 0 < t)
    (htρ : ENNReal.ofReal t < convexityRadius M) (hcover : (⋃ i, ballsAround A t i) = Set.univ)
    (k : ℕ) :
    (Hz2 k).obj (TopCat.of (Realization (nerve (ballsAround A t) (ballsAround_nonempty A ht)))) ≅
      (Hz2 k).obj (TopCat.of M) :=
  nerveHomologyIsoUnion _ (ballsAround_isOpen A t) (ballsAround_nonempty A ht)
      (ballsAround_good I A ht htρ) (ZMod 2) k ≪≫
    (Hz2 k).mapIso
      (TopCat.isoOfHomeo ((Homeomorph.setCongr hcover).trans (Homeomorph.Set.univ M)))

/-- If the balls of radius `t` around `A` cover `M` and `0 < t ≤ t' < ρ(M)`, the inclusion of
nerves induces an isomorphism in every degree (Corollary 2.4, homological form). -/
lemma isIso_Hz2_nerveInclusion (A : Set M) [DecidableEq A] {t t' : ℝ} (ht : 0 < t)
    (htt' : t ≤ t') (ht'ρ : ENNReal.ofReal t' < convexityRadius M)
    (hcover : (⋃ i, ballsAround A t i) = Set.univ) (k : ℕ) :
    IsIso ((Hz2 k).map (TopCat.ofHom (SimplicialMap.inclusion
      (nerve_mono (ballsAround_nonempty A ht) (ballsAround_nonempty A (ht.trans_le htt'))
        (fun _ ↦ ball_subset_ball htt'))).realizationMap)) := by
  have ht'' : 0 < t' := ht.trans_le htt'
  have htρ : ENNReal.ofReal t < convexityRadius M :=
    (ENNReal.ofReal_le_ofReal htt').trans_lt ht'ρ
  have hUV : ∀ x, ballsAround A t x ⊆ ballsAround A t' x := fun x ↦ ball_subset_ball htt'
  have hcover' : (⋃ i, ballsAround A t' i) = Set.univ :=
    Set.eq_univ_of_univ_subset (hcover ▸ Set.iUnion_mono hUV)
  have nat := nerveHomologyIsoUnion_hom_naturality (ballsAround A t) (ballsAround_isOpen A t)
    (ballsAround_nonempty A ht) (ballsAround_good I A ht htρ) (ballsAround A t')
    (ballsAround_isOpen A t') (ballsAround_nonempty A ht'') (ballsAround_good I A ht'' ht'ρ) hUV
    (ZMod 2) k
  have e1 : TopCat.ofHom (SimplicialMap.inclusion (nerve_mono (ballsAround_nonempty A ht)
      (ballsAround_nonempty A ht'') hUV)).realizationMap =
      TopCat.ofHom ⟨AbstractSimplicialComplex.realizationMap (nerve_mono
        (ballsAround_nonempty A ht) (ballsAround_nonempty A ht'') hUV),
        continuous_realizationMap _⟩ :=
    congrArg TopCat.ofHom (ContinuousMap.ext fun x ↦
      congrFun (PreAbstractSimplicialComplex.SimplicialMap.realizationMap_inclusion _) x)
  have e2 : (TopCat.ofHom ⟨Set.inclusion (Set.iUnion_mono hUV),
      continuous_inclusion (Set.iUnion_mono hUV)⟩ :
        TopCat.of ↥(⋃ i, ballsAround A t i) ⟶ TopCat.of ↥(⋃ i, ballsAround A t' i)) =
      (TopCat.isoOfHomeo (Homeomorph.setCongr (hcover.trans hcover'.symm))).hom := by
    ext x
    rfl
  rw [e1]
  rw [e2] at nat
  have : IsIso ((Hz2 k).map (TopCat.ofHom ⟨AbstractSimplicialComplex.realizationMap
      (nerve_mono (ballsAround_nonempty A ht) (ballsAround_nonempty A ht'') hUV),
      continuous_realizationMap _⟩) ≫ (nerveHomologyIsoUnion (ballsAround A t')
        (ballsAround_isOpen A t') (ballsAround_nonempty A ht'') (ballsAround_good I A ht'' ht'ρ)
          (ZMod 2) k).hom) := by
    rw [nat]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (nerveHomologyIsoUnion (ballsAround A t')
    (ballsAround_isOpen A t') (ballsAround_nonempty A ht'') (ballsAround_good I A ht'' ht'ρ)
    (ZMod 2) k).hom

/-- `isIso_Hz2_nerveInclusion` for complexes equal to the nerves. -/
lemma isIso_Hz2_inclusion_of_eq_nerve (A : Set M) [DecidableEq A]
    {K L : AbstractSimplicialComplex A} (hKL : K ≤ L) {t t' : ℝ} (ht : 0 < t) (htt' : t ≤ t')
    (ht'ρ : ENNReal.ofReal t' < convexityRadius M)
    (hcover : (⋃ i, ballsAround A t i) = Set.univ) (k : ℕ)
    (hK : K = nerve (ballsAround A t) (ballsAround_nonempty A ht))
    (hL : L = nerve (ballsAround A t') (ballsAround_nonempty A (ht.trans_le htt'))) :
    IsIso ((Hz2 k).map (TopCat.ofHom (SimplicialMap.inclusion hKL).realizationMap)) := by
  subst hK hL
  exact isIso_Hz2_nerveInclusion I A ht htt' ht'ρ hcover k

/-! ### Corollary 2.4 -/

/-- **Corollary 2.4 of arXiv:2309.16648**, homological form. If `0 < t < ρ(M)` and the balls of
radius `t` around `A ⊆ M` cover `M` (for instance `A = M`), then `Hₖ(Č(A; t); ℤ/2) ≅ Hₖ(M; ℤ/2)`
in every degree `k`. -/
noncomputable def corollary_2_4 (A : Set M) {t : ℝ} (ht : 0 < t)
    (htρ : ENNReal.ofReal t < convexityRadius M) (hcover : ∀ z : M, ∃ a ∈ A, dist z a < t)
    (k : ℕ) :
    (Hz2 k).obj (TopCat.of (Realization (cechComplex A t ht))) ≅ (Hz2 k).obj (TopCat.of M) :=
  eqToIso (by rw [cechComplex_eq_nerve_ballsAround]) ≪≫
    nerveIsoOfCover I A ht htρ (Set.eq_univ_of_forall fun z ↦ by
      obtain ⟨a, ha, hza⟩ := hcover z
      exact Set.mem_iUnion.mpr ⟨⟨a, ha⟩, mem_ball.mpr hza⟩) k

/-- **Corollary 2.4 of arXiv:2309.16648**, the inclusion, homological form. If
`0 < t ≤ t' < ρ(M)` and the balls of radius `t` around `A ⊆ M` cover `M`, the inclusion
`Č(A; t) ⊆ Č(A; t')` induces an isomorphism on `Hₖ(·; ℤ/2)` in every degree `k`. -/
theorem corollary_2_4_inclusion (A : Set M) [DecidableEq A] {t t' : ℝ} (ht : 0 < t)
    (htt' : t ≤ t') (ht'ρ : ENNReal.ofReal t' < convexityRadius M)
    (hcover : ∀ z : M, ∃ a ∈ A, dist z a < t) (k : ℕ) :
    IsIso ((Hz2 k).map (TopCat.ofHom
      (cechComplexInclusion A ht (ht.trans_le htt') htt').realizationMap)) := by
  have hc : (⋃ i, ballsAround A t i) = Set.univ := Set.eq_univ_of_forall fun z ↦ by
    obtain ⟨a, ha, hza⟩ := hcover z
    exact Set.mem_iUnion.mpr ⟨⟨a, ha⟩, mem_ball.mpr hza⟩
  exact isIso_Hz2_inclusion_of_eq_nerve I A (cechComplex_mono A ht (ht.trans_le htt') htt') ht htt'
    ht'ρ hc k (cechComplex_eq_nerve_ballsAround A ht)
    (cechComplex_eq_nerve_ballsAround A (ht.trans_le htt'))

variable [ConnectedSpace M]

omit [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M] in
/-- `Hₙ(M; ℤ/2) ≠ 0`. -/
lemma not_isZero_Hz2_self : ¬ IsZero ((Hz2 (finrank ℝ E)).obj (TopCat.of M)) := by
  let := chartedSpaceOfBoundaryless I M
  exact not_isZero_singularHomology_zmod_two E rfl

/-- If the balls of radius `0 < t < ρ(M)` around `A` do not cover `M`, the nerve has `Hₙ = 0`
(Lemma 2.5 and the nerve theorem). -/
lemma isZero_Hz2_nerve (A : Set M) {t : ℝ} (ht : 0 < t)
    (htρ : ENNReal.ofReal t < convexityRadius M)
    (hcover : (⋃ i, ballsAround A t i) ≠ Set.univ) :
    IsZero ((Hz2 (finrank ℝ E)).obj
      (TopCat.of (Realization (nerve (ballsAround A t) (ballsAround_nonempty A ht))))) := by
  let := chartedSpaceOfBoundaryless I M
  refine isZero_singularHomology_nerve_of_isZero_union _ (ballsAround_isOpen A t)
    (ballsAround_nonempty A ht) (ballsAround_good I A ht htρ) (ZMod 2) _ ?_
  exact isZero_singularHomology_opens_of_ne_univ (ModuleCat.of (ZMod 2) (ZMod 2)) rfl
    ⟨⋃ i, ballsAround A t i, isOpen_iUnion (ballsAround_isOpen A t)⟩ hcover le_rfl

/-- If the balls of radius `0 < t < ρ(M)` around `A` cover `M`, the nerve has `Hₙ ≠ 0`. -/
lemma not_isZero_Hz2_nerve (A : Set M) {t : ℝ} (ht : 0 < t)
    (htρ : ENNReal.ofReal t < convexityRadius M) (hcover : (⋃ i, ballsAround A t i) = Set.univ) :
    ¬ IsZero ((Hz2 (finrank ℝ E)).obj
      (TopCat.of (Realization (nerve (ballsAround A t) (ballsAround_nonempty A ht))))) :=
  fun h ↦ not_isZero_Hz2_self I (h.of_iso (nerveIsoOfCover I A ht htρ hcover _).symm)

/-- If the balls of radius `0 < t < ρ(M)` around `A` miss a point of `M`, then
`Hₙ(Č(A; t); ℤ/2) = 0`. -/
lemma isZero_Hz2_cechComplex (A : Set M) {t : ℝ} (ht : 0 < t)
    (htρ : ENNReal.ofReal t < convexityRadius M) {z : M} (hz : ∀ a ∈ A, t ≤ dist z a) :
    IsZero ((Hz2 (finrank ℝ E)).obj (TopCat.of (Realization (cechComplex A t ht)))) := by
  rw [cechComplex_eq_nerve_ballsAround]
  refine isZero_Hz2_nerve I A ht htρ fun h ↦ ?_
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (h ▸ Set.mem_univ z)
  exact (not_lt.mpr (hz a a.2)) (mem_ball.mp ha)

/-- The ambient Čech complex of `M` itself at a scale `0 < t < ρ(M)` has `Hₙ ≠ 0`. -/
lemma not_isZero_Hz2_cechComplex_univ {t : ℝ} (ht : 0 < t)
    (htρ : ENNReal.ofReal t < convexityRadius M) :
    ¬ IsZero ((Hz2 (finrank ℝ E)).obj
      (TopCat.of (Realization (cechComplex (Set.univ : Set M) t ht)))) :=
  fun h ↦ not_isZero_Hz2_self I (h.of_iso (corollary_2_4 I Set.univ ht htρ
    (fun z ↦ ⟨z, Set.mem_univ z, by simpa using ht⟩) _).symm)

/-- The inclusion `Č(M; t) ⊆ Č(M; t')` for `0 < t ≤ t' < ρ(M)` is nonzero on `Hₙ(·; ℤ/2)`. -/
lemma hmap_cechComplexInclusion_univ_ne_zero [DecidableEq M] {t t' : ℝ} (ht : 0 < t)
    (htt' : t ≤ t') (ht'ρ : ENNReal.ofReal t' < convexityRadius M) :
    hmap (finrank ℝ E)
      (cechComplexInclusion (Set.univ : Set M) ht (ht.trans_le htt') htt') ≠ 0 := by
  intro h0
  have hiso := corollary_2_4_inclusion I (Set.univ : Set M) ht htt' ht'ρ
    (fun z ↦ ⟨z, Set.mem_univ z, by simpa using ht⟩) (finrank ℝ E)
  change IsIso (hmap (finrank ℝ E) _) at hiso
  rw [h0] at hiso
  exact not_isZero_Hz2_cechComplex_univ I ht
    ((ENNReal.ofReal_le_ofReal htt').trans_lt ht'ρ)
    ((isIsoZero_iff_source_target_isZero _ _).mp hiso).1

/-! ### The Čech bypass for Vietoris–Rips complexes of `M` -/

/-- **The Čech bypass of Hausmann's theorem.** For `0 < ε ≤ R < ρ(M)`, the inclusion
`VR(M; ε) ⊆ VR(M; R)` is nonzero on `Hₙ(·; ℤ/2)`: composed with `Č(M; ε/2) ⊆ VR(M; ε)` and
`VR(M; R) ⊆ Č(M; R)` it is the inclusion of Čech complexes, an isomorphism between nonzero
groups (Corollary 2.4). -/
lemma map_vietorisRipsInclusion_ne_zero [DecidableEq M] {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R)
    (h : ε ≤ R) (hRρ : ENNReal.ofReal R < convexityRadius M) :
    hmap (finrank ℝ E) (vietorisRipsInclusion M hε hR h) ≠ 0 := by
  intro h0
  apply hmap_cechComplexInclusion_univ_ne_zero I (half_pos hε) (by linarith) hRρ
  rw [← vietorisRipsToCech_comp hε hR h, hmap_comp, hmap_comp, h0, comp_zero, zero_comp]

/-! ### Theorem 1 (a) -/

/-- **The core of Theorem 1 (a)**, in real numbers. If `2 d_GH(X, M) < r`, `ε > 0` and
`3r + 2ε < ρ(M)`, then the balls of radius `r + ε` around `X` cover `M`. -/
lemma forall_exists_dist_lt_of_cech (X : Set M) {r ε : ℝ} (hε : 0 < ε)
    (hr : 2 * correspondenceEGHDist X M < ENNReal.ofReal r)
    (hρ : ENNReal.ofReal (3 * r + 2 * ε) < convexityRadius M) :
    ∀ z : M, ∃ x ∈ X, dist z x < r + ε := by
  classical
  have hr0 : 0 < r := ENNReal.ofReal_pos.mp (bot_le.trans_lt hr)
  by_contra hcon
  push Not at hcon
  obtain ⟨z, hz⟩ := hcon
  -- Lemma 2.1: `Č(M; ε) → Č(X; r + ε) → Č(M; 3r + 2ε)`.
  obtain ⟨hBar, gBar, hcont⟩ := exists_cech_interleaving_of_correspondenceEGHDist_lt X hr hε
  have heq := hmap_eq_of_areContiguous (finrank ℝ E) hcont
  have hle : ENNReal.ofReal (r + ε) < convexityRadius M :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hρ
  -- `Hₙ(Č(X; r + ε)) = 0`, since the balls around `X` miss `z`.
  have hX := isZero_Hz2_cechComplex I X (by positivity) hle hz
  rw [hmap_comp, hX.eq_of_tgt (hmap _ hBar) 0, zero_comp] at heq
  exact hmap_cechComplexInclusion_univ_ne_zero I hε (by linarith) hρ heq.symm

/-- **Theorem 1 (a) of arXiv:2309.16648.** For a connected closed Riemannian manifold `M` with
convexity radius `ρ(M)` and every subset `X ⊆ M`,
`d_GH(X, M) ≥ min {d_H(X, M)/2, ρ(M)/6}`. Distances and `ρ(M)` take values in `[0, ∞]`. -/
theorem theorem_1_a (X : Set M) :
    min (hausdorffEDist X Set.univ / 2) (convexityRadius M / 6) ≤ correspondenceEGHDist X M := by
  by_contra hlt
  push Not at hlt
  set G := correspondenceEGHDist X M
  set D := hausdorffEDist X Set.univ
  have h1 : 2 * G < D := by
    have := lt_of_lt_of_le hlt (min_le_left _ _)
    rwa [ENNReal.lt_div_iff_mul_lt (Or.inl two_ne_zero) (Or.inl ofNat_ne_top), mul_comm] at this
  have h2 : 6 * G < convexityRadius M := by
    have := lt_of_lt_of_le hlt (min_le_right _ _)
    rwa [ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl ofNat_ne_top), mul_comm] at this
  have hGtop : G ≠ ⊤ := fun h ↦ by simp [h] at h1
  set g := G.toReal
  have hg : G = ENNReal.ofReal g := (ofReal_toReal hGtop).symm
  have hg0 : 0 ≤ g := toReal_nonneg
  have h1' : ENNReal.ofReal (2 * g) < D := by
    rwa [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ← hg]
  have h2' : ENNReal.ofReal (6 * g) < convexityRadius M := by
    rwa [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ← hg]
  obtain ⟨η₁, hη₁, hη₁'⟩ := exists_pos_ofReal_add_lt h1'
  obtain ⟨η₂, hη₂, hη₂'⟩ := exists_pos_ofReal_add_lt h2'
  obtain ⟨η, hη, hηle₁, hηle₂⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ η₁ / 7 ∧ η ≤ η₂ / 7 :=
    ⟨min η₁ η₂ / 7, by positivity, div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num),
      div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)⟩
  -- `r = 2g + η` and `ε = η`.
  have hcover := forall_exists_dist_lt_of_cech I X (r := 2 * g + η) (ε := η) hη
    (show 2 * G < _ by
      rw [hg, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two,
        ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      linarith)
    ((ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hη₂')
  have hDle : D ≤ ENNReal.ofReal (2 * g + η + η) := by
    refine hausdorffEDist_le_of_mem_edist (fun x _ ↦ ⟨x, Set.mem_univ x, by simp⟩)
      (fun z _ ↦ ?_)
    obtain ⟨x, hx, hzx⟩ := hcover z
    exact ⟨x, hx, (edist_lt_ofReal.mpr hzx).le⟩
  exact absurd (hDle.trans_lt ((ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hη₁'))
    (lt_irrefl _)

/-! ### Theorem 1 (b) -/

/-- **The core of Theorem 1 (b)**, in real numbers. If `2 d_GH(X, Y) < r`,
`2 d_H(Y, M) < δ`, `ε > 0` and `3r + 2δ + 2ε < ρ(M)`, then the balls of radius `r + δ + ε`
around `X` cover `M`. -/
lemma forall_exists_dist_lt_of_vietorisRips (X Y : Set M) {r δ ε : ℝ} (hε : 0 < ε)
    (hr : 2 * correspondenceEGHDist X Y < ENNReal.ofReal r)
    (hδ : 2 * hausdorffEDist Y Set.univ < ENNReal.ofReal δ)
    (hρ : ENNReal.ofReal (3 * r + 2 * δ + 2 * ε) < convexityRadius M) :
    ∀ z : M, ∃ x ∈ X, dist z x < r + δ + ε := by
  classical
  have hr0 : 0 < r := ENNReal.ofReal_pos.mp (bot_le.trans_lt hr)
  have hδ0 : 0 < δ := ENNReal.ofReal_pos.mp (bot_le.trans_lt hδ)
  by_contra hcon
  push Not at hcon
  obtain ⟨z, hz⟩ := hcon
  set n := finrank ℝ E
  -- Lemma 4.3: `f : VR(M; ε) → VR(Y; δ + ε)`, with `ν = 3r + δ + ε`.
  obtain ⟨f, hf⟩ := lemma_4_3 Y hδ hε (ν := 3 * r + δ + ε) (by positivity)
  -- Lemma 4.1 with `ε' = δ + ε`, `ν' = r + δ + ε`.
  obtain ⟨h, g, hgh⟩ := lemma_4_1 (X := ↥X) (Y := ↥Y) hr (ε := δ + ε) (ν := r + (δ + ε))
    (by positivity) (by positivity)
  have e3 := hmap_eq_of_areContiguous n hf
  have e1 := hmap_eq_of_areContiguous n hgh
  -- The inclusion `VR(X; a) ⊆ VR(X; a + ν')` factors through `Č(X; a)`, `a = r + δ + ε`.
  have ha : 0 < r + (δ + ε) := by positivity
  have hfac : vietorisRipsInclusion (↥X) (r₁ := r + (δ + ε)) (r₂ := r + (δ + ε) + (r + (δ + ε)))
      ha (by positivity) (by linarith) =
      (SimplicialMap.inclusion ((cechComplex_le_vietorisRipsComplex X _ ha).trans
        (vietorisRipsComplex_mono (↥X) _ (by positivity) (by linarith)))).comp
        (SimplicialMap.inclusion (vietorisRipsComplex_le_cechComplex X _ ha)) :=
    DFunLike.coe_injective (funext fun _ ↦ by simp [vietorisRipsInclusion])
  have hle : ENNReal.ofReal (r + (δ + ε)) < convexityRadius M :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hρ
  have hCX := isZero_Hz2_cechComplex I X ha hle (z := z) (fun x hx ↦ by linarith [hz x hx])
  have hzeroX : hmap n (vietorisRipsInclusion (↥X) (r₁ := r + (δ + ε))
      (r₂ := r + (δ + ε) + (r + (δ + ε))) ha (by positivity) (by linarith)) = 0 := by
    rw [hfac, hmap_comp, hCX.eq_of_tgt (hmap n _) 0, zero_comp]
  -- The inclusion `VR(Y; δ + ε) ⊆ VR(Y; R)`, `R = δ + ε + ν`, is zero on `Hₙ`.
  have hsplit : vietorisRipsInclusion (↥Y) (r₁ := δ + ε) (r₂ := δ + ε + (3 * r + δ + ε))
      (by positivity) (by positivity) (by linarith) =
      (vietorisRipsInclusion (↥Y) (r₁ := 2 * r + (δ + ε) + (r + (δ + ε)))
        (r₂ := δ + ε + (3 * r + δ + ε)) (by positivity) (by positivity) (by linarith)).comp
      (vietorisRipsInclusion (↥Y) (r₁ := δ + ε) (r₂ := 2 * r + (δ + ε) + (r + (δ + ε)))
        (by positivity) (by positivity) (by linarith)) :=
    DFunLike.coe_injective (funext fun _ ↦ by simp [vietorisRipsInclusion])
  have hzeroY : hmap n (vietorisRipsInclusion (↥Y) (r₁ := δ + ε)
      (r₂ := δ + ε + (3 * r + δ + ε)) (by positivity) (by positivity) (by linarith)) = 0 := by
    rw [hsplit, hmap_comp, ← e1, hmap_comp, hmap_comp, hzeroX]
    simp only [comp_zero, zero_comp]
  -- Hence the inclusion `VR(M; ε) ⊆ VR(M; R)` is zero on `Hₙ`, contradicting the Čech bypass.
  rw [hmap_comp, hmap_comp, hzeroY] at e3
  simp only [comp_zero, zero_comp] at e3
  exact map_vietorisRipsInclusion_ne_zero I hε _ _
    ((ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hρ) e3.symm

/-- **Theorem 1 (b) of arXiv:2309.16648.** For a connected closed Riemannian manifold `M` with
convexity radius `ρ(M)` and all subsets `X, Y ⊆ M`,
`d_GH(X, Y) ≥ min {d_H(X, M)/2 - d_H(Y, M), ρ(M)/6 - 2/3 · d_H(Y, M)}`.
Distances and `ρ(M)` take values in `[0, ∞]`, and subtraction is truncated at `0`. -/
theorem theorem_1_b (X Y : Set M) :
    min (hausdorffEDist X Set.univ / 2 - hausdorffEDist Y Set.univ)
        (convexityRadius M / 6 - 2 / 3 * hausdorffEDist Y Set.univ) ≤
      correspondenceEGHDist X Y := by
  by_contra hlt
  push Not at hlt
  set G := correspondenceEGHDist X Y
  set δH := hausdorffEDist Y Set.univ
  set D := hausdorffEDist X Set.univ
  have h1 : G + δH < D / 2 := lt_tsub_iff_right.mp (lt_of_lt_of_le hlt (min_le_left _ _))
  have h2 : G + 2 / 3 * δH < convexityRadius M / 6 :=
    lt_tsub_iff_right.mp (lt_of_lt_of_le hlt (min_le_right _ _))
  have hGtop : G ≠ ⊤ := fun h ↦ by simp [h] at h1
  have hδtop : δH ≠ ⊤ := fun h ↦ by simp [h] at h1
  set g := G.toReal
  set d := δH.toReal
  have hg : G = ENNReal.ofReal g := (ofReal_toReal hGtop).symm
  have hd : δH = ENNReal.ofReal d := (ofReal_toReal hδtop).symm
  have hg0 : 0 ≤ g := toReal_nonneg
  have hd0 : 0 ≤ d := toReal_nonneg
  have h23 : (2 / 3 : ℝ≥0∞) = ENNReal.ofReal (2 / 3) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  have h1' : ENNReal.ofReal (2 * g + 2 * d) < D := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl two_ne_zero) (Or.inl ofNat_ne_top), hg, hd,
      ← ENNReal.ofReal_add hg0 hd0, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]
      at h1
    convert h1 using 2
    ring
  have h2' : ENNReal.ofReal (6 * g + 4 * d) < convexityRadius M := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl ofNat_ne_top), hg, hd, h23,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add hg0 (by positivity),
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)] at h2
    convert h2 using 2
    ring
  obtain ⟨η₁, hη₁, hη₁'⟩ := exists_pos_ofReal_add_lt h1'
  obtain ⟨η₂, hη₂, hη₂'⟩ := exists_pos_ofReal_add_lt h2'
  obtain ⟨η, hη, hηle₁, hηle₂⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ η₁ / 7 ∧ η ≤ η₂ / 7 :=
    ⟨min η₁ η₂ / 7, by positivity, div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num),
      div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)⟩
  -- `r = 2g + η`, `δ = 2d + η` and `ε = η`.
  have hcover := forall_exists_dist_lt_of_vietorisRips I X Y (r := 2 * g + η) (δ := 2 * d + η)
    (ε := η) hη
    (show 2 * G < _ by
      rw [hg, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two,
        ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      linarith)
    (show 2 * δH < _ by
      rw [hd, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two,
        ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      linarith)
    ((ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hη₂')
  have hDle : D ≤ ENNReal.ofReal (2 * g + η + (2 * d + η) + η) := by
    refine hausdorffEDist_le_of_mem_edist (fun x _ ↦ ⟨x, Set.mem_univ x, by simp⟩)
      (fun z _ ↦ ?_)
    obtain ⟨x, hx, hzx⟩ := hcover z
    exact ⟨x, hx, (edist_lt_ofReal.mpr hzx).le⟩
  exact absurd (hDle.trans_lt ((ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hη₁'))
    (lt_irrefl _)

/-! ### Real-valued forms -/

omit [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [ConnectedSpace M] in
omit I in
lemma hausdorffEDist_univ_ne_top' {X : Set M} (hX : X.Nonempty) :
    hausdorffEDist X Set.univ ≠ ⊤ :=
  hausdorffEDist_ne_top_of_nonempty_of_bounded hX ⟨hX.some, Set.mem_univ _⟩
    (isCompact_univ.isBounded.subset (Set.subset_univ X)) isCompact_univ.isBounded

omit [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [ConnectedSpace M] in
omit I in
lemma correspondenceEGHDist_ne_top' {X Y : Set M} (hX : X.Nonempty) (hY : Y.Nonempty) :
    correspondenceEGHDist X Y ≠ ⊤ :=
  ne_top_of_le_ne_top (hausdorffEDist_ne_top_of_nonempty_of_bounded hX hY
    (isCompact_univ.isBounded.subset (Set.subset_univ X))
    (isCompact_univ.isBounded.subset (Set.subset_univ Y)))
    (TopComb.correspondenceEGHDist_le_hausdorffEDist X Y)

/-- **Theorem 1 (b) of arXiv:2309.16648**, real-valued form: for nonempty `X, Y ⊆ M` and every
real `ρ ≤ ρ(M)` (for instance `ρ = ρ(M)` when it is finite),
`d_GH(X, Y) ≥ min {d_H(X, M)/2 - d_H(Y, M), ρ/6 - 2/3 · d_H(Y, M)}`. -/
theorem theorem_1_b_toReal {X Y : Set M} (hX : X.Nonempty) (hY : Y.Nonempty) {ρ : ℝ}
    (hρ : ENNReal.ofReal ρ ≤ convexityRadius M) :
    min (hausdorffDist X Set.univ / 2 - hausdorffDist Y Set.univ)
        (ρ / 6 - 2 / 3 * hausdorffDist Y Set.univ) ≤
      (correspondenceEGHDist X Y).toReal := by
  refine le_toReal_of_ofReal_le (correspondenceEGHDist_ne_top' hX hY) ?_ (theorem_1_b I X Y)
  have hXt := hausdorffEDist_univ_ne_top' hX
  have hYt := hausdorffEDist_univ_ne_top' hY
  have hd0 : 0 ≤ hausdorffDist Y Set.univ := hausdorffDist_nonneg
  rw [ENNReal.ofReal_min]
  refine min_le_min ?_ ?_
  · rw [ENNReal.ofReal_sub _ hd0, hausdorffDist, hausdorffDist, ofReal_toReal hYt,
      ofReal_toReal_div hXt two_pos, ENNReal.ofReal_ofNat]
  · rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_mul (by norm_num), hausdorffDist,
      ofReal_toReal hYt, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 6),
      ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
    gcongr

/-- **Theorem 1 (a) of arXiv:2309.16648**, real-valued form: for nonempty `X ⊆ M` and every real
`ρ ≤ ρ(M)` (for instance `ρ = ρ(M)` when it is finite), `d_GH(X, M) ≥ min {d_H(X, M)/2, ρ/6}`. -/
theorem theorem_1_a_toReal {X : Set M} (hX : X.Nonempty) {ρ : ℝ}
    (hρ : ENNReal.ofReal ρ ≤ convexityRadius M) :
    min (hausdorffDist X Set.univ / 2) (ρ / 6) ≤ (correspondenceEGHDist X M).toReal := by
  have h := theorem_1_b_toReal I hX (Set.univ_nonempty (α := M)) hρ
  rwa [hausdorffDist_self_zero, sub_zero, mul_zero, sub_zero, correspondenceEGHDist_univ'] at h

/-! ### Remark 5.2 and Corollary 5.3 -/

/-- **Remark 5.2 of arXiv:2309.16648.** If `X, Y ⊆ M` are isometric and
`d_H(Y, M) < ρ(M)/4`, then `d_H(X, M) ≤ 2 · d_H(Y, M)`. -/
theorem remark_5_2 {X Y : Set M} (e : X ≃ᵢ Y)
    (hY : hausdorffEDist Y Set.univ < convexityRadius M / 4) :
    hausdorffEDist X Set.univ ≤ 2 * hausdorffEDist Y Set.univ := by
  have h := theorem_1_b I X Y
  rw [correspondenceEGHDist_eq_zero_of_isometryEquiv e, nonpos_iff_eq_zero, min_eq_iff] at h
  have hpos : 2 / 3 * hausdorffEDist Y Set.univ < convexityRadius M / 6 := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num))] at hY ⊢
    calc 2 / 3 * hausdorffEDist Y Set.univ * 6 = hausdorffEDist Y Set.univ * 4 := by
          rw [mul_comm, ← mul_assoc, mul_comm (6 : ℝ≥0∞), two_thirds_mul_six, mul_comm]
      _ < convexityRadius M := hY
  have h1 : hausdorffEDist X Set.univ / 2 - hausdorffEDist Y Set.univ = 0 := by
    rcases h with ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h (tsub_pos_of_lt hpos).ne'
  rw [tsub_eq_zero_iff_le, ENNReal.div_le_iff two_ne_zero ofNat_ne_top, mul_comm] at h1
  exact h1

omit [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [ConnectedSpace M] [CompactSpace M] in
omit I in
/-- **Remark 5.2 of arXiv:2309.16648**, singletons: for points `x, y ∈ M`,
`d_H({x}, M) ≤ 2 · d_H({y}, M)`, by the triangle inequality and without any density
assumption. -/
theorem remark_5_2_singleton (x y : M) :
    hausdorffEDist ({x} : Set M) Set.univ ≤ 2 * hausdorffEDist ({y} : Set M) Set.univ := by
  have hxy : edist x y ≤ hausdorffEDist ({y} : Set M) Set.univ := by
    rw [hausdorffEDist_comm, ← infEDist_singleton]
    exact infEDist_le_hausdorffEDist_of_mem (Set.mem_univ x)
  calc hausdorffEDist ({x} : Set M) Set.univ
      ≤ hausdorffEDist ({x} : Set M) {y} + hausdorffEDist ({y} : Set M) Set.univ :=
        hausdorffEDist_triangle
    _ = edist x y + hausdorffEDist ({y} : Set M) Set.univ := by
        rw [hausdorffEDist_singleton]
    _ ≤ 2 * hausdorffEDist ({y} : Set M) Set.univ := by
        rw [two_mul]
        gcongr

/-- **Corollary 5.3 of arXiv:2309.16648.** For `X, Y ⊆ M` with `d_H(Y, M) ≤ ε`,
`d_GH(X, Y) ≥ min {d_H(X, Y)/2 - 3/2 · ε, ρ(M)/6 - 2/3 · ε}`. -/
theorem corollary_5_3 {X Y : Set M} {ε : ℝ≥0∞} (hY : hausdorffEDist Y Set.univ ≤ ε) :
    min (hausdorffEDist X Y / 2 - 3 / 2 * ε) (convexityRadius M / 6 - 2 / 3 * ε) ≤
      correspondenceEGHDist X Y := by
  refine le_trans (min_le_min ?_ ?_) (theorem_1_b I X Y)
  · set δ := hausdorffEDist Y Set.univ
    set D := hausdorffEDist X Set.univ
    rw [tsub_le_iff_right]
    calc hausdorffEDist X Y / 2 ≤ (D + δ) / 2 := by
          gcongr
          calc hausdorffEDist X Y ≤ D + hausdorffEDist (Set.univ : Set M) Y :=
                hausdorffEDist_triangle
            _ = D + δ := by rw [hausdorffEDist_comm]
      _ = D / 2 + δ / 2 := ENNReal.add_div
      _ ≤ (D / 2 - δ) + δ + δ / 2 := by gcongr; exact le_tsub_add
      _ = (D / 2 - δ) + 3 / 2 * δ := by rw [add_assoc, add_half_eq_three_halves_mul]
      _ ≤ (D / 2 - δ) + 3 / 2 * ε := by gcongr
  · gcongr

end Riemannian

end HausdorffGH
