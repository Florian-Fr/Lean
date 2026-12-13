module

public import TopComb.GromovHausdorff.FillingRadius
public import Mathlib.Analysis.Convex.Contractible
public import HausdorffGH.Riemannian

/-!
# Theorem 3: the filling radius

Theorem 3 of arXiv:2309.16648 (H. Adams, F. Frick, S. Majhi, N. McBride) for a connected closed
Riemannian manifold `M` of dimension `n`, with convexity radius `ρ(M)` and Gromov's filling
radius `FillRad(M)` (`TopComb.fillingRadius M n`, with `ℤ/2` coefficients, defined through the
Kuratowski embedding `ι : M → ℓ^∞(M)`).

The paper cites Lim, Mémoli and Okutan for the fact that `VR(M; ε) ⊆ VR(M; R)` induces an
isomorphism on `Hₙ` for small `ε` and `R < 2 FillRad(M)`. The proof only needs that this map is
nonzero, and this is proved here directly (`map_vietorisRipsInclusion_ne_zero_of_fillingRadius`):
with `s = ε/2 < ρ(M)` and `s' = R/2 < FillRad(M)`, the inclusions
`Č(M; s) ⊆ VR(M; ε) ⊆ VR(M; R) ⊆ Č_∞(M; s')`, where `Č_∞(M; s')` is the nerve of the balls of
radius `s'` around `ι(M)` in `ℓ^∞(M)` (`TopComb.exists_dist_kuratowskiLinfty_lt`), compose to the
inclusion of nerves of the covers `{B(m, s)}` of `M` and `{B(ι m, s')}` of `U_{s'}`, which `ι`
maps into each other. Both covers are good (geodesically convex balls, convex balls of
`ℓ^∞(M)`), so by the natural homological nerve theorem the composite is `ι_* : Hₙ(M) → Hₙ(U_{s'})`,
injective by definition of the filling radius, on `Hₙ(M; ℤ/2) ≠ 0`.

The rest is the printed proof of Theorem 1 (b), with the chain of Lemmas 4.1 and 4.3.

## Main results

* `HausdorffGH.theorem_3_a`, `HausdorffGH.theorem_3_b`, with `…_toReal` forms.
* `HausdorffGH.map_vietorisRipsInclusion_ne_zero_of_fillingRadius`.
-/

@[expose] public section

open Metric ENNReal AbstractSimplicialComplex CategoryTheory Limits AlgebraicTopology Module
  TopComb TopologicalSpace
open PreAbstractSimplicialComplex (SimplicialMap)
open scoped ContDiff Manifold
open Bundle

namespace HausdorffGH

/-- The underlying set of a finite infimum of open sets. -/
lemma coe_finset_inf_opens {X : TopCat.{0}} {ι : Type} (U : ι → Opens X) (σ : Finset ι) :
    ((σ.inf U : Opens X) : Set X) = ⋂ i ∈ σ, (U i : Set X) := by
  ext x
  rw [Opens.coe_finset_inf]
  simp only [Finset.inf_eq_iInf, Set.iInf_eq_iInter, Set.mem_iInter, Function.comp_apply]

/-- Inclusions out of equal complexes vanish together on `Hₖ`. -/
lemma hmap_inclusion_eq_zero_iff (k : ℕ) {α : Type} [DecidableEq α]
    {K K' L : AbstractSimplicialComplex α} (hK : K = K') (h : K ≤ L) (h' : K' ≤ L) :
    hmap k (SimplicialMap.inclusion h) = 0 ↔ hmap k (SimplicialMap.inclusion h') = 0 := by
  subst hK
  rfl

/-- The inclusion of nerves induced by a map of open covers is the inclusion of complexes, for
any choice of decidable equality on the indices. -/
lemma inclusion_heq_openCoverNerveInclusion {X Y : TopCat.{0}} {ι : Type} (i₁ i₂ : DecidableEq ι)
    (U : ι → Opens X) (hU : ∀ i, ((U i : Opens X) : Set X).Nonempty)
    (V : ι → Opens Y) (hV : ∀ i, ((V i : Opens Y) : Set Y).Nonempty)
    (f : X ⟶ Y) (hf : ∀ i, Set.MapsTo f (U i) (V i))
    (hle : openCoverNerve U hU ≤ openCoverNerve V hV) :
    (letI := i₁; SimplicialMap.inclusion hle) ≍
      (letI := i₂; openCoverNerveInclusion U hU V hV f hf) := by
  obtain rfl := Subsingleton.elim i₁ i₂
  exact heq_of_eq (DFunLike.coe_injective
    (by rw [SimplicialMap.coe_inclusion, coe_openCoverNerveInclusion]))

section Linfty

variable (M : Type) [MetricSpace M] [CompactSpace M]

/-- The balls of radius `s` around the points of `M`, as open sets. -/
def ballOpens (s : ℝ) : ↥(Set.univ : Set M) → Opens (TopCat.of M) :=
  fun x ↦ ⟨ball (x : M) s, isOpen_ball⟩

/-- The balls of radius `s` in `ℓ^∞(M)` around the image of the Kuratowski embedding, as open
subsets of their union `U_s`. -/
noncomputable def linftyOpens (s : ℝ) :
    ↥(Set.univ : Set M) → Opens (TopCat.of ↥(fillingNbhd M s)) :=
  fun x ↦ ⟨Subtype.val ⁻¹' ball (kuratowskiLinfty M x) s,
    isOpen_ball.preimage continuous_subtype_val⟩

variable {M}

omit [CompactSpace M] in
lemma ballOpens_nonempty {s : ℝ} (hs : 0 < s) :
    ∀ x, ((ballOpens M s x : Opens (TopCat.of M)) : Set M).Nonempty :=
  fun x ↦ ⟨x, mem_ball_self hs⟩

lemma linftyOpens_nonempty {s : ℝ} (hs : 0 < s) :
    ∀ x, ((linftyOpens M s x : Opens (TopCat.of ↥(fillingNbhd M s))) :
      Set ↥(fillingNbhd M s)).Nonempty :=
  fun x ↦ ⟨⟨kuratowskiLinfty M x, Set.mem_iUnion.mpr ⟨x, mem_ball_self hs⟩⟩, mem_ball_self hs⟩

omit [CompactSpace M] in
lemma ballOpens_cover {s : ℝ} (hs : 0 < s) :
    ⋃ i, ((ballOpens M s i : Opens (TopCat.of M)) : Set M) = Set.univ :=
  Set.eq_univ_of_forall fun z ↦ Set.mem_iUnion.mpr ⟨⟨z, Set.mem_univ z⟩, mem_ball_self hs⟩

lemma linftyOpens_cover (s : ℝ) :
    ⋃ i, ((linftyOpens M s i : Opens (TopCat.of ↥(fillingNbhd M s))) :
      Set ↥(fillingNbhd M s)) = Set.univ :=
  Set.eq_univ_of_forall fun y ↦ by
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp y.2
    exact Set.mem_iUnion.mpr ⟨⟨m, Set.mem_univ m⟩, hm⟩

omit [CompactSpace M] in
/-- `Č(M; s)` is the nerve of the open balls of radius `s`. -/
lemma cechComplex_univ_eq_openCoverNerve {s : ℝ} (hs : 0 < s) :
    cechComplex (Set.univ : Set M) s hs =
      openCoverNerve (ballOpens M s) (ballOpens_nonempty hs) := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_cechComplex_iff, mem_openCoverNerve, coe_finset_inf_opens]
  simp only [Set.Nonempty, Set.mem_iInter, ballOpens, Opens.coe_mk, mem_ball]

/-- Nonempty finite intersections of balls in `ℓ^∞(M)`, inside `U_s`, are contractible. -/
lemma linftyOpens_good (s : ℝ) :
    ∀ σ : Finset (Set.univ : Set M), σ.Nonempty →
      ((σ.inf (linftyOpens M s) : Opens (TopCat.of ↥(fillingNbhd M s))) :
        Set ↥(fillingNbhd M s)).Nonempty →
      ContractibleSpace ↥((σ.inf (linftyOpens M s) : Opens (TopCat.of ↥(fillingNbhd M s))) :
        Set ↥(fillingNbhd M s)) := by
  intro σ hσ hne
  set T : Set (lp (fun _ : M ↦ ℝ) ∞) := ⋂ i ∈ σ, ball (kuratowskiLinfty M i) s with hT
  have hset : ((σ.inf (linftyOpens M s) : Opens (TopCat.of ↥(fillingNbhd M s))) :
      Set ↥(fillingNbhd M s)) = Subtype.val ⁻¹' T := by
    rw [coe_finset_inf_opens, hT, Set.preimage_iInter₂]
    rfl
  rw [hset] at hne ⊢
  obtain ⟨i₀, hi₀⟩ := hσ
  have hTS : T ⊆ fillingNbhd M s := fun y hy ↦
    Set.mem_iUnion.mpr ⟨i₀, Set.mem_iInter₂.mp hy i₀ hi₀⟩
  have hconv : Convex ℝ T := convex_iInter₂ fun i _ ↦ convex_ball _ _
  have hTne : T.Nonempty := let ⟨y, hy⟩ := hne; ⟨y.1, hy⟩
  have : ContractibleSpace ↥T := hconv.contractibleSpace hTne
  let e : ↥((Subtype.val : ↥(fillingNbhd M s) → lp (fun _ : M ↦ ℝ) ∞) ⁻¹' T) ≃ₜ ↥T :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, hTS y.2⟩, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact e.contractibleSpace

/-- The Kuratowski embedding maps the ball of radius `s` around `x` into the ball of radius
`s' ≥ s` around `ι(x)`. -/
lemma mapsTo_fillingNbhdMap {s s' : ℝ} (hs' : 0 < s') (hss' : s ≤ s') :
    ∀ i, Set.MapsTo (TopCat.ofHom (fillingNbhdMap M hs') : TopCat.of M ⟶ TopCat.of _)
      (ballOpens M s i) (linftyOpens M s' i) := by
  intro i x hx
  change dist (kuratowskiLinfty M x) (kuratowskiLinfty M i) < s'
  rw [isometry_kuratowskiLinfty.dist_eq]
  exact lt_of_lt_of_le hx hss'

/-- `VR(M; R) ⊆ Č_∞(M; R/2)`: the simplicial map, the identity on vertices. -/
noncomputable def vietorisRipsToLinfty [DecidableEq M] {R : ℝ} (hR : 0 < R) :
    SimplicialMap (vietorisRipsComplex M R hR).toPreAbstractSimplicialComplex
      (openCoverNerve (linftyOpens M (R / 2))
        (linftyOpens_nonempty (half_pos hR))).toPreAbstractSimplicialComplex where
  toFun x := ⟨x, Set.mem_univ x⟩
  map_face' σ hσ := by
    obtain ⟨f, hf⟩ := exists_dist_kuratowskiLinfty_lt σ hσ.1 hσ.2
    obtain ⟨m₀, hm₀⟩ := hσ.1
    refine mem_openCoverNerve.mpr ⟨hσ.1.image _, ⟨f, Set.mem_iUnion.mpr ⟨m₀, hf m₀ hm₀⟩⟩, ?_⟩
    rw [coe_finset_inf_opens, Set.mem_iInter₂]
    intro i hi
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hi
    exact hf m hm

lemma cechComplex_le_openCoverNerve_linfty {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) (h : ε ≤ R) :
    cechComplex (Set.univ : Set M) (ε / 2) (half_pos hε) ≤
      openCoverNerve (linftyOpens M (R / 2)) (linftyOpens_nonempty (half_pos hR)) := by
  rintro σ ⟨hσ, z, hz⟩
  have hdist : ∀ x ∈ σ.map (Function.Embedding.subtype _), ∀ y ∈ σ.map
      (Function.Embedding.subtype _), dist x y < R := by
    intro x hx y hy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
    have := hz x' hx'
    have := hz y' hy'
    change dist (x' : M) (y' : M) < R
    linarith [dist_triangle (x' : M) z (y' : M), dist_comm z (x' : M)]
  obtain ⟨f, hf⟩ := exists_dist_kuratowskiLinfty_lt _ (hσ.map) hdist
  obtain ⟨m₀, hm₀⟩ := hσ
  refine mem_openCoverNerve.mpr ⟨⟨m₀, hm₀⟩,
    ⟨f, Set.mem_iUnion.mpr ⟨m₀, hf m₀ (Finset.mem_map_of_mem _ hm₀)⟩⟩, ?_⟩
  rw [coe_finset_inf_opens, Set.mem_iInter₂]
  intro i hi
  exact hf i (Finset.mem_map_of_mem _ hi)

lemma vietorisRipsToLinfty_comp [DecidableEq M] {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R)
    (h : ε ≤ R) :
    (vietorisRipsToLinfty hR).comp ((vietorisRipsInclusion M hε hR h).comp
      (cechToVietorisRips M hε)) =
      SimplicialMap.inclusion (cechComplex_le_openCoverNerve_linfty hε hR h) :=
  DFunLike.coe_injective (funext fun _ ↦ by
    simp [vietorisRipsToLinfty, cechToVietorisRips, vietorisRipsInclusion,
      vietorisRipsSubtypeInclusion]
    rfl)

end Linfty

section Riemannian

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M] [ConnectedSpace M]

include I

/-- **Theorem of Lim, Mémoli and Okutan, injective form, without Hausmann's theorem.** For
`0 < ε ≤ R` with `ε/2 < ρ(M)` and `R/2 < FillRad(M)`, the inclusion `VR(M; ε) ⊆ VR(M; R)` is
nonzero on `Hₙ(·; ℤ/2)`. -/
theorem map_vietorisRipsInclusion_ne_zero_of_fillingRadius [DecidableEq M] {ε R : ℝ}
    (hε : 0 < ε) (hR : 0 < R) (h : ε ≤ R)
    (hερ : ENNReal.ofReal (ε / 2) < convexityRadius M)
    (hRfr : ENNReal.ofReal (R / 2) < fillingRadius M (finrank ℝ E)) :
    hmap (finrank ℝ E) (vietorisRipsInclusion M hε hR h) ≠ 0 := by
  intro h0
  set n := finrank ℝ E
  -- The nerve theorem needs a linear order on the index set; any order does.
  let _ : DecidableRel (WellOrderingRel (α := ↥(Set.univ : Set M))) := Classical.decRel _
  let : LinearOrder ↥(Set.univ : Set M) := linearOrderOfSTO WellOrderingRel
  have hs : 0 < ε / 2 := half_pos hε
  have hs' : 0 < R / 2 := half_pos hR
  have hss' : ε / 2 ≤ R / 2 := by linarith
  -- The composite `Č(M; ε/2) → VR(M; ε) → VR(M; R) → Č_∞(M; R/2)` vanishes on `Hₙ`.
  have hzero : hmap n (SimplicialMap.inclusion
      (cechComplex_le_openCoverNerve_linfty (M := M) hε hR h)) = 0 := by
    rw [← vietorisRipsToLinfty_comp hε hR h, hmap_comp, hmap_comp, h0, comp_zero, zero_comp]
  have hle := openCoverNerve_le (ballOpens M (ε / 2)) (ballOpens_nonempty hs)
    (linftyOpens M (R / 2)) (linftyOpens_nonempty hs') _ (mapsTo_fillingNbhdMap hs' hss')
  rw [hmap_inclusion_eq_zero_iff n (cechComplex_univ_eq_openCoverNerve hs) _ hle] at hzero
  -- Naturality of the nerve theorem for the Kuratowski embedding `M → U_{R/2}`.
  have hgoodU : ∀ σ : Finset (Set.univ : Set M), σ.Nonempty →
      ((σ.inf (ballOpens M (ε / 2)) : Opens (TopCat.of M)) : Set M).Nonempty →
      ContractibleSpace ↥((σ.inf (ballOpens M (ε / 2)) : Opens (TopCat.of M)) : Set M) := by
    intro σ hσ hne
    rw [coe_finset_inf_opens] at hne ⊢
    exact contractibleSpace_biInter_ball I (fun x : (Set.univ : Set M) ↦ (x : M)) hs hερ σ hσ hne
  have nat := nerveHomologyIso_hom_naturality (ballOpens M (ε / 2)) (ballOpens_nonempty hs)
    (ballOpens_cover hs) hgoodU (linftyOpens M (R / 2)) (linftyOpens_nonempty hs')
    (linftyOpens_cover _) (linftyOpens_good _) _ (mapsTo_fillingNbhdMap hs' hss') (ZMod 2) n
  have nat' : hmap n (SimplicialMap.inclusion hle) ≫ (nerveHomologyIso (linftyOpens M (R / 2))
      (linftyOpens_nonempty hs') (linftyOpens_cover _) (linftyOpens_good _) (ZMod 2) n).hom =
      (nerveHomologyIso (ballOpens M (ε / 2)) (ballOpens_nonempty hs)
      (ballOpens_cover hs) hgoodU (ZMod 2) n).hom ≫
        (Hz2 n).map (TopCat.ofHom (fillingNbhdMap M hs')) := by
    convert nat using 4
    exact inclusion_heq_openCoverNerveInclusion _ _ _ _ _ _ _ _ _
  rw [hzero, zero_comp] at nat'
  have hf0 : (Hz2 n).map (TopCat.ofHom (fillingNbhdMap M hs')) = 0 := by
    rw [← cancel_epi (nerveHomologyIso (ballOpens M (ε / 2)) (ballOpens_nonempty hs)
      (ballOpens_cover hs) hgoodU (ZMod 2) n).hom, comp_zero]
    exact nat'.symm
  have hinj := injective_of_lt_fillingRadius hs' hRfr
  apply not_isZero_Hz2_self I (M := M)
  refine @ModuleCat.isZero_of_subsingleton _ _ _ ⟨fun x y ↦ hinj ?_⟩
  change ((Hz2 n).map (TopCat.ofHom (fillingNbhdMap M hs'))).hom x =
    ((Hz2 n).map (TopCat.ofHom (fillingNbhdMap M hs'))).hom y
  rw [hf0]
  rfl

/-! ### Theorem 3 (b) -/

/-- **The core of Theorem 3 (b)**, in real numbers. If `2 d_GH(X, Y) < r`,
`2 d_H(Y, M) < δ`, `ε > 0`, `r + δ + ε < ρ(M)` and `3r + 2δ + 2ε < 2 FillRad(M)`, then the
balls of radius `r + δ + ε` around `X` cover `M`. -/
lemma forall_exists_dist_lt_of_fillingRadius (X Y : Set M) {r δ ε : ℝ} (hε : 0 < ε)
    (hr : 2 * correspondenceEGHDist X Y < ENNReal.ofReal r)
    (hδ : 2 * hausdorffEDist Y Set.univ < ENNReal.ofReal δ)
    (hρ : ENNReal.ofReal (r + δ + ε) < convexityRadius M)
    (hfr : ENNReal.ofReal ((3 * r + 2 * δ + 2 * ε) / 2) < fillingRadius M (finrank ℝ E)) :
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
  -- Hence the inclusion `VR(M; ε) ⊆ VR(M; R)` is zero on `Hₙ`, contradicting the filling radius.
  rw [hmap_comp, hmap_comp, hzeroY] at e3
  simp only [comp_zero, zero_comp] at e3
  exact map_vietorisRipsInclusion_ne_zero_of_fillingRadius I hε _ _
    ((ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hρ)
    ((ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hfr) e3.symm

/-- **Theorem 3 (b) of arXiv:2309.16648.** For a connected closed Riemannian manifold `M` of
dimension `n` with convexity radius `ρ(M)` and filling radius `FillRad(M)`, and all subsets
`X, Y ⊆ M`,
`d_GH(X, Y) ≥ min {d_H(X, M)/2 - d_H(Y, M), ρ(M)/2 - d_H(Y, M), FillRad(M)/3 - 2/3 · d_H(Y, M)}`.
Distances, `ρ(M)` and `FillRad(M)` take values in `[0, ∞]`, and subtraction is truncated at
`0`. -/
theorem theorem_3_b (X Y : Set M) :
    min (min (hausdorffEDist X Set.univ / 2 - hausdorffEDist Y Set.univ)
          (convexityRadius M / 2 - hausdorffEDist Y Set.univ))
        (fillingRadius M (finrank ℝ E) / 3 - 2 / 3 * hausdorffEDist Y Set.univ) ≤
      correspondenceEGHDist X Y := by
  by_contra hlt
  push Not at hlt
  set G := correspondenceEGHDist X Y
  set δH := hausdorffEDist Y Set.univ
  set D := hausdorffEDist X Set.univ
  set F := fillingRadius M (finrank ℝ E)
  have h1 : G + δH < D / 2 :=
    lt_tsub_iff_right.mp (lt_of_lt_of_le hlt ((min_le_left _ _).trans (min_le_left _ _)))
  have h2 : G + δH < convexityRadius M / 2 :=
    lt_tsub_iff_right.mp (lt_of_lt_of_le hlt ((min_le_left _ _).trans (min_le_right _ _)))
  have h3 : G + 2 / 3 * δH < F / 3 :=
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
  have h2' : ENNReal.ofReal (2 * g + 2 * d) < convexityRadius M := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl two_ne_zero) (Or.inl ofNat_ne_top), hg, hd,
      ← ENNReal.ofReal_add hg0 hd0, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]
      at h2
    convert h2 using 2
    ring
  have h3' : ENNReal.ofReal (3 * g + 2 * d) < F := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl ofNat_ne_top), hg, hd, h23,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add hg0 (by positivity),
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)] at h3
    convert h3 using 2
    ring
  obtain ⟨η₁, hη₁, hη₁'⟩ := exists_pos_ofReal_add_lt h1'
  obtain ⟨η₂, hη₂, hη₂'⟩ := exists_pos_ofReal_add_lt h2'
  obtain ⟨η₃, hη₃, hη₃'⟩ := exists_pos_ofReal_add_lt h3'
  obtain ⟨η, hη, hηle₁, hηle₂, hηle₃⟩ :
      ∃ η : ℝ, 0 < η ∧ η ≤ η₁ / 7 ∧ η ≤ η₂ / 7 ∧ η ≤ η₃ / 7 :=
    ⟨min (min η₁ η₂) η₃ / 7, by positivity,
      div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num),
      div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num),
      div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)⟩
  -- `r = 2g + η`, `δ = 2d + η` and `ε = η`.
  have hcover := forall_exists_dist_lt_of_fillingRadius I X Y (r := 2 * g + η) (δ := 2 * d + η)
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
    ((ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hη₃')
  have hDle : D ≤ ENNReal.ofReal (2 * g + η + (2 * d + η) + η) := by
    refine hausdorffEDist_le_of_mem_edist (fun x _ ↦ ⟨x, Set.mem_univ x, by simp⟩)
      (fun z _ ↦ ?_)
    obtain ⟨x, hx, hzx⟩ := hcover z
    exact ⟨x, hx, (edist_lt_ofReal.mpr hzx).le⟩
  exact absurd (hDle.trans_lt ((ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hη₁'))
    (lt_irrefl _)

/-- **Theorem 3 (a) of arXiv:2309.16648.** For a connected closed Riemannian manifold `M` of
dimension `n` and every `X ⊆ M`, `d_GH(X, M) ≥ min {d_H(X, M)/2, ρ(M)/2, FillRad(M)/3}`, with
values in `[0, ∞]`. -/
theorem theorem_3_a (X : Set M) :
    min (min (hausdorffEDist X Set.univ / 2) (convexityRadius M / 2))
        (fillingRadius M (finrank ℝ E) / 3) ≤ correspondenceEGHDist X M := by
  have h := theorem_3_b I X Set.univ
  rwa [hausdorffEDist_self, tsub_zero, tsub_zero, mul_zero, tsub_zero,
    correspondenceEGHDist_univ'] at h

/-! ### Real-valued forms -/

/-- **Theorem 3 (b) of arXiv:2309.16648**, real-valued form: for nonempty `X, Y ⊆ M` and all
reals `ρ ≤ ρ(M)` and `φ ≤ FillRad(M)`,
`d_GH(X, Y) ≥ min {d_H(X, M)/2 - d_H(Y, M), ρ/2 - d_H(Y, M), φ/3 - 2/3 · d_H(Y, M)}`. -/
theorem theorem_3_b_toReal {X Y : Set M} (hX : X.Nonempty) (hY : Y.Nonempty) {ρ φ : ℝ}
    (hρ : ENNReal.ofReal ρ ≤ convexityRadius M)
    (hφ : ENNReal.ofReal φ ≤ fillingRadius M (finrank ℝ E)) :
    min (min (hausdorffDist X Set.univ / 2 - hausdorffDist Y Set.univ)
          (ρ / 2 - hausdorffDist Y Set.univ))
        (φ / 3 - 2 / 3 * hausdorffDist Y Set.univ) ≤
      (correspondenceEGHDist X Y).toReal := by
  refine le_toReal_of_ofReal_le (correspondenceEGHDist_ne_top' hX hY) ?_ (theorem_3_b I X Y)
  have hXt := hausdorffEDist_univ_ne_top' hX
  have hYt := hausdorffEDist_univ_ne_top' hY
  have hd0 : 0 ≤ hausdorffDist Y Set.univ := hausdorffDist_nonneg
  rw [ENNReal.ofReal_min, ENNReal.ofReal_min]
  refine min_le_min (min_le_min ?_ ?_) ?_
  · rw [ENNReal.ofReal_sub _ hd0, hausdorffDist, hausdorffDist, ofReal_toReal hYt,
      ofReal_toReal_div hXt two_pos, ENNReal.ofReal_ofNat]
  · rw [ENNReal.ofReal_sub _ hd0, hausdorffDist, ofReal_toReal hYt,
      ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat]
    gcongr
  · rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_mul (by norm_num), hausdorffDist,
      ofReal_toReal hYt, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3),
      ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_ofNat]
    gcongr

/-- **Theorem 3 (a) of arXiv:2309.16648**, real-valued form: for nonempty `X ⊆ M` and all reals
`ρ ≤ ρ(M)` and `φ ≤ FillRad(M)`, `d_GH(X, M) ≥ min {d_H(X, M)/2, ρ/2, φ/3}`. -/
theorem theorem_3_a_toReal {X : Set M} (hX : X.Nonempty) {ρ φ : ℝ}
    (hρ : ENNReal.ofReal ρ ≤ convexityRadius M)
    (hφ : ENNReal.ofReal φ ≤ fillingRadius M (finrank ℝ E)) :
    min (min (hausdorffDist X Set.univ / 2) (ρ / 2)) (φ / 3) ≤
      (correspondenceEGHDist X M).toReal := by
  have h := theorem_3_b_toReal I hX (Set.univ_nonempty (α := M)) hρ hφ
  rwa [hausdorffDist_self_zero, sub_zero, sub_zero, mul_zero, sub_zero,
    correspondenceEGHDist_univ'] at h

end Riemannian

end HausdorffGH
