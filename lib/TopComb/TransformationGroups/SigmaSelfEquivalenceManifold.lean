module

public import TopComb.TransformationGroups.SigmaSelfEquivalenceActs
public import TopComb.TransformationGroups.HalfTurnClassify
public import TopComb.TransformationGroups.PrincipalOrbitOrientation
public import TopComb.Cech.LocalFiniteness
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# `Σ_k^{2n-1}` is a closed orientable manifold

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Section I.7
and Example V.7.5 (p. 266), `n ≥ 2`. The union of the first copy of `S^{n-1} × Dⁿ` and the
complement of `S^{n-1} × {0}` in the second copy is an open subset of `Σ_k^{2n-1}` homeomorphic to
`S^{n-1} × ℝⁿ` (`TopComb.SigmaSpace.tubeChart`). The two copies of `S^{n-1} × Dⁿ` give two such
sets, which cover `Σ_k^{2n-1}`.

* `TopComb.SigmaSpace.isLocallyEuclidean`: `Σ_k^{2n-1}` is locally Euclidean of dimension `2n - 1`.
* `TopComb.SigmaSpace.preconnectedSpace`, `TopComb.SigmaSpace.secondCountableTopology`.
* `TopComb.SigmaSpace.isOrientable`: `Σ_k^{2n-1}` is orientable: `S^{n-1} × ℝⁿ` is, and the
  complement `S^{n-1}` of its image has no cohomology in degree `2n - 2`
  (`TopComb.Cech.isOrientable_of_isOpenEmbedding`).
-/

@[expose] public section

noncomputable section

open Set Metric MulAction Matrix Topology Module

open scoped RealInnerProductSpace

namespace TopComb

/-! ### Open embeddings from compact exhaustions -/

/-- **An injective map `f : X → Y` is an open embedding** if every point of `X` lies in an open set
with compact closure whose image is open. -/
theorem isOpenEmbedding_of_isOpen_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {f : X → Y} (hf : Continuous f) (hinj : Function.Injective f)
    (h : ∀ x, ∃ U K : Set X, IsOpen U ∧ IsCompact K ∧ x ∈ U ∧ U ⊆ K ∧ IsOpen (f '' U)) :
    IsOpenEmbedding f := by
  refine .of_continuous_injective_isOpenMap hf hinj fun O hO => ?_
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨U, K, hU, hK, hxU, hUK, hfU⟩ := h x
  refine ⟨f '' U \ f '' (K \ O), ?_, hfU.sdiff ((hK.diff hO).image hf).isClosed,
    mem_image_of_mem f hxU, ?_⟩
  · rintro _ ⟨⟨u, hu, rfl⟩, hu'⟩
    by_contra huO
    exact hu' ⟨u, ⟨hUK hu, fun h => huO ⟨u, h, rfl⟩⟩, rfl⟩
  · rintro ⟨w, ⟨-, hw⟩, hwx⟩
    exact hw (hinj hwx ▸ hx)

namespace SigmaSpace

variable {n : ℕ} {k : ℤ}

/-! ### The chart `S^{n-1} × ℝⁿ → Σ_k^{2n-1}` -/

/-- The point `(x, u/max(1, |u|))` of `S^{n-1} × Dⁿ`. -/
def tubePiece (q : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × EuclideanSpace ℝ (Fin n)) :
    SigmaPiece n :=
  SigmaPiece.mk q.1 ((max 1 ‖q.2‖)⁻¹ • q.2) (norm_eq_of_mem_sphere q.1) (by
    have h : (0 : ℝ) < max 1 ‖q.2‖ := zero_lt_one.trans_le (le_max_left _ _)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg h.le, inv_mul_le_one₀ h]
    exact le_max_right _ _)

theorem tubePiece_fst (q : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × EuclideanSpace ℝ (Fin n)) :
    (tubePiece q).fst = q.1 := rfl

theorem tubePiece_snd (q : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × EuclideanSpace ℝ (Fin n)) :
    (tubePiece q).snd = (max 1 ‖q.2‖)⁻¹ • q.2 := rfl

theorem tubePiece_snd_of_le
    {q : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × EuclideanSpace ℝ (Fin n)} (h : ‖q.2‖ ≤ 1) :
    (tubePiece q).snd = q.2 := by
  rw [tubePiece_snd, max_eq_left h, inv_one, one_smul]

theorem tubePiece_snd_of_ge
    {q : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × EuclideanSpace ℝ (Fin n)} (h : 1 ≤ ‖q.2‖) :
    (tubePiece q).snd = ‖q.2‖⁻¹ • q.2 := by
  rw [tubePiece_snd, max_eq_right h]

theorem tubePiece_mem {q : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × EuclideanSpace ℝ (Fin n)}
    (h : 1 ≤ ‖q.2‖) : tubePiece q ∈ sigmaTorus n := by
  change ‖(tubePiece q).snd‖ = 1
  rw [tubePiece_snd_of_ge h, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (zero_lt_one.trans_le h).ne']

theorem continuous_tubePiece : Continuous (tubePiece (n := n)) :=
  SigmaPiece.continuous_mk (continuous_subtype_val.comp continuous_fst)
    (((continuous_const.max (continuous_norm.comp continuous_snd)).inv₀ fun _ =>
      (zero_lt_one.trans_le (le_max_left _ _)).ne').smul continuous_snd) _ _

/-- The point `(x', y'/max(1, r))` for a point `(x', y')` of the torus. -/
def shrinkTorus (r : ℝ) (b : SigmaTorus n) : SigmaPiece n :=
  SigmaPiece.mk b.fst ((max 1 r)⁻¹ • b.snd) b.norm_fst (by
    have h : (0 : ℝ) < max 1 r := zero_lt_one.trans_le (le_max_left _ _)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg h.le, b.norm_snd, mul_one]
    exact inv_le_one_of_one_le₀ (le_max_left _ _))

theorem shrinkTorus_fst (r : ℝ) (b : SigmaTorus n) : (shrinkTorus r b).fst = b.fst := rfl

theorem shrinkTorus_snd {r : ℝ} (hr : 1 ≤ r) (b : SigmaTorus n) :
    (shrinkTorus r b).snd = r⁻¹ • b.snd := by
  change (max 1 r)⁻¹ • b.snd = _
  rw [max_eq_right hr]

theorem norm_shrinkTorus_snd {r : ℝ} (hr : 1 ≤ r) (b : SigmaTorus n) :
    ‖(shrinkTorus r b).snd‖ = r⁻¹ := by
  rw [shrinkTorus_snd hr, norm_smul, b.norm_snd, mul_one, norm_inv,
    Real.norm_of_nonneg (zero_le_one.trans hr)]

theorem shrinkTorus_one (b : SigmaTorus n) : shrinkTorus 1 b = b.val := by
  refine SigmaPiece.ext rfl ?_
  rw [shrinkTorus_snd le_rfl, inv_one, one_smul]
  rfl

theorem continuous_shrinkTorus :
    Continuous fun q : ℝ × SigmaTorus n => shrinkTorus q.1 q.2 :=
  SigmaPiece.continuous_mk (SigmaTorus.continuous_fst.comp continuous_snd)
    (((continuous_const.max continuous_fst).inv₀ fun _ =>
      (zero_lt_one.trans_le (le_max_left _ _)).ne').smul
        (SigmaTorus.continuous_snd.comp continuous_snd)) _ _

variable (n k) in
/-- **The chart `S^{n-1} × ℝⁿ → Σ_k^{2n-1}`** onto the complement of `S^{n-1} × {0}` in the second
copy of `S^{n-1} × Dⁿ`: `(x, u)` is a point of the first copy for `|u| ≤ 1`, and the point
`(x', y'/|u|)` of the second copy, `(x', y') = φ^k(x, u/|u|)`, for `|u| ≥ 1`. -/
def tubeChart (q : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × EuclideanSpace ℝ (Fin n)) :
    SigmaSpace n k :=
  if ‖q.2‖ ≤ 1 then inl (tubePiece q)
  else inr (shrinkTorus ‖q.2‖ ((sigmaPhi n ^ k) (tubePiece q).normalize))

theorem tubeChart_of_le
    {q : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × EuclideanSpace ℝ (Fin n)} (h : ‖q.2‖ ≤ 1) :
    tubeChart n k q = inl (tubePiece q) := ite_eq_left h

theorem normalize_val (a : SigmaTorus n) : a.val.normalize = a := by
  have h0 : a.val.snd ≠ 0 := norm_ne_zero_iff.1 (by rw [a.val_mem]; exact one_ne_zero)
  refine SigmaTorus.ext rfl ?_
  rw [SigmaPiece.normalize_snd_of_ne h0, a.val_mem, inv_one, one_smul]
  rfl

theorem tubeChart_of_ge
    {q : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × EuclideanSpace ℝ (Fin n)} (h : 1 ≤ ‖q.2‖) :
    tubeChart n k q = inr (shrinkTorus ‖q.2‖ ((sigmaPhi n ^ k) (tubePiece q).normalize)) := by
  rcases h.eq_or_lt with h1 | h1
  · rw [tubeChart_of_le h1.ge, ← h1, shrinkTorus_one, ← inl_torus]
    exact congrArg (fun a : SigmaTorus n => (inl a.val : SigmaSpace n k))
      (normalize_val (SigmaTorus.ofMem _ (tubePiece_mem h))).symm
  · rw [tubeChart, ite_eq_right h1.not_ge]

theorem continuous_tubeChart : Continuous (tubeChart n k) := by
  have cn : Continuous fun q : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × EuclideanSpace ℝ (Fin n) =>
    ‖q.2‖ := continuous_norm.comp continuous_snd
  have hcover : {q : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × EuclideanSpace ℝ (Fin n) |
      ‖q.2‖ ≤ 1} ∪ {q | 1 ≤ ‖q.2‖} = univ := eq_univ_of_forall fun q => le_total ‖q.2‖ 1
  rw [← continuousOn_univ, ← hcover]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le cn continuous_const)
    (isClosed_le continuous_const cn)
  · exact (continuous_inl.comp continuous_tubePiece).continuousOn.congr
      fun q hq => tubeChart_of_le hq
  · refine ContinuousOn.congr (f := fun q => inr (shrinkTorus ‖q.2‖
      ((sigmaPhi n ^ k) (tubePiece q).normalize))) ?_ fun q hq => tubeChart_of_ge hq
    refine continuous_inr.comp_continuousOn (continuous_shrinkTorus.comp_continuousOn
      (cn.continuousOn.prodMk ((sigmaPhi n ^ k).continuous.comp_continuousOn
        (SigmaPiece.continuousOn_normalize.comp continuous_tubePiece.continuousOn fun q hq => ?_))))
    exact norm_ne_zero_iff.1 (by rw [show ‖(tubePiece q).snd‖ = 1 from tubePiece_mem hq]
                                 exact one_ne_zero)

/-- A common point of the two copies lies on the torus. -/
theorem mem_sigmaTorus_of_inl_eq_inr {p q : SigmaPiece n}
    (h : (inl p : SigmaSpace n k) = inr q) : p ∈ sigmaTorus n ∧ q ∈ sigmaTorus n := by
  have hp : p ∈ sigmaTorus n := by
    by_contra hp
    exact inl_ne_inr hp q h
  refine ⟨hp, ?_⟩
  rw [show p = (SigmaTorus.ofMem p hp).val from rfl, inl_torus] at h
  rw [← inr_injective h]
  exact SigmaTorus.val_mem _

theorem inl_injective : Function.Injective (inl : SigmaPiece n → SigmaSpace n k) :=
  HalfTurnSpace.inl_injective (ψ := sigmaPhiPow n k)

theorem tubeChart_injective : Function.Injective (tubeChart n k) := by
  have hmix : ∀ q q' : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × EuclideanSpace ℝ (Fin n),
      ‖q.2‖ ≤ 1 → 1 < ‖q'.2‖ → tubeChart n k q ≠ tubeChart n k q' := fun q q' h h' he => by
    rw [tubeChart_of_le h, tubeChart_of_ge h'.le] at he
    have h1 : ‖(shrinkTorus ‖q'.2‖ _).snd‖ = 1 := (mem_sigmaTorus_of_inl_eq_inr he).2
    rw [norm_shrinkTorus_snd h'.le, inv_eq_one] at h1
    exact h'.ne' h1
  intro q q' he
  rcases le_or_gt ‖q.2‖ 1 with h | h <;> rcases le_or_gt ‖q'.2‖ 1 with h' | h'
  · rw [tubeChart_of_le h, tubeChart_of_le h'] at he
    have he' := inl_injective he
    refine Prod.ext (Subtype.ext (congrArg SigmaPiece.fst he')) ?_
    rw [← tubePiece_snd_of_le h, ← tubePiece_snd_of_le h', he']
  · exact (hmix q q' h h' he).elim
  · exact (hmix q' q h' h he.symm).elim
  · rw [tubeChart_of_ge h.le, tubeChart_of_ge h'.le] at he
    have he' := inr_injective he
    have hr : ‖q.2‖ = ‖q'.2‖ := by
      have := congrArg (fun p : SigmaPiece n => ‖p.snd‖) he'
      simp only [norm_shrinkTorus_snd h.le, norm_shrinkTorus_snd h'.le] at this
      exact inv_injective this
    have h0 : ‖q.2‖ ≠ 0 := (zero_lt_one.trans h).ne'
    have hb : (sigmaPhi n ^ k) (tubePiece q).normalize =
        (sigmaPhi n ^ k) (tubePiece q').normalize := by
      have h1 := congrArg SigmaPiece.fst he'
      rw [shrinkTorus_fst, shrinkTorus_fst] at h1
      refine SigmaTorus.ext h1 ?_
      have := congrArg SigmaPiece.snd he'
      rw [shrinkTorus_snd h.le, shrinkTorus_snd h'.le, ← hr] at this
      exact smul_right_injective _ (inv_ne_zero h0) this
    have ha := (sigmaPhi n ^ k).injective hb
    have hn : ∀ {q : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × EuclideanSpace ℝ (Fin n)},
        1 < ‖q.2‖ → (tubePiece q).normalize.snd = ‖q.2‖⁻¹ • q.2 := fun {q} h => by
      rw [← tubePiece_snd_of_ge h.le]
      exact congrArg SigmaTorus.snd (normalize_val (SigmaTorus.ofMem _ (tubePiece_mem h.le)))
    refine Prod.ext (Subtype.ext (congrArg SigmaTorus.fst ha)) ?_
    have := congrArg SigmaTorus.snd ha
    rw [hn h, hn h', ← hr] at this
    exact smul_right_injective _ (inv_ne_zero h0) this

/-- The point `(x, y) ∈ S^{n-1} × Dⁿ` as a point of `S^{n-1} × ℝⁿ`. -/
def pieceTube (p : SigmaPiece n) :
    sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × EuclideanSpace ℝ (Fin n) :=
  (⟨p.fst, mem_sphere_zero_iff_norm.2 p.norm_fst⟩, p.snd)

theorem pieceTube_snd (p : SigmaPiece n) : (pieceTube p).2 = p.snd := rfl

theorem norm_pieceTube_snd_le (p : SigmaPiece n) : ‖(pieceTube p).2‖ ≤ 1 := by
  rw [pieceTube_snd]
  exact p.norm_snd_le

theorem tubePiece_pieceTube (p : SigmaPiece n) : tubePiece (pieceTube p) = p := by
  refine SigmaPiece.ext rfl ?_
  rw [tubePiece_snd_of_le (norm_pieceTube_snd_le p), pieceTube_snd]

theorem tubeChart_pieceTube (p : SigmaPiece n) : tubeChart n k (pieceTube p) = inl p := by
  rw [tubeChart_of_le (norm_pieceTube_snd_le p), tubePiece_pieceTube]

/-- The points of the second copy with `y ≠ 0` are in the image of the chart. -/
theorem exists_tubeChart_eq_inr {p : SigmaPiece n} (hp : p.snd ≠ 0) :
    ∃ q, ‖q.2‖ = ‖p.snd‖⁻¹ ∧ tubeChart n k q = inr p := by
  set a : SigmaTorus n := (sigmaPhi n ^ k).symm p.normalize with ha
  have h0 : 0 < ‖p.snd‖ := norm_pos_iff.2 hp
  have hq2 : ‖‖p.snd‖⁻¹ • a.snd‖ = ‖p.snd‖⁻¹ := by
    rw [norm_smul, a.norm_snd, mul_one, norm_inv, norm_norm]
  set q : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × EuclideanSpace ℝ (Fin n) :=
    (⟨a.fst, mem_sphere_zero_iff_norm.2 a.norm_fst⟩, ‖p.snd‖⁻¹ • a.snd) with hq
  have h1 : 1 ≤ ‖q.2‖ := by
    rw [hq2]
    exact (one_le_inv₀ h0).2 p.norm_snd_le
  have hpa : tubePiece q = a.val := by
    refine SigmaPiece.ext rfl ?_
    rw [tubePiece_snd_of_ge h1, hq2, inv_inv, smul_smul, mul_inv_cancel₀ h0.ne', one_smul]
    rfl
  refine ⟨q, hq2, ?_⟩
  rw [tubeChart_of_ge h1, hpa, normalize_val, ha, Homeomorph.apply_symm_apply]
  refine congrArg _ (SigmaPiece.ext rfl ?_)
  rw [shrinkTorus_snd h1, hq2, inv_inv, SigmaPiece.normalize_snd_of_ne hp, smul_smul,
    mul_inv_cancel₀ h0.ne', one_smul]

theorem image_tubeChart_ball {r : ℝ} (hr : 1 < r) :
    tubeChart n k '' {q | ‖q.2‖ < r} = (inr '' {p : SigmaPiece n | ‖p.snd‖ ≤ r⁻¹})ᶜ := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  ext z
  constructor
  · rintro ⟨q, hq, rfl⟩ ⟨p, hp, hpq⟩
    rcases le_or_gt ‖q.2‖ 1 with h | h
    · rw [tubeChart_of_le h] at hpq
      have h1 : ‖p.snd‖ = 1 := (mem_sigmaTorus_of_inl_eq_inr hpq.symm).2
      rw [mem_ofPred_eq, h1] at hp
      exact hp.not_gt (inv_lt_one_of_one_lt₀ hr)
    · rw [tubeChart_of_ge h.le] at hpq
      rw [mem_ofPred_eq, inr_injective hpq, norm_shrinkTorus_snd h.le] at hp
      exact hp.not_gt ((inv_lt_inv₀ hr0 (zero_lt_one.trans h)).2 hq)
  · intro hz
    rcases inl_or_inr z with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact ⟨pieceTube p, (norm_pieceTube_snd_le p).trans_lt hr, tubeChart_pieceTube p⟩
    · have h1 : r⁻¹ < ‖p.snd‖ := not_le.1 fun h => hz ⟨p, h, rfl⟩
      have h0 : 0 < ‖p.snd‖ := (inv_pos.2 hr0).trans h1
      obtain ⟨q, hq, hqp⟩ := exists_tubeChart_eq_inr (k := k) (norm_pos_iff.1 h0)
      refine ⟨q, ?_, hqp⟩
      rw [mem_ofPred_eq, hq]
      exact inv_lt_of_inv_lt₀ hr0 h1

/-- **The chart `S^{n-1} × ℝⁿ → Σ_k^{2n-1}` is an open embedding.** -/
theorem isOpenEmbedding_tubeChart : IsOpenEmbedding (tubeChart n k) := by
  refine isOpenEmbedding_of_isOpen_image continuous_tubeChart tubeChart_injective fun q => ?_
  have hr : 1 < ‖q.2‖ + 2 := by linarith [norm_nonneg q.2]
  refine ⟨{p | ‖p.2‖ < ‖q.2‖ + 2}, univ ×ˢ closedBall 0 (‖q.2‖ + 2),
    isOpen_lt (continuous_norm.comp continuous_snd) continuous_const,
    isCompact_univ.prod (isCompact_closedBall _ _), by
      rw [mem_ofPred_eq]
      linarith, fun p hp => ⟨mem_univ _, mem_closedBall_zero_iff.2 (le_of_lt hp)⟩, ?_⟩
  rw [image_tubeChart_ball hr, isOpen_compl_iff]
  exact ((isClosed_le (continuous_norm.comp SigmaPiece.continuous_snd)
    continuous_const).isCompact.image continuous_inr).isClosed

/-- **The complement of the image of the chart** is `S^{n-1} × {0}` in the second copy. -/
theorem compl_range_tubeChart :
    (range (tubeChart n k))ᶜ = inr '' {p : SigmaPiece n | p.snd = 0} := by
  ext z
  constructor
  · intro hz
    rcases inl_or_inr z with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact (hz ⟨pieceTube p, tubeChart_pieceTube p⟩).elim
    · refine ⟨p, ?_, rfl⟩
      by_contra hp
      obtain ⟨q, -, hq⟩ := exists_tubeChart_eq_inr (k := k) hp
      exact hz ⟨q, hq⟩
  · rintro ⟨p, hp, rfl⟩ ⟨q, hq⟩
    have hq' : tubeChart n k q ∈ tubeChart n k '' {p | ‖p.2‖ < ‖q.2‖ + 2} :=
      ⟨q, by rw [mem_ofPred_eq]; linarith, rfl⟩
    rw [image_tubeChart_ball (by linarith [norm_nonneg q.2]), hq] at hq'
    refine hq' ⟨p, ?_, rfl⟩
    rw [mem_ofPred_eq, show p.snd = 0 from hp, norm_zero]
    exact inv_nonneg.2 (by linarith [norm_nonneg q.2])

/-! ### The manifold `Σ_k^{2n-1}` -/

/-- The chart onto the complement of `S^{n-1} × {0}` in the first copy. -/
theorem isOpenEmbedding_swap_tubeChart :
    IsOpenEmbedding fun q => swapMap (-k) k (neg_neg k).symm (tubeChart n (-k) q) :=
  (swapEquiv k).symm.toHomeomorph.isOpenEmbedding.comp isOpenEmbedding_tubeChart

theorem mem_range_tubeChart_or (z : SigmaSpace n k) :
    z ∈ range (tubeChart n k) ∨
      z ∈ range fun q => swapMap (-k) k (neg_neg k).symm (tubeChart n (-k) q) := by
  rcases inl_or_inr z with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · exact .inl ⟨pieceTube p, tubeChart_pieceTube p⟩
  · refine .inr ⟨pieceTube p, ?_⟩
    beta_reduce
    rw [tubeChart_pieceTube, swapMap_inl]

variable (k)

theorem isLocallyEuclidean_sphere (m : ℕ) :
    Cech.IsLocallyEuclidean m (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact Cech.isLocallyEuclidean_of_chartedSpace

/-- **`Σ_k^{2n-1}` is locally Euclidean of dimension `2n - 1`.** -/
theorem isLocallyEuclidean (hn : 2 ≤ n) : Cech.IsLocallyEuclidean (2 * n - 1) (SigmaSpace n k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show 2 * (m + 1) - 1 = m + (m + 1) by omega]
  have hT := (isLocallyEuclidean_sphere m).prod (m + 1)
  intro z
  rcases mem_range_tubeChart_or z with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · obtain ⟨U, hU, hq⟩ := hT q
    exact ⟨_, hU.image_of_isOpenEmbedding isOpenEmbedding_tubeChart, mem_image_of_mem _ hq⟩
  · obtain ⟨U, hU, hq⟩ := hT q
    exact ⟨_, hU.image_of_isOpenEmbedding isOpenEmbedding_swap_tubeChart,
      ⟨q, hq, rfl⟩⟩

theorem secondCountableTopology (hn : 2 ≤ n) : SecondCountableTopology (SigmaSpace n k) :=
  (isLocallyEuclidean k hn).secondCountableTopology_of_compactSpace

theorem connectedSpace_sphere (hn : 2 ≤ n) :
    ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  isConnected_iff_connectedSpace.1 (isConnected_sphere (by
    rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast hn) 0 zero_le_one)

/-- **`Σ_k^{2n-1}` is connected.** -/
theorem preconnectedSpace (hn : 2 ≤ n) : PreconnectedSpace (SigmaSpace n k) := by
  have := connectedSpace_sphere hn
  have h1 : IsPreconnected (range (tubeChart n k)) := isPreconnected_range continuous_tubeChart
  have h2 : IsPreconnected
      (range fun q => swapMap (-k) k (neg_neg k).symm (tubeChart n (-k) q)) :=
    isPreconnected_range isOpenEmbedding_swap_tubeChart.continuous
  refine ⟨?_⟩
  rw [← eq_univ_of_forall (s := range (tubeChart n k) ∪ _) mem_range_tubeChart_or]
  let x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := Classical.arbitrary _
  let a : SigmaTorus n := SigmaTorus.mk x x (norm_eq_of_mem_sphere x) (norm_eq_of_mem_sphere x)
  refine h1.union (inl a.val) ⟨pieceTube a.val, tubeChart_pieceTube a.val⟩ ?_ h2
  refine ⟨pieceTube ((sigmaPhi n ^ k) a).val, ?_⟩
  beta_reduce
  rw [tubeChart_pieceTube, swapMap_inl, inl_torus]

theorem isOrientable_sphere (m : ℕ) :
    Cech.IsOrientable ℤ m (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) := by
  have h1 : Cech.IsOrientable ℤ (m + 1) (({0}ᶜ : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
    (Cech.isOrientable_euclideanSpace ℤ (m + 1)).subtype isOpen_compl_singleton
  have e : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × ℝ ≃ₜ
      (({0}ᶜ : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
    ((Homeomorph.refl _).prodCongr Real.expOrderIso.toHomeomorph).trans
      (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin (m + 1)))).symm
  exact (Cech.isOrientable_prod_real_iff (isLocallyEuclidean_sphere m)).1 (h1.of_homeomorph e)

/-- **`Σ_k^{2n-1}` is orientable.** -/
theorem isOrientable (hn : 2 ≤ n) : Cech.IsOrientable ℤ (2 * n - 1) (SigmaSpace n k) := by
  have hL := isLocallyEuclidean k hn
  have := secondCountableTopology k hn
  have := preconnectedSpace k hn
  have hc := connectedSpace_sphere hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show 2 * (m + 1) - 1 = m + m + 1 by omega] at hL ⊢
  refine Cech.isOrientable_of_isOpenEmbedding hL (isOpenEmbedding_tubeChart (n := m + 1) (k := k))
    ((isLocallyEuclidean_sphere m).prod (m + 1))
    ((Cech.isOrientable_prod_iff (isLocallyEuclidean_sphere m) (m + 1)).2 (isOrientable_sphere m))
    ?_
  let c : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → SigmaSpace (m + 1) k := fun x =>
    inr (SigmaPiece.mk x 0 (norm_eq_of_mem_sphere x) (norm_zero.trans_le zero_le_one))
  have cc : Continuous c := continuous_inr.comp
    (SigmaPiece.continuous_mk continuous_subtype_val continuous_const _ _)
  have hcr : range c = (range (tubeChart (m + 1) k))ᶜ := by
    rw [compl_range_tubeChart]
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, rfl, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      have h0 : p.snd = 0 := hp
      refine ⟨⟨p.fst, mem_sphere_zero_iff_norm.2 p.norm_fst⟩, ?_⟩
      have : p = SigmaPiece.mk p.fst 0 p.norm_fst (norm_zero.trans_le zero_le_one) :=
        SigmaPiece.ext rfl h0
      rw [this]
      rfl
  have hce : IsClosedEmbedding c := cc.isClosedEmbedding fun x y h =>
    Subtype.ext (congrArg SigmaPiece.fst (inr_injective h))
  have hS : Cech.IsLocallyEuclidean m
      ((range (tubeChart (m + 1) k))ᶜ : Set (SigmaSpace (m + 1) k)) :=
    (isLocallyEuclidean_sphere m).homeomorph
      (hce.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hcr))
  have : CompactSpace ((range (tubeChart (m + 1) k))ᶜ : Set (SigmaSpace (m + 1) k)) :=
    isCompact_iff_compactSpace.1 (hcr ▸ isCompact_range cc)
  exact Cech.subsingleton_cohomology_of_isLocallyEuclidean_of_compactSpace hS _ (by omega)

end SigmaSpace

end TopComb
