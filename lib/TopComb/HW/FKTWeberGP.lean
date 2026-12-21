module

public import TopComb.HW.FKTExterior
public import TopComb.PLTop.Whitney.Path

@[expose] public section

/-!
# Step B of Weber's theorem: general position (vi)–(vii) of Lemma 5 in Weber's situation (W4)

`TubeFrame.exists_trace_link` (`HW/FKTCubeSphere.lean`) and `exists_trace_exterior`
(`HW/FKTExterior.lean`) give Weber's `C₃` and `C₄` ([We67, §6], (iv), (v) of the proof of Lemma 5)
with general position against sets `Zⱼ` of bounded dimension. Here they are applied in Weber's
situation: `f` affine on a subdivision `L₁` of `K`, `γ` a simplex of `L₁` with barycentre `b`,
`N = {Φ.gauge λ δ ≤ 1}` Weber's neighbourhood of `f(γ)` with the far condition, `S = Φ.link δ`
its link sphere. The sets of (vi) are the link parts `f(T) ∩ S` of faces `T` of `K` (Weber's
`f₁(V)`, `V` the link of `η^r` in the faces preceding `σ^q`, and the link balls `f₁(v^{p-r-1})`,
`f₁(v^{q-r-1})`); those of (vii) are the images `f(T)` of faces of `K`.

* `TubeFrame.affineIndependent`, `TubeFrame.dimLE_inter_link`: a plane `H` through the vertices
  of the frame meets the link sphere in dimension `≤ dim H - #ι`.
* `dimLE_image_face_link`: **the link part of a face `T` of `K` has dimension `≤ #T - #γ - 1`**
  (Weber's `dim V ≤ q - r - 1`), by the cone structure of `f⁻¹ N` (`exists_star_simplex`).
* `TubeFrame.convex_gauge_le`, `isBounded_gauge_le`, `inter_interior_gauge_le`: `N` is a bounded
  convex body with interior points, and `{G ≥ 1}` misses its interior.
* `exists_trace_link_weber`, `weber_vi`: Weber's `C₃` with (vi):
  `C₃ ∩ f(σ) = C₂ ∩ S`, `C₃ ∩ f(τ) = C₁ ∩ S`, and `C₃` meets the link parts of given faces only
  in `Y = (C₁ ∪ C₂) ∩ S`.
* `exists_trace_exterior_weber`, `weber_vii`: Weber's `C₄` with (vii): `C₄ ∩ N ⊆ X`,
  `C₄ ∩ f(T) ⊆ X` for given faces `T`, `C₄ ∩ f(τ₂) = C₁`, `C₄ ∩ f(B₂ᵖ) = C₂`
  (`X = C₁ ∪ C₂ ∪ C₃`).
* `weber_gp_arith`: the dimension conditions of (vi) and (vii) hold for faces of dimension
  `≤ n` when `3n + 3 ≤ 2d`.
-/

noncomputable section

open Set Finset Module Metric Geometry

namespace TopComb.HW

variable {d : ℕ}

/-! ### The link sphere cut by a plane through the simplex -/

namespace TubeFrame

variable {ι : Type*} [Fintype ι] {a : ι → Fin d → ℝ} {m : ℕ} (Φ : TubeFrame a m)

include Φ in
/-- The vertices of a frame are affinely independent (`μ` are their barycentric coordinates). -/
theorem affineIndependent : AffineIndependent ℝ a := by
  classical
  rw [affineIndependent_iff_eq_of_fintype_affineCombination_eq]
  intro w1 w2 hw1 hw2 heq
  have key : ∀ w : ι → ℝ, ∑ i, w i = 1 → ∀ j,
      Φ.μ j (Finset.univ.affineCombination ℝ a w) = w j := by
    intro w hw j
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw]
    exact Φ.μ_sum_smul w hw j
  funext j
  rw [← key w1 hw1 j, ← key w2 hw2 j, heq]

/-- `ω` kills the directions of the plane of the simplex. -/
theorem vectorSpan_le_ker_ω : vectorSpan ℝ (range a) ≤ LinearMap.ker Φ.ω.linear := by
  rw [vectorSpan_def, Submodule.span_le]
  rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, AffineMap.linear_apply_vsub, Φ.ω_vertex, Φ.ω_vertex,
    vsub_self]

variable [Nonempty ι]

/-- **A plane through the vertices meets the link sphere in codimension `#ι`**: if the affine
subspace `H` contains all `a i`, then `H ∩ Φ.link δ` has dimension `≤ dim H - #ι`. -/
theorem dimLE_inter_link (H : AffineSubspace ℝ (Fin d → ℝ)) (ha : ∀ i, a i ∈ H) {δ : ℝ}
    (hδ : 0 < δ) :
    DimLE ((H : Set (Fin d → ℝ)) ∩ Φ.link δ)
      ((finrank ℝ H.direction : ℤ) - Fintype.card ι) := by
  classical
  set c₀ : ℝ := (Fintype.card ι : ℝ)⁻¹ with hc₀
  let F : AffineSubspace ℝ (Fin d → ℝ) :=
    (affineSpan ℝ {fun _ : ι => c₀}).comap (AffineMap.pi fun i => Φ.μ i)
  have hF : ∀ y, y ∈ F ↔ ∀ i, Φ.μ i y = c₀ := by
    intro y
    simp only [F, AffineSubspace.mem_comap, AffineSubspace.mem_affineSpan_singleton, funext_iff,
      AffineMap.pi_apply]
  let P : AffineSubspace ℝ (Fin d → ℝ) := H ⊓ F
  have hspan : affineSpan ℝ (range a) ≤ H := affineSpan_le.2 (by rintro _ ⟨i, rfl⟩; exact ha i)
  have hvH : vcentre a ∈ H := by
    apply hspan
    have h := affineCombination_mem_affineSpan (s := Finset.univ)
      (w := fun _ : ι => (Fintype.card ι : ℝ)⁻¹) (sum_inv_card (ι := ι)) a
    rwa [Finset.affineCombination_eq_linear_combination _ _ _ (sum_inv_card (ι := ι))] at h
  have hcP : vcentre a ∈ P := (AffineSubspace.mem_inf_iff _ _ _).2 ⟨hvH, (hF _).2 Φ.μ_centre⟩
  -- the directions of `P` meet the plane of the simplex only in `0`
  have hdisj : P.direction ⊓ vectorSpan ℝ (range a) = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨hvP, hvV⟩
    have h1 : v +ᵥ vcentre a ∈ P := AffineSubspace.vadd_mem_of_mem_direction hvP hcP
    have h2 : Φ.ω.linear v = 0 := Φ.vectorSpan_le_ker_ω hvV
    have h3 : v +ᵥ vcentre a = vcentre a :=
      Φ.eq_of_coords _ _ (fun i => by
        rw [(hF _).1 ((AffineSubspace.mem_inf_iff _ _ _).1 h1).2 i, Φ.μ_centre])
        (by rw [AffineMap.map_vadd, h2, zero_vadd])
    rw [vadd_eq_add] at h3
    exact (Submodule.mem_bot ℝ).2 (by simpa using h3)
  have hcard : 0 < Fintype.card ι := Fintype.card_pos
  have hle : finrank ℝ P.direction + (Fintype.card ι - 1) ≤ finrank ℝ H.direction := by
    have hV : finrank ℝ (vectorSpan ℝ (range a)) = Fintype.card ι - 1 :=
      Φ.affineIndependent.finrank_vectorSpan (by omega)
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq P.direction (vectorSpan ℝ (range a))
    rw [hdisj, finrank_bot, add_zero, hV] at hsum
    have hsup : P.direction ⊔ vectorSpan ℝ (range a) ≤ H.direction :=
      sup_le (AffineSubspace.direction_le inf_le_left)
        (by rw [← direction_affineSpan]; exact AffineSubspace.direction_le hspan)
    have := Submodule.finrank_mono hsup
    omega
  -- the faces `ω_j = ± δ` of the cube sphere
  let g : Fin m × Bool → (Fin d → ℝ) →ᵃ[ℝ] ℝ := fun p =>
    (LinearMap.proj p.1 : (Fin m → ℝ) →ₗ[ℝ] ℝ).toAffineMap.comp Φ.ω -
      AffineMap.const ℝ (Fin d → ℝ) (sgn p.2 * δ)
  have hg : ∀ p y, g p y = Φ.ω y p.1 - sgn p.2 * δ := fun p y => by simp [g]
  have hcover : (H : Set (Fin d → ℝ)) ∩ Φ.link δ ⊆
      ⋃ p ∈ (univ : Set (Fin m × Bool)), {y | y ∈ P ∧ g p y = 0} := by
    rintro y ⟨hyH, hyS⟩
    have hm : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      subst hm0
      have h := hyS.2
      rw [Subsingleton.elim (Φ.ω y) 0, norm_zero] at h
      exact hδ.ne h
    obtain ⟨j, b, hjb⟩ := exists_mem_cubeSector hm 0 (Φ.ω y)
    have hn := norm_eq_of_mem_cubeSector hjb
    rw [sub_zero, hyS.2, Pi.zero_apply, sub_zero] at hn
    refine Set.mem_biUnion (mem_univ (j, b))
      ⟨(AffineSubspace.mem_inf_iff _ _ _).2 ⟨hyH, (hF _).2 hyS.1⟩, ?_⟩
    rw [hg, hn, ← mul_assoc, sgn_mul_self, one_mul, sub_self]
  refine (DimLE.biUnion (k := (finrank ℝ P.direction : ℤ) - 1) (Set.toFinite _)
    fun p _ => ?_).mono hcover ?_
  · refine dimLE_zero_locus P (g p) fun h => ?_
    have h0 := h _ hcP
    rw [hg, Φ.ω_centre, Pi.zero_apply, zero_sub, neg_eq_zero] at h0
    rcases mul_eq_zero.1 h0 with h0 | h0
    · have := abs_sgn p.2; rw [h0, abs_zero] at this; exact zero_ne_one this
    · exact hδ.ne' h0
  · omega

end TubeFrame

/-! ### Weber's neighbourhood is a convex body -/

namespace TubeFrame

variable {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → Fin d → ℝ} {m : ℕ} (Φ : TubeFrame a m)

/-- The gauge of Weber's neighbourhood is convex along segments. -/
theorem gauge_lineMap_le {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) (y y' : Fin d → ℝ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Φ.gauge lam δ (AffineMap.lineMap y y' t) ≤
      (1 - t) * Φ.gauge lam δ y + t * Φ.gauge lam δ y' := by
  have hP : Φ.gaugeP lam (AffineMap.lineMap y y' t) ≤
      (1 - t) * Φ.gaugeP lam y + t * Φ.gaugeP lam y' := by
    refine (Φ.gaugeP_le_iff hlam _ _).2 fun i => ?_
    have h1 := Φ.le_gaugeP hlam y i
    have h2 := Φ.le_gaugeP hlam y' i
    rw [div_le_iff₀ hlam] at h1 h2
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]
    have h3 : 0 ≤ 1 - t := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 h3, mul_le_mul_of_nonneg_left h2 ht0]
  have hW : ‖Φ.ω (AffineMap.lineMap y y' t)‖ ≤ (1 - t) * ‖Φ.ω y‖ + t * ‖Φ.ω y'‖ := by
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - t),
      Real.norm_of_nonneg ht0]
  unfold gauge
  have hW' : ‖Φ.ω (AffineMap.lineMap y y' t)‖ / δ ≤
      (1 - t) * (‖Φ.ω y‖ / δ) + t * (‖Φ.ω y'‖ / δ) := by
    rw [div_le_iff₀ hδ]
    calc ‖Φ.ω (AffineMap.lineMap y y' t)‖ ≤ (1 - t) * ‖Φ.ω y‖ + t * ‖Φ.ω y'‖ := hW
      _ = ((1 - t) * (‖Φ.ω y‖ / δ) + t * (‖Φ.ω y'‖ / δ)) * δ := by field_simp
  linarith

/-- **Weber's `N` is convex.** -/
theorem convex_gauge_le {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) (r : ℝ) :
    Convex ℝ {y | Φ.gauge lam δ y ≤ r} := by
  intro y hy y' hy' s t hs ht hst
  obtain rfl : s = 1 - t := by linarith
  have h := Φ.gauge_lineMap_le hlam hδ y y' ht (by linarith)
  rw [AffineMap.lineMap_apply_module] at h
  have hy1 : Φ.gauge lam δ y ≤ r := hy
  have hy2 : Φ.gauge lam δ y' ≤ r := hy'
  show Φ.gauge lam δ ((1 - t) • y + t • y') ≤ r
  nlinarith [mul_le_mul_of_nonneg_left hy1 hs, mul_le_mul_of_nonneg_left hy2 ht]

end TubeFrame

namespace IsGaugeAt

variable {c : Fin d → ℝ} {G : (Fin d → ℝ) → ℝ}

/-- The unit ball of a gauge is bounded. -/
theorem isBounded_le (hG : IsGaugeAt c G) (r : ℝ) : Bornology.IsBounded {y | G y ≤ r} := by
  obtain ⟨k, hk, hkG⟩ := hG.exists_pos_le
  refine (isBounded_closedBall (x := c) (r := r / k)).subset fun y hy => ?_
  rw [mem_closedBall, dist_eq_norm, le_div_iff₀ hk, mul_comm]
  exact (hkG y).trans hy

/-- The centre is an interior point of the unit ball. -/
theorem centre_mem_interior (hG : IsGaugeAt c G) : c ∈ interior {y | G y ≤ 1} := by
  refine interior_maximal (t := {y | G y < 1}) (fun y (hy : G y < 1) => (le_of_lt hy : G y ≤ 1))
    (isOpen_lt hG.continuous continuous_const) ?_
  show G c < 1
  rw [hG.apply_centre]; exact one_pos

/-- **Points with `G ≥ 1` are not interior points of the unit ball.** -/
theorem inter_interior_eq_empty (hG : IsGaugeAt c G) {X : Set (Fin d → ℝ)}
    (hX : ∀ y ∈ X, 1 ≤ G y) : X ∩ interior {y | G y ≤ 1} = ∅ := by
  refine eq_empty_of_forall_notMem fun y ⟨hyX, hyi⟩ => ?_
  have hcont : Continuous fun t : ℝ => AffineMap.lineMap c y t := AffineMap.lineMap_continuous
  have hev : ∀ᶠ t in nhds (1 : ℝ), AffineMap.lineMap c y t ∈ interior {y | G y ≤ 1} :=
    hcont.continuousAt.preimage_mem_nhds
      (isOpen_interior.mem_nhds (by rwa [AffineMap.lineMap_apply_one]))
  obtain ⟨t, ht, ht1⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (1 : ℝ)))).exists
  have h1 : G (AffineMap.lineMap c y t) ≤ 1 := interior_subset ht
  rw [hG.lineMap y t (by linarith [mem_Ioi.1 ht1])] at h1
  have := hX y hyX
  have ht1' : (1 : ℝ) < t := ht1
  nlinarith

end IsGaugeAt

/-! ### Dimension of the link parts of the faces of `K` -/

section Weber

variable {N : ℕ}

/-- An affinely independent set of points of `face T` has at most `#T` points. -/
theorem card_le_of_subset_face {T : Finset (Fin (N + 1))} {s : Finset (Fin (N + 1) → ℝ)}
    (hs : AffineIndependent ℝ ((↑) : s → Fin (N + 1) → ℝ))
    (hsT : (s : Set (Fin (N + 1) → ℝ)) ⊆ face T) : #s ≤ #T := by
  classical
  have h1 : (s : Set (Fin (N + 1) → ℝ)) ⊆
      affineSpan ℝ ((T.image fun v : Fin (N + 1) => (Pi.single v 1 : Fin (N + 1) → ℝ) :
        Finset (Fin (N + 1) → ℝ)) : Set (Fin (N + 1) → ℝ)) := by
    intro x hx
    have hx' := hsT hx
    rw [face_eq_convexHull, ← Finset.coe_image] at hx'
    exact convexHull_subset_affineSpan _ hx'
  exact (hs.card_le_card_of_subset_affineSpan h1).trans Finset.card_image_le

/-- A closed face `T` has dimension `≤ #T - 1`. -/
theorem dimLE_closedFace (T : Finset (Fin (N + 1))) : DimLE (face T) ((#T : ℤ) - 1) := by
  classical
  rw [face_eq_convexHull, ← Finset.coe_image]
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.image_empty, Finset.coe_empty, convexHull_empty]
    exact dimLE_empty _
  refine dimLE_of_subset (convexHull_subset_affineSpan _) ?_
  rw [direction_affineSpan]
  have := finrank_vectorSpan_image_finset_le (k := ℝ)
    (fun v : Fin (N + 1) => (Pi.single v 1 : Fin (N + 1) → ℝ)) T
    (n := #T - 1) (by have := hne.card_pos; omega)
  have := hne.card_pos
  omega

/-- **The link part of a face of `K` (Weber's `V`, `v^{p-r-1}`).** Let `f` be affine on a
subdivision `L₁` of `K`, `γ ∈ L₁` with a frame `Φ` of `f(γ)`, and `δ > 0` such that the far
condition holds on `face T` for a face `T` of `K`. Then the points of `f(T)` on the link sphere
`Φ.link δ` form a set of dimension `≤ #T - #γ - 1`. -/
theorem dimLE_image_face_link {K : Cx N} {L₁ : SimplicialComplex ℝ (Fin (N + 1) → ℝ)}
    (hL₁ : IsSubdiv K L₁) {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hfL : AffOn L₁ f)
    {γ : Finset (Fin (N + 1) → ℝ)} (hγ : γ ∈ L₁.faces) {m : ℕ}
    (Φ : TubeFrame (fun e : γ => f e.1) m) [Nonempty γ] {lam δ : ℝ} (hδ : 0 < δ)
    {T : Finset (Fin (N + 1))} (hT : T ∈ K.faces)
    (hfar : FarCond L₁ f (face T) (bary γ) (Φ.gauge lam δ)) :
    DimLE (f '' face T ∩ Φ.link δ) ((#T : ℤ) - #γ - 1) := by
  classical
  set A : Set (Finset (Fin (N + 1) → ℝ)) :=
    {s | s ∈ L₁.faces ∧ γ ⊆ s ∧ convexHull ℝ (s : Set (Fin (N + 1) → ℝ)) ⊆ face T}
  have hAfin : A.Finite := hL₁.finite.subset fun s hs => hs.1
  have hsub : f '' face T ∩ Φ.link δ ⊆ ⋃ s ∈ A,
      ((affineSpan ℝ (f '' (s : Set (Fin (N + 1) → ℝ))) : Set (Fin d → ℝ)) ∩ Φ.link δ) := by
    rintro _ ⟨⟨x, hx, rfl⟩, hxS⟩
    have hτL : face T ⊆ L₁.space := hL₁.space_eq ▸ face_subset_space hT
    obtain ⟨s, hs, hγs, hxs, hsT⟩ := exists_star_simplex (hL₁.isSubOf T hT) hτL hγ hfar hx
      (le_of_eq (Φ.gauge_of_mem_link hδ hxS))
    refine Set.mem_biUnion (show s ∈ A from ⟨hs, hγs, hsT⟩) ⟨?_, hxS⟩
    obtain ⟨B, hB⟩ := hfL s hs
    have hxc := intrinsicInterior_subset hxs
    rw [hB hxc]
    have h1 : x ∈ affineSpan ℝ (s : Set (Fin (N + 1) → ℝ)) := convexHull_subset_affineSpan _ hxc
    have h2 : B x ∈ (affineSpan ℝ (s : Set (Fin (N + 1) → ℝ))).map B :=
      AffineSubspace.mem_map.2 ⟨x, h1, rfl⟩
    rw [AffineSubspace.map_span] at h2
    have h3 : B '' (s : Set (Fin (N + 1) → ℝ)) = f '' (s : Set (Fin (N + 1) → ℝ)) :=
      (Set.EqOn.image_eq (hB.mono (subset_convexHull ℝ _))).symm
    rwa [h3] at h2
  refine (DimLE.biUnion hAfin fun s hs => ?_).mono hsub le_rfl
  obtain ⟨hs, hγs, hsT⟩ := hs
  have hdim := Φ.dimLE_inter_link (affineSpan ℝ (f '' (s : Set (Fin (N + 1) → ℝ))))
    (fun e => subset_affineSpan ℝ _ ⟨e.1, hγs e.2, rfl⟩) hδ
  refine hdim.mono le_rfl ?_
  have hcard : #s ≤ #T :=
    card_le_of_subset_face (L₁.indep hs) ((subset_convexHull ℝ _).trans hsT)
  have hne : s.Nonempty := L₁.nonempty_of_mem_faces hs
  have hfin : finrank ℝ (affineSpan ℝ (f '' (s : Set (Fin (N + 1) → ℝ)))).direction ≤
      #s - 1 := by
    rw [direction_affineSpan, ← Finset.coe_image]
    exact finrank_vectorSpan_image_finset_le ℝ f s (by have := hne.card_pos; omega)
  rw [Fintype.card_coe]
  have := hne.card_pos
  omega

/-! ### (vi): Weber's `C₃` -/

/-- **Weber's `C₃` with the general position of (vi)** ([We67, §6], (iv), (vi) of the proof of
Lemma 5). In Weber's situation (the far condition on `X`), a nonempty compact polyhedron
`Y ⊆ S = Φ.link δ` of dimension `≤ k`, `2k + 3 ≤ m`, lies in a collapsible compact polyhedron
`C ⊆ S` of dimension `≤ k + 1` that meets the images of given faces `Tⱼ ⊆ X` of `K` only in `Y`,
provided `k + #Tⱼ + 1 ≤ d`. -/
theorem exists_trace_link_weber {K : Cx N} {L₁ : SimplicialComplex ℝ (Fin (N + 1) → ℝ)}
    (hL₁ : IsSubdiv K L₁) {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hfL : AffOn L₁ f)
    {γ : Finset (Fin (N + 1) → ℝ)} (hγ : γ ∈ L₁.faces) {m : ℕ}
    (Φ : TubeFrame (fun e : γ => f e.1) m) [Nonempty γ] {lam δ : ℝ} (hδ : 0 < δ)
    {X : Set (Fin (N + 1) → ℝ)} (hfar : FarCond L₁ f X (bary γ) (Φ.gauge lam δ)) {k : ℤ}
    {Y : Set (Fin d → ℝ)} (hYp : IsCompactPolyhedron Y) (hYne : Y.Nonempty) (hYk : DimLE Y k)
    (hk : 2 * k + 3 ≤ m) (hYS : Y ⊆ Φ.link δ) {r : ℕ} (T : Fin r → Finset (Fin (N + 1)))
    (hTK : ∀ j, T j ∈ K.faces) (hTX : ∀ j, face (T j) ⊆ X) (hTk : ∀ j, k + #(T j) + 1 ≤ d) :
    ∃ C : Set (Fin d → ℝ), (∃ z, Collapses C {z}) ∧ IsCompactPolyhedron C ∧
      DimLE C (k + 1) ∧ Y ⊆ C ∧ C ⊆ Φ.link δ ∧ ∀ j, C ∩ f '' face (T j) ⊆ Y := by
  have hcard : (m : ℤ) + #γ = d + 1 := by
    have := Φ.card_eq
    rw [Fintype.card_coe] at this
    exact_mod_cast this
  obtain ⟨C, hcol, hCp, hCk, hYC, hCS, hCZ⟩ := Φ.exists_trace_link hδ hYp hYne hYk hk hYS
    (fun j => f '' face (T j) ∩ Φ.link δ) (fun j => (#(T j) : ℤ) - #γ - 1)
    (fun j => dimLE_image_face_link hL₁ hfL hγ Φ hδ (hTK j)
      fun s hs hb y hy hyT => hfar s hs hb y hy (hTX j hyT))
    (fun j => by have := hTk j; omega)
  exact ⟨C, hcol, hCp, hCk, hYC, hCS, fun j z hz => hCZ j ⟨hz.1, hz.2, hCS hz.1⟩⟩

/-- **(vi) of Lemma 5** ([We67, §6]). Let `C₁ ⊆ f(τ)`, `C₂ ⊆ f(σ)` with `C₁ ∩ f(σ) ⊆ C₂` and
`C₂ ∩ f(τ) ⊆ C₁` (in Weber's situation both intersections are the double set
`f(B₂ᵖ) ∩ f(τ₂)`), and let `Y = (C₁ ∪ C₂) ∩ S` be a nonempty compact polyhedron of dimension
`≤ k` (Weber's `Y = (C₂ ∩ f₁(v^{p-1})) ∪ (C₁ ∩ f₁(v^{q-r-1}))` on the link sphere). Then Weber's
`C₃ ⊆ S` (collapsible, dimension `≤ k + 1`, containing `Y`) can be chosen with
`C₃ ∩ f(σ) = C₂ ∩ S`, `C₃ ∩ f(τ) = C₁ ∩ S`, and `C₃ ∩ f(Tⱼ) ⊆ Y` for given faces `Tⱼ ⊆ X`
(Weber's `C₃ ∩ f₁(V) = ∅` once `Y` misses `f₁(V)`). -/
theorem weber_vi {K : Cx N} {L₁ : SimplicialComplex ℝ (Fin (N + 1) → ℝ)}
    (hL₁ : IsSubdiv K L₁) {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hfL : AffOn L₁ f)
    {γ : Finset (Fin (N + 1) → ℝ)} (hγ : γ ∈ L₁.faces) {m : ℕ}
    (Φ : TubeFrame (fun e : γ => f e.1) m) [Nonempty γ] {lam δ : ℝ} (hδ : 0 < δ)
    {X : Set (Fin (N + 1) → ℝ)} (hfar : FarCond L₁ f X (bary γ) (Φ.gauge lam δ))
    {σ τ : Finset (Fin (N + 1))} (hσK : σ ∈ K.faces) (hτK : τ ∈ K.faces) (hσX : face σ ⊆ X)
    (hτX : face τ ⊆ X) {C₁ C₂ : Set (Fin d → ℝ)} (hC₁ : C₁ ⊆ f '' face τ)
    (hC₂ : C₂ ⊆ f '' face σ) (h12 : C₁ ∩ f '' face σ ⊆ C₂) (h21 : C₂ ∩ f '' face τ ⊆ C₁)
    {k : ℤ} (hYp : IsCompactPolyhedron ((C₁ ∪ C₂) ∩ Φ.link δ))
    (hYne : ((C₁ ∪ C₂) ∩ Φ.link δ).Nonempty) (hYk : DimLE ((C₁ ∪ C₂) ∩ Φ.link δ) k)
    (hk : 2 * k + 3 ≤ m) (hσk : k + #σ + 1 ≤ d) (hτk : k + #τ + 1 ≤ d) {r : ℕ}
    (T : Fin r → Finset (Fin (N + 1))) (hTK : ∀ j, T j ∈ K.faces) (hTX : ∀ j, face (T j) ⊆ X)
    (hTk : ∀ j, k + #(T j) + 1 ≤ d) :
    ∃ C₃ : Set (Fin d → ℝ), (∃ z, Collapses C₃ {z}) ∧ IsCompactPolyhedron C₃ ∧
      DimLE C₃ (k + 1) ∧ (C₁ ∪ C₂) ∩ Φ.link δ ⊆ C₃ ∧ C₃ ⊆ Φ.link δ ∧
      C₃ ∩ f '' face σ = C₂ ∩ Φ.link δ ∧ C₃ ∩ f '' face τ = C₁ ∩ Φ.link δ ∧
      ∀ j, C₃ ∩ f '' face (T j) ⊆ (C₁ ∪ C₂) ∩ Φ.link δ := by
  let T' : Fin (r + 2) → Finset (Fin (N + 1)) := Fin.cons σ (Fin.cons τ T)
  obtain ⟨C, hcol, hCp, hCk, hYC, hCS, hCZ⟩ := exists_trace_link_weber hL₁ hfL hγ Φ hδ hfar
    hYp hYne hYk hk inter_subset_right T'
    (Fin.cases hσK (Fin.cases hτK hTK)) (Fin.cases hσX (Fin.cases hτX hTX))
    (Fin.cases hσk (Fin.cases hτk hTk))
  refine ⟨C, hcol, hCp, hCk, hYC, hCS, ?_, ?_, fun j => hCZ j.succ.succ⟩
  · refine Subset.antisymm (fun z hz => ?_) fun z hz => ⟨hYC ⟨Or.inr hz.1, hz.2⟩, hC₂ hz.1⟩
    obtain ⟨hzY, hzS⟩ := hCZ 0 hz
    rcases hzY with hz1 | hz2
    · exact ⟨h12 ⟨hz1, hz.2⟩, hzS⟩
    · exact ⟨hz2, hzS⟩
  · refine Subset.antisymm (fun z hz => ?_) fun z hz => ⟨hYC ⟨Or.inl hz.1, hz.2⟩, hC₁ hz.1⟩
    obtain ⟨hzY, hzS⟩ := hCZ 1 hz
    rcases hzY with hz1 | hz2
    · exact ⟨hz1, hzS⟩
    · exact ⟨h21 ⟨hz2, hz.2⟩, hzS⟩

/-! ### (vii): Weber's `C₄` -/

/-- **Weber's `C₄` with the general position of (vii)** ([We67, §6], (v), (vii) of the proof of
Lemma 5). Let `N = {Φ.gauge λ δ ≤ 1}` be Weber's neighbourhood and `X` a nonempty compact
polyhedron of dimension `≤ k`, `2k + 3 ≤ d`, with `Φ.gauge λ δ ≥ 1` on `X` (as for
`C₁ ∪ C₂ ∪ C₃`). Then `X` lies in a collapsible compact polyhedron `C` of dimension `≤ k + 1`
that meets `N` only in `X` and meets the images of given faces `Tⱼ` of `K` only in `X`, provided
`k + #Tⱼ + 1 ≤ d`. -/
theorem exists_trace_exterior_weber {K : Cx N} {L₁ : SimplicialComplex ℝ (Fin (N + 1) → ℝ)}
    (hL₁ : IsSubdiv K L₁) {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hfL : AffOn L₁ f)
    {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → Fin d → ℝ} {m : ℕ} (Φ : TubeFrame a m)
    {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) {k : ℤ} {X : Set (Fin d → ℝ)}
    (hXp : IsCompactPolyhedron X) (hXne : X.Nonempty) (hXk : DimLE X k) (hk : 2 * k + 3 ≤ d)
    (hXG : ∀ y ∈ X, 1 ≤ Φ.gauge lam δ y) {r : ℕ} (T : Fin r → Finset (Fin (N + 1)))
    (hTK : ∀ j, T j ∈ K.faces) (hTk : ∀ j, k + #(T j) + 1 ≤ d) :
    ∃ C : Set (Fin d → ℝ), (∃ z, Collapses C {z}) ∧ IsCompactPolyhedron C ∧
      DimLE C (k + 1) ∧ X ⊆ C ∧ C ∩ {y | Φ.gauge lam δ y ≤ 1} ⊆ X ∧
      ∀ j, C ∩ f '' face (T j) ⊆ X := by
  have hG := Φ.isGaugeAt hlam hδ
  have hfpl : ∀ j, TauCeti.IsPiecewiseAffineOn f (face (T j)) := fun j =>
    (hL₁.isPLOn hfL).isPiecewiseAffineOn.mono (face_subset_space (hTK j))
  exact exists_trace_exterior (Φ.convex_gauge_le hlam hδ 1) (hG.isBounded_le 1)
    ⟨_, hG.centre_mem_interior⟩ hXp hXne hXk hk (hG.inter_interior_eq_empty hXG)
    (fun j => f '' face (T j)) (fun j => (#(T j) : ℤ) - 1)
    (fun j => DimLE.image_of_isPiecewiseAffineOn (hfpl j) (dimLE_closedFace (T j)) subset_rfl)
    (fun j => ((isCompact_face (T j)).image_of_continuousOn (hfpl j).continuousOn).isBounded)
    (fun j => by have := hTk j; omega)

/-- **(vii) of Lemma 5** ([We67, §6]). Let `X = C₁ ∪ C₂ ∪ C₃` satisfy the hypotheses of
`exists_trace_exterior_weber`, with `C₁ ⊆ A₁ ⊆ f(τ)`, `C₂ ⊆ A₂ ⊆ f(σ)` (Weber's `A₁ = f₁(τ₂)`,
`A₂ = f₁(B₂ᵖ)`), `(C₂ ∪ C₃) ∩ A₁ ⊆ C₁` and `(C₁ ∪ C₃) ∩ A₂ ⊆ C₂`. Then Weber's `C₄` can be
chosen with `C₄ ∩ N ⊆ X`, `C₄ ∩ A₁ = C₁`, `C₄ ∩ A₂ = C₂`, and `C₄ ∩ f(Tⱼ) ⊆ X` for given faces
`Tⱼ` of `K` (Weber's `C₄ ∩ f₁(Q) = ∅` once `X` misses `f₁(Q)`). -/
theorem weber_vii {K : Cx N} {L₁ : SimplicialComplex ℝ (Fin (N + 1) → ℝ)}
    (hL₁ : IsSubdiv K L₁) {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hfL : AffOn L₁ f)
    {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → Fin d → ℝ} {m : ℕ} (Φ : TubeFrame a m)
    {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) {σ τ : Finset (Fin (N + 1))}
    (hσK : σ ∈ K.faces) (hτK : τ ∈ K.faces) {C₁ C₂ C₃ A₁ A₂ : Set (Fin d → ℝ)}
    (hA₁ : A₁ ⊆ f '' face τ) (hA₂ : A₂ ⊆ f '' face σ) (hC₁ : C₁ ⊆ A₁) (hC₂ : C₂ ⊆ A₂)
    (h1 : (C₂ ∪ C₃) ∩ A₁ ⊆ C₁) (h2 : (C₁ ∪ C₃) ∩ A₂ ⊆ C₂) {k : ℤ}
    (hXp : IsCompactPolyhedron (C₁ ∪ C₂ ∪ C₃)) (hXne : (C₁ ∪ C₂ ∪ C₃).Nonempty)
    (hXk : DimLE (C₁ ∪ C₂ ∪ C₃) k) (hk : 2 * k + 3 ≤ d)
    (hXG : ∀ y ∈ C₁ ∪ C₂ ∪ C₃, 1 ≤ Φ.gauge lam δ y) (hσk : k + #σ + 1 ≤ d)
    (hτk : k + #τ + 1 ≤ d) {r : ℕ} (T : Fin r → Finset (Fin (N + 1)))
    (hTK : ∀ j, T j ∈ K.faces) (hTk : ∀ j, k + #(T j) + 1 ≤ d) :
    ∃ C₄ : Set (Fin d → ℝ), (∃ z, Collapses C₄ {z}) ∧ IsCompactPolyhedron C₄ ∧
      DimLE C₄ (k + 1) ∧ C₁ ∪ C₂ ∪ C₃ ⊆ C₄ ∧
      C₄ ∩ {y | Φ.gauge lam δ y ≤ 1} ⊆ C₁ ∪ C₂ ∪ C₃ ∧ C₄ ∩ A₁ = C₁ ∧ C₄ ∩ A₂ = C₂ ∧
      ∀ j, C₄ ∩ f '' face (T j) ⊆ C₁ ∪ C₂ ∪ C₃ := by
  let T' : Fin (r + 2) → Finset (Fin (N + 1)) := Fin.cons σ (Fin.cons τ T)
  obtain ⟨C, hcol, hCp, hCk, hXC, hCN, hCZ⟩ := exists_trace_exterior_weber hL₁ hfL Φ hlam hδ
    hXp hXne hXk hk hXG T' (Fin.cases hσK (Fin.cases hτK hTK))
    (Fin.cases hσk (Fin.cases hτk hTk))
  refine ⟨C, hcol, hCp, hCk, hXC, hCN, ?_, ?_, fun j => hCZ j.succ.succ⟩
  · refine Subset.antisymm (fun z hz => ?_) fun z hz => ⟨hXC (Or.inl (Or.inl hz)), hC₁ hz⟩
    rcases hCZ 1 ⟨hz.1, hA₁ hz.2⟩ with (hz1 | hz2) | hz3
    · exact hz1
    · exact h1 ⟨Or.inl hz2, hz.2⟩
    · exact h1 ⟨Or.inr hz3, hz.2⟩
  · refine Subset.antisymm (fun z hz => ?_) fun z hz => ⟨hXC (Or.inl (Or.inr hz)), hC₂ hz⟩
    rcases hCZ 0 ⟨hz.1, hA₂ hz.2⟩ with (hz1 | hz2) | hz3
    · exact h2 ⟨Or.inl hz1, hz.2⟩
    · exact hz2
    · exact h2 ⟨Or.inr hz3, hz.2⟩

/-- **The dimension conditions of (vi) and (vii) in the metastable range.** For faces `σ, τ, T`
of `K` with at most `n + 1` vertices, a common face with `#ρ ≥ 1` vertices and `3n + 3 ≤ 2d`:
with `k₃ = #σ + #τ - #ρ - 1 - d` (Weber's `p + q - r - m`, the dimension of `Y`) and the link
sphere of dimension `m - 1`, `m = d + 1 - #ρ`, the conditions of `exists_trace_link_weber` hold;
with `k₄ = #σ + #τ - #ρ - d` (Weber's `p + q - r - m + 1`, the dimension of `C₁ ∪ C₂ ∪ C₃`) those
of `exists_trace_exterior_weber` hold. -/
theorem weber_gp_arith {n d p q r t : ℕ} (hd : 3 * n + 3 ≤ 2 * d) (hp : p ≤ n + 1)
    (hq : q ≤ n + 1) (ht : t ≤ n + 1) (hr : 1 ≤ r) :
    2 * ((p : ℤ) + q - r - 1 - d) + 3 ≤ (d : ℤ) + 1 - r ∧
      (p : ℤ) + q - r - 1 - d + t + 1 ≤ d ∧
      2 * ((p : ℤ) + q - r - d) + 3 ≤ d ∧ (p : ℤ) + q - r - d + t + 1 ≤ d := by
  omega

end Weber

end TopComb.HW
