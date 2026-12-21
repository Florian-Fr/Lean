module

public import TopComb.HW.FKTSlice

@[expose] public section

/-!
# Step B of Weber's theorem: Weber's `C₁` in the situation of Lemma 5 (W4)

`exists_trace_slice_face` (`HW/FKTSlice.lean`) is Lemma 4 in the outer part of Weber's slice of a
face `τ` of `K` through `Λ = face τ ∩ f⁻¹ S`, under three hypotheses on `Λ`: it misses the face
spanned by the carrier of the centre `b`, and the projection `oppProj` from that face maps it
bijectively onto the opposite face. Here they are proved in Weber's situation: `f` affine on a
subdivision `L₁` of `K` and injective on `face τ`, `γ` a simplex of `L₁` in a face `ρ ⊆ τ` of `K`
with `#γ = #ρ` (top-dimensional in `ρ`), `b` its barycentre, `N` Weber's neighbourhood of `f(γ)`
(`exists_tube_nbhd`) and `S` its link sphere `Φ.link δ`.

* `face_subset_affineSpan`, `exists_add_smul_mem_convexHull`: `γ` spans the plane of `ρ` and is
  a neighbourhood of `b` in it; so the carrier of `b` in `τ` is `ρ` (`bary_ne_zero_iff`).
* `exists_wedge`: for `z ∈ face τ` off `face ρ`, the points near `b` of the ray from `b` towards
  `oppProj z` lie in the join of `γ` and `z`.
* `sum_sdiff_pos_of_link`, `injOn_oppProj_link`, `subset_image_oppProj_link`: the hypotheses
  `hΛpos`, `hΛinj`, `hΛsurj`. Injectivity: two link points `z₁, z₂` with the same `oppProj` give
  the same point `y` near `b` in the joins `γ * zᵢ`; `f` is affine on each join, and the frame
  coordinates of `f y` determine the join parameter and the point of `γ`. Surjectivity: the ray
  from `b` towards a point of the opposite face meets `∂N` in the join `f(∂γ_λ) * S`
  (`join_form`), and `oppProj` is constant along the segments from `γ`.
* `exists_trace_slice_weber`: Weber's `C₁` without these hypotheses.
-/

noncomputable section

open Set Finset Module Geometry

namespace TopComb.HW

/-! ### The simplex `γ` in the plane of `ρ` -/

section Span

/-- **The simplex is a neighbourhood of its barycentre in its plane**: for `p` in the affine span
of `γ`, the ray from `p` through `b = bary γ` continues a little beyond `b` inside `conv γ`. -/
theorem exists_add_smul_mem_convexHull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : Finset E} (hγne : γ.Nonempty) {p : E} (hp : p ∈ affineSpan ℝ (γ : Set E)) :
    ∃ κ > 0, ∀ κ' ∈ Icc (0 : ℝ) κ, bary γ + κ' • (bary γ - p) ∈ convexHull ℝ (γ : Set E) := by
  classical
  have hp' : p ∈ affineSpan ℝ (Set.range ((↑) : γ → E)) := by rwa [Subtype.range_coe]
  obtain ⟨η, hη1, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hp'
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hη1]
  set n : ℝ := (#γ : ℝ) with hn_def
  have hn : 0 < n := Nat.cast_pos.2 hγne.card_pos
  set M := ∑ i, |η i| with hM_def
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨1 / (n * (M + 1)), by positivity, fun κ' hκ' => ?_⟩
  have hb : bary γ = ∑ i : γ, n⁻¹ • (i : E) := by
    rw [bary]
    exact (Finset.sum_coe_sort γ fun e => n⁻¹ • e).symm
  have heq : bary γ + κ' • (bary γ - ∑ i, η i • (i : E)) =
      ∑ i : γ, ((1 + κ') * n⁻¹ - κ' * η i) • (i : E) := by
    rw [hb, ← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    module
  rw [heq]
  refine (convex_convexHull ℝ _).sum_mem (fun i _ => ?_) ?_
    (fun i _ => subset_convexHull ℝ _ i.2)
  · have hle : |η i| ≤ M := Finset.single_le_sum (f := fun j => |η j|)
      (fun j _ => abs_nonneg (η j)) (Finset.mem_univ i)
    have h1 : κ' * η i ≤ κ' * M := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hle) hκ'.1
    have h2 : κ' * M ≤ 1 / (n * (M + 1)) * M := mul_le_mul_of_nonneg_right hκ'.2 hM
    have h3 : 1 / (n * (M + 1)) * M ≤ n⁻¹ := by
      have : 1 / (n * (M + 1)) * M = n⁻¹ * (M / (M + 1)) := by field_simp
      rw [this]
      exact mul_le_of_le_one_right (inv_nonneg.2 hn.le) ((div_le_one (by linarith)).2 (by linarith))
    have h4 : n⁻¹ ≤ (1 + κ') * n⁻¹ :=
      le_mul_of_one_le_left (inv_nonneg.2 hn.le) (by linarith [hκ'.1])
    linarith
  · rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      ← Finset.mul_sum, hη1, nsmul_eq_mul]
    field_simp
    ring

variable {N : ℕ}

/-- A simplex `γ` in `face ρ` with `#γ = #ρ` spans the plane of `ρ`. -/
theorem face_subset_affineSpan {ρ : Finset (Fin (N + 1))} {γ : Finset (Fin (N + 1) → ℝ)}
    (hγi : AffineIndependent ℝ ((↑) : γ → Fin (N + 1) → ℝ)) (hγne : γ.Nonempty)
    (hγρ : convexHull ℝ (γ : Set (Fin (N + 1) → ℝ)) ⊆ face ρ) (hcard : #γ = #ρ) :
    face ρ ⊆ affineSpan ℝ (γ : Set (Fin (N + 1) → ℝ)) := by
  have hrange : Set.range ((↑) : γ → Fin (N + 1) → ℝ) = (γ : Set (Fin (N + 1) → ℝ)) :=
    Subtype.range_coe
  have hle : affineSpan ℝ (Set.range ((↑) : γ → Fin (N + 1) → ℝ)) ≤
      affineSpan ℝ (vtx ρ : Set (Fin (N + 1) → ℝ)) := by
    rw [hrange]
    refine affineSpan_le.2 fun x hx => ?_
    have h := hγρ (subset_convexHull ℝ _ hx)
    rw [← convexHull_vtx] at h
    exact convexHull_subset_affineSpan _ h
  have hpos := hγne.card_pos
  have hrk : finrank ℝ (affineSpan ℝ (vtx ρ : Set (Fin (N + 1) → ℝ))).direction = #ρ - 1 := by
    rw [direction_affineSpan]
    have hsing : AffineIndependent ℝ fun j : Fin (N + 1) => (Pi.single j 1 : Fin (N + 1) → ℝ) := by
      convert (Pi.basisFun ℝ (Fin (N + 1))).linearIndependent.affineIndependent using 1
      funext j
      simp
    have h := hsing.finrank_vectorSpan_image_finset (s := ρ) (n := #ρ - 1) (by omega)
    have e : (vtx ρ : Set (Fin (N + 1) → ℝ)) =
        ((ρ.image fun j => (Pi.single j 1 : Fin (N + 1) → ℝ) : Finset _) : Set _) := by
      rw [vtx, Finset.coe_image]
    rw [e]
    exact h
  have heq := hγi.affineSpan_eq_of_le_of_card_eq_finrank_add_one hle (by
    rw [hrk, Fintype.card_coe]; omega)
  intro x hx
  rw [← convexHull_vtx] at hx
  have h := convexHull_subset_affineSpan _ hx
  rwa [← heq, hrange] at h

/-- **The carrier of the barycentre.** If `γ` spans the plane of `ρ` inside `face ρ`, the
coordinates of `bary γ` are nonzero exactly on `ρ`. -/
theorem bary_ne_zero_iff {ρ : Finset (Fin (N + 1))} {γ : Finset (Fin (N + 1) → ℝ)}
    (hγne : γ.Nonempty) (hγρ : convexHull ℝ (γ : Set (Fin (N + 1) → ℝ)) ⊆ face ρ)
    (hspan : face ρ ⊆ affineSpan ℝ (γ : Set (Fin (N + 1) → ℝ))) (i : Fin (N + 1)) :
    bary γ i ≠ 0 ↔ i ∈ ρ := by
  constructor
  · intro h
    by_contra hi
    exact h (zero_of_mem_face (hγρ (bary_mem hγne)) hi)
  · intro hi h0
    obtain ⟨κ, hκ, hmem⟩ := exists_add_smul_mem_convexHull hγne (hspan (single_mem_face i hi))
    have h := (hγρ (hmem κ ⟨hκ.le, le_rfl⟩)).1.1 i
    have h' : (bary γ + κ • (bary γ - (Pi.single i 1 : Fin (N + 1) → ℝ))) i = -κ := by
      simp [h0]
    linarith

end Span

/-! ### Coordinates on the opposite face -/

section Opp

variable {N : ℕ}

theorem sum_sdiff_lineMap (τ ρ : Finset (Fin (N + 1))) (x y : Fin (N + 1) → ℝ) (c : ℝ) :
    ∑ i ∈ τ \ ρ, AffineMap.lineMap x y c i =
      (1 - c) * ∑ i ∈ τ \ ρ, x i + c * ∑ i ∈ τ \ ρ, y i := by
  simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, Finset.mul_sum]

theorem oppProj_of_mem_face {τ ρ : Finset (Fin (N + 1))} {w : Fin (N + 1) → ℝ}
    (hw : w ∈ face (τ \ ρ)) : oppProj τ ρ w = w := by
  unfold oppProj
  rw [sum_face hw, inv_one, one_smul]
  funext i
  split_ifs with hi
  · rfl
  · exact (zero_of_mem_face hw hi).symm

/-- **The wedge.** Let `γ` span the plane of `ρ ⊆ τ` and `z ∈ face τ` have positive mass
`a = ∑_{τ ∖ ρ} z` off `ρ`. For small `t > 0`, the point at parameter `t` on the ray from
`b = bary γ` towards `oppProj z` is the point at parameter `t / a < 1` on a segment from a point
of `conv γ` to `z`. -/
theorem exists_wedge {τ ρ : Finset (Fin (N + 1))} {γ : Finset (Fin (N + 1) → ℝ)}
    (hγne : γ.Nonempty) (hρτ : ρ ⊆ τ)
    (hspan : face ρ ⊆ affineSpan ℝ (γ : Set (Fin (N + 1) → ℝ))) {z : Fin (N + 1) → ℝ}
    (hz : z ∈ face τ) (ha : 0 < ∑ i ∈ τ \ ρ, z i) :
    ∃ t₀ > 0, ∀ t, 0 < t → t ≤ t₀ → ∃ g ∈ convexHull ℝ (γ : Set (Fin (N + 1) → ℝ)),
      AffineMap.lineMap (bary γ) (oppProj τ ρ z) t =
        AffineMap.lineMap g z (t / ∑ i ∈ τ \ ρ, z i) ∧ t / ∑ i ∈ τ \ ρ, z i < 1 := by
  classical
  set a := ∑ i ∈ τ \ ρ, z i with ha_def
  set w := oppProj τ ρ z with hw_def
  have hsplit : ∑ i ∈ τ \ ρ, z i + ∑ i ∈ ρ, z i = 1 := by
    rw [Finset.sum_sdiff hρτ, sum_face hz]
  have hρnn : 0 ≤ ∑ i ∈ ρ, z i := Finset.sum_nonneg fun i _ => hz.1.1 i
  have ha1 : a ≤ 1 := by linarith
  have hwi : ∀ i, a * w i = if i ∈ τ \ ρ then z i else 0 := fun i => by
    simp only [hw_def, oppProj, Pi.smul_apply, smul_eq_mul, ← ha_def]
    rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  -- `z = (1 - a) p + a w` with `p` in the plane of `ρ`
  obtain ⟨p, hp, hzp⟩ : ∃ p ∈ affineSpan ℝ (γ : Set (Fin (N + 1) → ℝ)),
      ∀ i, z i = (1 - a) * p i + a * w i := by
    rcases lt_or_eq_of_le ha1 with hlt | heq
    · have h1a : 0 < 1 - a := by linarith
      refine ⟨(1 - a)⁻¹ • fun i => if i ∈ τ \ ρ then 0 else z i, hspan (mem_face_of
        (fun i => ?_) (fun i hi => ?_) ?_), fun i => ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul]
        split_ifs
        · simp
        · exact mul_nonneg (inv_nonneg.2 h1a.le) (hz.1.1 i)
      · simp only [Pi.smul_apply, smul_eq_mul]
        split_ifs with h
        · simp
        · have hiτ : i ∉ τ := fun hiτ => h (Finset.mem_sdiff.2 ⟨hiτ, hi⟩)
          rw [zero_of_mem_face hz hiτ, mul_zero]
      · simp only [Pi.smul_apply, smul_eq_mul]
        rw [← Finset.mul_sum, Finset.sum_congr rfl fun i hi =>
          (show (if i ∈ τ \ ρ then 0 else z i) = z i from
            by simp [hi])]
        rw [show ∑ i ∈ ρ, z i = 1 - a by linarith, inv_mul_cancel₀ h1a.ne']
      · rw [hwi]
        simp only [Pi.smul_apply, smul_eq_mul]
        split_ifs
        · ring
        · field_simp
          ring
    · refine ⟨bary γ, convexHull_subset_affineSpan _ (bary_mem hγne), fun i => ?_⟩
      rw [hwi, ← heq, sub_self, zero_mul, zero_add]
      split_ifs with h
      · rfl
      · by_cases hiτ : i ∈ τ
        · have hiρ : i ∈ ρ := by
            by_contra hiρ; exact h (Finset.mem_sdiff.2 ⟨hiτ, hiρ⟩)
          have h0 : ∑ i ∈ ρ, z i = 0 := by linarith
          exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hz.1.1 j).1 h0 i hiρ
        · exact zero_of_mem_face hz hiτ
  obtain ⟨κ, hκ, hmem⟩ := exists_add_smul_mem_convexHull hγne hp
  refine ⟨a * κ / (1 + κ), by positivity, fun t ht htt => ?_⟩
  set c := t / a with hc_def
  have hc0 : 0 < c := div_pos ht ha
  have hca : c * a = t := div_mul_cancel₀ t ha.ne'
  have hcκ : c ≤ κ / (1 + κ) := by
    rw [hc_def, div_le_iff₀ ha]
    calc t ≤ a * κ / (1 + κ) := htt
      _ = κ / (1 + κ) * a := by ring
  have hc1 : c < 1 := hcκ.trans_lt ((div_lt_one (by linarith)).2 (by linarith))
  have h1c : 0 < 1 - c := by linarith
  set κ' := (c - t) / (1 - c) with hκ'_def
  have hct : 0 ≤ c - t := by nlinarith
  have hκ'1 : (1 - c) * κ' = c - t := by rw [hκ'_def]; field_simp
  have hκ'0 : 0 ≤ κ' := div_nonneg hct h1c.le
  have hκ'κ : κ' ≤ κ := by
    rw [hκ'_def, div_le_iff₀ h1c]
    have : c ≤ κ * (1 - c) := by
      rw [le_div_iff₀ (by linarith)] at hcκ; linarith
    linarith
  refine ⟨bary γ + κ' • (bary γ - p), hmem κ' ⟨hκ'0, hκ'κ⟩, ?_, hc1⟩
  funext i
  simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.sub_apply]
  rw [hzp i]
  linear_combination (-(bary γ i - p i)) * hκ'1 + (p i - w i) * hca

end Opp

/-! ### The three hypotheses on the link part in Weber's situation -/

section Weber

variable {N d : ℕ}

/-- The simplex of `L` whose relative interior contains a point `x` of a union of simplices `T`
with `G (f x) ≤ 1` contains `γ`, by the far condition. -/
theorem exists_star_simplex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : SimplicialComplex ℝ E} {T : Set E} (hT : PLGen.IsSubOf L T) (hTL : T ⊆ L.space)
    {f : E → Fin d → ℝ} {γ : Finset E} (hγ : γ ∈ L.faces) {G : (Fin d → ℝ) → ℝ}
    (hfar : FarCond L f T (bary γ) G) {x : E} (hx : x ∈ T) (hxG : G (f x) ≤ 1) :
    ∃ s ∈ L.faces, γ ⊆ s ∧ x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) ∧
      convexHull ℝ (s : Set E) ⊆ T := by
  obtain ⟨s, ⟨hs, hxs⟩, -⟩ := SimplicialComplex.existsUnique_mem_intrinsicInterior (hTL hx)
  have hbs : bary γ ∈ convexHull ℝ (s : Set E) := by
    by_contra hbs
    exact absurd hxG (not_le.2 (hfar s hs hbs x (intrinsicInterior_subset hxs) hx))
  exact ⟨s, hs, subset_of_bary_mem hγ hs hbs, hxs, hT s hs ⟨x, hxs, hx⟩⟩

/-- **`hΛpos`**: the link part of `face τ` misses `face ρ`. -/
theorem sum_sdiff_pos_of_link {K : Cx N} {L₁ : SimplicialComplex ℝ (Fin (N + 1) → ℝ)}
    (hL₁ : IsSubdiv K L₁) {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hfL : AffOn L₁ f)
    {τ ρ : Finset (Fin (N + 1))} (hτK : τ ∈ K.faces) (hρK : ρ ∈ K.faces) (hρτ : ρ ⊆ τ)
    {γ : Finset (Fin (N + 1) → ℝ)} (hγ : γ ∈ L₁.faces)
    (hspan : face ρ ⊆ affineSpan ℝ (γ : Set (Fin (N + 1) → ℝ))) {m : ℕ}
    (Φ : TubeFrame (fun e : γ => f e.1) m) [Nonempty γ] {lam δ : ℝ} (hδ : 0 < δ)
    (hfar : FarCond L₁ f (face τ) (bary γ) (Φ.gauge lam δ)) {z : Fin (N + 1) → ℝ}
    (hz : z ∈ face τ) (hzS : f z ∈ Φ.link δ) : 0 < ∑ i ∈ τ \ ρ, z i := by
  classical
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hz.1.1 i) fun h0 => ?_
  have h0' := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hz.1.1 i).1 h0.symm
  have hzρ : z ∈ face ρ := by
    refine mem_face_of hz.1.1 (fun i hi => ?_) ?_
    · by_cases hiτ : i ∈ τ
      · exact h0' i (Finset.mem_sdiff.2 ⟨hiτ, hi⟩)
      · exact zero_of_mem_face hz hiτ
    · have h := Finset.sum_sdiff hρτ (f := z)
      rw [sum_face hz, ← h0] at h
      linarith
  have hτL : face τ ⊆ L₁.space := hL₁.space_eq ▸ face_subset_space hτK
  obtain ⟨s, hs, hγs, hzs, -⟩ := exists_star_simplex (hL₁.isSubOf τ hτK) hτL hγ hfar hz
    (le_of_eq (Φ.gauge_of_mem_link hδ hzS))
  have hsρ : convexHull ℝ (s : Set _) ⊆ face ρ := hL₁.isSubOf ρ hρK s hs ⟨z, hzs, hzρ⟩
  have hcard : #s ≤ #γ := (L₁.indep hs).card_le_card_of_subset_affineSpan fun x hx =>
    hspan (hsρ (subset_convexHull ℝ _ hx))
  obtain rfl := Finset.eq_of_subset_of_card_le hγs hcard
  have hω := ω_f_of_mem hfL hγ Φ (intrinsicInterior_subset hzs)
  have h := hzS.2
  rw [hω, norm_zero] at h
  exact hδ.ne h

/-- **`hΛinj`**: `oppProj` is injective on the link part of `face τ`. -/
theorem injOn_oppProj_link {K : Cx N} {L₁ : SimplicialComplex ℝ (Fin (N + 1) → ℝ)}
    (hL₁ : IsSubdiv K L₁) {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hfL : AffOn L₁ f)
    {τ ρ : Finset (Fin (N + 1))} (hτK : τ ∈ K.faces) (hρK : ρ ∈ K.faces) (hρτ : ρ ⊆ τ)
    (hinj : InjOn f (face τ)) {γ : Finset (Fin (N + 1) → ℝ)} (hγ : γ ∈ L₁.faces)
    (hγρ : convexHull ℝ (γ : Set (Fin (N + 1) → ℝ)) ⊆ face ρ)
    (hspan : face ρ ⊆ affineSpan ℝ (γ : Set (Fin (N + 1) → ℝ))) {m : ℕ}
    (Φ : TubeFrame (fun e : γ => f e.1) m) [Nonempty γ] {lam δ : ℝ} (hδ : 0 < δ)
    (hfar : FarCond L₁ f (face τ) (bary γ) (Φ.gauge lam δ)) :
    InjOn (oppProj τ ρ) {x | x ∈ face τ ∧ f x ∈ Φ.link δ} := by
  rintro z₁ ⟨hz₁, hz₁S⟩ z₂ ⟨hz₂, hz₂S⟩ hzz
  have hγne := L₁.nonempty_of_mem_faces hγ
  have hτL : face τ ⊆ L₁.space := hL₁.space_eq ▸ face_subset_space hτK
  have hγτ : convexHull ℝ (γ : Set (Fin (N + 1) → ℝ)) ⊆ face τ :=
    fun x hx => ⟨(hγρ hx).1, (hγρ hx).2.trans hρτ⟩
  have ha₁ := sum_sdiff_pos_of_link hL₁ hfL hτK hρK hρτ hγ hspan Φ hδ hfar hz₁ hz₁S
  have ha₂ := sum_sdiff_pos_of_link hL₁ hfL hτK hρK hρτ hγ hspan Φ hδ hfar hz₂ hz₂S
  obtain ⟨s₁, hs₁, hγs₁, hz₁s, -⟩ := exists_star_simplex (hL₁.isSubOf τ hτK) hτL hγ hfar hz₁
    (le_of_eq (Φ.gauge_of_mem_link hδ hz₁S))
  obtain ⟨s₂, hs₂, hγs₂, hz₂s, -⟩ := exists_star_simplex (hL₁.isSubOf τ hτK) hτL hγ hfar hz₂
    (le_of_eq (Φ.gauge_of_mem_link hδ hz₂S))
  obtain ⟨t₁, ht₁, hw₁⟩ := exists_wedge hγne hρτ hspan hz₁ ha₁
  obtain ⟨t₂, ht₂, hw₂⟩ := exists_wedge hγne hρτ hspan hz₂ ha₂
  obtain ⟨g₁, hg₁, he₁, hc₁⟩ := hw₁ (min t₁ t₂) (lt_min ht₁ ht₂) (min_le_left _ _)
  obtain ⟨g₂, hg₂, he₂, hc₂⟩ := hw₂ (min t₁ t₂) (lt_min ht₁ ht₂) (min_le_right _ _)
  rw [hzz] at he₁
  set c₁ := min t₁ t₂ / ∑ i ∈ τ \ ρ, z₁ i
  set c₂ := min t₁ t₂ / ∑ i ∈ τ \ ρ, z₂ i
  have hc₁0 : 0 < c₁ := div_pos (lt_min ht₁ ht₂) ha₁
  have hc₂0 : 0 < c₂ := div_pos (lt_min ht₁ ht₂) ha₂
  -- `f` is affine on the joins `γ * zᵢ`
  have hfj : ∀ s ∈ L₁.faces, γ ⊆ s → ∀ g ∈ convexHull ℝ (γ : Set (Fin (N + 1) → ℝ)),
      ∀ z ∈ convexHull ℝ (s : Set (Fin (N + 1) → ℝ)), ∀ c ∈ Icc (0 : ℝ) 1,
        f (AffineMap.lineMap g z c) = AffineMap.lineMap (f g) (f z) c := by
    intro s hs hγs g hg z hz c hc
    obtain ⟨A, hA⟩ := hfL s hs
    have hgs : g ∈ convexHull ℝ (s : Set (Fin (N + 1) → ℝ)) :=
      convexHull_mono (Finset.coe_subset.2 hγs) hg
    rw [hA ((convex_convexHull ℝ _).lineMap_mem hgs hz hc), AffineMap.apply_lineMap, ← hA hgs,
      ← hA hz]
  have hY : AffineMap.lineMap (f g₁) (f z₁) c₁ = AffineMap.lineMap (f g₂) (f z₂) c₂ := by
    rw [← hfj s₁ hs₁ hγs₁ g₁ hg₁ z₁ (intrinsicInterior_subset hz₁s) c₁ ⟨hc₁0.le, hc₁.le⟩,
      ← hfj s₂ hs₂ hγs₂ g₂ hg₂ z₂ (intrinsicInterior_subset hz₂s) c₂ ⟨hc₂0.le, hc₂.le⟩, ← he₁,
      ← he₂]
  have hωg₁ := ω_f_of_mem hfL hγ Φ hg₁
  have hωg₂ := ω_f_of_mem hfL hγ Φ hg₂
  -- the transversal coordinates give the join parameter
  have hω : ∀ g z : Fin (N + 1) → ℝ, ∀ c : ℝ, Φ.ω (f g) = 0 →
      Φ.ω (AffineMap.lineMap (f g) (f z) c) = c • Φ.ω (f z) := by
    intro g z c h
    rw [AffineMap.apply_lineMap, h, AffineMap.lineMap_apply_module, smul_zero, zero_add]
  have hcc : c₁ = c₂ := by
    have h := congrArg (fun y => ‖Φ.ω y‖) hY
    rw [hω _ _ _ hωg₁, hω _ _ _ hωg₂, norm_smul, norm_smul, hz₁S.2, hz₂S.2,
      Real.norm_of_nonneg hc₁0.le, Real.norm_of_nonneg hc₂0.le] at h
    exact mul_right_cancel₀ hδ.ne' h
  -- the barycentric coordinates give the point of `γ`
  have hμ : ∀ e, Φ.μ e (f g₁) = Φ.μ e (f g₂) := by
    intro e
    have h := congrArg (Φ.μ e) hY
    rw [AffineMap.apply_lineMap, AffineMap.apply_lineMap, hz₁S.1 e, hz₂S.1 e, ← hcc,
      AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module] at h
    simp only [smul_eq_mul] at h
    have h1c : (1 - c₁) ≠ 0 := by linarith
    exact mul_left_cancel₀ h1c (by linarith)
  have hfg : f g₁ = f g₂ := Φ.eq_of_coords _ _ hμ (by rw [hωg₁, hωg₂])
  have hgg : g₁ = g₂ := hinj (hγτ hg₁) (hγτ hg₂) hfg
  rw [← hgg, ← hcc] at he₂
  have h := he₁.symm.trans he₂
  rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module] at h
  exact smul_right_injective _ hc₁0.ne' (add_left_cancel h)

/-- **`hΛsurj`**: `oppProj` maps the link part of `face τ` onto the opposite face. -/
theorem subset_image_oppProj_link {K : Cx N} {L₁ : SimplicialComplex ℝ (Fin (N + 1) → ℝ)}
    (hL₁ : IsSubdiv K L₁) {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hfL : AffOn L₁ f)
    {τ ρ : Finset (Fin (N + 1))} (hτK : τ ∈ K.faces) (hρτ : ρ ⊆ τ)
    (hinj : InjOn f (face τ)) (hfc : ContinuousOn f (face τ)) {γ : Finset (Fin (N + 1) → ℝ)}
    (hγ : γ ∈ L₁.faces) (hγρ : convexHull ℝ (γ : Set (Fin (N + 1) → ℝ)) ⊆ face ρ) {m : ℕ}
    (Φ : TubeFrame (fun e : γ => f e.1) m) [Nonempty γ] {lam δ : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) (hδ : 0 < δ)
    (hfar : FarCond L₁ f (face τ) (bary γ) (Φ.gauge lam δ)) :
    face (τ \ ρ) ⊆ oppProj τ ρ '' {x | x ∈ face τ ∧ f x ∈ Φ.link δ} := by
  intro w hw
  have hγne := L₁.nonempty_of_mem_faces hγ
  have hτL : face τ ⊆ L₁.space := hL₁.space_eq ▸ face_subset_space hτK
  have hγτ : convexHull ℝ (γ : Set (Fin (N + 1) → ℝ)) ⊆ face τ :=
    fun x hx => ⟨(hγρ hx).1, (hγρ hx).2.trans hρτ⟩
  have hwτ : w ∈ face τ := ⟨hw.1, hw.2.trans Finset.sdiff_subset⟩
  have hbτ : bary γ ∈ face τ := hγτ (bary_mem hγne)
  have hτcv : Convex ℝ (face τ) := by rw [← convexHull_vtx]; exact convex_convexHull ℝ _
  have hG : IsGaugeAt (f (bary γ)) (Φ.gauge lam δ) := by
    rw [f_bary hfL hγ]; exact Φ.isGaugeAt hlam0 hδ
  have hGf : ContinuousOn (fun x => Φ.gauge lam δ (f x)) (face τ) :=
    (Φ.continuous_gauge lam δ).comp_continuousOn hfc
  obtain ⟨ε, hε0, hε1, hεX⟩ := exists_homExt_eps (isCompact_face τ) hτcv hbτ hG hGf
  have hγ0 : ∀ x ∈ convexHull ℝ (γ : Set (Fin (N + 1) → ℝ)), ∀ i ∈ τ \ ρ, x i = 0 :=
    fun x hx i hi => zero_of_mem_face (hγρ hx) (Finset.mem_sdiff.1 hi).2
  have hb0 := hγ0 _ (bary_mem hγne)
  have hyτ : AffineMap.lineMap (bary γ) w ε ∈ face τ := hτcv.lineMap_mem hbτ hwτ ⟨hε0.le, hε1⟩
  have hysum : ∑ i ∈ τ \ ρ, AffineMap.lineMap (bary γ) w ε i = ε := by
    rw [sum_sdiff_lineMap, Finset.sum_eq_zero hb0, sum_face hw]; ring
  have hyb : AffineMap.lineMap (bary γ) w ε ≠ bary γ := fun h => by
    rw [h, Finset.sum_eq_zero hb0] at hysum; linarith
  obtain ⟨s, hs, hγs, hys, hsτ⟩ := exists_star_simplex (hL₁.isSubOf τ hτK) hτL hγ hfar hyτ
    (hεX w hwτ)
  have hbs : bary γ ∈ convexHull ℝ (s : Set (Fin (N + 1) → ℝ)) :=
    convexHull_mono (Finset.coe_subset.2 hγs) (bary_mem hγne)
  obtain ⟨y', hy's, hy'G, t', ht', hyy'⟩ := exists_gauge_boundary_point hfL hG
    (fun x hx h => hinj hx hbτ h) hfar hs hbs hsτ (intrinsicInterior_subset hys) (hεX w hwτ) hyb
  have hj := join_form hfL hγ Φ (fun x hx y hy h => hinj hx (hγτ hy) h) hlam0 hlam1 hδ hfar hs
    hγs hsτ
  have hy'J : y' ∈ joinSet {x | x ∈ convexHull ℝ (γ : Set (Fin (N + 1) → ℝ)) ∧
      Φ.gauge lam δ (f x) = 1} {z | z ∈ convexHull ℝ (s : Set (Fin (N + 1) → ℝ)) ∧
      f z ∈ Φ.link δ} := by
    rw [← hj]; exact ⟨hy's, hy'G⟩
  have hy'sum : ∑ i ∈ τ \ ρ, y' i ≠ 0 := by
    intro h0
    rw [hyy', sum_sdiff_lineMap, Finset.sum_eq_zero hb0, h0] at hysum
    linarith
  have hopp : oppProj τ ρ y' = w := by
    rw [← oppProj_lineMap hb0 y' ht'.1.ne', ← hyy', oppProj_lineMap hb0 w hε0.ne',
      oppProj_of_mem_face hw]
  rcases hy'J with (hA | hB) | hseg
  · exact absurd (Finset.sum_eq_zero (hγ0 y' hA.1)) hy'sum
  · exact ⟨y', ⟨hsτ hB.1, hB.2⟩, hopp⟩
  · simp only [Set.mem_iUnion, exists_prop] at hseg
    obtain ⟨x, hxA, z, hzB, hy'xz⟩ := hseg
    rw [segment_eq_image_lineMap] at hy'xz
    obtain ⟨β, -, rfl⟩ := hy'xz
    have hβ0 : β ≠ 0 := by
      rintro rfl
      rw [AffineMap.lineMap_apply_zero] at hy'sum
      exact hy'sum (Finset.sum_eq_zero (hγ0 x hxA.1))
    refine ⟨z, ⟨hsτ hzB.1, hzB.2⟩, ?_⟩
    rw [← oppProj_lineMap (hγ0 x hxA.1) z hβ0]
    exact hopp

/-- The link sphere `Φ.link δ` is a compact polyhedron. -/
theorem TubeFrame.isCompactPolyhedron_link {ι : Type*} [Fintype ι] [Nonempty ι]
    {a : ι → Fin d → ℝ} {m : ℕ} (Φ : TubeFrame a m) {δ : ℝ} (hδ : 0 < δ) :
    IsCompactPolyhedron (Φ.link δ) := by
  have heq : Φ.link δ = {y | Φ.gauge 1 δ y = 1} ∩
      (AffineMap.pi fun i => Φ.μ i) ⁻¹' {fun _ => (Fintype.card ι : ℝ)⁻¹} := by
    ext z
    constructor
    · intro hz
      exact ⟨Φ.gauge_of_mem_link hδ hz, funext fun i => by simp [hz.1 i]⟩
    · rintro ⟨h1, h2⟩
      have hμ : ∀ i, Φ.μ i z = (Fintype.card ι : ℝ)⁻¹ := fun i => by
        have := congrFun h2 i; simpa using this
      refine ⟨hμ, ?_⟩
      have h1' : Φ.gauge 1 δ z = 1 := h1
      rw [TubeFrame.gauge, Φ.gaugeP_eq_zero_of_μ hμ, zero_add, div_eq_one_iff_eq hδ.ne'] at h1'
      exact h1'
  rw [heq]
  have hpt : IsCompactPolyhedron ({fun _ => (Fintype.card ι : ℝ)⁻¹} : Set (ι → ℝ)) := by
    have := isCompactPolyhedron_convexHull_finset
      ({fun _ => (Fintype.card ι : ℝ)⁻¹} : Finset (ι → ℝ))
    rwa [Finset.coe_singleton, convexHull_singleton] at this
  exact ((Φ.isGaugeAt one_pos hδ).isCompactPolyhedron_level
    (Φ.isPiecewiseAffineOn_gauge 1 δ univ) 1).inter_preimage
    (isPiecewiseAffineOn_affineMap _ _).isPLOn hpt

/-- **Weber's `C₁` in the situation of Lemma 5.** Let `f` be affine on a subdivision `L₁` of `K`
and satisfy Weber's invariant, `τ` a face of `K`, `ρ ⊆ τ` a face of `K`, and `γ` a simplex of
`L₁` in `face ρ` with `#γ = #ρ` (top-dimensional in `ρ`, as the common simplex of Prop. 7 in
the common face `σ ∩ τ`). For a frame `Φ` of `f(γ)` and `0 < λ < 1`, for all small `δ` (Weber's
neighbourhood `N = {Φ.gauge λ δ ≤ 1}`, `b = bary γ`, `S = Φ.link δ`): every nonempty compact
polyhedron `X` of dimension `≤ k`, `2k + 2 ≤ #(τ ∖ ρ)`, in the image of the outer part of Weber's
slice of `τ` through `Λ = face τ ∩ f⁻¹ S` lies in a collapsible compact polyhedron `C` in the same
image, of dimension `≤ k + 1`, that meets `∂N` and the images of the facets of `τ` only in
`X`, and each of finitely many sets `Yⱼ` of dimension `≤ mⱼ`, `k + mⱼ + 2 ≤ #(τ ∖ ρ)`, only in
`X`. -/
theorem exists_trace_slice_weber {K : Cx N} {L₁ : SimplicialComplex ℝ (Fin (N + 1) → ℝ)}
    (hL₁ : IsSubdiv K L₁) {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hfL : AffOn L₁ f)
    (hf : WInv K f) {τ ρ : Finset (Fin (N + 1))} (hτK : τ ∈ K.faces) (hρK : ρ ∈ K.faces)
    (hρτ : ρ ⊆ τ) {γ : Finset (Fin (N + 1) → ℝ)} (hγ : γ ∈ L₁.faces)
    (hγρ : convexHull ℝ (γ : Set (Fin (N + 1) → ℝ)) ⊆ face ρ) (hcard : #γ = #ρ) {m : ℕ}
    (Φ : TubeFrame (fun e : γ => f e.1) m) [Nonempty γ] {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ {k : ℤ} {X : Set (Fin d → ℝ)}, IsCompactPolyhedron X →
      X.Nonempty → DimLE X k → 2 * k + 2 ≤ #(τ \ ρ) →
      X ⊆ f '' outerSlice (face τ) (bary γ) {x | x ∈ face τ ∧ f x ∈ Φ.link δ}
        (fun x => Φ.gauge lam δ (f x)) →
      ∀ {r : ℕ} (Y : Fin r → Set (Fin d → ℝ)) (mY : Fin r → ℤ), (∀ j, DimLE (Y j) (mY j)) →
        (∀ j, k + mY j + 2 ≤ #(τ \ ρ)) →
      ∃ C : Set (Fin d → ℝ), (∃ z, Collapses C {z}) ∧ IsCompactPolyhedron C ∧
        DimLE C (k + 1) ∧ X ⊆ C ∧
        C ⊆ f '' outerSlice (face τ) (bary γ) {x | x ∈ face τ ∧ f x ∈ Φ.link δ}
          (fun x => Φ.gauge lam δ (f x)) ∧
        C ∩ ({z | Φ.gauge lam δ z = 1} ∪ ⋃ i ∈ τ, f '' face (τ.erase i)) ⊆ X ∧
        ∀ j, C ∩ Y j ⊆ X := by
  classical
  have hγne := L₁.nonempty_of_mem_faces hγ
  have hinjτ : InjOn f (face τ) := hf.2.1 τ hτK
  have hτL : face τ ⊆ L₁.space := hL₁.space_eq ▸ face_subset_space hτK
  have hspan := face_subset_affineSpan (L₁.indep hγ) hγne hγρ hcard
  have hγτ : convexHull ℝ (γ : Set (Fin (N + 1) → ℝ)) ⊆ face τ :=
    fun x hx => ⟨(hγρ hx).1, (hγρ hx).2.trans hρτ⟩
  obtain ⟨δ₀, hδ₀, htube⟩ := exists_tube_nbhd hL₁.finite hfL (hL₁.isSubOf τ hτK) hτL
    (isCompact_face τ).isClosed hγ Φ (fun x hx y hy h => hinjτ hx (hγτ hy) h) hlam0 hlam1
  refine ⟨δ₀, hδ₀, fun δ hδ hδδ₀ k X hXp hXne hXk hk hXB r Y mY hY hYk => ?_⟩
  obtain ⟨hfar, hcone⟩ := htube δ hδ hδδ₀
  have hbiff := bary_ne_zero_iff hγne hγρ hspan
  have hcar : carrier τ (bary γ) = ρ := by
    ext i
    simp only [carrier, Finset.mem_filter]
    exact ⟨fun h => (hbiff i).1 h.2, fun h => ⟨hρτ h, (hbiff i).2 h⟩⟩
  have hsd : τ.filter (fun i => bary γ i = 0) = τ \ ρ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    refine ⟨fun h => ⟨h.1, fun hiρ => (hbiff i).2 hiρ h.2⟩, fun h => ⟨h.1, ?_⟩⟩
    by_contra h0
    exact h.2 ((hbiff i).1 h0)
  have hfpl : TauCeti.IsPiecewiseAffineOn f (face τ) :=
    (hL₁.isPLOn hfL).isPiecewiseAffineOn.mono (face_subset_space hτK)
  have hb : bary γ ∈ face τ := hγτ (bary_mem hγne)
  have hG : IsGaugeAt (f (bary γ)) (Φ.gauge lam δ) := by
    rw [f_bary hfL hγ]; exact Φ.isGaugeAt hlam0 hδ
  refine exists_trace_slice_face hfpl hinjτ hb hG (Φ.isPiecewiseAffineOn_gauge lam δ univ)
    (fun x hx hxG t ht => ?_) (fun i hi hbi y hy => ?_) (Φ.isCompactPolyhedron_link hδ)
    (fun z hz => Φ.gauge_of_mem_link hδ hz) (fun z hz hzS => ?_) ?_ ?_ hXp hXne hXk
    (by rw [hsd]; exact hk) hXB Y mY hY (fun j => by rw [hsd]; exact hYk j)
  · obtain ⟨s, -, -, -, -, hrad, -⟩ := hcone x hx hxG
    exact hrad t ht
  · have hne : (τ.erase i).Nonempty :=
      Finset.nonempty_of_sum_ne_zero (by rw [sum_face hy]; exact one_ne_zero)
    have hK' := K.down_closed τ hτK _ (Finset.erase_subset i τ) hne
    obtain ⟨s, ⟨hs, hys⟩, -⟩ :=
      SimplicialComplex.existsUnique_mem_intrinsicInterior (hτL (face_erase_subset τ i hy))
    have hsF : convexHull ℝ (s : Set (Fin (N + 1) → ℝ)) ⊆ face (τ.erase i) :=
      hL₁.isSubOf _ hK' s hs ⟨y, hys, hy⟩
    have hbs : bary γ ∉ convexHull ℝ (s : Set (Fin (N + 1) → ℝ)) := fun h =>
      hbi (zero_of_mem_face (hsF h) (Finset.notMem_erase i τ))
    exact hfar s hs hbs y (intrinsicInterior_subset hys) (face_erase_subset τ i hy)
  · rw [hsd]
    exact sum_sdiff_pos_of_link hL₁ hfL hτK hρK hρτ hγ hspan Φ hδ hfar hz hzS
  · rw [hcar]
    exact injOn_oppProj_link hL₁ hfL hτK hρK hρτ hinjτ hγ hγρ hspan Φ hδ hfar
  · rw [hsd, hcar]
    exact subset_image_oppProj_link hL₁ hfL hτK hρτ hinjτ hfpl.continuousOn hγ hγρ Φ hlam0
      hlam1.le hδ hfar

end Weber

end TopComb.HW
