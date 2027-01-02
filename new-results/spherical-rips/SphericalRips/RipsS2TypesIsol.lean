import SphericalRips.RipsS2TypesFirst
import SphericalRips.RipsSepIsol

/-!
# No stationary diameter just right of `r₉`

Manuscript, §"The nonagon scale": "choose `η₉ > 0` such that `(r₉, r₉ + η₉)` contains no
stationary diameter and `r₉ + η₉ < 2π/3`". The manuscript takes this from the finiteness
theorem (MW3). Here it is proved from the isolation lemma `no_stationary_right_of_rigid`
(module `RipsSepIsol`), which needs two inputs at the level `r₉`.

* Rigidity (`rigidLevel_rP_nine`): every positively stressed set at `r₉` is a copy of `Σ` or of
  the regular nonagon pyramid (Theorem `thm:s2spectrum`), and both are rigid (Lemmas `lem:stack`
  and `lem:pyramid`).
* Local isolation (`not_nearSet_rP_nine`): no positively stressed set at a diameter
  `D ∈ (r₉, 2π/3)` is `1/10`-close to one at `r₉`.
  - Near `Σ` it has seven points, so `D = r₉` by Proposition `prop:seven`.
  - Near the nonagon pyramid (`not_near_nonagon`) it has ten points. A non-tight pair of the
    pyramid stays non-tight, so every ring point has at most three tight neighbours, the apex and
    its two star neighbours. In the band every point has at least three tight neighbours
    (`IsStressedSet.tight_degree`), so the apex is tight to all other points. By Lemma `lem:apex`
    the ring projects to a positively stressed set of nine points on a great circle at the pair
    bound `-a/(1-a)`, which Lemma `lem:circle` identifies as a regular nonagon. Hence
    `a/(1-a) = cos(π/9)`, that is `a = a₉` and `D = r₉`.

Main result: `exists_eta_nine`.
-/

noncomputable section

open Finset Real Topology Filter
open scoped RealInnerProductSpace

namespace SphericalRips.Law

/-! ## Transport of stressed sets along maps preserving inner products -/

section Transport

variable {m m' : ℕ}

/-- **Stressed sets are transported** by a linear map that preserves the inner products of the
points. -/
theorem isStressedSet_map_linear {S : Finset (Eu m)} {α : ℝ} (hS : IsStressedSet S α)
    (F : Eu m →ₗ[ℝ] Eu m') (hF : ∀ u ∈ S, ∀ v ∈ S, ⟪F u, F v⟫ = ⟪u, v⟫) :
    IsStressedSet (S.image F) α ∧ Set.InjOn F S := by
  obtain ⟨hne, hunit, hpair, W, hW0, hWt, hWeq, hWdeg, hWsym⟩ := hS
  have hinj : Set.InjOn F S := by
    intro u hu v hv huv
    have h1 : ‖u - v‖ ^ 2 = ‖F u - F v‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_sub_sq_real, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq (F u),
        ← real_inner_self_eq_norm_sq (F v), hF u hu u hu, hF v hv v hv, hF u hu v hv]
    rw [huv, sub_self, norm_zero] at h1
    have h2 : ‖u - v‖ = 0 := by nlinarith [norm_nonneg (u - v)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h2)
  refine ⟨?_, hinj⟩
  set g := Function.invFunOn F (S : Set (Eu m)) with hg
  have hgF : ∀ u ∈ S, g (F u) = u := fun u hu => hinj.leftInvOn_invFunOn hu
  set W' : Eu m' → Eu m' → ℝ := fun a b =>
    if a ∈ S.image F ∧ b ∈ S.image F then W (g a) (g b) else 0 with hW'
  have hW'F : ∀ u ∈ S, ∀ v ∈ S, W' (F u) (F v) = W u v := by
    intro u hu v hv
    simp only [hW', mem_image_of_mem F hu, mem_image_of_mem F hv, and_self, ↓reduceIte,
      hgF u hu, hgF v hv]
  have hsum : ∀ u ∈ S, ∀ φ : Eu m' → Eu m', ∑ b ∈ S.image F, W' (F u) b • φ b =
      ∑ v ∈ S, W u v • φ (F v) := by
    intro u hu φ
    rw [sum_image hinj]
    exact sum_congr rfl fun v hv => by rw [hW'F u hu v hv]
  have hsum' : ∀ u ∈ S, ∑ b ∈ S.image F, W' (F u) b = ∑ v ∈ S, W u v := by
    intro u hu
    rw [sum_image hinj]
    exact sum_congr rfl fun v hv => hW'F u hu v hv
  refine ⟨hne.image F, fun a ha => ?_, fun a ha b hb hab => ?_, W', fun a b => ?_,
    fun a b hab => ?_, fun a ha => ?_, fun a ha => ?_, fun a b => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
    apply norm_eq_one_of_sq
    rw [← real_inner_self_eq_norm_sq, hF u hu u hu, real_inner_self_eq_norm_sq, hunit u hu,
      one_pow]
  · obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hb
    rw [hF u hu v hv]; exact hpair u hu v hv fun e => hab (by rw [e])
  · simp only [hW']; split_ifs
    · exact hW0 _ _
    · exact le_rfl
  · simp only [hW'] at hab
    split_ifs at hab with h
    · obtain ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩ := And.intro (mem_image.mp h.1) (mem_image.mp h.2)
      rw [hgF u hu, hgF v hv] at hab
      obtain ⟨-, huv, htight⟩ := hWt u v hab
      refine ⟨mem_image_of_mem F hv, fun e => huv (hinj hu hv e), ?_⟩
      rw [hF u hu v hv, htight]
    · exact absurd rfl hab
  · obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
    have hs := hsum u hu id
    simp only [id] at hs
    rw [hs, hsum' u hu]
    have : ∑ v ∈ S, W u v • F v = F (∑ v ∈ S, W u v • v) := by
      rw [map_sum]; exact sum_congr rfl fun v _ => by rw [map_smul]
    rw [this, hWeq u hu, map_smul]
  · obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
    rw [hsum' u hu]; exact hWdeg u hu
  · simp only [hW']
    by_cases h : a ∈ S.image F ∧ b ∈ S.image F
    · rw [ite_eq_left h, ite_eq_left ⟨h.2, h.1⟩]; exact hWsym _ _
    · have h' : ¬ (b ∈ S.image F ∧ a ∈ S.image F) := fun h' => h ⟨h'.2, h'.1⟩
      simp only [h, h', ↓reduceIte]

/-- A linear map `Eu 3 → Eu 2` preserving the inner products on the plane orthogonal to a unit
vector `z`. -/
theorem exists_plane_map {z : Eu 3} (hz : ‖z‖ = 1) :
    ∃ F : Eu 3 →ₗ[ℝ] Eu 2, ∀ u v, ⟪u, z⟫ = 0 → ⟪v, z⟫ = 0 → ⟪F u, F v⟫ = ⟪u, v⟫ := by
  obtain ⟨L, hL⟩ := exists_linearIsometryEquiv_of_inner_eq (fun _ : Unit => z)
    (fun _ => zN) (fun _ _ => by rw [real_inner_self_eq_norm_sq, hz, inner_zN_zN]; norm_num)
  have hLz : L z = zN := hL ()
  let P : Eu 3 →ₗ[ℝ] Eu 2 :=
    { toFun := fun y => !₂[y 0, y 1]
      map_add' := fun y y' => by ext i; fin_cases i <;> simp
      map_smul' := fun c y => by ext i; fin_cases i <;> simp }
  refine ⟨P.comp L.toLinearEquiv.toLinearMap, fun u v hu hv => ?_⟩
  have hcoord : ∀ y : Eu 3, ⟪y, zN⟫ = y 2 := fun y => by
    rw [zN, inner_eu3]; ring
  have hu2 : (L u) 2 = 0 := by
    rw [← hcoord, ← hLz, LinearIsometryEquiv.inner_map_map, hu]
  have hv2 : (L v) 2 = 0 := by
    rw [← hcoord, ← hLz, LinearIsometryEquiv.inner_map_map, hv]
  have hexp : ∀ y y' : Eu 3, ⟪y, y'⟫ = y 0 * y' 0 + y 1 * y' 1 + y 2 * y' 2 := fun y y' => by
    have : y' = !₂[y' 0, y' 1, y' 2] := eu3_ext rfl rfl rfl
    rw [this, inner_eu3]; rfl
  change ⟪(!₂[(L u) 0, (L u) 1] : Eu 2), !₂[(L v) 0, (L v) 1]⟫ = ⟪u, v⟫
  rw [inner_two, ← LinearIsometryEquiv.inner_map_map L, hexp, hu2, hv2]; ring

end Transport

/-! ## The level `r₉` is rigid -/

theorem zeta_one : zeta 1 = 2 * π / 3 := by
  rw [zeta, show -1 / ((1 : ℕ) + 1 : ℝ) = -(1 / 2) by norm_num, arccos_neg,
    ← cos_pi_div_three, arccos_cos (by positivity) (by linarith [pi_pos])]
  ring

/-- **The level `r₉` is rigid**: every positively stressed set at diameter `r₉` is a copy of `Σ`
or of the regular nonagon pyramid (Theorem `thm:s2spectrum`), and both are rigid (Lemmas
`lem:stack`, `lem:pyramid`). -/
theorem rigidLevel_rP_nine (hK : KatzTiling) : RigidLevel 2 (rP 9) := by
  intro S hS y hy hc
  have hcos : cos (rP 9) = -aP 9 := cos_rP (by norm_num)
  rw [hcos, neg_neg] at hS
  rw [hcos] at hc
  rcases s2_classify_of_katzTiling hK (aP_lt_aP (by norm_num) (by norm_num)) le_rfl hS with
    ⟨h, -⟩ | ⟨-, e, L, hL⟩ | ⟨-, e, L, hL⟩
  · exact absurd h (aP_lt_aP (p := 7) (by norm_num) (by norm_num)).ne'
  · exact IsCopyOf.mem_of_rigid ⟨e, L, hL⟩ stack_rigid hy hc
  · exact IsCopyOf.mem_of_rigid ⟨e, L, hL⟩ (pyramid_rigid (by decide) (by norm_num)) hy hc

/-! ## Stressed sets near the nonagon pyramid -/

/-- `cos (2πd/9) ≥ -1/2` unless `d ≡ 0, ±4 (mod 9)`. -/
theorem neg_half_le_cos_ninth {d : ℤ} (hd : d % 9 = 1 ∨ d % 9 = 2 ∨ d % 9 = 3 ∨ d % 9 = 6 ∨
    d % 9 = 7 ∨ d % 9 = 8) : -1 / 2 ≤ cos (2 * π * d / 9) := by
  have hsplit : (d : ℝ) = ((d % 9 : ℤ) : ℝ) + 9 * ((d / 9 : ℤ) : ℝ) := by
    have := Int.emod_add_mul_ediv d 9; exact_mod_cast this.symm
  have hred : cos (2 * π * d / 9) = cos (2 * π * ((d % 9 : ℤ) : ℝ) / 9) := by
    rw [hsplit, show 2 * π * (((d % 9 : ℤ) : ℝ) + 9 * ((d / 9 : ℤ) : ℝ)) / 9 =
      2 * π * ((d % 9 : ℤ) : ℝ) / 9 + ((d / 9 : ℤ) : ℝ) * (2 * π) by ring,
      cos_add_int_mul_two_pi]
  have h23 : cos (2 * π / 3) = -1 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]; norm_num
  have hlow : ∀ r : ℝ, 0 ≤ r → r ≤ 3 → -1 / 2 ≤ cos (2 * π * r / 9) := fun r h0 h3 => by
    rw [← h23]
    exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos])
      (by nlinarith [pi_pos])
  have hhigh : ∀ r : ℝ, 6 ≤ r → r ≤ 9 → -1 / 2 ≤ cos (2 * π * r / 9) := fun r h6 h9 => by
    have := hlow (9 - r) (by linarith) (by linarith)
    rwa [show 2 * π * (9 - r) / 9 = 2 * π - 2 * π * r / 9 by ring, cos_two_pi_sub] at this
  rw [hred]
  rcases hd with h | h | h | h | h | h <;> rw [h] <;> push_cast
  · exact hlow _ (by norm_num) (by norm_num)
  · exact hlow _ (by norm_num) (by norm_num)
  · exact hlow _ (by norm_num) (by norm_num)
  · exact hhigh _ (by norm_num) (by norm_num)
  · exact hhigh _ (by norm_num) (by norm_num)
  · exact hhigh _ (by norm_num) (by norm_num)

/-- A pair of ring points of the nonagon pyramid that are not star neighbours has inner product at
least `-a₉ + 3/10`. -/
theorem pyramid_nine_ring_far {i j : Fin 9} (hij : j ≠ i) (h4 : j ≠ i + 4) (h5 : j ≠ i + 5) :
    -aP 9 + 3 / 10 ≤ ⟪pyramid 9 (some i), pyramid 9 (some j)⟫ := by
  have hd : ((i.val : ℤ) - j.val) % 9 = 1 ∨ ((i.val : ℤ) - j.val) % 9 = 2 ∨
      ((i.val : ℤ) - j.val) % 9 = 3 ∨ ((i.val : ℤ) - j.val) % 9 = 6 ∨
      ((i.val : ℤ) - j.val) % 9 = 7 ∨ ((i.val : ℤ) - j.val) % 9 = 8 := by
    have hij' : j.val ≠ i.val := fun e => hij (Fin.ext e)
    have h4' : j.val ≠ (i.val + 4) % 9 := fun e => h4 (Fin.ext (by rw [e, Fin.val_add]; rfl))
    have h5' : j.val ≠ (i.val + 5) % 9 := fun e => h5 (Fin.ext (by rw [e, Fin.val_add]; rfl))
    have := i.isLt; have := j.isLt
    omega
  have hc := neg_half_le_cos_ninth hd
  have hpoly : ⟪poly 9 i, poly 9 j⟫ = cos (2 * π * (((i.val : ℤ) - j.val : ℤ) : ℝ) / 9) := by
    rw [poly, poly, inner_polyZ]; push_cast; ring_nf
  rw [pyramid, inner_lift_some_some _ (aP_sq_le_one (by norm_num)), hpoly]
  have ha := a9_bounds
  have h1a : 0 ≤ 1 - aP 9 ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hc h1a]

theorem abs_inner_sub_le {a b c d : Eu 3} (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    |⟪a, b⟫ - ⟪c, d⟫| ≤ ‖a - c‖ + ‖b - d‖ := by
  have e : ⟪a, b⟫ - ⟪c, d⟫ = ⟪a - c, b⟫ + ⟪c, b - d⟫ := by
    rw [inner_sub_left, inner_sub_right]; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · have := abs_real_inner_le_norm (a - c) b; rwa [hb, mul_one] at this
  · have := abs_real_inner_le_norm c (b - d); rwa [hc, one_mul] at this

/-- **No stressed set above `r₉` is near the nonagon pyramid.** A positively stressed set of
`S²` at `a₉ < a < 1/2`, in bijection with the regular nonagon pyramid (up to a linear isometry)
by a map moving every point by less than `1/10`, does not exist. -/
theorem not_near_nonagon {S : Finset (Eu 3)} {a : ℝ} (hS : IsStressedSet S a)
    (ha9 : aP 9 < a) (ha : a < 1 / 2) (L : Eu 3 ≃ₗᵢ[ℝ] Eu 3) (f : Option (Fin 9) ≃ S)
    (hf : ∀ i, dist (L (pyramid 9 i)) (f i) < 1 / 10) : False := by
  have ha0 : 0 < a := lt_trans (aP_pos (by norm_num)) ha9
  have hunit := hS.2.1
  have hP1 : ∀ i, ‖L (pyramid 9 i)‖ = 1 := fun i => by
    rw [LinearIsometryEquiv.norm_map]; exact pyramid_unit (by norm_num) i
  -- inner products of `S` are within `1/5` of those of the pyramid
  have hclose : ∀ i j, |⟪(f i : Eu 3), f j⟫ - ⟪pyramid 9 i, pyramid 9 j⟫| < 1 / 5 := by
    intro i j
    have h := abs_inner_sub_le (a := (f i : Eu 3)) (b := f j) (c := L (pyramid 9 i))
      (d := L (pyramid 9 j)) (hunit _ (f j).2) (hP1 i)
    rw [LinearIsometryEquiv.inner_map_map] at h
    have h1 := hf i; have h2 := hf j
    rw [dist_eq_norm] at h1 h2
    rw [norm_sub_rev] at h1 h2
    linarith
  set z' : Eu 3 := (f none : Eu 3) with hz'
  have hz'S : z' ∈ S := (f none).2
  have hsurj : ∀ u ∈ S, ∃ o, (f o : Eu 3) = u := fun u hu => ⟨f.symm ⟨u, hu⟩, by simp⟩
  -- the apex is tight to every ring point
  have hring : ∀ i : Fin 9, ⟪(f (some i) : Eu 3), z'⟫ = -a := by
    intro i
    set r := (f (some i) : Eu 3)
    have hdeg : 3 ≤ (S.filter (fun u => u ≠ r ∧ ⟪r, u⟫ = -a)).card :=
      hS.tight_degree ha0 (by push_cast; linarith) (f (some i)).2
    have hsub : S.filter (fun u => u ≠ r ∧ ⟪r, u⟫ = -a) ⊆
        {z', (f (some (i + 4)) : Eu 3), (f (some (i + 5)) : Eu 3)} := by
      intro u hu
      obtain ⟨huS, hur, htight⟩ := mem_filter.mp hu
      obtain ⟨o, rfl⟩ := hsurj u huS
      simp only [mem_insert, mem_singleton]
      rcases o with _ | j
      · left; rfl
      · by_cases hji : j = i
        · exact absurd (by rw [hji]) hur
        by_cases hj4 : j = i + 4
        · right; left; rw [hj4]
        by_cases hj5 : j = i + 5
        · right; right; rw [hj5]
        exfalso
        have hfar := pyramid_nine_ring_far hji hj4 hj5
        have hcl := hclose (some i) (some j)
        rw [htight] at hcl
        have := (abs_lt.mp hcl).2
        linarith [(abs_lt.mp hcl).1]
    have hcard3 := card_le_three (a := z') (b := (f (some (i + 4)) : Eu 3))
      (c := (f (some (i + 5)) : Eu 3))
    have heq := eq_of_subset_of_card_le hsub (by omega)
    have hz'mem : z' ∈ S.filter (fun u => u ≠ r ∧ ⟪r, u⟫ = -a) := by
      rw [heq]; simp
    exact (mem_filter.mp hz'mem).2.2
  have htight : ∀ y ∈ S, y ≠ z' → ⟪z', y⟫ = -a := by
    intro y hy hyz
    obtain ⟨o, rfl⟩ := hsurj y hy
    rcases o with _ | i
    · exact absurd rfl hyz
    · rw [real_inner_comm]; exact hring i
  obtain ⟨hU, horth, hinjU, -⟩ := apex_lemma hS ha0 (by linarith) hz'S htight
  set U := (S.erase z').image (apexProj a z') with hUdef
  have hcardS : S.card = 10 := by
    rw [← Fintype.card_coe S, ← Fintype.card_congr f]; simp
  have hcardU : U.card = 9 := by
    rw [card_image_of_injOn hinjU, card_erase_of_mem hz'S, hcardS]
  -- transport to the plane
  obtain ⟨F, hF⟩ := exists_plane_map (hunit z' hz'S)
  have hFU : ∀ u ∈ U, ∀ v ∈ U, ⟪F u, F v⟫ = ⟪u, v⟫ := by
    intro u hu v hv
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hu
    obtain ⟨y', hy', rfl⟩ := mem_image.mp hv
    exact hF _ _ (horth y hy) (horth y' hy')
  obtain ⟨hU', hinjF⟩ := isStressedSet_map_linear hU F hFU
  have hcardU' : (U.image F).card = 9 := by rw [card_image_of_injOn hinjF, hcardU]
  have hα' : 0 < a / (1 - a) := div_pos ha0 (by linarith)
  have hα'1 : a / (1 - a) < 1 := by rw [div_lt_one (by linarith)]; linarith
  obtain ⟨p, -, hp3, hαp, g, -, hrange⟩ := hU'.circle (by linarith) hα'1
  have hp9 : p = 9 := by
    have hinj : Function.Injective fun i => g (poly p i) :=
      g.injective.comp (poly_injective (by omega))
    have h2 : U.image F = univ.image fun i => g (poly p i) := by
      apply coe_injective; rw [hrange, coe_image, coe_univ, Set.image_univ]
    rw [h2, card_image_of_injective _ hinj, card_fin] at hcardU'
    exact hcardU'
  subst hp9
  have hc9 := cos_pi_div_pos (p := 9) (by norm_num)
  have haP : a = aP 9 := by
    rw [aP]; push_cast at hαp
    rw [eq_div_iff (by linarith)]
    rw [div_eq_iff (by linarith)] at hαp
    linarith
  linarith

/-- **Local isolation at `r₉`**: no positively stressed set at a diameter `D ∈ (r₉, 2π/3)` is
`1/10`-near (by a bijection) to a positively stressed set at `r₉`. -/
theorem not_nearSet_rP_nine (hK : KatzTiling) {S₀ S : Finset (Eu 3)} {D : ℝ}
    (hS₀ : IsStressedSet S₀ (-cos (rP 9))) (hS : IsStressedSet S (-cos D)) (hD1 : rP 9 < D)
    (hD2 : D < 2 * π / 3) : ¬ NearSet S S₀ (1 / 10) := by
  rintro ⟨e, he⟩
  have hcos : cos (rP 9) = -aP 9 := cos_rP (by norm_num)
  rw [hcos, neg_neg] at hS₀
  have hr9 := rP_pos (p := 9) (by norm_num)
  have hD0 : 0 ≤ D := by linarith
  have hDπ : D ≤ π := by linarith [pi_pos]
  have ha9 : aP 9 < -cos D := by
    have := cos_lt_cos_of_nonneg_of_le_pi hr9.le hDπ hD1; linarith
  have ha2 : -cos D < 1 / 2 := by
    have := cos_lt_cos_of_nonneg_of_le_pi hD0 (by linarith [pi_pos]) hD2
    rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three] at this; linarith
  have h13 : 1 / 3 < -cos D := by linarith [a9_bounds.1]
  rcases s2_classify_of_katzTiling hK (aP_lt_aP (by norm_num) (by norm_num)) le_rfl hS₀ with
    ⟨h, -⟩ | ⟨-, e₀, L, hL⟩ | ⟨-, e₀, L, hL⟩
  · exact absurd h (aP_lt_aP (p := 7) (by norm_num) (by norm_num)).ne'
  · -- near `Σ`: seven points, so `D = r₉`
    have hcard : S.card = 7 := by
      rw [← Fintype.card_coe S, Fintype.card_congr e, Fintype.card_coe,
        ← Fintype.card_coe S₀, ← Fintype.card_congr e₀, card_stackIdx]
    obtain ⟨ha, -⟩ := (prop_seven_uncond h13 ha2 hS).2 hcard
    have : cos D = cos (rP 9) := by rw [hcos]; linarith
    have := injOn_cos ⟨hD0, hDπ⟩ ⟨hr9.le, (rP_lt_pi (by norm_num)).le⟩ this
    linarith
  · -- near the nonagon pyramid
    refine not_near_nonagon hS ha9 ha2 L (e₀.trans e.symm) fun i => ?_
    have := he (e.symm (e₀ i))
    rw [Equiv.apply_symm_apply] at this
    rw [hL i, Equiv.trans_apply]
    exact this

/-- **No stationary diameter just right of `r₉`** (manuscript, §"The nonagon scale"; there from
(MW3)): there is `η₉ > 0` with `r₉ + η₉ < 2π/3` such that no `D ∈ (r₉, r₉ + η₉)` is a stationary
diameter of `S²`. -/
theorem exists_eta_nine (hK : KatzTiling) :
    ∃ η₉ > 0, rP 9 + η₉ < 2 * π / 3 ∧
      ∀ D, rP 9 < D → D < rP 9 + η₉ → ¬ StationaryDiam 2 D := by
  have h9 := rP_lt_two_pi_div_three (p := 9) (by norm_num)
  set b := (rP 9 + 2 * π / 3) / 2 with hb
  have hb1 : rP 9 < b := by simp only [hb]; linarith
  have hb2 : b < 2 * π / 3 := by simp only [hb]; linarith
  have hbz : b < zeta (2 - 1) := by rw [show 2 - 1 = 1 from rfl, zeta_one]; exact hb2
  obtain ⟨ε, hε, hεb, hno⟩ := no_stationary_right_of_rigid (m := 2) (by norm_num)
    (rP_pos (by norm_num)) hb1 hbz (rigidLevel_rP_nine hK)
    ⟨1 / 10, by norm_num, fun S₀ S D hS₀ hS hD1 hD2 =>
      not_nearSet_rP_nine hK hS₀ hS hD1 (hD2.trans hb2)⟩
  exact ⟨ε, hε, hεb.trans hb2, hno⟩

end SphericalRips.Law
