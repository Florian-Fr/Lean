import SphericalRips.RipsStackPent
import SphericalRips.RipsS2TypesCover

/-!
# The facets of the stack polytope `P_s` and the boundary of the stack

Manuscript, proof of Proposition `prop:stacksphere`, third paragraph. The balancing polytope
`P_s = P(Σ)` of the triangular stack `Σ = {u₁,u₂,u₃,v₁,v₂,v₃,z}` is a three-polytope dual to
the octahedron stacked on the face `v₁v₂v₃` (proof of Proposition `prop:seven`, Table
`tab:stackedoct`), in which `v₁,v₂,v₃` have degree five, `u₁,u₂,u₃` degree four and `z` degree
three. Its facets are the faces `{p_x = 0}`, one for each point `x`, and the vertices of the facet
of `x` are the positive bases avoiding `x`.

* `posBasesOf_stack`: **the positive bases of `Σ`** are exactly the ten complements
  `{z,v₁,v₂,v₃}`, `{u₁,u₂,u₃,vₖ}`, `{vᵢ,z,uⱼ,uₖ}`, `{uₖ,vᵢ,vⱼ,z}` of the triangles
  `{u₁,u₂,u₃}`, `{z,vᵢ,vⱼ}`, `{uᵢ,vⱼ,vₖ}`, `{uᵢ,uⱼ,vₖ}` of the stacked octahedron. The four-sets
  that are not positive bases lie in an open hemisphere (`not_isPosBasis_of_inner_pos`, with the
  normals `z - 2eₖ`, `-z - eₖ/2` and `z`).
* `finrank_facet_stack`, `card_basesIn_stack_erase_*`: each of the seven facets is a polygon
  (dimension two); **`∂P_s` consists of three pentagons (the facets of the `vᵢ`), three
  quadrilaterals (the `uᵢ`) and one triangle (`z`)**.
* `stack_comp_mem_pentTup`: the pentagonal facet of `vᵢ` is the balancing polytope of the six
  points `Σ ∖ {vᵢ}`, a pentagonal six-tuple of diameter at most `r₉`, so by
  `exists_joinedIn_pyramid` it is joined to a labeled pentagonal pyramid.
* `pentFree_stack_comp_u`, `pentFree_stack_comp_z`: the quadrilateral and triangular facets are
  supported on six points with nonpentagonal balancing polytope (pentagon-free);
  `pentFreePts_of_card_le`: laws on at most five points are pentagon-free.
* `boundary_generator`, `boundary_bijective`: **the divisibility argument**. If `H` embeds in
  `ℤ` with image `3ℤ` and `c ∈ H` maps to a sum of three units, then `c = ±3` generates `H`, and
  a homomorphism `ℤ → H` sending `1` to `c` is an isomorphism.
-/

noncomputable section

open Finset Real
open scoped RealInnerProductSpace

namespace SphericalRips.StackSphere

open Law

/-! ## Transfer of positive bases along injective relabelings -/

section Transfer

variable {m : ℕ} {κ ι : Type*} {x : ι → Eu m} {f : κ → ι}

theorem exists_isBal_comp_iff [DecidableEq ι] (hf : Function.Injective f) {B : Finset κ} :
    (∃ p, IsBal (x ∘ f) B p) ↔ ∃ q, IsBal x (B.map ⟨f, hf⟩) q := by
  classical
  constructor
  · rintro ⟨p, hp0, hpB, hp1, hps⟩
    refine ⟨Function.extend f p 0, fun i => ?_, fun i hi => ?_, ?_, ?_⟩
    · by_cases h : ∃ k, f k = i
      · obtain ⟨k, rfl⟩ := h; rw [hf.extend_apply]; exact hp0 k
      · rw [Function.extend_apply' _ _ _ h]; exact le_refl _
    · by_cases h : ∃ k, f k = i
      · obtain ⟨k, rfl⟩ := h
        rw [hf.extend_apply]
        exact hpB k fun hk => hi (mem_map_of_mem _ hk)
      · rw [Function.extend_apply' _ _ _ h]; rfl
    · rw [sum_map]
      simpa only [Function.Embedding.coeFn_mk, hf.extend_apply] using hp1
    · rw [sum_map]
      simpa only [Function.Embedding.coeFn_mk, hf.extend_apply, Function.comp_apply] using hps
  · rintro ⟨q, hq0, hqB, hq1, hqs⟩
    refine ⟨q ∘ f, fun k => hq0 _, fun k hk => hqB _ fun h => hk ?_, ?_, ?_⟩
    · obtain ⟨l, hl, he⟩ := mem_map.1 h
      rwa [← hf he]
    · rw [sum_map] at hq1; exact hq1
    · rw [sum_map] at hqs; exact hqs

theorem isPosBasis_comp_iff [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ]
    (hf : Function.Injective f) (hN : NoSmall x univ) (hN' : NoSmall (x ∘ f) univ)
    {B : Finset κ} : IsPosBasis (x ∘ f) B ↔ IsPosBasis x (B.map ⟨f, hf⟩) := by
  rw [isPosBasis_iff_of_noSmall hN' (subset_univ B),
    isPosBasis_iff_of_noSmall hN (subset_univ _), card_map, exists_isBal_comp_iff hf]

/-- The positive bases of a relabeled subtuple are the positive bases of the tuple inside it. -/
theorem card_posBasesOf_comp [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ]
    (hf : Function.Injective f) (hN : NoSmall x univ) (hN' : NoSmall (x ∘ f) univ) :
    (posBasesOf (x ∘ f)).card = (basesIn x (univ.map ⟨f, hf⟩)).card := by
  refine card_bij (fun B _ => B.map ⟨f, hf⟩) (fun B hB => ?_) (fun B _ C _ h => ?_)
    (fun C hC => ?_)
  · rw [mem_posBasesOf] at hB
    exact mem_basesIn.2 ⟨map_subset_map.2 (subset_univ B), (isPosBasis_comp_iff hf hN hN').1 hB⟩
  · exact map_injective _ h
  · obtain ⟨hCs, hC⟩ := mem_basesIn.1 hC
    obtain ⟨B, -, rfl⟩ := subset_map_iff.1 hCs
    exact ⟨B, mem_posBasesOf.2 ((isPosBasis_comp_iff hf hN hN').2 hC), rfl⟩

end Transfer

/-! ## Hemispheres -/

/-- Four points in an open hemisphere are not a positive basis. -/
theorem not_isPosBasis_of_inner_pos {m : ℕ} {ι : Type*} {x : ι → Eu m} {B : Finset ι}
    (w : Eu m) (h : ∀ i ∈ B, 0 < ⟪w, x i⟫) : ¬ IsPosBasis x B := by
  rintro ⟨hc, -, p, ⟨-, -, -, hs⟩, hp⟩
  have hne : B.Nonempty := by rw [← card_pos, hc]; omega
  have h0 : ⟪w, ∑ i ∈ B, p i • x i⟫ = ∑ i ∈ B, p i * ⟪w, x i⟫ := by
    rw [inner_sum]; exact sum_congr rfl fun i _ => inner_smul_right _ _ _
  rw [hs, inner_zero_right] at h0
  have : 0 < ∑ i ∈ B, p i * ⟪w, x i⟫ := sum_pos (fun i hi => mul_pos (hp i hi) (h i hi)) hne
  linarith

/-! ## The positive bases of the stack -/

/-- The apex of the stack. -/
abbrev zS : StackIdx := .inr (.inr ())

/-- The upper point `uᵢ`. -/
abbrev uS (i : Fin 3) : StackIdx := .inl i

/-- The lower point `vᵢ`. -/
abbrev vS (i : Fin 3) : StackIdx := .inr (.inl i)

theorem inner_dir_stack (s t : ℝ) (k : Fin 3) (I : StackIdx) :
    ⟪s • zN + t • triDir k, stack I⟫ =
      match I with
      | .inl i => s * stackH + t * stackRu * (if k = i then 1 else -1 / 2)
      | .inr (.inl i) => -s * aP 9 + t * stackRv * (if k = i then 1 else -1 / 2)
      | .inr (.inr _) => s := by
  rcases I with i | i | u
  · rw [stack_u, inner_add_left, inner_smul_left, inner_smul_left, inner_add_right,
      inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
      inner_zN_triDir, inner_zN_zN, inner_triDir, inner_triDir_zN]
    simp only [RCLike.conj_to_real]; ring
  · rw [stack_v, inner_add_left, inner_smul_left, inner_smul_left, inner_add_right,
      inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
      inner_zN_triDir, inner_zN_zN, inner_triDir, inner_triDir_zN]
    simp only [RCLike.conj_to_real]; ring
  · rw [stack_z, inner_add_left, inner_smul_left, inner_smul_left, inner_zN_zN, inner_triDir_zN]
    simp only [RCLike.conj_to_real]; ring

theorem stack_bounds : 12 / 25 < aP 9 ∧ aP 9 < 49 / 100 ∧ 0 < stackH ∧ stackH < 1 / 8 ∧
    3 / 4 ≤ stackRu ∧ 0 < stackRv ∧ stackRv ^ 2 = 1 - aP 9 ^ 2 :=
  ⟨a9_bounds.1, a9_bounds.2, stackH_pos, stackH_lt_eighth, stackRu_ge_half, stackRv_pos,
    stackRv_sq⟩

/-- Four labels missing both `uₖ` and `vₖ` are not a positive basis (normal `z - 2eₖ`). -/
theorem not_isPosBasis_stack_one {B : Finset StackIdx} (k : Fin 3) (hu : uS k ∉ B)
    (hv : vS k ∉ B) : ¬ IsPosBasis stack B := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := stack_bounds
  have hRv : aP 9 < stackRv := by nlinarith
  refine not_isPosBasis_of_inner_pos ((1 : ℝ) • zN + (-2 : ℝ) • triDir k) fun I hI => ?_
  rw [inner_dir_stack]
  rcases I with i | i | u
  · have : k ≠ i := fun e => hu (e ▸ hI)
    simp only [this, ↓reduceIte]; nlinarith
  · have : k ≠ i := fun e => hv (e ▸ hI)
    simp only [this, ↓reduceIte]; nlinarith
  · norm_num

/-- Four labels missing `z` and some `uₖ` are not a positive basis (normal `-z - eₖ/2`). -/
theorem not_isPosBasis_stack_two {B : Finset StackIdx} (k : Fin 3) (hz : zS ∉ B)
    (hu : uS k ∉ B) : ¬ IsPosBasis stack B := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := stack_bounds
  have hRv : stackRv < 2 * aP 9 := by nlinarith
  refine not_isPosBasis_of_inner_pos ((-1 : ℝ) • zN + (-1 / 2 : ℝ) • triDir k) fun I hI => ?_
  rw [inner_dir_stack]
  rcases I with i | i | u
  · have : k ≠ i := fun e => hu (e ▸ hI)
    simp only [this, ↓reduceIte]; nlinarith
  · dsimp only; split_ifs <;> nlinarith
  · exact absurd hI hz

/-- The upper triangle with the apex is not a positive basis (normal `z`). -/
theorem not_isPosBasis_stack_three :
    ¬ IsPosBasis stack {uS 0, uS 1, uS 2, zS} := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := stack_bounds
  refine not_isPosBasis_of_inner_pos ((1 : ℝ) • zN + (0 : ℝ) • triDir 0) fun I hI => ?_
  rw [inner_dir_stack]
  simp only [mem_insert, mem_singleton] at hI
  rcases hI with rfl | rfl | rfl | rfl <;> norm_num <;> linarith

/-- The positive basis `{uₖ, vᵢ, vⱼ, z}`, complement of the triangle `{uᵢ, uⱼ, vₖ}`. -/
theorem isPosBasis_stack_four {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    IsPosBasis stack {uS k, vS i, vS j, zS} := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := stack_bounds
  have hRu : 0 < stackRu := by linarith
  have hc : 0 < 2 * aP 9 * stackRu - stackH * stackRv := by
    have e1 : 12 / 25 * (3 / 4) ≤ aP 9 * stackRu := by nlinarith
    have e2 : stackH * stackRv ≤ 1 / 8 := by nlinarith [stackRv_le_one]
    linarith
  refine isPosBasis_of_pos_dep noSmall_stack (subset_univ _) ?_
    (fun I => match I with
      | .inl _ => stackRv
      | .inr (.inl _) => stackRu
      | .inr (.inr _) => 2 * aP 9 * stackRu - stackH * stackRv) ?_ ?_
  · rw [card_insert_of_notMem (by simp), card_insert_of_notMem (by simp [hij]),
      card_insert_of_notMem (by simp), card_singleton]
  · intro I hI
    simp only [mem_insert, mem_singleton] at hI
    rcases hI with rfl | rfl | rfl | rfl
    · exact h6
    · exact hRu
    · exact hRu
    · exact hc
  · rw [sum_insert (by simp), sum_insert (by simp [hij]), sum_insert (by simp), sum_singleton]
    dsimp only
    simp only [stack_u, stack_v, stack_z]
    have H := triDir_add_three hij hik hjk
    linear_combination (norm := module) (stackRu * stackRv) • H

/-- The ten positive bases of the stack: the complements of the triangles of the octahedron
stacked on the face `v₁v₂v₃`. -/
def stackBases : Finset (Finset StackIdx) :=
  {{zS, vS 0, vS 1, vS 2},
    {uS 0, uS 1, uS 2, vS 0}, {uS 0, uS 1, uS 2, vS 1}, {uS 0, uS 1, uS 2, vS 2},
    {vS 0, zS, uS 1, uS 2}, {vS 1, zS, uS 0, uS 2}, {vS 2, zS, uS 0, uS 1},
    {uS 0, vS 1, vS 2, zS}, {uS 1, vS 0, vS 2, zS}, {uS 2, vS 0, vS 1, zS}}

theorem four_cases : ∀ B : Finset StackIdx, B.card = 4 → B ∈ stackBases ∨
    (∃ k : Fin 3, uS k ∉ B ∧ vS k ∉ B) ∨ (zS ∉ B ∧ ∃ k : Fin 3, uS k ∉ B) ∨
    B = {uS 0, uS 1, uS 2, zS} := by
  set_option maxRecDepth 100000 in decide +kernel

/-- **The positive bases of the stack** (vertices of `P_s`). -/
theorem posBasesOf_stack : posBasesOf stack = stackBases := by
  ext B
  rw [mem_posBasesOf]
  constructor
  · intro hB
    rcases four_cases B hB.1 with h | ⟨k, hu, hv⟩ | ⟨hz, k, hu⟩ | rfl
    · exact h
    · exact absurd hB (not_isPosBasis_stack_one k hu hv)
    · exact absurd hB (not_isPosBasis_stack_two k hz hu)
    · exact absurd hB not_isPosBasis_stack_three
  · intro hB
    simp only [stackBases, mem_insert, mem_singleton] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPosBasis_stack_two
    · have h := isPosBasis_stack_three (i := 1) (j := 2) (k := 0) (by decide) (by decide)
        (by decide)
      convert h using 1; decide
    · have h := isPosBasis_stack_three (i := 0) (j := 2) (k := 1) (by decide) (by decide)
        (by decide)
      convert h using 1; decide
    · exact isPosBasis_stack_three (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
    · exact isPosBasis_stack_one (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
    · exact isPosBasis_stack_one (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide)
    · exact isPosBasis_stack_one (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide)
    · exact isPosBasis_stack_four (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide)
    · exact isPosBasis_stack_four (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide)
    · exact isPosBasis_stack_four (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)

/-! ## The facets of `P_s` -/

theorem basesIn_stack_erase (I : StackIdx) :
    basesIn stack (univ.erase I) = stackBases.filter (I ∉ ·) := by
  rw [basesIn_eq_filter, posBasesOf_stack]
  refine filter_congr fun B _ => ?_
  constructor
  · intro h hI; exact (mem_erase.1 (h hI)).1 rfl
  · intro h J hJ; exact mem_erase.2 ⟨fun e => h (e ▸ hJ), mem_univ J⟩

/-- The facet of `vᵢ` is a pentagon. -/
theorem card_basesIn_stack_erase_v (i : Fin 3) :
    (basesIn stack (univ.erase (vS i))).card = 5 := by
  rw [basesIn_stack_erase]; revert i; decide

/-- The facet of `uᵢ` is a quadrilateral. -/
theorem card_basesIn_stack_erase_u (i : Fin 3) :
    (basesIn stack (univ.erase (uS i))).card = 4 := by
  rw [basesIn_stack_erase]; revert i; decide

/-- The facet of `z` is a triangle. -/
theorem card_basesIn_stack_erase_z : (basesIn stack (univ.erase zS)).card = 3 := by
  rw [basesIn_stack_erase]; decide

/-- Every coordinate of `P_s` vanishes on a two-dimensional face: the seven facets of `P_s` are
polygons, and the vertices of the facet of `I` are the positive bases avoiding `I`. -/
theorem finrank_facet_stack (I : StackIdx) :
    Module.finrank ℝ (depSub stack (univ.erase I)) = 2 := by
  have hne : (basesIn stack (univ.erase I)).Nonempty := by
    rw [← card_pos]
    rcases I with i | i | u
    · rw [card_basesIn_stack_erase_u]; norm_num
    · rw [card_basesIn_stack_erase_v]; norm_num
    · rw [card_basesIn_stack_erase_z]; norm_num
  obtain ⟨B, hB⟩ := hne
  obtain ⟨hBs, -, -, p, hp, -⟩ := mem_basesIn.1 hB
  have hpI : p I = 0 := hp.2.1 I fun h => (mem_erase.1 (hBs h)).1 rfl
  rw [finrank_depSub_erase noSmall_stack (isBal_mono hp (subset_univ B)) (mem_univ I) hpI]
  simp

/-! ## The facets as six-point configurations -/

theorem bandParam_aP_nine : BandParam 3 (aP 9) :=
  bandParam_of_le (aP_pos (by norm_num)).le le_rfl

theorem stack_mem_bandTup : stack ∈ bandTup 3 StackIdx (aP 9) := ⟨stack_unit, stack_pairBound⟩

theorem stack_comp_mem_bandTup {f : Fin 6 → StackIdx} (hf : Function.Injective f) :
    stack ∘ f ∈ bandTup 3 (Fin 6) (aP 9) :=
  ⟨fun k => stack_unit (f k), fun _ _ hkl => stack_pairBound _ _ fun e => hkl (hf e)⟩

theorem univ_map_eq_erase {f : Fin 6 → StackIdx} (hf : Function.Injective f) {I : StackIdx}
    (hI : ∀ k, f k ≠ I) : univ.map ⟨f, hf⟩ = univ.erase I := by
  refine eq_of_subset_of_card_le (fun J hJ => ?_) ?_
  · obtain ⟨k, -, rfl⟩ := mem_map.1 hJ
    exact mem_erase.2 ⟨hI k, mem_univ _⟩
  · rw [card_map, card_erase_of_mem (mem_univ I)]; simp

/-- The positive bases of the six points `Σ ∖ {I}` are those of `Σ` avoiding `I`. -/
theorem card_posBasesOf_stack_comp {f : Fin 6 → StackIdx} (hf : Function.Injective f)
    {I : StackIdx} (hI : ∀ k, f k ≠ I) :
    (posBasesOf (stack ∘ f)).card = (basesIn stack (univ.erase I)).card := by
  rw [card_posBasesOf_comp hf noSmall_stack
    (bandParam_aP_nine.noSmall (stack_comp_mem_bandTup hf) univ), univ_map_eq_erase hf hI]

/-- **The pentagonal facets.** For any labeling `f` of `Σ ∖ {vᵢ}` by six labels, `Σ ∖ {vᵢ}` is a
pentagonal six-tuple of diameter at most `r₉`. -/
theorem stack_comp_mem_pentTup (i : Fin 3) {f : Fin 6 → StackIdx} (hf : Function.Injective f)
    (hI : ∀ k, f k ≠ vS i) : stack ∘ f ∈ PentTup (aP 9) := by
  refine ⟨stack_comp_mem_bandTup hf, ?_⟩
  rw [card_posBasesOf_stack_comp hf hI, card_basesIn_stack_erase_v]

/-- The pentagonal facets are joined inside the pentagonal six-tuples to labeled regular
pentagonal pyramids. -/
theorem stack_facet_joinedIn_pyramid (i : Fin 3) {f : Fin 6 → StackIdx}
    (hf : Function.Injective f) (hI : ∀ k, f k ≠ vS i) :
    ∃ y, JoinedIn (PentTup (aP 9)) (stack ∘ f) y ∧
      ∃ e : Option (Fin 5) ≃ Fin 6, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ j, y (e j) = L (pyramid 5 j) := by
  obtain ⟨y, hj, -, he⟩ := exists_joinedIn_pyramid (stack_comp_mem_pentTup i hf hI)
  exact ⟨y, hj, he⟩

theorem pentFree_of_card_le {f : Fin 6 → StackIdx} (hf : Function.Injective f)
    (h : (posBasesOf (stack ∘ f)).card ≤ 4) : PentFreePts (univ.image (stack ∘ f)) := by
  have hx := stack_comp_mem_bandTup hf
  rw [pentFree_iff_fewVerts_of_mem bandParam_aP_nine hx,
    fewVerts_iff_posBases (bandParam_aP_nine.noSmall hx univ)]
  exact fun T _ => (card_filter_le _ _).trans h

/-- **The quadrilateral facets are pentagon-free**: `Σ ∖ {uᵢ}` has four positive bases. -/
theorem pentFree_stack_comp_u (i : Fin 3) {f : Fin 6 → StackIdx} (hf : Function.Injective f)
    (hI : ∀ k, f k ≠ uS i) :
    (posBasesOf (stack ∘ f)).card = 4 ∧ PentFreePts (univ.image (stack ∘ f)) := by
  have h : (posBasesOf (stack ∘ f)).card = 4 := by
    rw [card_posBasesOf_stack_comp hf hI, card_basesIn_stack_erase_u]
  exact ⟨h, pentFree_of_card_le hf h.le⟩

/-- **The triangular facet is pentagon-free**: `Σ ∖ {z}` has three positive bases. -/
theorem pentFree_stack_comp_z {f : Fin 6 → StackIdx} (hf : Function.Injective f)
    (hI : ∀ k, f k ≠ zS) :
    (posBasesOf (stack ∘ f)).card = 3 ∧ PentFreePts (univ.image (stack ∘ f)) := by
  have h : (posBasesOf (stack ∘ f)).card = 3 := by
    rw [card_posBasesOf_stack_comp hf hI, card_basesIn_stack_erase_z]
  exact ⟨h, pentFree_of_card_le hf (by omega)⟩

/-- Sets of at most five points are pentagon-free (the boundary laws of a pentagonal polytope
`P(F)` are supported on at most five points). -/
theorem pentFreePts_of_card_le {m : ℕ} {P : Finset (Eu m)} (h : P.card ≤ m + 2) :
    PentFreePts P := fun T hT hc => by
  have := card_le_card hT; omega

theorem exists_facet_labeling (I : StackIdx) :
    ∃ f : Fin 6 → StackIdx, Function.Injective f ∧ ∀ k, f k ≠ I := by
  have hc : Fintype.card {J : StackIdx // J ≠ I} = 6 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, card_stackIdx]
  let e := (Fintype.equivFinOfCardEq hc).symm
  exact ⟨fun k => (e k).1, fun k l h => e.injective (Subtype.ext h), fun k => (e k).2⟩

/-! ## The divisibility argument -/

/-- **Divisibility** (end of the proof of Proposition `prop:stacksphere`). Let `H` embed in `ℤ`
by `j` with image `3ℤ` (the absolute group `H₂(𝓑)` inside the relative group
`H₂(𝓑, 𝓑⁰) ≅ ℤ`), and let `c ∈ H` map to a sum of three units (the classes of the three
pentagonal facets of `∂P_s`, each a generator up to sign). Then `j c = ±3` and `c` generates
`H`. -/
theorem boundary_generator {H : Type*} [AddCommGroup H] (j : H →+ ℤ)
    (hj : Function.Injective j) (hrange : ∀ n : ℤ, (∃ h, j h = n) ↔ (3 : ℤ) ∣ n) (c : H)
    (ε : Fin 3 → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hc : j c = ∑ i, ε i) :
    (j c = 3 ∨ j c = -3) ∧ ∀ h : H, ∃ n : ℤ, h = n • c := by
  have h3 : (3 : ℤ) ∣ j c := (hrange _).1 ⟨c, rfl⟩
  have hpm : j c = 3 ∨ j c = -3 := by
    rw [hc, Fin.sum_univ_three] at h3 ⊢
    rcases hε 0 with h0 | h0 <;> rcases hε 1 with h1 | h1 <;> rcases hε 2 with h2 | h2 <;>
      rw [h0, h1, h2] at h3 ⊢ <;> omega
  refine ⟨hpm, fun h => ?_⟩
  obtain ⟨m, hm⟩ := (hrange (j h)).1 ⟨h, rfl⟩
  rcases hpm with hp | hp
  · exact ⟨m, hj (by rw [map_zsmul, hp, hm, smul_eq_mul, mul_comm])⟩
  · exact ⟨-m, hj (by rw [map_zsmul, hp, hm, smul_eq_mul]; ring)⟩

/-- **The boundary homomorphism is an isomorphism**: under the hypotheses of
`boundary_generator`, a homomorphism `ℤ → H` (the boundary map of the pair
`(Y⁽⁹⁾, Y⁽⁹⁾₀)` on the relative group `H₃ ≅ ℤ` of the stack disk bundle) sending `1` to the
class `c` of `∂P_s` is bijective. -/
theorem boundary_bijective {H : Type*} [AddCommGroup H] (j : H →+ ℤ)
    (hj : Function.Injective j) (hrange : ∀ n : ℤ, (∃ h, j h = n) ↔ (3 : ℤ) ∣ n) (c : H)
    (ε : Fin 3 → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hc : j c = ∑ i, ε i) (d : ℤ →+ H)
    (hd : d 1 = c) : Function.Bijective d := by
  obtain ⟨hpm, hgen⟩ := boundary_generator j hj hrange c ε hε hc
  have hdn : ∀ n : ℤ, d n = n • c := fun n => by
    rw [← hd, ← map_zsmul, smul_eq_mul, mul_one]
  refine ⟨fun a b hab => ?_, fun h => ?_⟩
  · rw [hdn, hdn] at hab
    have := congrArg j hab
    rw [map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul] at this
    rcases hpm with hp | hp <;> rw [hp] at this <;> omega
  · obtain ⟨n, rfl⟩ := hgen h
    exact ⟨n, hdn n⟩

end SphericalRips.StackSphere
