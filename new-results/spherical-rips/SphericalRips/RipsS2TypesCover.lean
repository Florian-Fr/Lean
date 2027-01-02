import SphericalRips.RipsS2TypesPair
import SphericalRips.RipsSymPyramid
import SphericalRips.RipsSymStack

/-!
# The regular polygons, the pyramids and the triangular stack are pair-covering

Manuscript, Lemma `lem:paircovering`: the regular `p`-gon in `S¹` and the regular `p`-gon
pyramid in `S²`, for odd `p ≥ 3`, and the triangular stack `Σ` are pair-covering.

* Polygon (`pairCovering_poly`). Two vertices at angular positions `0` and `kφ`, `φ = 2π/p`,
  `1 ≤ k ≤ (p-1)/2`, together with the vertex at `π + π/p` carry the positive dependence
  `sin(γ-β) v_α + sin(α-γ) v_β + sin(β-α) v_γ = 0` (`sin_dep`), whose coefficients are positive.
* Pyramids (`pairCovering_pyramid`). A positive basis `B` of the base gives the positive basis
  `B ∪ {apex}` of the lift (`isPosBasis_lift`): `∑ pᵢ (s xᵢ, h) + h (0, -1) = 0`.
* The stack (`pairCovering_stack`). The positive bases `{vᵢ, z, uⱼ, uₖ}`, `{z, v₁, v₂, v₃}` and
  `{u₁, u₂, u₃, vₖ}` (complements of the triples `{uᵢ, vⱼ, vₖ}`, `{u₁, u₂, u₃}` and
  `{z, vᵢ, vⱼ}` of the proof of Proposition `prop:seven`) cover all pairs; their positive
  dependences are checked in coordinates.
-/

noncomputable section

open Finset Real
open scoped RealInnerProductSpace

namespace SphericalRips.Law

/-! ## The regular polygon -/

section Polygon

variable {p : ℕ}

/-- The unit vector at angle `θ`. -/
theorem polyZ_eq (k : ℤ) : polyZ p k = !₂[cos (2 * π * k / p), sin (2 * π * k / p)] := rfl

/-- **Three vectors of the circle are linearly dependent**, with the sines of the angle
differences as coefficients. -/
theorem sin_dep (A B G : ℝ) :
    sin (G - B) • (!₂[cos A, sin A] : Eu 2) + sin (A - G) • (!₂[cos B, sin B] : Eu 2) +
      sin (B - A) • (!₂[cos G, sin G] : Eu 2) = 0 := by
  ext i
  fin_cases i <;>
    simp [sin_sub] <;> ring

theorem polyM_pairBound [NeZero p] (hp : Odd p) : PairBound (polyM p) (cos (π / p)) := by
  intro a b _
  obtain ⟨k, rfl⟩ := exists_intCast_eq a
  obtain ⟨l, rfl⟩ := exists_intCast_eq b
  rw [inner_polyM_intCast]
  have := neg_cos_le_cos p hp (k - l)
  push_cast at this
  exact this

theorem noSmall_polyM [NeZero p] (hp : Odd p) (hp3 : 3 ≤ p) : NoSmall (polyM p) univ := by
  have hc := cos_pi_div_pos (p := p) (by omega)
  have hc1 : cos (π / p) < 1 := by
    have h0 : 0 < π / p := by have : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
                              positivity
    exact cos_lt_one_of_pos h0 (div_le_self pi_pos.le (by exact_mod_cast (show 1 ≤ p by omega)))
  refine noSmall_of_pairBound (fun i _ => polyM_unit i) hc.le (by push_cast; linarith)
    fun i _ j _ hij => polyM_pairBound hp i j hij

theorem natCast_ne_zero_zmod {k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p) : (k : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h; exact absurd (Nat.le_of_dvd (by omega) h) (by omega)

theorem natCast_ne_natCast_zmod {k l : ℕ} (hk : k < p) (hl : l < p) (hkl : k ≠ l) :
    (k : ZMod p) ≠ (l : ZMod p) := by
  rw [Ne, ZMod.natCast_eq_natCast_iff']
  rwa [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl]

/-- **A positive basis of the regular polygon**: the vertices `a`, `a + k` and
`a + (p + 1)/2` for `1 ≤ k ≤ (p - 1)/2`. -/
theorem isPosBasis_polyM_triple [NeZero p] (hp : Odd p) (hp3 : 3 ≤ p) (a : ZMod p) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ p - 1) :
    IsPosBasis (polyM p) {a, a + (k : ZMod p), a + (((p + 1) / 2 : ℕ) : ZMod p)} := by
  obtain ⟨q, rfl⟩ := hp
  set h := ((2 * q + 1 + 1) / 2 : ℕ) with hh
  have hhq : h = q + 1 := by omega
  have hkp : k < 2 * q + 1 := by omega
  have hhp : h < 2 * q + 1 := by omega
  have hk0 := natCast_ne_zero_zmod (p := 2 * q + 1) hk1 hkp
  have hh0 := natCast_ne_zero_zmod (p := 2 * q + 1) (by omega) hhp
  have hkh := natCast_ne_natCast_zmod hkp hhp (by omega)
  have d1 : a ≠ a + (k : ZMod (2 * q + 1)) := fun e => hk0 (by
    have := congrArg (fun z => z - a) e; simpa using this.symm)
  have d2 : a ≠ a + (h : ZMod (2 * q + 1)) := fun e => hh0 (by
    have := congrArg (fun z => z - a) e; simpa using this.symm)
  have d3 : a + (k : ZMod (2 * q + 1)) ≠ a + (h : ZMod (2 * q + 1)) := fun e =>
    hkh (add_left_cancel e)
  obtain ⟨n, rfl⟩ := exists_intCast_eq a
  have hpR : (0 : ℝ) < ((2 * q + 1 : ℕ) : ℝ) := by positivity
  set A := 2 * π * (n : ℝ) / ((2 * q + 1 : ℕ) : ℝ) with hA
  set B := 2 * π * ((n + k : ℤ) : ℝ) / ((2 * q + 1 : ℕ) : ℝ) with hB
  set G := 2 * π * ((n + h : ℤ) : ℝ) / ((2 * q + 1 : ℕ) : ℝ) with hG
  have eB : ((n : ZMod (2 * q + 1)) + (k : ZMod (2 * q + 1))) = ((n + k : ℤ) : ZMod _) := by
    push_cast; ring
  have eG : ((n : ZMod (2 * q + 1)) + (h : ZMod (2 * q + 1))) = ((n + h : ℤ) : ZMod _) := by
    push_cast; ring
  refine isPosBasis_of_pos_dep (noSmall_polyM ⟨q, rfl⟩ hp3) (subset_univ _) ?_
    (fun b => if b = (n : ZMod (2 * q + 1)) then sin (G - B) else
      if b = (n : ZMod (2 * q + 1)) + (k : ZMod (2 * q + 1)) then
      sin (A - G) else sin (B - A)) ?_ ?_
  · rw [card_insert_of_notMem (by simp [d1, d2]), card_insert_of_notMem (by simp [d3]),
      card_singleton]
  · -- positivity of the coefficients
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hk2R : 2 * (k : ℝ) ≤ 2 * q := by
      have : 2 * k ≤ 2 * q := by omega
      exact_mod_cast this
    have hhR : (h : ℝ) = q + 1 := by rw [hhq]; push_cast; ring
    have eGB : G - B = π * (2 * ((q : ℝ) + 1 - k)) / (2 * q + 1) := by
      rw [hG, hB]; push_cast; rw [hhR]; field_simp; ring
    have eAG : A - G = -(π + π / (2 * q + 1)) := by
      rw [hA, hG]; push_cast; rw [hhR]; field_simp; ring
    have eBA : B - A = π * (2 * k) / (2 * q + 1) := by
      rw [hA, hB]; push_cast; field_simp; ring
    have hq0 : (0 : ℝ) < 2 * q + 1 := by positivity
    have s1 : 0 < sin (G - B) := by
      rw [eGB]; apply sin_pos_of_pos_of_lt_pi
      · apply div_pos (mul_pos pi_pos (by linarith)) hq0
      · rw [div_lt_iff₀ hq0]; nlinarith [pi_pos]
    have s2 : 0 < sin (A - G) := by
      rw [eAG, sin_neg, sin_add, sin_pi, cos_pi]
      have : 0 < sin (π / (2 * q + 1)) := by
        apply sin_pos_of_pos_of_lt_pi (div_pos pi_pos hq0)
        rw [div_lt_iff₀ hq0]; nlinarith [pi_pos, (Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
      linarith
    have s3 : 0 < sin (B - A) := by
      rw [eBA]; apply sin_pos_of_pos_of_lt_pi
      · apply div_pos (mul_pos pi_pos (by linarith)) hq0
      · rw [div_lt_iff₀ hq0]; nlinarith [pi_pos]
    intro b hb
    simp only [mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl | rfl
    · rw [ite_eq_left rfl]; exact s1
    · rw [ite_eq_right d1.symm, ite_eq_left rfl]; exact s2
    · rw [ite_eq_right d2.symm, ite_eq_right d3.symm]; exact s3
  · rw [sum_insert (by simp [d1, d2]), sum_insert (by simp [d3]), sum_singleton]
    rw [ite_eq_left rfl, ite_eq_right d1.symm, ite_eq_left rfl, ite_eq_right d2.symm,
      ite_eq_right d3.symm]
    rw [eB, eG, polyM_intCast, polyM_intCast, polyM_intCast, polyZ_eq, polyZ_eq, polyZ_eq,
      ← add_assoc]
    exact sin_dep A B G

/-- **Lemma `lem:paircovering`, polygon (labels).** Every two vertices of the regular `p`-gon,
`p` odd, lie in a common positive basis of its vertices. -/
theorem pairCovLab_polyM [NeZero p] (hp : Odd p) (hp3 : 3 ≤ p) : PairCovLab (polyM p) univ := by
  intro a _ b _ hab
  set d := b - a with hd
  have hd0 : d ≠ 0 := sub_ne_zero.mpr hab.symm
  set kk := d.val with hkk
  have hkk0 : kk ≠ 0 := fun e => hd0 ((ZMod.val_eq_zero d).mp e)
  have hkkp : kk < p := ZMod.val_lt d
  have hcast : (kk : ZMod p) = d := ZMod.natCast_zmod_val d
  obtain ⟨q, hq⟩ := hp
  by_cases hsmall : 2 * kk ≤ p - 1
  · refine ⟨_, subset_univ _, isPosBasis_polyM_triple ⟨q, hq⟩ hp3 a (by omega) hsmall,
      by simp, ?_⟩
    simp only [mem_insert, mem_singleton]
    right; left; rw [hcast, hd]; ring
  · have h1 : 1 ≤ p - kk := by omega
    have h2 : 2 * (p - kk) ≤ p - 1 := by omega
    refine ⟨_, subset_univ _, isPosBasis_polyM_triple ⟨q, hq⟩ hp3 b h1 h2, ?_, by simp⟩
    simp only [mem_insert, mem_singleton]
    right; left
    rw [Nat.cast_sub hkkp.le, ZMod.natCast_self, hcast, hd]; ring

theorem image_polyM_eq [NeZero p] : (univ.image (polyM p)) = univ.image (poly p) := by
  ext v
  simp only [mem_image, mem_univ, true_and]
  have := congrArg (fun s : Set (Eu 2) => v ∈ s) (range_polyM (p := p))
  simpa using this

/-- **Lemma `lem:paircovering`, polygon.** The regular `p`-gon in `S¹`, `p` odd, `p ≥ 3`, is
pair-covering. -/
theorem pairCovering_poly (hp : Odd p) (hp3 : 3 ≤ p) : PairCovering (univ.image (poly p)) := by
  have : NeZero p := ⟨by omega⟩
  rw [← image_polyM_eq]
  have hc := cos_pi_div_pos (p := p) (by omega)
  refine (pairCovLab_iff_image (noSmall_polyM hp hp3) ?_
    (polyM_injective (p := p)).injOn).mp (pairCovLab_polyM hp hp3)
  have hc1 : cos (π / p) * ((2 : ℕ) - 1 : ℝ) < 1 := by
    have h0 : 0 < π / p := by have : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
                              positivity
    have := cos_lt_one_of_pos h0 (div_le_self pi_pos.le (by exact_mod_cast (show 1 ≤ p by omega)))
    push_cast; linarith
  refine noSmall_of_pairBound (fun v hv => ?_) hc.le hc1 fun v hv u hu hvu => ?_
  · obtain ⟨a, -, rfl⟩ := mem_image.mp hv; exact polyM_unit a
  · obtain ⟨a, -, rfl⟩ := mem_image.mp hv
    obtain ⟨b, -, rfl⟩ := mem_image.mp hu
    exact polyM_pairBound hp a b fun e => hvu (by rw [e])

end Polygon

/-! ## Lifts and pyramids -/

section Lift

variable {m : ℕ} {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- **The positive bases of a lift** contain the apex: a positive basis `B` of the base gives the
positive basis `B ∪ {apex}` of the lift (manuscript, proof of Lemma `lem:paircovering`). -/
theorem isPosBasis_lift {h : ℝ} (hh : 0 < h) {x : ι → Eu m} {B : Finset ι}
    (hB : IsPosBasis x B) (hN : NoSmall (lift h x) univ) :
    IsPosBasis (lift h x) (insert none (B.map Function.Embedding.some)) := by
  obtain ⟨hc, -, q, hq, hqpos⟩ := hB
  have hnm : none ∉ B.map Function.Embedding.some := by simp
  refine isPosBasis_of_pos_dep hN (subset_univ _) ?_ (fun o => o.elim h q) ?_ ?_
  · rw [card_insert_of_notMem hnm, card_map, hc]
  · intro o ho
    rcases mem_insert.mp ho with rfl | ho
    · exact hh
    · obtain ⟨i, hi, rfl⟩ := mem_map.mp ho; exact hqpos i hi
  · rw [sum_insert hnm, sum_map]
    simp only [Option.elim, Function.Embedding.some_apply, lift_none, lift_some, smul_app,
      sum_app]
    have e : ∑ i ∈ B, q i • √(1 - h ^ 2) • x i = √(1 - h ^ 2) • ∑ i ∈ B, q i • x i := by
      rw [smul_sum]; exact sum_congr rfl fun i _ => smul_comm _ _ _
    rw [e, hq.2.2.2, ← sum_mul, hq.2.2.1, smul_zero, smul_zero, app_add]
    simp [app_zero]

/-- The lift of a pair-covered configuration with at least two labels is pair-covered. -/
theorem pairCovLab_lift {h : ℝ} (hh : 0 < h) {x : ι → Eu m} (hx : PairCovLab x univ)
    (h2 : ∀ i : ι, ∃ j, j ≠ i) (hN : NoSmall (lift h x) univ) :
    PairCovLab (lift h x) univ := by
  intro o _ o' _ hoo'
  have key : ∀ i j : ι, i ≠ j → ∃ B ⊆ (univ : Finset (Option ι)), IsPosBasis (lift h x) B ∧
      none ∈ B ∧ some i ∈ B ∧ some j ∈ B := by
    intro i j hij
    obtain ⟨B, -, hB, hiB, hjB⟩ := hx i (mem_univ i) j (mem_univ j) hij
    exact ⟨_, subset_univ _, isPosBasis_lift hh hB hN, mem_insert_self _ _,
      mem_insert_of_mem (mem_map_of_mem _ hiB), mem_insert_of_mem (mem_map_of_mem _ hjB)⟩
  rcases o with _ | i <;> rcases o' with _ | j
  · exact absurd rfl hoo'
  · obtain ⟨k, hk⟩ := h2 j
    obtain ⟨B, hB, hb, h1, -, h2⟩ := key k j hk
    exact ⟨B, hB, hb, h1, h2⟩
  · obtain ⟨k, hk⟩ := h2 i
    obtain ⟨B, hB, hb, h1, -, h2⟩ := key k i hk
    exact ⟨B, hB, hb, h2, h1⟩
  · obtain ⟨B, hB, hb, -, h1, h2⟩ := key i j fun e => hoo' (by rw [e])
    exact ⟨B, hB, hb, h1, h2⟩

end Lift

section Pyramid

variable {p : ℕ}

theorem pyramidM_pairBound [NeZero p] (hp : Odd p) (hp3 : 3 ≤ p) :
    PairBound (pyramidM p) (aP p) :=
  lift_pairBound _ (cos_pi_div_pos (by omega)).le (aP_rel (by omega)) (polyM_pairBound hp)

theorem pyramidM_unit [NeZero p] (hp3 : 3 ≤ p) : IsUnit (pyramidM p) :=
  lift_unit _ (aP_sq_le_one (by omega)) polyM_unit

theorem bandParam_aP (hp3 : 3 ≤ p) : BandParam 3 (aP p) := by
  refine ⟨(aP_pos (by omega)).le, ?_⟩
  have := aP_lt_half (p := p) (by omega); push_cast; linarith

theorem noSmall_pyramidM [NeZero p] (hp : Odd p) (hp3 : 3 ≤ p) : NoSmall (pyramidM p) univ :=
  noSmall_of_pairBound (fun i _ => pyramidM_unit hp3 i) (bandParam_aP hp3).1
    (bandParam_aP hp3).2 fun i _ j _ hij => pyramidM_pairBound hp hp3 i j hij

theorem image_pyramidM_eq [NeZero p] : (univ.image (pyramidM p)) = univ.image (pyramid p) := by
  ext v
  simp only [mem_image, mem_univ, true_and]
  have := congrArg (fun s : Set (Eu 3) => v ∈ s) (range_pyramidM (p := p))
  simpa using this

/-- **Lemma `lem:paircovering`, pyramids.** The regular `p`-gon pyramid in `S²`, `p` odd,
`p ≥ 3`, is pair-covering. -/
theorem pairCovering_pyramid (hp : Odd p) (hp3 : 3 ≤ p) :
    PairCovering (univ.image (pyramid p)) := by
  have : NeZero p := ⟨by omega⟩
  rw [← image_pyramidM_eq]
  have hlab : PairCovLab (pyramidM p) univ :=
    pairCovLab_lift (aP_pos (by omega)) (pairCovLab_polyM hp hp3)
      (fun a => ⟨a + 1, fun e => natCast_ne_zero_zmod (p := p) (k := 1) le_rfl (by omega)
        (by have := congrArg (· - a) e; simpa using this)⟩) (noSmall_pyramidM hp hp3)
  refine (pairCovLab_iff_image (noSmall_pyramidM hp hp3) ?_
    (pyramidM_injective (by omega)).injOn).mp hlab
  refine noSmall_of_pairBound (fun v hv => ?_) (bandParam_aP hp3).1 (bandParam_aP hp3).2
    fun v hv u hu hvu => ?_
  · obtain ⟨a, -, rfl⟩ := mem_image.mp hv; exact pyramidM_unit hp3 a
  · obtain ⟨a, -, rfl⟩ := mem_image.mp hv
    obtain ⟨b, -, rfl⟩ := mem_image.mp hu
    exact pyramidM_pairBound hp hp3 a b fun e => hvu (by rw [e])

end Pyramid

/-! ## The triangular stack -/

section Stack

theorem triDir_add_three {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    triDir i + triDir j + triDir k = 0 := by
  have h := sum_triDir
  rw [Fin.sum_univ_three] at h
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hik hjk ⊢ <;>
    first | exact h | (rw [← h]; abel)

theorem stack_u (i : Fin 3) : stack (.inl i) = stackRu • triDir i + stackH • zN := rfl

theorem stack_v (i : Fin 3) : stack (.inr (.inl i)) = stackRv • triDir i + (-aP 9) • zN := rfl

theorem stack_z : stack (.inr (.inr ())) = zN := rfl

theorem stackRu_ge_half : 3 / 4 ≤ stackRu := by
  have h1 := stackRu_sq; have h2 := stackH_lt_eighth; have h3 := stackH_pos
  have h4 := stackRu_pos
  nlinarith

theorem stackRv_le_one : stackRv ≤ 1 := by
  have h1 := stackRv_sq; have h2 := stackRv_pos
  nlinarith [sq_nonneg (aP 9)]

/-- The coefficient `a Rᵤ - 2 h R_v` of the apex in the first family of bases is positive. -/
theorem stack_coef_pos : 0 < aP 9 * stackRu - 2 * stackH * stackRv := by
  have h1 := stackRu_ge_half; have h2 := stackH_lt_eighth; have h3 := stackH_pos
  have h4 := stackRv_le_one; have h5 := stackRv_pos; have h6 := a9_bounds.1
  have e1 : 12 / 25 * (3 / 4) ≤ aP 9 * stackRu := by nlinarith
  have e2 : stackH * stackRv ≤ 1 / 8 := by nlinarith
  linarith

theorem noSmall_stack : NoSmall stack univ := by
  have h1 := a9_bounds
  refine noSmall_of_pairBound (fun I _ => stack_unit I) (by linarith) (by push_cast; linarith)
    fun I _ J _ hIJ => stack_pairBound I J hIJ

/-- The positive basis `{vᵢ, z, uⱼ, uₖ}`. -/
theorem isPosBasis_stack_one {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    IsPosBasis stack {.inr (.inl i), .inr (.inr ()), .inl j, .inl k} := by
  have hc := stack_coef_pos; have hRu := stackRu_pos; have hRv := stackRv_pos
  refine isPosBasis_of_pos_dep noSmall_stack (subset_univ _) ?_
    (fun I => match I with
      | .inl _ => stackRv
      | .inr (.inl _) => stackRu
      | .inr (.inr _) => aP 9 * stackRu - 2 * stackH * stackRv) ?_ ?_
  · rw [card_insert_of_notMem (by simp), card_insert_of_notMem (by simp),
      card_insert_of_notMem (by simp [hjk]), card_singleton]
  · intro I hI
    simp only [mem_insert, mem_singleton] at hI
    rcases hI with rfl | rfl | rfl | rfl
    · exact hRu
    · exact hc
    · exact hRv
    · exact hRv
  · rw [sum_insert (by simp), sum_insert (by simp), sum_insert (by simp [hjk]), sum_singleton]
    dsimp only
    simp only [stack_u, stack_v, stack_z]
    have H := triDir_add_three hij hik hjk
    linear_combination (norm := module) (stackRu * stackRv) • H

/-- The positive basis `{z, v₁, v₂, v₃}`. -/
theorem isPosBasis_stack_two :
    IsPosBasis stack {.inr (.inr ()), .inr (.inl 0), .inr (.inl 1), .inr (.inl 2)} := by
  have ha := a9_bounds.1
  refine isPosBasis_of_pos_dep noSmall_stack (subset_univ _) (by decide)
    (fun I => match I with
      | .inr (.inr _) => 3 * aP 9
      | _ => 1) ?_ ?_
  · intro I hI
    simp only [mem_insert, mem_singleton] at hI
    rcases hI with rfl | rfl | rfl | rfl
    · show 0 < 3 * aP 9; linarith
    all_goals exact one_pos
  · rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
    dsimp only
    simp only [stack_v, stack_z]
    have H := triDir_add_three (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
    linear_combination (norm := module) stackRv • H

/-- The positive basis `{u₁, u₂, u₃, vₖ}`. -/
theorem isPosBasis_stack_three {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    IsPosBasis stack {.inl i, .inl j, .inl k, .inr (.inl k)} := by
  have hc := stack_coef_pos; have hRu := stackRu_pos; have hRv := stackRv_pos
  have hh := stackH_pos; have ha := a9_bounds.1
  set Q := stackH * stackRv + aP 9 * stackRu with hQ
  set P := aP 9 * stackRu - 2 * stackH * stackRv with hP
  have hQ0 : 0 < Q := by positivity
  refine isPosBasis_of_pos_dep noSmall_stack (subset_univ _) ?_
    (fun I => if I = .inl k then aP 9 * P else if I = .inr (.inl k) then stackH * (2 * Q + P)
      else aP 9 * Q) ?_ ?_
  · rw [card_insert_of_notMem (by simp [hij, hik]), card_insert_of_notMem (by simp [hjk]),
      card_insert_of_notMem (by simp), card_singleton]
  · intro I hI
    simp only [mem_insert, mem_singleton] at hI
    have e1 : ∀ l : Fin 3, l ≠ k → (Sum.inl l : StackIdx) ≠ .inl k := fun l hl e =>
      hl (Sum.inl_injective e)
    have e2 : ∀ l : Fin 3, (Sum.inl l : StackIdx) ≠ .inr (.inl k) := fun l => by simp
    have e3 : (Sum.inr (.inl k) : StackIdx) ≠ .inl k := by simp
    rcases hI with rfl | rfl | rfl | rfl
    · simp only [e1 _ hik, e2, ↓reduceIte]; exact mul_pos (by linarith) hQ0
    · simp only [e1 _ hjk, e2, ↓reduceIte]; exact mul_pos (by linarith) hQ0
    · simp only [↓reduceIte]; exact mul_pos (by linarith) hc
    · simp only [e3, ↓reduceIte]; exact mul_pos hh (by linarith)
  · rw [sum_insert (by simp [hij, hik]), sum_insert (by simp [hjk]), sum_insert (by simp),
      sum_singleton]
    have e1 : (Sum.inl i : StackIdx) ≠ .inl k := fun e => hik (Sum.inl_injective e)
    have e1' : (Sum.inl j : StackIdx) ≠ .inl k := fun e => hjk (Sum.inl_injective e)
    have e2 : ∀ l : Fin 3, (Sum.inl l : StackIdx) ≠ .inr (.inl k) := fun l => by simp
    have e3 : (Sum.inr (.inl k) : StackIdx) ≠ .inl k := by simp
    simp only [e1, e1', e2, e3, ↓reduceIte, stack_u, stack_v]
    have H := triDir_add_three hij hik hjk
    linear_combination (norm := module) (aP 9 * Q * stackRu) • H

/-- **Lemma `lem:paircovering`, stack (labels).** -/
theorem pairCovLab_stack : PairCovLab stack univ := by
  -- the third index
  have third : ∀ i j : Fin 3, i ≠ j → ∃ k, i ≠ k ∧ j ≠ k := by decide
  have other : ∀ i : Fin 3, ∃ j, i ≠ j := by decide
  intro I _ J _ hIJ
  rcases I with i | i | ⟨⟩ <;> rcases J with j | j | ⟨⟩
  · have hij : i ≠ j := fun e => hIJ (by rw [e])
    obtain ⟨k, hik, hjk⟩ := third i j hij
    exact ⟨_, subset_univ _, isPosBasis_stack_one hik.symm hjk.symm hij, by simp, by simp⟩
  · by_cases hij : i = j
    · subst hij
      obtain ⟨j, hj⟩ := other i
      obtain ⟨k, hik, hjk⟩ := third i j hj
      exact ⟨_, subset_univ _, isPosBasis_stack_three hjk hj.symm hik.symm, by simp, by simp⟩
    · obtain ⟨k, hik, hjk⟩ := third i j hij
      exact ⟨_, subset_univ _, isPosBasis_stack_one (Ne.symm hij) hjk hik, by simp, by simp⟩
  · obtain ⟨j, hj⟩ := other i
    obtain ⟨k, hik, hjk⟩ := third i j hj
    exact ⟨_, subset_univ _, isPosBasis_stack_one hj.symm hjk hik, by simp, by simp⟩
  · by_cases hij : i = j
    · subst hij
      obtain ⟨j, hj⟩ := other i
      obtain ⟨k, hik, hjk⟩ := third i j hj
      exact ⟨_, subset_univ _, isPosBasis_stack_three hjk hj.symm hik.symm, by simp, by simp⟩
    · obtain ⟨k, hik, hjk⟩ := third i j hij
      exact ⟨_, subset_univ _, isPosBasis_stack_one hij hik hjk, by simp, by simp⟩
  · have hij : i ≠ j := fun e => hIJ (by rw [e])
    exact ⟨_, subset_univ _, isPosBasis_stack_two, by fin_cases i <;> simp,
      by fin_cases j <;> simp⟩
  · exact ⟨_, subset_univ _, isPosBasis_stack_two, by fin_cases i <;> simp, by simp⟩
  · obtain ⟨l, hl⟩ := other j
    obtain ⟨k, hjk, hlk⟩ := third j l hl
    exact ⟨_, subset_univ _, isPosBasis_stack_one hl.symm hlk hjk, by simp, by simp⟩
  · exact ⟨_, subset_univ _, isPosBasis_stack_two, by simp, by fin_cases j <;> simp⟩
  · exact absurd rfl hIJ

/-- **Lemma `lem:paircovering`, stack.** The triangular stack `Σ` is pair-covering. -/
theorem pairCovering_stack : PairCovering (univ.image stack) := by
  have h1 := a9_bounds
  refine (pairCovLab_iff_image noSmall_stack ?_ stack_injective.injOn).mp pairCovLab_stack
  refine noSmall_of_pairBound (fun v hv => ?_) (by linarith) (by push_cast; linarith)
    fun v hv u hu hvu => ?_
  · obtain ⟨a, -, rfl⟩ := mem_image.mp hv; exact stack_unit a
  · obtain ⟨a, -, rfl⟩ := mem_image.mp hv
    obtain ⟨b, -, rfl⟩ := mem_image.mp hu
    exact stack_pairBound a b fun e => hvu (by rw [e])

end Stack

/-- **Lemma `lem:paircovering`.** The regular `p`-gon in `S¹` and the regular `p`-gon pyramid in
`S²`, for odd `p ≥ 3`, and the triangular stack `Σ` are pair-covering. -/
theorem lem_paircovering :
    (∀ p : ℕ, Odd p → 3 ≤ p → PairCovering (univ.image (poly p))) ∧
    (∀ p : ℕ, Odd p → 3 ≤ p → PairCovering (univ.image (pyramid p))) ∧
    PairCovering (univ.image stack) :=
  ⟨fun _ hp hp3 => pairCovering_poly hp hp3, fun _ hp hp3 => pairCovering_pyramid hp hp3,
    pairCovering_stack⟩

end SphericalRips.Law
