import SphericalRips.RipsSpecApex

/-!
# Seven-point stressed supports on `S²` (Proposition `prop:seven`)

Manuscript, Proposition `prop:seven`: "Let `S` be the stressed support of a stationary
configuration on `S²` of diameter `D ∈ (ζ₂, 2π/3)`. If `S` has at most six points, then it is the
regular pentagonal pyramid. If `S` has seven points, then `D = r₉` and `S` is congruent to `Σ`."

The proof has a combinatorial half (the dual triangulated sphere of the balancing polytope, which
yields labels `z, u₁, u₂, u₃, v₁, v₂, v₃` with the tight pairs
`⟪z, vᵢ⟫ = ⟪uᵢ, uⱼ⟫ = ⟪vᵢ, uⱼ⟫ = -a`, `i ≠ j`) and an algebraic half. The algebraic half is
proved here (`stack_of_pattern`): the pattern forces `a = a₉` and congruence to the stack `Σ`.
The combinatorial half enters as the named proposition `SevenPattern`; `prop_seven` is the
proposition given it.
-/

noncomputable section

open Finset Real
open scoped RealInnerProductSpace

namespace SphericalRips

section Seven

variable {a : ℝ}

/-- A lower point: tight to two of three upper points `stackPt ρ τ j` and compatible with the
third, and distinct from it, is `stackPt r c* i` with `c* = -(3a+1)τ/(1-a)` and `r ≥ 0`. -/
theorem lower_pt (h13 : 1 / 3 < a) (h12 : a < 1 / 2) {ρ τ : ℝ} (hρ0 : 0 < ρ)
    (hρ : ρ ^ 2 = 2 * (1 + a) / 3) (hτ : τ ^ 2 = (1 - 2 * a) / 3) {V : Eu 3}
    (hV : ‖V‖ = 1) (i : Fin 3) (ht1 : ⟪V, stackPt ρ τ (i + 1)⟫ = -a)
    (ht2 : ⟪V, stackPt ρ τ (i + 2)⟫ = -a) (hti : -a ≤ ⟪V, stackPt ρ τ i⟫)
    (hne : V ≠ stackPt ρ τ i) :
    V = stackPt (√(1 - (-(3 * a + 1) * τ / (1 - a)) ^ 2)) (-(3 * a + 1) * τ / (1 - a)) i := by
  set c := ⟪V, zN⟫ with hc
  set B := (-a - τ * c) / ρ with hB
  rw [inner_stackPt_right] at ht1 ht2 hti
  have hb1 : ⟪V, triDir (i + 1)⟫ = B := by rw [hB, eq_div_iff hρ0.ne']; linarith
  have hb2 : ⟪V, triDir (i + 2)⟫ = B := by rw [hB, eq_div_iff hρ0.ne']; linarith
  have hsum := sum_three_rot (fun l => ⟪V, triDir l⟫) i
  rw [inner_triDir_sum, hb1, hb2] at hsum
  have hbi : ⟪V, triDir i⟫ = -2 * B := by linarith
  have hsq := inner_triDir_sq_sum V hV
  rw [sum_three_rot (fun l => ⟪V, triDir l⟫ ^ 2) i] at hsq
  rw [hb1, hb2, hbi] at hsq
  have hBle : B ≤ 0 := by
    rw [hbi] at hti
    have : ρ * B + τ * c = -a := by rw [hB]; field_simp; ring
    nlinarith
  have hρB : ρ * B = -a - τ * c := by rw [hB]; field_simp
  have h1a : (1 : ℝ) - a ≠ 0 := by linarith
  -- `c` is a root of `(c - τ)((1 - a) c + (3a + 1) τ)`
  have h6 : 6 * B ^ 2 = 3 / 2 * (1 - c ^ 2) := by linarith
  have hquad : (c - τ) * ((1 - a) * c + (3 * a + 1) * τ) = 0 := by
    have e1 : 4 * (ρ * B) ^ 2 = ρ ^ 2 * (1 - c ^ 2) := by
      have : 4 * (ρ * B) ^ 2 = ρ ^ 2 * (6 * B ^ 2) * (2 / 3) := by ring
      rw [this, h6]; ring
    rw [hρB, hρ] at e1
    linear_combination (1 / 2 : ℝ) * e1 + (-2 * c ^ 2 - (3 * a + 1)) * hτ
  rcases mul_eq_zero.mp hquad with h | h
  · exfalso; apply hne
    have hcτ : c = τ := by linarith
    have hB' : B = -ρ / 2 := by
      rw [hB, hcτ, div_eq_iff hρ0.ne']; nlinarith
    apply eq_stackPt_of V hV (by rw [hbi, hB']; ring) (hc.symm.trans hcτ)
    nlinarith
  · have hcv : c = -(3 * a + 1) * τ / (1 - a) := by
      rw [eq_div_iff h1a]; linarith
    have hr : √(1 - c ^ 2) = -2 * B := by
      rw [show 1 - c ^ 2 = (-2 * B) ^ 2 by linarith, Real.sqrt_sq (by linarith)]
    rw [← hcv, hr]
    exact eq_stackPt_of V hV hbi rfl (by linarith)

/-- The apex: a unit vector tight to the three points `stackPt r c i`, `r ≠ 0`, `c < 0`, is the
north pole, and `c = -a`. -/
theorem apex_pt (ha : 0 < a) {r c : ℝ} (hr : r ≠ 0) (hc : c < 0) {Z : Eu 3} (hZ : ‖Z‖ = 1)
    (ht : ∀ i, ⟪Z, stackPt r c i⟫ = -a) : Z = zN ∧ c = -a := by
  have hi : ∀ i, r * ⟪Z, triDir i⟫ + c * ⟪Z, zN⟫ = -a := fun i => by
    rw [← ht i, inner_stackPt_right]
  have hsum := inner_triDir_sum Z
  rw [Fin.sum_univ_three] at hsum
  have h0 := hi 0; have h1 := hi 1; have h2 := hi 2
  have hz : c * ⟪Z, zN⟫ = -a := by
    have : r * (⟪Z, triDir 0⟫ + ⟪Z, triDir 1⟫ + ⟪Z, triDir 2⟫) + 3 * (c * ⟪Z, zN⟫) = -3 * a := by
      linarith
    rw [hsum, mul_zero] at this; linarith
  have hzero : ∀ i, ⟪Z, triDir i⟫ = 0 := fun i => by
    have := hi i; rw [hz] at this
    rcases mul_eq_zero.mp (show r * ⟪Z, triDir i⟫ = 0 by linarith) with h | h
    · exact absurd h hr
    · exact h
  have hsq := inner_triDir_sq_sum Z hZ
  rw [Fin.sum_univ_three, hzero 0, hzero 1, hzero 2] at hsq
  have hzz : ⟪Z, zN⟫ ^ 2 = 1 := by linarith
  have hpos : 0 < ⟪Z, zN⟫ := by
    by_contra h; push Not at h; nlinarith
  have h1 : ⟪Z, zN⟫ = 1 := by nlinarith
  refine ⟨?_, by rw [h1] at hz; linarith⟩
  have := eq_stackPt_of Z hZ (j := 0) (hzero 0) h1 (by norm_num)
  rw [this, stackPt]; simp

/-- The tight pattern of the stack: `⟪z, vᵢ⟫ = ⟪uᵢ, uⱼ⟫ = ⟪vᵢ, uⱼ⟫ = -a` for `i ≠ j`
(`.inl i = uᵢ`, `.inr (.inl i) = vᵢ`, `.inr (.inr ()) = z`, as in `stack`). -/
def StackPattern (y : StackIdx → Eu 3) (a : ℝ) : Prop :=
  (∀ i, ⟪y (.inr (.inr ())), y (.inr (.inl i))⟫ = -a) ∧
    (∀ i j, i ≠ j → ⟪y (.inl i), y (.inl j)⟫ = -a) ∧
    (∀ i j, i ≠ j → ⟪y (.inr (.inl i)), y (.inl j)⟫ = -a)

theorem stack_stackPattern : StackPattern stack (aP 9) := by
  refine ⟨fun i => ?_, fun i j h => stack_tight_uu h, fun i j h => ?_⟩
  · simp only [stack]; rw [inner_zN_stackPt]
  · rw [real_inner_comm]; exact stack_tight_uv (Ne.symm h)

/-- **Proposition `prop:seven`, algebraic half**: seven distinct unit vectors with pair bound
`-a`, `1/3 < a < 1/2`, and the tight pattern of the stack have `a = a₉` and are congruent to the
stack `Σ`, label by label. -/
theorem stack_of_pattern (h13 : 1 / 3 < a) (h12 : a < 1 / 2) (y : StackIdx → Eu 3)
    (hy : IsUnit y) (hinj : Function.Injective y) (hb : PairBound y a)
    (hP : StackPattern y a) :
    a = aP 9 ∧ ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ I, L (stack I) = y I := by
  obtain ⟨hzv, huu, hvu⟩ := hP
  set ρ := √(2 * (1 + a) / 3) with hρdef
  set τ := √((1 - 2 * a) / 3) with hτdef
  have hρ0 : 0 < ρ := Real.sqrt_pos.mpr (by linarith)
  have hτ0 : 0 < τ := Real.sqrt_pos.mpr (by linarith)
  have hρ : ρ ^ 2 = 2 * (1 + a) / 3 := Real.sq_sqrt (by linarith)
  have hτ : τ ^ 2 = (1 - 2 * a) / 3 := Real.sq_sqrt (by linarith)
  -- move the upper triangle into standard position
  obtain ⟨L0, hL0⟩ := exists_linearIsometryEquiv_of_inner_eq (fun i : Fin 3 => y (.inl i))
    (fun i => stackPt ρ τ i) (fun i j => by
      rw [inner_stackPt]
      by_cases hij : i = j
      · subst hij; rw [real_inner_self_eq_norm_sq, hy]; simp; nlinarith
      · rw [huu i j hij]; simp [hij]; nlinarith)
  set cs := -(3 * a + 1) * τ / (1 - a) with hcs
  set r := √(1 - cs ^ 2) with hr
  have hV : ∀ i, L0 (y (.inr (.inl i))) = stackPt r cs i := by
    intro i
    have hu : ∀ j, L0 (y (.inl j)) = stackPt ρ τ j := hL0
    have ht : ∀ j, j ≠ i → ⟪L0 (y (.inr (.inl i))), stackPt ρ τ j⟫ = -a := by
      intro j hj; rw [← hu, LinearIsometryEquiv.inner_map_map]; exact hvu i j (Ne.symm hj)
    refine lower_pt h13 h12 hρ0 hρ hτ (by rw [LinearIsometryEquiv.norm_map]; exact hy _) i
      (ht _ (by fin_cases i <;> decide)) (ht _ (by fin_cases i <;> decide)) ?_ ?_
    · rw [← hu, LinearIsometryEquiv.inner_map_map]; exact hb _ _ (by simp)
    · rw [← hu]; intro e; exact absurd (hinj (L0.injective e)) (by simp)
  have hcs0 : cs < 0 := by
    rw [hcs, div_neg_iff]; right; constructor
    · nlinarith
    · linarith
  have hr0 : r ≠ 0 := by
    intro h0
    have : y (.inr (.inl 0)) = y (.inr (.inl 1)) := by
      apply L0.injective; rw [hV 0, hV 1, h0]; simp [stackPt]
    exact absurd (hinj this) (by simp)
  obtain ⟨hZ, hcsa⟩ := apex_pt (a := a) (ha := by linarith) (hr := hr0) (hc := hcs0)
    (Z := L0 (y (.inr (.inr ())))) (hZ := by rw [LinearIsometryEquiv.norm_map]; exact hy _)
    (ht := fun i => by rw [← hV, LinearIsometryEquiv.inner_map_map]; exact hzv i)
  -- the cubic
  have ha9 : a = aP 9 := by
    apply eq_aP_nine_of_cubic h13 h12
    have e : (3 * a + 1) * τ = a * (1 - a) := by
      rw [hcs, div_eq_iff (by linarith)] at hcsa; linarith
    have e2 := congrArg (· ^ 2) e
    simp only [mul_pow, hτ] at e2
    have : (a + 1) * (3 * a ^ 3 + 9 * a ^ 2 - 3 * a - 1) = 0 := by linear_combination -3 * e2
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact h
  subst ha9
  -- identify the parameters with those of `stack`
  have hτH : τ = stackH := by
    have h1 := stackH_sq; have h2 := stackH_pos
    nlinarith [sq_nonneg (τ - stackH), sq_nonneg (τ + stackH)]
  have hρU : ρ = stackRu := by
    have h1 := stackRu_sq; have h2 := stackRu_pos
    have h3 := stackH_sq
    have : ρ ^ 2 = stackRu ^ 2 := by rw [hρ]; linarith
    nlinarith [sq_nonneg (ρ - stackRu), sq_nonneg (ρ + stackRu)]
  have hrV : r = stackRv := by
    rw [hr, hcsa, stackRv]; ring_nf
  refine ⟨rfl, L0.symm, fun I => ?_⟩
  rw [LinearIsometryEquiv.symm_apply_eq]
  rcases I with i | i | u
  · rw [hL0 i]; simp only [stack]; rw [hρU, hτH]
  · rw [hV i]; simp only [stack]; rw [hrV, hcsa]
  · rw [hZ]; rfl

end Seven

/-- **Named proposition (the combinatorial half of the proof of Proposition `prop:seven`).** It
is not a result of other authors but part of the manuscript's own proof: the balancing polytope
of a seven-point stressed support is a simple three-polytope with two-faces of at most five
vertices (Theorem `thm:pent`); by Lemma `lem:cone`
no facet is adjacent to all outside vertices; a hand enumeration of the triangulated two-spheres
on at most seven vertices leaves only the octahedron stacked on one face, and its zero triples
yield the tight pairs. Statement: every positively stressed set of seven points on `S²` at pair
bound `-a`, `1/3 < a < 1/2`, has labels with the tight pattern `StackPattern` of the stack. It is
proved as `sevenPattern` (module `RipsSevenPattern`, with the enumeration done by a kernel-checked
search); the theorems stated here take it as an explicit hypothesis, never an axiom, and their
unconditional forms are `prop_seven_uncond` and the variants in module `RipsTightCover`. -/
def SevenPattern : Prop :=
  ∀ (S : Finset (Eu 3)) (a : ℝ), 1 / 3 < a → a < 1 / 2 → IsStressedSet S a → S.card = 7 →
    ∃ e : StackIdx ≃ S, StackPattern (fun I => (e I : Eu 3)) a

/-- **Proposition `prop:seven`**, given the named proposition `SevenPattern` for the
seven-point case: a positively stressed set on `S²` at `1/3 < a < 1/2` (diameter in
`(ζ₂, 2π/3)`) with at most six points is the regular pentagonal pyramid at `a₅`; with seven
points, `a = a₉` and it is congruent to the stack `Σ`. -/
theorem prop_seven (hP : SevenPattern) {S : Finset (Eu 3)} {a : ℝ} (h13 : 1 / 3 < a)
    (h12 : a < 1 / 2) (hS : IsStressedSet S a) :
    (S.card ≤ 6 → S.card = 6 ∧ a = aP 5 ∧
      ∃ e : Option (Fin 5) ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3, ∀ i, L (pyramid 5 i) = e i) ∧
    (S.card = 7 → a = aP 9 ∧ ∃ e : StackIdx ≃ S, ∃ L : Eu 3 ≃ₗᵢ[ℝ] Eu 3,
      ∀ I, L (stack I) = e I) := by
  refine ⟨fun h => stressedSet_six_s2 hS h13 h12 h, fun h7 => ?_⟩
  obtain ⟨e, he⟩ := hP S a h13 h12 hS h7
  obtain ⟨ha, L, hL⟩ := stack_of_pattern h13 h12 (fun I => (e I : Eu 3))
    (fun I => hS.2.1 _ (e I).2) (fun I J h => e.injective (Subtype.ext h))
    (fun I J h => hS.2.2.1 _ (e I).2 _ (e J).2 fun h' => h (e.injective (Subtype.ext h'))) he
  exact ⟨ha, e, L, hL⟩

end SphericalRips
