import SphericalRips.RipsPolygon
import SphericalRips.RipsScales

/-!
# The critical configurations: the pentagonal lift `X_*` and the odd pyramids

* `pyramid p` (odd `p ≥ 3`): the regular `p`-gonal pyramid on `S²`, the one-layer lift of the
  regular `p`-gon with apex. Its closed diameter is exactly `r_p = arccos(-a_p)`; it is rigid
  (its compatible region at `r_p` is itself), and it is positively stressed, i.e. a stationary
  (Clarke-critical) configuration (Section `subsec:lifts`, Lemma `lem:pyramid`).
* `crit k`: the iterated regular pentagon lift `X_*` in `ℝ^{k+2}`, i.e. on `S^n` with
  `n = k+1`. It has `n+4 = d+3` distinct points, minimum pair inner product
  `-1/(n-2+√5) = cos r*_n`, so its closed diameter is exactly `r*_n` (Section
  `subsec:lifts`); it is rigid at `r*_n` (Lemma `lem:rigid`); it carries an
  equilibrium stress positive at every site; and its zero slice `P(X_*)` is affinely isomorphic
  to that of the regular pentagon.

Consequently the finite set `X_*` is a simplex of the strict Rips complex at scale `r` exactly
when `r > r*_n` (`crit_strict_clique_iff`), and likewise for the pyramids and `r_p`.
-/

noncomputable section

open Real Finset
open scoped RealInnerProductSpace

namespace SphericalRips

/-! ## Geodesic diameter from pair bounds -/

section Diameter

variable {m : ℕ} {ι : Type*}

/-- A unit configuration with pair bound `-a` and a tight partner for every point has all
geodesic distances `arccos ⟪xᵢ, xⱼ⟫` strictly below `r` exactly when `arccos(-a) < r`; i.e. it is
a simplex of the strict Rips complex at scale `r` iff `r` exceeds its closed diameter
`arccos(-a)`. -/
theorem strict_clique_iff [Nonempty ι] (x : ι → Eu m) (hx : IsUnit x) {a : ℝ}
    (hb : PairBound x a) (ht : AllTight x a) (r : ℝ) :
    (∀ i j, arccos ⟪x i, x j⟫ < r) ↔ arccos (-a) < r := by
  constructor
  · intro h
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨j, -, hj⟩ := ht i
    have := h i j; rwa [hj] at this
  · intro h i j
    by_cases hij : i = j
    · subst hij
      rw [real_inner_self_eq_norm_sq, hx i, one_pow, arccos_one]
      exact lt_of_le_of_lt (arccos_nonneg _) h
    · exact lt_of_le_of_lt (arccos_le_arccos (hb i j hij)) h

/-- Closed form: every geodesic pair distance is at most `arccos(-a)`, with equality attained. -/
theorem closed_diameter [Nonempty ι] (x : ι → Eu m) {a : ℝ} (hb : PairBound x a)
    (ht : AllTight x a) (hx : IsUnit x) :
    (∀ i j, arccos ⟪x i, x j⟫ ≤ arccos (-a)) ∧ ∃ i j, i ≠ j ∧ arccos ⟪x i, x j⟫ = arccos (-a) := by
  refine ⟨fun i j => ?_, ?_⟩
  · by_cases hij : i = j
    · subst hij
      rw [real_inner_self_eq_norm_sq, hx i, one_pow, arccos_one]; exact arccos_nonneg _
    · exact arccos_le_arccos (hb i j hij)
  · obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨j, hji, hj⟩ := ht i
    exact ⟨i, j, Ne.symm hji, by rw [hj]⟩

end Diameter

/-! ## The regular odd pyramids on `S²` -/

/-- The regular `p`-gonal pyramid on `S²`: ring `(√(1-a_p²) · vertex, a_p)`, apex `(0,0,-1)`.
This is exactly the lift `Λ` of the regular `p`-gon (Section `subsec:lifts`). -/
def pyramid (p : ℕ) : Option (Fin p) → Eu 3 := lift (aP p) (poly p)

section Pyramid

variable {p : ℕ}

theorem aP_rel (hp3 : 2 < p) : aP p * (1 + cos (π / p)) = cos (π / p) := by
  have := cos_pi_div_pos hp3; unfold aP; field_simp

theorem aP_sq_le_one (hp3 : 2 < p) : aP p ^ 2 ≤ 1 := by
  have h0 := aP_pos hp3; have h1 := aP_lt_half hp3; nlinarith

theorem card_pyramid : Fintype.card (Option (Fin p)) = p + 1 := by simp

theorem pyramid_unit (hp3 : 2 < p) : IsUnit (pyramid p) :=
  lift_unit _ (aP_sq_le_one hp3) poly_unit

theorem pyramid_injective (hp3 : 2 < p) : Function.Injective (pyramid p) :=
  lift_injective _ (by linarith [aP_pos hp3]) (by linarith [aP_lt_half hp3])
    (poly_injective (by omega))

theorem pyramid_pairBound (hp : Odd p) (hp3 : 2 < p) : PairBound (pyramid p) (aP p) :=
  lift_pairBound _ (cos_pi_div_pos hp3).le (aP_rel hp3) (poly_pairBound hp)

theorem pyramid_allTight (hp3 : 2 < p) : AllTight (pyramid p) (aP p) := by
  have : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
  exact lift_allTight _

/-- Rigidity of the regular odd pyramid at `r_p` (Lemma `lem:pyramid`):
every unit vector compatible with all pyramid points at the closed bound `-a_p` is one of them.
-/
theorem pyramid_rigid (hp : Odd p) (hp3 : 2 < p) : Rigid (pyramid p) (aP p) :=
  lift_rigid _ (cos_pi_div_pos hp3) (aP_rel hp3) (poly_rigid hp hp3) (poly_allTight hp hp3)

/-- The regular odd pyramid is a positively stressed (stationary) support at diameter `r_p`. -/
theorem pyramid_posStressed (hp : Odd p) (hp3 : 2 < p) : PosStressed (pyramid p) (aP p) := by
  have : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
  exact lift_posStressed _ (cos_pi_div_pos hp3) (aP_rel hp3) (poly_posStressed hp hp3)

/-- The pyramid is a strict Rips simplex at scale `r` iff `r > r_p`. -/
theorem pyramid_strict_clique_iff (hp : Odd p) (hp3 : 2 < p) (r : ℝ) :
    (∀ i j, arccos ⟪pyramid p i, pyramid p j⟫ < r) ↔ rP p < r :=
  strict_clique_iff _ (pyramid_unit hp3) (pyramid_pairBound hp hp3)
    (pyramid_allTight hp3) r

end Pyramid

/-! ## The iterated pentagonal lift `X_*` -/

/-- Index types: `Fin 5` for the pentagon, one more apex label per lift. -/
def Idx : ℕ → Type
  | 0 => Fin 5
  | k + 1 => Option (Idx k)

instance instFintypeIdx : (k : ℕ) → Fintype (Idx k)
  | 0 => inferInstanceAs (Fintype (Fin 5))
  | k + 1 => @instFintypeOption _ (instFintypeIdx k)

instance instNonemptyIdx : (k : ℕ) → Nonempty (Idx k)
  | 0 => inferInstanceAs (Nonempty (Fin 5))
  | _ + 1 => ⟨none⟩

theorem card_idx : ∀ k, Fintype.card (Idx k) = k + 5
  | 0 => Fintype.card_fin 5
  | k + 1 => by
    change Fintype.card (Option (Idx k)) = k + 1 + 5
    rw [Fintype.card_option, card_idx k]

/-- The pair-bound parameters along the iterated lift: `a₀ = cos(π/5)`, `a_{k+1} = a_k/(1+a_k)`.
-/
def critA : ℕ → ℝ
  | 0 => cos (π / 5)
  | k + 1 => critA k / (1 + critA k)

/-- The iterated regular pentagon lift in `ℝ^{k+2}`. -/
def crit : (k : ℕ) → Idx k → Eu (k + 2)
  | 0 => poly 5
  | k + 1 => lift (critA (k + 1)) (crit k)

theorem critA_eq (k : ℕ) : critA k = 1 / ((k : ℝ) - 1 + √5) := by
  have h2 := two_lt_sqrt5
  induction k with
  | zero =>
    rw [critA, cos_pi_div_five]; push_cast
    have h := sqrt5_sq
    rw [div_eq_div_iff (by norm_num) (by linarith)]; nlinarith
  | succ k ih =>
    rw [critA, ih]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h1 : (0 : ℝ) < (k : ℝ) - 1 + √5 := by linarith
    have h3 : (0 : ℝ) < (k : ℝ) + √5 := by linarith
    have h1' := h1.ne'
    have h3' := h3.ne'
    push_cast
    rw [show (k : ℝ) + 1 - 1 + √5 = k + √5 by ring]
    field_simp
    ring

/-- `a_k = α*_{k+1} = -cos r*_{k+1}`: the iterated lift lives on `S^n`, `n = k+1`. -/
theorem critA_eq_alphaStar (k : ℕ) : critA k = alphaStar (k + 1) := by
  rw [critA_eq, alphaStar]; push_cast; ring_nf

theorem critA_pos (k : ℕ) : 0 < critA k := by
  rw [critA_eq_alphaStar]; exact alphaStar_pos (by omega)

theorem critA_rel (k : ℕ) : critA (k + 1) * (1 + critA k) = critA k := by
  have := critA_pos k; rw [critA]; field_simp

theorem critA_lt_one (k : ℕ) : critA (k + 1) < 1 := by
  have := critA_pos k; rw [critA, div_lt_one (by linarith)]; linarith

/-- The full package of properties of `X_*` in `ℝ^{k+2}`. -/
theorem crit_props (k : ℕ) :
    IsUnit (crit k) ∧ Function.Injective (crit k) ∧ PairBound (crit k) (critA k) ∧
      AllTight (crit k) (critA k) ∧ Rigid (crit k) (critA k) ∧
      PosStressed (crit k) (critA k) := by
  induction k with
  | zero =>
    have h5 : Odd 5 := by decide
    exact ⟨poly_unit, poly_injective (by norm_num), poly_pairBound h5,
      poly_allTight h5 (by norm_num), poly_rigid h5 (by norm_num),
      poly_posStressed h5 (by norm_num)⟩
  | succ k ih =>
    obtain ⟨hu, hi, hb, ht, hr, hs⟩ := ih
    have ha := critA_pos k
    have hh := critA_pos (k + 1)
    have hh1 := critA_lt_one k
    have hrel := critA_rel k
    refine ⟨lift_unit _ (by nlinarith) hu, lift_injective _ (by linarith) hh1 hi,
      lift_pairBound _ ha.le hrel hb, lift_allTight _, lift_rigid _ ha hrel hr ht,
      lift_posStressed _ ha hrel hs⟩

/-! ### Headline statements for `X_*` on `S^n`, `n = k + 1` -/

/-- `X_*` consists of `n + 4 = d + 3` distinct unit vectors of `ℝ^{n+1}`. -/
theorem crit_card_unit_injective (k : ℕ) :
    Fintype.card (Idx k) = (k + 1) + 4 ∧ IsUnit (crit k) ∧ Function.Injective (crit k) :=
  ⟨by rw [card_idx], (crit_props k).1, (crit_props k).2.1⟩

/-- The minimum pair inner product of `X_*` is `-α*_n = cos r*_n`, attained at every point. -/
theorem crit_pairBound (k : ℕ) :
    PairBound (crit k) (alphaStar (k + 1)) ∧ AllTight (crit k) (alphaStar (k + 1)) := by
  rw [← critA_eq_alphaStar]; exact ⟨(crit_props k).2.2.1, (crit_props k).2.2.2.1⟩

/-- The closed geodesic diameter of `X_*` is exactly `r*_n`. -/
theorem crit_closed_diameter (k : ℕ) :
    (∀ i j, arccos ⟪crit k i, crit k j⟫ ≤ rStar (k + 1)) ∧
      ∃ i j, i ≠ j ∧ arccos ⟪crit k i, crit k j⟫ = rStar (k + 1) := by
  rw [rStar_eq]
  exact closed_diameter _ (crit_pairBound k).1 (crit_pairBound k).2 (crit_props k).1

/-- `X_*` is a simplex of the strict Rips complex of `S^n` at scale `r` iff `r > r*_n`. -/
theorem crit_strict_clique_iff (k : ℕ) (r : ℝ) :
    (∀ i j, arccos ⟪crit k i, crit k j⟫ < r) ↔ rStar (k + 1) < r := by
  rw [rStar_eq]
  exact strict_clique_iff _ (crit_props k).1
    (crit_pairBound k).1 (crit_pairBound k).2 r

/-- Lemma `lem:rigid`: at the closed scale `r*_n` the only unit vectors
compatible with the entire critical configuration are its own points. -/
theorem crit_rigid (k : ℕ) : Rigid (crit k) (alphaStar (k + 1)) := by
  rw [← critA_eq_alphaStar]; exact (crit_props k).2.2.2.2.1

/-- `X_*` is a positively stressed (stationary) support at diameter `r*_n` (Section
`subsec:lifts`; Mémoli–Wang Prop. 5.4, Cor. 5.5). -/
theorem crit_posStressed (k : ℕ) : PosStressed (crit k) (alphaStar (k + 1)) := by
  rw [← critA_eq_alphaStar]; exact (crit_props k).2.2.2.2.2

/-- On `S²` the pentagonal lift is the regular pentagonal pyramid. -/
theorem crit_one_eq_pyramid : crit 1 = pyramid 5 := by
  change lift (critA 1) (poly 5) = lift (aP 5) (poly 5)
  congr 1

/-! ### The zero slice of `X_*` -/

/-- The affine map from balanced vectors on the pentagon to balanced vectors on `X_*`. -/
def critWeights : (k : ℕ) → (Fin 5 → ℝ) → Idx k → ℝ
  | 0 => id
  | k + 1 => fun p => liftWeights (critA (k + 1)) (critWeights k p)

/-- The zero slice `P(X_*)` is the image of the zero slice of the regular pentagon under the
explicit affine map `critWeights k` (Section `subsec:lifts`: "The balancing polytope of
`Λ(X)` is affinely isomorphic to that of `X`"). -/
theorem balanced_crit_iff (k : ℕ) (q : Idx k → ℝ) :
    Balanced (crit k) q ↔ ∃ p, Balanced (poly 5) p ∧ q = critWeights k p := by
  induction k with
  | zero => exact ⟨fun h => ⟨q, h, rfl⟩, fun ⟨p, hp, e⟩ => e ▸ hp⟩
  | succ k ih =>
    refine (balanced_lift_iff (crit k) (critA_pos (k + 1)) (critA_lt_one k)
      (q : Option (Idx k) → ℝ)).trans ?_
    constructor
    · rintro ⟨p', hp', rfl⟩
      obtain ⟨p, hp, rfl⟩ := (ih p').mp hp'
      exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨critWeights k p, (ih _).mpr ⟨p, hp, rfl⟩, rfl⟩

theorem critWeights_injective (k : ℕ) : Function.Injective (critWeights k) := by
  induction k with
  | zero => exact Function.injective_id
  | succ k ih =>
    intro p p' h
    apply ih
    funext i
    have := congrFun h (some i)
    change critWeights k p i / (1 + critA (k + 1)) = critWeights k p' i / (1 + critA (k + 1))
      at this
    have hpos := critA_pos (k + 1)
    exact (div_left_inj₀ (by linarith)).mp this

end SphericalRips
