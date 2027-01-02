import SphericalRips.RipsSymPolygon
import SphericalRips.RipsGap

/-!
# Stationary configurations on the circle (Lemma `lem:circle`, classification)

**Lemma `lem:circle`.** The stressed support of a stationary configuration on `S¹` of diameter
`D < π` is a regular `p`-gon with `p` odd and `D = u_p = π(1 - 1/p)`.

The proof follows the manuscript. At a point `v` of positive stressed degree, the tangential
component of the equilibrium equation forces tight neighbours on both sides, at angles `±D`
(`tight_eq_rotV`, `rotV_mem_of_stressed`), so the stressed support is invariant under the
rotation by `D`. Finiteness gives `D = 2π M / p` with `M, p` coprime (`exists_rat_angle`), so the
support contains a whole regular `p`-gon through any of its points. An even `p` would contain
antipodal points; the odd polygon has diameter `u_p`, which with the pair bound forces
`α = cos(π/p)`; and the rigidity of the polygon (`poly_rigid`, second assertion of the lemma)
shows that the stressed support is a single polygon.

Main results:
* `IsStressedSet.circle`: a positively stressed set on `S¹` at `-1 < α < 1` is the image of the
  regular `p`-gon under a rotation, `p` odd, `p ≥ 3`, `α = cos(π/p)`;
* `stationaryDiam_one_iff`: the stationary diameters of `S¹` are exactly the `u_p`, odd `p ≥ 3`
  (the case `n = 1` of (MW3), and Mémoli–Wang Theorem 4.7);
* `stressedSupport_circle`: the stressed support of any stationary configuration on `S¹`.
-/

noncomputable section

open Real Finset
open scoped RealInnerProductSpace

namespace SphericalRips

/-! ## Planar rotations in coordinates -/

/-- The rotation of `v ∈ ℝ²` by the angle `θ`. -/
def rotV (θ : ℝ) (v : Eu 2) : Eu 2 := !₂[cos θ * v 0 - sin θ * v 1, sin θ * v 0 + cos θ * v 1]

theorem inner_eu2 (u v : Eu 2) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]; ring

theorem norm_sq_eu2 (v : Eu 2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eu2]; ring

theorem eu2_ext {u v : Eu 2} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i <;> assumption

@[simp] theorem rotV_zero_apply (θ : ℝ) (v : Eu 2) :
    rotV θ v 0 = cos θ * v 0 - sin θ * v 1 := rfl

@[simp] theorem rotV_one_apply (θ : ℝ) (v : Eu 2) :
    rotV θ v 1 = sin θ * v 0 + cos θ * v 1 := rfl

theorem rotV_rotV (a b : ℝ) (v : Eu 2) : rotV a (rotV b v) = rotV (a + b) v := by
  apply eu2_ext <;> simp only [rotV_zero_apply, rotV_one_apply, cos_add, sin_add] <;> ring

theorem rotV_zero (v : Eu 2) : rotV 0 v = v := by
  apply eu2_ext <;> simp

theorem rotV_pi (v : Eu 2) : rotV π v = -v := by
  apply eu2_ext <;> simp

theorem rotV_add_int_mul (θ : ℝ) (n : ℤ) (v : Eu 2) : rotV (θ + n * (2 * π)) v = rotV θ v := by
  simp only [rotV, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

theorem inner_rotV (a b : ℝ) (v : Eu 2) :
    ⟪rotV a v, rotV b v⟫ = cos (a - b) * ‖v‖ ^ 2 := by
  rw [inner_eu2, norm_sq_eu2, cos_sub]
  simp only [rotV_zero_apply, rotV_one_apply]; ring

theorem norm_rotV {v : Eu 2} (hv : ‖v‖ = 1) (θ : ℝ) : ‖rotV θ v‖ = 1 := by
  apply norm_eq_one_of_sq
  rw [← real_inner_self_eq_norm_sq, inner_rotV, sub_self, cos_zero, hv]; ring

/-! ## Tight neighbours on the circle -/

/-- A unit vector at inner product `cos D` from the unit vector `v` is `rotV (±D) v`. -/
theorem tight_eq_rotV {v u : Eu 2} (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) {D : ℝ} (hD0 : 0 ≤ D)
    (hDπ : D ≤ π) (h : ⟪v, u⟫ = cos D) :
    (u = rotV D v ∧ v 0 * u 1 - v 1 * u 0 = sin D) ∨
      (u = rotV (-D) v ∧ v 0 * u 1 - v 1 * u 0 = -sin D) := by
  have hv2 := norm_sq_eu2 v; have hu2 := norm_sq_eu2 u
  rw [hv] at hv2; rw [hu] at hu2
  rw [inner_eu2] at h
  set t := v 0 * u 1 - v 1 * u 0
  have ht : t ^ 2 = sin D ^ 2 := by
    rw [sin_sq, ← h]; nlinarith [hv2, hu2]
  have hs : 0 ≤ sin D := sin_nonneg_of_nonneg_of_le_pi hD0 hDπ
  have hu0 : u 0 = cos D * v 0 - t * v 1 := by
    rw [← h]; simp only [t]; linear_combination (-u 0) * hv2.symm
  have hu1 : u 1 = cos D * v 1 + t * v 0 := by
    rw [← h]; simp only [t]; linear_combination (-u 1) * hv2.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with e | e
  · left
    refine ⟨eu2_ext ?_ ?_, e⟩
    · rw [hu0, e]; simp
    · rw [hu1, e]; simp; ring
  · right
    refine ⟨eu2_ext ?_ ?_, e⟩
    · rw [hu0, e]; simp
    · rw [hu1, e]; simp; ring

/-- At a point of positive stressed degree of a stressed set on `S¹`, both rotations by the
diameter `D` stay in the set: the tangential component of `eq:stress` needs tight neighbours on
both sides. -/
theorem rotV_mem_of_stressed {S : Finset (Eu 2)} {α : ℝ} (hS : IsStressedSet S α)
    (hα1 : -1 < α) (hα2 : α < 1) {v : Eu 2} (hv : v ∈ S) :
    rotV (arccos (-α)) v ∈ S ∧ rotV (-arccos (-α)) v ∈ S := by
  obtain ⟨-, hunit, -, W, hW0, hWt, hWeq, hWdeg, -⟩ := hS
  set D := arccos (-α)
  have hD0 : 0 ≤ D := arccos_nonneg _
  have hDπ : D ≤ π := arccos_le_pi _
  have hcos : cos D = -α := cos_arccos (by linarith) (by linarith)
  have hsin : 0 < sin D := by
    rw [sin_arccos]; apply Real.sqrt_pos.mpr; nlinarith
  -- tangential component of the equilibrium equation at `v`
  set φ : Eu 2 → ℝ := fun y => v 0 * y 1 - v 1 * y 0
  have hφlin : ∀ (c : Eu 2 → ℝ) (T : Finset (Eu 2)),
      φ (∑ u ∈ T, c u • u) = ∑ u ∈ T, c u * φ u := by
    intro c T
    simp only [φ]
    rw [show (∑ u ∈ T, c u • u) 1 = ∑ u ∈ T, c u * u 1 by
      simp [WithLp.ofLp_sum, Finset.sum_apply]]
    rw [show (∑ u ∈ T, c u • u) 0 = ∑ u ∈ T, c u * u 0 by
      simp [WithLp.ofLp_sum, Finset.sum_apply]]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ => by ring
  have htan : ∑ u ∈ S, W v u * φ u = 0 := by
    have e := congrArg φ (hWeq v hv)
    rw [hφlin] at e
    rw [e]; simp only [φ, PiLp.smul_apply, smul_eq_mul]; ring
  -- every stressed neighbour is one of the two rotations
  have hnb : ∀ u ∈ S, W v u ≠ 0 →
      (u = rotV D v ∧ φ u = sin D) ∨ (u = rotV (-D) v ∧ φ u = -sin D) := by
    intro u _ hu
    obtain ⟨hu', -, ht⟩ := hWt v u hu
    exact tight_eq_rotV (hunit v hv) (hunit u hu') hD0 hDπ (by rw [ht, hcos])
  have hdeg := hWdeg v hv
  constructor
  · by_contra hno
    have : ∑ u ∈ S, W v u * φ u = ∑ u ∈ S, W v u * (-sin D) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      by_cases h0 : W v u = 0
      · rw [h0]; ring
      · rcases hnb u hu h0 with ⟨rfl, -⟩ | ⟨-, h⟩
        · exact absurd hu hno
        · rw [h]
    rw [htan, ← Finset.sum_mul] at this
    nlinarith
  · by_contra hno
    have : ∑ u ∈ S, W v u * φ u = ∑ u ∈ S, W v u * (sin D) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      by_cases h0 : W v u = 0
      · rw [h0]; ring
      · rcases hnb u hu h0 with ⟨-, h⟩ | ⟨rfl, -⟩
        · rw [h]
        · exact absurd hu hno
    rw [htan, ← Finset.sum_mul] at this
    nlinarith

/-- The whole orbit of a point under the rotation by the diameter lies in the set. -/
theorem rotV_int_mem_of_stressed {S : Finset (Eu 2)} {α : ℝ} (hS : IsStressedSet S α)
    (hα1 : -1 < α) (hα2 : α < 1) {v : Eu 2} (hv : v ∈ S) (n : ℤ) :
    rotV (n * arccos (-α)) v ∈ S := by
  induction n using Int.induction_on with
  | zero => simpa [rotV_zero] using hv
  | succ n ih =>
    have := (rotV_mem_of_stressed hS hα1 hα2 ih).1
    rw [rotV_rotV] at this
    have e : (((n : ℤ) + 1 : ℤ) : ℝ) * arccos (-α) =
        arccos (-α) + (((n : ℤ) : ℤ) : ℝ) * arccos (-α) := by push_cast; ring
    rw [e]; exact this
  | pred n ih =>
    have := (rotV_mem_of_stressed hS hα1 hα2 ih).2
    rw [rotV_rotV] at this
    have e : ((-(n : ℤ) - 1 : ℤ) : ℝ) * arccos (-α) =
        -arccos (-α) + ((-(n : ℤ) : ℤ) : ℝ) * arccos (-α) := by push_cast; ring
    rw [e]; exact this

/-- Finiteness: the diameter is a rational multiple `2π M/p` of the full turn, in lowest terms. -/
theorem exists_rat_angle {S : Finset (Eu 2)} {α : ℝ} (hS : IsStressedSet S α)
    (hα1 : -1 < α) (hα2 : α < 1) {v : Eu 2} (hv : v ∈ S) :
    ∃ (M : ℤ) (p : ℕ), 0 < p ∧ IsCoprime M (p : ℤ) ∧ arccos (-α) = 2 * π * M / p := by
  set D := arccos (-α)
  have hunit : ‖v‖ = 1 := hS.2.1 v hv
  let f : ℕ → S := fun n => ⟨rotV (n * D) v, by
    simpa using rotV_int_mem_of_stressed hS hα1 hα2 hv n⟩
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have he' : rotV (i * D) v = rotV (j * D) v := congrArg Subtype.val he
  -- `rotV ((j - i) D) v = v`
  have hrot : rotV (((j : ℤ) - i : ℤ) * D) v = v := by
    have := congrArg (rotV (-(i * D))) he'
    rw [rotV_rotV, rotV_rotV, neg_add_cancel, rotV_zero] at this
    calc rotV (((j : ℤ) - i : ℤ) * D) v = rotV (-(i * D) + j * D) v := by
          congr 1; push_cast; ring
      _ = v := this.symm
  have hc : cos ((((j : ℤ) - i : ℤ) : ℝ) * D) = 1 := by
    have := inner_rotV ((((j : ℤ) - i : ℤ) : ℝ) * D) 0 v
    rw [hrot, rotV_zero, real_inner_self_eq_norm_sq, hunit, sub_zero] at this
    linarith
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).mp hc
  set n : ℤ := (j : ℤ) - i
  have hn : n ≠ 0 := by
    intro h; apply hij; simp only [n] at h; omega
  set q : ℚ := (m : ℚ) / n
  refine ⟨q.num, q.den, q.pos, ?_, ?_⟩
  · rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd] using q.reduced
  · have hq : (q : ℝ) = q.num / q.den := by
      rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
    have hq' : (q : ℝ) = m / n := by simp [q]
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have hD : D = 2 * π * q := by
      rw [hq']; field_simp; linarith
    rw [hD, hq]; ring

/-- **Lemma `lem:circle`, classification.** A positively stressed set on `S¹` at the pair bound
`-α`, `-1 < α < 1` (the stressed support of a stationary configuration of diameter
`arccos (-α) ∈ (0, π)`), is a rotated regular `p`-gon with `p` odd, `p ≥ 3`, and
`α = cos (π/p)`, i.e. diameter `u_p`. -/
theorem IsStressedSet.circle {S : Finset (Eu 2)} {α : ℝ} (hS : IsStressedSet S α)
    (hα1 : -1 < α) (hα2 : α < 1) :
    ∃ p : ℕ, Odd p ∧ 3 ≤ p ∧ α = cos (π / p) ∧
      ∃ g : OrthEu 2, isoDet 2 g = 1 ∧
        (S : Set (Eu 2)) = Set.range (fun i => g (poly p i)) := by
  obtain ⟨v, hv⟩ := hS.1
  have hunit := hS.2.1
  have hpair := hS.2.2.1
  have hv1 : ‖v‖ = 1 := hunit v hv
  set D := arccos (-α) with hDdef
  have hD0 : 0 < D := arccos_pos.mpr (by linarith)
  have hDπ : D < π := arccos_lt_pi.mpr (by linarith)
  have hcos : cos D = -α := cos_arccos (by linarith) (by linarith)
  obtain ⟨M, p, hp0, hcop, hDM⟩ := exists_rat_angle hS hα1 hα2 hv
  have : NeZero p := ⟨hp0.ne'⟩
  replace hDM : D = 2 * π * M / p := hDM
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
  obtain ⟨u, w, huw⟩ := hcop
  have huwR : (u : ℝ) * M + w * p = 1 := by exact_mod_cast huw
  -- the regular `p`-gon through `v` lies in `S`
  have hmem : ∀ k : ℤ, rotV (2 * π * k / p) v ∈ S := by
    intro k
    have e : 2 * π * k / p = ((k * u : ℤ) : ℝ) * D + ((k * w : ℤ) : ℝ) * (2 * π) := by
      rw [hDM]; push_cast; field_simp; linear_combination (-(k : ℝ)) * huwR
    rw [e, rotV_add_int_mul]; exact rotV_int_mem_of_stressed hS hα1 hα2 hv _
  -- `p` is odd: an even polygon contains `-v`
  have hodd : Odd p := by
    rcases Nat.even_or_odd p with ⟨t, ht⟩ | h
    · exfalso
      have e : 2 * π * ((t : ℤ) : ℝ) / p = π := by
        rw [ht]; push_cast
        have : (t : ℝ) ≠ 0 := by
          intro h0; have : t = 0 := by exact_mod_cast h0
          omega
        field_simp; ring
      have hneg := hmem t; rw [e, rotV_pi] at hneg
      have hne : v ≠ -v := by
        intro h
        have : v = 0 := by
          have h2 : (2 : ℝ) • v = 0 := by rw [two_smul]; nth_rewrite 2 [h]; simp
          exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
        rw [this, norm_zero] at hv1; exact zero_ne_one hv1
      have := hpair v hv (-v) hneg hne
      rw [inner_neg_right, real_inner_self_eq_norm_sq, hv1] at this; linarith
    · exact h
  -- `p ≠ 1`, since `0 < D < π`
  have hp3 : 3 ≤ p := by
    obtain ⟨t, rfl⟩ := hodd
    rcases t with _ | t
    · exfalso
      simp only [mul_zero, zero_add, Nat.cast_one, div_one] at hDM
      have h1 : (0 : ℝ) < M := by nlinarith [pi_pos]
      have h2 : (M : ℝ) < 1 := by nlinarith [pi_pos]
      have h1' : (0 : ℤ) < M := by exact_mod_cast h1
      have h2' : M < 1 := by exact_mod_cast h2
      omega
    · omega
  -- the polygon as an isometric image of `poly p`
  set G : Fin p → Eu 2 := fun i => rotV (2 * π * ((i.val : ℤ) : ℝ) / p) v
  have hGmem : ∀ i, G i ∈ S := fun i => hmem i.val
  have hG : ∀ i j, ⟪poly p i, poly p j⟫ = ⟪G i, G j⟫ := by
    intro i j
    simp only [G, poly]
    rw [inner_polyZ, inner_rotV, hv1, one_pow, mul_one]; congr 1; ring
  obtain ⟨g, hg⟩ := TauCeti.exists_linearIsometryEquiv_of_inner_eq hG
  have hGu : ∀ i, ‖G i‖ = 1 := fun i => norm_rotV hv1 _
  -- `α = cos (π/p)`
  have hα : α = cos (π / p) := by
    apply le_antisymm
    · have := neg_cos_le_cos p hodd M
      rw [← hDM, hcos] at this; linarith
    · obtain ⟨j, hj, hjt⟩ := poly_allTight hodd (by omega) (0 : Fin p)
      have hne : G 0 ≠ G j := by
        intro h; rw [← hg, ← hg] at h
        exact hj (poly_injective hp0 (g.injective h)).symm
      have := hpair _ (hGmem 0) _ (hGmem j) hne
      rw [← hg, ← hg, LinearIsometryEquiv.inner_map_map, hjt] at this; linarith
  -- `S` is a single polygon, by rigidity
  have hS' : (S : Set (Eu 2)) = Set.range (fun i => g (poly p i)) := by
    ext y; constructor
    · intro hy
      have hcomp : ∀ i, -cos (π / p) ≤ ⟪g.symm y, poly p i⟫ := by
        intro i
        rw [← LinearIsometryEquiv.inner_map_map g, g.apply_symm_apply, hg]
        by_cases h : y = G i
        · rw [h, real_inner_self_eq_norm_sq, hGu, one_pow]
          linarith [cos_le_one (π / p), neg_one_le_cos (π / p)]
        · rw [← hα]; exact hpair y hy (G i) (hGmem i) h
      obtain ⟨i, hi⟩ := poly_rigid hodd (by omega) (g.symm y)
        (by rw [LinearIsometryEquiv.norm_map, hunit y hy]) hcomp
      exact ⟨i, by simp only; rw [← hi, g.apply_symm_apply]⟩
    · rintro ⟨i, rfl⟩; simp only [Finset.mem_coe]; rw [hg]; exact hGmem i
  -- choose a rotation
  obtain ⟨F, hF, hFdet⟩ := exists_polySymm_det_neg hodd hp3
  obtain ⟨g', hg'det, hg'⟩ := exists_rotation_copy hF hFdet g
  exact ⟨p, hodd, hp3, hα, g', hg'det, by rw [hS', hg']⟩

theorem cos_mem_Ioo {D : ℝ} (hD0 : 0 < D) (hDπ : D < π) : -1 < cos D ∧ cos D < 1 := by
  constructor
  · have := cos_lt_cos_of_nonneg_of_le_pi hD0.le le_rfl hDπ
    rwa [cos_pi] at this
  · have := cos_lt_cos_of_nonneg_of_le_pi le_rfl hDπ.le hD0
    rwa [cos_zero] at this

/-- **Lemma `lem:circle`** for stationary configurations: the stressed support of a stationary
configuration on `S¹` of diameter `D ∈ (0, π)` is the image of the regular `p`-gon under a
rotation, with `p` odd, `p ≥ 3`, and `D = u_p = π(1 - 1/p)`. -/
theorem stressedSupport_circle {ι : Type*} [Fintype ι] (x : ι → Eu 2) (hx : IsUnit x) {D : ℝ}
    (hD0 : 0 < D) (hDπ : D < π) (hb : PairBound x (-cos D)) {w : ι → ι → ℝ}
    (hw : IsStress x (-cos D) w) (hw0 : w ≠ 0) :
    ∃ p : ℕ, Odd p ∧ 3 ≤ p ∧ D = π * (1 - 1 / p) ∧
      ∃ g : OrthEu 2, isoDet 2 g = 1 ∧
        (stressedSupport x w : Set (Eu 2)) = Set.range (fun i => g (poly p i)) := by
  obtain ⟨h1, h2⟩ := cos_mem_Ioo hD0 hDπ
  have hS := isStressedSet_stressedSupport x hx (α := -cos D) (by linarith) hb hw hw0
  obtain ⟨p, hodd, hp3, hα, g, hg, hrange⟩ := hS.circle (by linarith) (by linarith)
  refine ⟨p, hodd, hp3, ?_, g, hg, hrange⟩
  have hpR : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hcos : cos D = cos (π - π / p) := by rw [cos_pi_sub]; linarith
  have h0 : 0 ≤ π / p := by positivity
  have h1' : π / p ≤ π := div_le_self pi_pos.le (by exact_mod_cast (by omega : 1 ≤ p))
  have := injOn_cos ⟨hD0.le, hDπ.le⟩ ⟨by linarith, by linarith⟩ hcos
  rw [this]; ring

/-- **The stationary diameters of the circle** are exactly the diameters `u_p = π(1 - 1/p)` of
the regular odd polygons, `p ≥ 3` (Lemma `lem:circle`; the case `n = 1` of (MW3)). -/
theorem stationaryDiam_one_iff {D : ℝ} :
    StationaryDiam 1 D ↔ ∃ p : ℕ, Odd p ∧ 3 ≤ p ∧ D = π * (1 - 1 / p) := by
  constructor
  · rintro ⟨hD0, hDπ, ι, _, x, hx, hb, w, hw, hw0⟩
    obtain ⟨p, hodd, hp3, hD, -⟩ := stressedSupport_circle x hx hD0 hDπ hb hw hw0
    exact ⟨p, hodd, hp3, hD⟩
  · rintro ⟨p, hodd, hp3, rfl⟩
    have hpR : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    have h1 : π / p < π := div_lt_self pi_pos (by exact_mod_cast (by omega : 1 < p))
    have h0 : 0 < π / p := by positivity
    have e : π * (1 - 1 / (p : ℝ)) = π - π / p := by ring
    refine ⟨by rw [e]; linarith, by rw [e]; linarith, ?_⟩
    rw [e, cos_pi_sub, neg_neg]
    obtain ⟨w, hw, hdeg⟩ := poly_posStressed hodd (by omega)
    have : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
    exact ⟨Fin p, inferInstance, poly p, poly_unit, poly_pairBound hodd, w, hw,
      posStressed_ne_zero hdeg⟩

/-- **Lemma `lem:circle`** (both assertions): the stressed support of a stationary configuration
on `S¹` of diameter `D < π` is a regular `p`-gon, `p` odd, with `D = u_p`; and a point
compatible with a regular `p`-gon at the closed bound `u_p` is one of its vertices. -/
theorem lem_circle :
    (∀ {ι : Type} [Fintype ι] (x : ι → Eu 2), IsUnit x → ∀ {D : ℝ}, 0 < D → D < π →
      PairBound x (-cos D) → ∀ {w : ι → ι → ℝ}, IsStress x (-cos D) w → w ≠ 0 →
        ∃ p : ℕ, Odd p ∧ 3 ≤ p ∧ D = π * (1 - 1 / p) ∧
          ∃ g : OrthEu 2, isoDet 2 g = 1 ∧
            (stressedSupport x w : Set (Eu 2)) = Set.range (fun i => g (poly p i))) ∧
    (∀ p : ℕ, Odd p → 3 ≤ p → Rigid (poly p) (cos (π / p))) :=
  ⟨fun x hx _ hD0 hDπ hb _ hw hw0 => stressedSupport_circle x hx hD0 hDπ hb hw hw0,
    fun _ hp hp3 => poly_rigid hp (by omega)⟩

end SphericalRips
