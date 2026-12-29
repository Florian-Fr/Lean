module

public import TopComb.PolynomialPlanks.Segments
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Zones that cover the sphere: the case of equality

A zone of width `2δ` on the unit sphere of a Euclidean space is the set of points at angular
distance at most `δ` from a great sphere, the section by the hyperplane orthogonal to a nonzero
vector `v`. Zones that cover the sphere have total width at least `π`
(`pi_le_sum_width_of_sphere_subset_zones`). Here we treat the case of equality in this theorem of
Z. Jiang, A. Polyanskii, *Proof of László Fejes Tóth's zone conjecture*, Geom. Funct. Anal. 27
(2017), 1367–1377, arXiv:1703.10550: zones of positive widths cover the sphere with total width `π`
if and only if the normal lines lie in one plane, and in the cyclic order of this plane neighbouring
lines enclose the angle `δ + δ'`, where `2δ` and `2δ'` are the widths of their zones.

As in the paper, several zones are replaced by one zone. If caps of radii `δ i` around the normal
vectors lie in a cap of radius `ρ`, then the zones lie in a zone of width `2ρ`. So `ρ` is at least
`∑ δ i` if the total width is `π` (`sum_le_of_forall_angle_add_le`). This has three consequences.

* Two normal lines enclose an angle of at least `δ + δ'`.
* There are two normal lines with the angle `δ + δ'` (`exists_angle_eq_add`). This uses signs for
  which the sum of the vectors `± sin (δ i) • v i` has the largest norm.
* If such a pair is replaced by one zone, and a third normal line has the smallest possible angle to
  the line of this zone, then the three lines are coplanar (`mem_span_of_angle_eq`).

By induction all normal lines are coplanar. The lines are then ordered by their angle, and the sum
of the inequalities for neighbouring lines is an equality.

## Main results

* `sphere_subset_zones_and_sum_width_eq_pi_iff`: the case of equality
-/

@[expose] public section

open Module InnerProductGeometry
open scoped RealInnerProductSpace

namespace TopComb.PolynomialPlanks

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ### Angles -/

/-- If the angles from `a` to `b` and from `b` to `c` add up to the angle from `a` to `c`, then the
three unit vectors are linearly dependent, with explicit coefficients. -/
theorem sin_angle_smul_eq_of_angle_add_eq {a b c : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (h : angle a b + angle b c = angle a c) :
    Real.sin (angle a c) • b = Real.sin (angle b c) • a + Real.sin (angle a b) • c := by
  have h1 : ⟪a, b⟫ = Real.cos (angle a b) := by rw [cos_angle, ha, hb]; simp
  have h2 : ⟪b, c⟫ = Real.cos (angle b c) := by rw [cos_angle, hb, hc]; simp
  have h3 : ⟪a, c⟫ = Real.cos (angle a b + angle b c) := by rw [h, cos_angle, ha, hc]; simp
  rw [← h]
  generalize angle a b = α at *
  generalize angle b c = β at *
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, real_inner_self_eq_norm_sq, ha, hb, hc, real_inner_comm a b,
    real_inner_comm b c, real_inner_comm a c, h1, h2, h3, Real.sin_add, Real.cos_add,
    RCLike.conj_to_real]
  have h4 := Real.sin_sq_add_cos_sq α
  have h5 := Real.sin_sq_add_cos_sq β
  generalize Real.sin α = s at *
  generalize Real.cos α = p at *
  generalize Real.sin β = t at *
  generalize Real.cos β = q at *
  have h6 : p ^ 2 = 1 - s ^ 2 := by linarith
  have h7 : q ^ 2 = 1 - t ^ 2 := by linarith
  ring_nf
  simp only [h6, h7]
  ring

theorem mem_span_pair_of_angle_add_eq {a b c : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (h : angle a b + angle b c = angle a c) (h0 : 0 < angle a c) (hπ : angle a c < Real.pi) :
    b ∈ Submodule.span ℝ {a, c} := by
  have h1 := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  have h2 := sin_angle_smul_eq_of_angle_add_eq ha hb hc h
  rw [← Submodule.smul_mem_iff _ h1.ne', h2]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

theorem mem_span_pair_of_angle_add_eq' {a b c : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (h : angle a b + angle b c = angle a c) (h0 : 0 < angle a b) (hπ : angle a b < Real.pi) :
    c ∈ Submodule.span ℝ {a, b} := by
  have h1 := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  have h2 := sin_angle_smul_eq_of_angle_add_eq ha hb hc h
  rw [← Submodule.smul_mem_iff _ h1.ne', ← sub_eq_iff_eq_add'.2 h2]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- The unit vector with the angle `φ` in the plane spanned by the orthonormal vectors `a, b`. -/
noncomputable def planeVector (a b : V) (φ : ℝ) : V := Real.cos φ • a + Real.sin φ • b

theorem inner_planeVector {a b : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0) (φ ψ : ℝ) :
    ⟪planeVector a b φ, planeVector a b ψ⟫ = Real.cos (φ - ψ) := by
  simp only [planeVector, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq, ha, hb, hab, real_inner_comm a b, RCLike.conj_to_real,
    Real.cos_sub]
  ring

theorem norm_planeVector {a b : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0) (φ : ℝ) :
    ‖planeVector a b φ‖ = 1 := by
  have h := inner_planeVector ha hb hab φ φ
  rw [real_inner_self_eq_norm_sq, sub_self, Real.cos_zero] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

/-- The angle between two vectors of the plane is the difference of their angles. -/
theorem angle_planeVector {a b : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0) {φ ψ : ℝ}
    (h : |φ - ψ| ≤ Real.pi) : angle (planeVector a b φ) (planeVector a b ψ) = |φ - ψ| := by
  rw [angle, inner_planeVector ha hb hab, norm_planeVector ha hb hab, norm_planeVector ha hb hab,
    mul_one, div_one, ← Real.cos_abs, Real.arccos_cos (abs_nonneg _) h]

/-- Every unit vector of the plane is up to sign the vector of an angle in `[0, π)`. -/
theorem exists_eq_planeVector_or_eq_neg {a b v : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : ⟪a, b⟫ = 0) (hv : ‖v‖ = 1) (hvs : v ∈ Submodule.span ℝ {a, b}) :
    ∃ φ, 0 ≤ φ ∧ φ < Real.pi ∧ (v = planeVector a b φ ∨ v = -planeVector a b φ) := by
  obtain ⟨x, y, rfl⟩ := Submodule.mem_span_pair.1 hvs
  have h1 : x ^ 2 + y ^ 2 = 1 := by
    have h2 : ⟪x • a + y • b, x • a + y • b⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, hv, one_pow]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, ha, hb, hab, real_inner_comm a b, RCLike.conj_to_real] at h2
    linarith
  -- the case of a positive second coordinate
  have key : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 → 0 < y → ∃ φ, 0 ≤ φ ∧ φ < Real.pi ∧
      x • a + y • b = planeVector a b φ := by
    intro x y h hy
    have hx : -1 < x ∧ x < 1 := ⟨by nlinarith, by nlinarith⟩
    refine ⟨Real.arccos x, Real.arccos_nonneg _, ?_, ?_⟩
    · refine lt_of_le_of_ne (Real.arccos_le_pi x) fun h => ?_
      exact hx.1.not_ge (Real.arccos_eq_pi.1 h)
    · rw [planeVector, Real.cos_arccos hx.1.le hx.2.le, Real.sin_arccos,
        show 1 - x ^ 2 = y ^ 2 by linarith, Real.sqrt_sq hy.le]
  rcases lt_trichotomy y 0 with hy | hy | hy
  · obtain ⟨φ, h0, hπ, h⟩ := key (-x) (-y) (by linarith) (by linarith)
    exact ⟨φ, h0, hπ, Or.inr (by rw [← h]; module)⟩
  · refine ⟨0, le_rfl, Real.pi_pos, ?_⟩
    have h2 : x = 1 ∨ x = -1 := by
      refine sq_eq_one_iff.1 ?_
      rw [hy] at h1
      linarith
    rcases h2 with rfl | rfl <;> simp [planeVector, hy]
  · obtain ⟨φ, h0, hπ, h⟩ := key x y h1 hy
    exact ⟨φ, h0, hπ, Or.inl h⟩

/-! ### Replacing several zones by one -/

/-- Zones of total width `π` with unit normal vectors `v k`, for `k` in the finite set `s`, that
cover the unit sphere. The points of the zones are described by their angle to the normal vector. -/
structure IsTightCover {κ : Type*} (s : Finset κ) (v : κ → V) (δ : κ → ℝ) : Prop where
  norm_eq : ∀ k ∈ s, ‖v k‖ = 1
  pos : ∀ k ∈ s, 0 < δ k
  cover : ∀ x : V, ‖x‖ = 1 → ∃ k ∈ s, |angle (v k) x - Real.pi / 2| ≤ δ k
  sum_eq : ∑ k ∈ s, δ k = Real.pi / 2

namespace IsTightCover

variable {κ : Type*} {s : Finset κ} {v : κ → V} {δ : κ → ℝ}

theorem ne_zero (h : IsTightCover s v δ) {k : κ} (hk : k ∈ s) : v k ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [h.norm_eq k hk]; exact one_ne_zero)

/-- A cap that contains, up to signs, the caps of radii `δ i` around `v i` for `i ∈ I` has radius at
least `∑ i ∈ I, δ i`. -/
theorem sum_le_of_forall_angle_add_le [DecidableEq κ] (hV : 2 ≤ finrank ℝ V)
    (h : IsTightCover s v δ) {I : Finset κ} (hI : I ⊆ s) {w : V} (hw : w ≠ 0) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hwI : ∀ i ∈ I, angle w (v i) + δ i ≤ ρ ∨ angle w (-v i) + δ i ≤ ρ) :
    ∑ i ∈ I, δ i ≤ ρ := by
  have h1 := pi_le_sum_width_of_forall_abs_angle_sub_le hV
    (fun o : Option ↥(s \ I) => o.elim w fun k => v k)
    (by
      rintro (_ | k)
      · exact hw
      · exact h.ne_zero (Finset.mem_sdiff.1 k.2).1)
    (fun _ => Real.pi / 2) (fun o => o.elim ρ fun k => δ k)
    (by
      rintro (_ | k)
      · exact hρ
      · exact (h.pos k (Finset.mem_sdiff.1 k.2).1).le)
    (by
      intro x hx
      obtain ⟨k, hk, hkx⟩ := h.cover x hx
      by_cases hkI : k ∈ I
      · refine ⟨none, ?_⟩
        change |angle w x - Real.pi / 2| ≤ ρ
        rcases hwI k hkI with h2 | h2
        · have h3 := abs_angle_sub_angle_le x w (v k)
          rw [angle_comm x w, angle_comm x (v k)] at h3
          rw [abs_le] at *
          constructor <;> linarith
        · have h3 := abs_angle_sub_angle_le x w (-v k)
          rw [angle_comm x w, angle_comm x (-v k), angle_neg_left] at h3
          rw [abs_le] at *
          constructor <;> linarith
      · exact ⟨some ⟨k, Finset.mem_sdiff.2 ⟨hk, hkI⟩⟩, hkx⟩)
  rw [← Finset.mul_sum, Fintype.sum_option] at h1
  change Real.pi ≤ 2 * (ρ + ∑ k : ↥(s \ I), δ k) at h1
  rw [Finset.sum_coe_sort (s \ I) δ] at h1
  have h2 := Finset.sum_sdiff hI (f := δ)
  rw [h.sum_eq] at h2
  linarith

/-- Two normal lines enclose an angle of at least the sum of the half-widths. -/
theorem add_le_angle (hV : 2 ≤ finrank ℝ V) (h : IsTightCover s v δ) {i j : κ} (hi : i ∈ s)
    (hj : j ∈ s) (hij : i ≠ j) {x : V} (hx : x = v j ∨ x = -v j) :
    δ i + δ j ≤ angle (v i) x := by
  classical
  by_contra! hlt
  have hi0 := h.pos i hi
  have hj0 := h.pos j hj
  have hxn : ‖x‖ = 1 := by rcases hx with rfl | rfl <;> simp [h.norm_eq j hj]
  set θ := angle (v i) x with hθ
  have hθ0 : 0 ≤ θ := angle_nonneg _ _
  set t := θ * (δ j / (δ i + δ j)) with ht
  have ht0 : 0 ≤ t := by positivity
  have h1 : δ j / (δ i + δ j) * (δ i + δ j) = δ j := div_mul_cancel₀ _ (by positivity)
  have hq : 0 < δ j / (δ i + δ j) := by positivity
  have hq1 : δ j / (δ i + δ j) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have htj : t < δ j := by nlinarith
  have hti : θ - t < δ i := by nlinarith
  have htθ : t ≤ θ := by nlinarith
  obtain ⟨w, hw, hw1, hw2⟩ := exists_angle_eq_and_angle_eq_abs_sub hV (h.ne_zero hi) hxn ht0
    (htθ.trans (angle_le_pi _ _))
  rw [← hθ, abs_of_nonneg (sub_nonneg.2 htθ)] at hw2
  have h2 := h.sum_le_of_forall_angle_add_le hV (I := {i, j}) (w := w)
    (ρ := max (t + δ i) (θ - t + δ j))
    (Finset.insert_subset hi (Finset.singleton_subset_iff.2 hj))
    (norm_ne_zero_iff.1 (by rw [hw]; exact one_ne_zero)) (le_max_of_le_left (by positivity)) (by
      intro k hk
      rw [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact Or.inl (by rw [angle_comm, hw1]; exact le_max_left _ _)
      · rcases hx with rfl | rfl
        · exact Or.inl (by rw [angle_comm, hw2]; exact le_max_right _ _)
        · exact Or.inr (by rw [angle_comm, hw2]; exact le_max_right _ _))
  rw [Finset.sum_pair hij] at h2
  rcases le_max_iff.1 h2 with h3 | h3 <;> linarith

/-- There are two normal lines that enclose exactly the sum of the half-widths. -/
theorem exists_angle_eq_add (hV : 2 ≤ finrank ℝ V) (h : IsTightCover s v δ) (hs : 2 ≤ s.card) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ∃ x : V, (x = v j ∨ x = -v j) ∧ angle (v i) x = δ i + δ j := by
  classical
  by_contra! hne
  have hlt : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x : V, (x = v j ∨ x = -v j) →
      δ i + δ j < angle (v i) x := fun i hi j hj hij x hx =>
    lt_of_le_of_ne (h.add_le_angle hV hi hj hij hx) (hne i hi j hj hij x hx).symm
  have hδπ : ∀ I ⊆ s, ∑ i ∈ I, δ i ≤ Real.pi / 2 := fun I hI => by
    rw [← h.sum_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hI fun k hk _ => (h.pos k hk).le
  have hδ1 : ∀ k ∈ s, δ k ≤ Real.pi / 2 := fun k hk => by
    simpa using hδπ {k} (Finset.singleton_subset_iff.2 hk)
  have hsin : ∀ k ∈ s, 0 < Real.sin (δ k) := fun k hk =>
    Real.sin_pos_of_pos_of_lt_pi (h.pos k hk) (by linarith [hδ1 k hk, Real.pi_pos])
  -- signs for which the sum has the largest norm
  obtain ⟨ε, hε⟩ := Finite.exists_max fun ε : s → ℤˣ =>
    ‖∑ k : s, Real.sin (δ k) • ((ε k : ℤ) : ℝ) • v k‖
  set u : κ → V := fun k => if hk : k ∈ s then ((ε ⟨k, hk⟩ : ℤ) : ℝ) • v k else 0 with hu
  have huk : ∀ k ∈ s, u k = v k ∨ u k = -v k := by
    intro k hk
    simp only [hu, hk, dite_true]
    rcases Int.units_eq_one_or (ε ⟨k, hk⟩) with h1 | h1 <;> simp [h1]
  have hun : ∀ k ∈ s, ‖u k‖ = 1 := by
    intro k hk
    rcases huk k hk with h1 | h1 <;> rw [h1] <;> simp [h.norm_eq k hk]
  set W : Finset κ → V := fun I => ∑ k ∈ I, Real.sin (δ k) • u k with hW
  have hWs : W s = ∑ k : s, Real.sin (δ k) • ((ε k : ℤ) : ℝ) • v k := by
    simp only [hW]
    rw [← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hu, k.2, dite_true]
  have hinner : ∀ k ∈ s, Real.sin (δ k) ≤ ⟪W s, u k⟫ := by
    intro k hk
    have h1 := hε (Function.update ε ⟨k, hk⟩ (-ε ⟨k, hk⟩))
    have h2 : ∑ l : s, Real.sin (δ l) •
        ((Function.update ε ⟨k, hk⟩ (-ε ⟨k, hk⟩) l : ℤ) : ℝ) • v l =
        W s - (2 * Real.sin (δ k)) • u k := by
      rw [hWs, eq_sub_iff_add_eq, eq_comm, ← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib,
        Finset.sum_eq_single ⟨k, hk⟩]
      · simp only [hu, hk, dite_true, Function.update_self]
        push_cast
        module
      · intro l _ hl
        rw [Function.update_of_ne hl, sub_self]
      · simp
    rw [h2, ← hWs] at h1
    have h3 : ‖W s - (2 * Real.sin (δ k)) • u k‖ ^ 2 ≤ ‖W s‖ ^ 2 := by gcongr
    rw [norm_sub_sq_real, norm_smul, hun k hk, inner_smul_right, mul_one, Real.norm_eq_abs,
      sq_abs] at h3
    have h4 := hsin k hk
    nlinarith
  -- partial sums have a smaller norm than in the case of equality
  have hpart : ∀ n, ∀ I ⊆ s, I.card = n + 2 → ‖W I‖ < Real.sin (∑ i ∈ I, δ i) := by
    intro n
    induction n with
    | zero =>
      intro I hI hc
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 hc
      have hi : i ∈ s := hI (by simp)
      have hj : j ∈ s := hI (by simp)
      have h1 : δ i + δ j < angle (u i) (u j) := by
        rcases huk i hi with h1 | h1 <;> rcases huk j hj with h2 | h2 <;> rw [h1, h2]
        · exact hlt i hi j hj hij _ (Or.inl rfl)
        · exact hlt i hi j hj hij _ (Or.inr rfl)
        · have := hlt i hi j hj hij _ (Or.inr rfl)
          rwa [← angle_neg_neg, neg_neg] at this
        · rw [angle_neg_neg]
          exact hlt i hi j hj hij _ (Or.inl rfl)
      have h2 : ⟪u i, u j⟫ < Real.cos (δ i + δ j) := by
        have := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [h.pos i hi, h.pos j hj])
          (angle_le_pi (u i) (u j)) h1
        rwa [cos_angle, hun i hi, hun j hj, mul_one, div_one] at this
      have h3 : 0 ≤ Real.sin (δ i + δ j) := by
        have := hδπ _ hI
        rw [Finset.sum_pair hij] at this
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [h.pos i hi, h.pos j hj])
          (by linarith [Real.pi_pos])
      simp only [hW]
      rw [Finset.sum_pair hij, Finset.sum_pair hij]
      refine lt_of_pow_lt_pow_left₀ 2 h3 ?_
      rw [norm_add_sq_real, norm_smul, norm_smul, hun i hi, hun j hj, inner_smul_left,
        inner_smul_right, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        RCLike.conj_to_real]
      have h4 := mul_lt_mul_of_pos_left h2 (mul_pos (hsin i hi) (hsin j hj))
      have h5 : Real.sin (δ i) ^ 2 + 2 * (Real.sin (δ i) * Real.sin (δ j) * Real.cos (δ i + δ j)) +
          Real.sin (δ j) ^ 2 = Real.sin (δ i + δ j) ^ 2 := by
        rw [Real.cos_add, Real.sin_add]
        have h6 := Real.sin_sq_add_cos_sq (δ i)
        have h7 := Real.sin_sq_add_cos_sq (δ j)
        linear_combination (-Real.sin (δ i) ^ 2) * h7 - Real.sin (δ j) ^ 2 * h6
      linarith
    | succ n ih =>
      intro I hI hc
      by_contra! hle
      have hIne : I.Nonempty := Finset.card_pos.1 (by omega)
      have hI0 : 0 < ∑ i ∈ I, δ i := Finset.sum_pos (fun i hi => h.pos i (hI hi)) hIne
      have hW0 : 0 < ‖W I‖ := lt_of_lt_of_le
        (Real.sin_pos_of_pos_of_lt_pi hI0 (by linarith [hδπ I hI, Real.pi_pos])) hle
      have hang : ∀ i ∈ I, angle (W I) (u i) + δ i < ∑ i ∈ I, δ i := by
        intro i hi
        have hi' := hI hi
        have h1 := ih (I.erase i) ((Finset.erase_subset _ _).trans hI)
          (by rw [Finset.card_erase_of_mem hi]; omega)
        have h2 : W (I.erase i) = W I - Real.sin (δ i) • u i :=
          eq_sub_of_add_eq (Finset.sum_erase_add I (fun k => Real.sin (δ k) • u k) hi)
        have h3 : ∑ k ∈ I, δ k = ∑ k ∈ I.erase i, δ k + δ i :=
          (Finset.sum_erase_add I δ hi).symm
        rw [h2] at h1
        rw [h3] at hle ⊢
        have hI1 := hδπ I hI
        rw [h3] at hI1
        have hβ0 : 0 ≤ ∑ k ∈ I.erase i, δ k := Finset.sum_nonneg fun k hk =>
          (h.pos k (hI (Finset.mem_of_mem_erase hk))).le
        generalize ∑ k ∈ I.erase i, δ k = β at *
        by_contra! h4
        have h5 : Real.cos (angle (W I) (u i)) ≤ Real.cos β :=
          Real.cos_le_cos_of_nonneg_of_le_pi hβ0 (angle_le_pi _ _) (by linarith)
        rw [cos_angle, hun i hi', mul_one, div_le_iff₀ hW0] at h5
        have h6 : ‖W I - Real.sin (δ i) • u i‖ ^ 2 < Real.sin β ^ 2 := by gcongr
        rw [norm_sub_sq_real, norm_smul, hun i hi', inner_smul_right, mul_one, Real.norm_eq_abs,
          sq_abs] at h6
        rw [Real.sin_add] at hle
        have h7 := hsin i hi'
        have h8 : 0 ≤ Real.cos (δ i) := Real.cos_nonneg_of_mem_Icc
          ⟨by linarith [h.pos i hi', Real.pi_pos], hδ1 i hi'⟩
        have h9 : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi hβ0
          (by linarith [h.pos i hi', Real.pi_pos])
        have h10 : (Real.sin β * Real.cos (δ i)) ^ 2 ≤ (‖W I‖ - Real.cos β * Real.sin (δ i)) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg h9 h8) (by linarith) 2
        have h11 := Real.sin_sq_add_cos_sq (δ i)
        have h12 := Real.sin_sq_add_cos_sq β
        have h13 := mul_le_mul_of_nonneg_left h5 h7.le
        nlinarith
      obtain ⟨i, hi, himax⟩ := I.exists_max_image (fun i => angle (W I) (u i) + δ i) hIne
      have h1 := h.sum_le_of_forall_angle_add_le hV hI (norm_pos_iff.1 hW0)
        (ρ := angle (W I) (u i) + δ i) (add_nonneg (angle_nonneg _ _) (h.pos i (hI hi)).le) (by
          intro k hk
          rcases huk k (hI hk) with h1 | h1
          · exact Or.inl (h1 ▸ himax k hk)
          · exact Or.inr (h1 ▸ himax k hk))
      exact (hang i hi).not_ge h1
  -- so the direction of the longest sum is not covered
  have h1 := hpart (s.card - 2) s subset_rfl (by omega)
  rw [h.sum_eq, Real.sin_pi_div_two] at h1
  obtain ⟨k₀, hk₀⟩ : s.Nonempty := Finset.card_pos.1 (by omega)
  have hW0 : 0 < ‖W s‖ := by
    refine norm_pos_iff.2 fun h0 => ?_
    have := hinner k₀ hk₀
    rw [h0, inner_zero_left] at this
    exact (hsin k₀ hk₀).not_ge this
  obtain ⟨k, hk, hkx⟩ := h.cover (‖W s‖⁻¹ • W s)
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hW0.ne'])
  rw [angle_smul_right_of_pos _ _ (inv_pos.2 hW0)] at hkx
  have h2 : |Real.pi / 2 - angle (u k) (W s)| ≤ δ k := by
    rcases huk k hk with h3 | h3 <;> rw [h3]
    · rwa [abs_sub_comm]
    · rw [angle_neg_left]
      convert hkx using 2
      ring
  have h3 : Real.cos (angle (u k) (W s)) ≤ Real.sin (δ k) := by
    rw [← Real.sin_pi_div_two_sub]
    have h4 := abs_le.1 h2
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [angle_le_pi (u k) (W s)])
      (hδ1 k hk) h4.2
  rw [cos_angle, hun k hk, one_mul, real_inner_comm, div_le_iff₀ hW0] at h3
  nlinarith [hinner k hk, hsin k hk]

/-- Suppose that the normal lines of the zones `i` and `j` enclose the angle `δ i + δ j`, and that
`w` is the centre of the cap of radius `δ i + δ j` that contains both caps. If the normal line of a
third zone `k` encloses the angle `δ i + δ j + δ k` with `w`, then the three normal lines are
coplanar. -/
theorem mem_span_of_angle_eq (hV : 2 ≤ finrank ℝ V) (h : IsTightCover s v δ) {i j k : κ}
    (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {x y w : V}
    (hx : x = v j ∨ x = -v j) (hy : y = v k ∨ y = -v k) (hw : ‖w‖ = 1)
    (hix : angle (v i) x = δ i + δ j) (hiw : angle (v i) w = δ j) (hwx : angle w x = δ i)
    (hwy : angle w y = δ i + δ j + δ k) :
    v i ∈ Submodule.span ℝ {w, y} ∧ x ∈ Submodule.span ℝ {w, y} := by
  classical
  have hi0 := h.pos i hi
  have hj0 := h.pos j hj
  have hk0 := h.pos k hk
  have hπ := Real.pi_pos
  have hin := h.norm_eq i hi
  have hxn : ‖x‖ = 1 := by rcases hx with rfl | rfl <;> simp [h.norm_eq j hj]
  have hyn : ‖y‖ = 1 := by rcases hy with rfl | rfl <;> simp [h.norm_eq k hk]
  have hsub : ({i, j, k} : Finset κ) ⊆ s := by
    simp [Finset.insert_subset_iff, hi, hj, hk]
  have hsum : ∑ l ∈ ({i, j, k} : Finset κ), δ l = δ i + (δ j + δ k) := by
    rw [Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk]
  have htot : δ i + (δ j + δ k) ≤ Real.pi / 2 := by
    rw [← hsum, ← h.sum_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun l hl _ => (h.pos l hl).le
  have hmem : ∀ {A : Submodule ℝ V} {a b c : V}, a ∈ A → b ∈ A → c ∈ Submodule.span ℝ {a, b} →
      c ∈ A := fun ha hb hc =>
    Submodule.span_le.2 (Set.insert_subset ha (Set.singleton_subset_iff.2 hb)) hc
  set A := Submodule.span ℝ {w, y} with hA
  have hwA : w ∈ A := Submodule.subset_span (by simp)
  have hyA : y ∈ A := Submodule.subset_span (by simp)
  have hixA : v i ∈ A ↔ x ∈ A := by
    constructor
    · intro h1
      exact hmem h1 hwA (mem_span_pair_of_angle_add_eq' hin hw hxn (by linarith)
        (by linarith) (by linarith))
    · intro h1
      refine hmem h1 hwA (mem_span_pair_of_angle_add_eq' hxn hw hin ?_ ?_ ?_) <;>
        rw [angle_comm x w] <;> try rw [angle_comm w (v i), angle_comm x (v i)]
      all_goals linarith
  by_contra hcon
  have hiA : v i ∉ A := fun h1 => hcon ⟨h1, hixA.1 h1⟩
  have hxA : x ∉ A := fun h1 => hcon ⟨hixA.2 h1, h1⟩
  -- the centre of a cap that contains the three caps
  obtain ⟨z, hz, hz1, hz2⟩ := exists_angle_eq_and_angle_eq_abs_sub hV
    (norm_ne_zero_iff.1 (by rw [hw]; exact one_ne_zero)) hyn hk0.le (by linarith)
  rw [hwy, add_sub_cancel_right, abs_of_pos (by positivity)] at hz2
  have hzA : z ∈ A := by
    refine mem_span_pair_of_angle_add_eq hw hz hyn ?_ ?_ ?_
    · rw [angle_comm z y]; linarith
    · linarith
    · linarith
  have hstrict : ∀ {a : V} {β : ℝ}, ‖a‖ = 1 → a ∉ A → angle w a = β → β + δ k ≤ Real.pi / 2 →
      angle z a < δ k + β := by
    intro a β ha haA hwa hβ
    have h1 := angle_le_angle_add_angle z w a
    rw [angle_comm z w, hz1, hwa] at h1
    refine lt_of_le_of_ne h1 fun h2 => haA ?_
    refine hmem hzA hwA (mem_span_pair_of_angle_add_eq' hz hw ha ?_ ?_ ?_) <;>
      rw [angle_comm z w] <;> linarith
  have hs1 := hstrict (β := δ j) hin hiA (by rw [angle_comm]; exact hiw) (by linarith)
  have hs2 := hstrict hxn hxA hwx (by linarith)
  -- move the centre towards the third normal vector
  obtain ⟨η, hη0, hη1, hη2, hη3⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ δ i + δ j ∧
      angle z (v i) + η < δ k + δ j ∧ angle z x + η < δ k + δ i := by
    refine ⟨min (δ i + δ j) (min ((δ k + δ j - angle z (v i)) / 2)
      ((δ k + δ i - angle z x) / 2)), ?_, min_le_left _ _, ?_, ?_⟩
    · exact lt_min (by linarith) (lt_min (by linarith) (by linarith))
    · have := (min_le_right (δ i + δ j) _).trans
        (min_le_left ((δ k + δ j - angle z (v i)) / 2) ((δ k + δ i - angle z x) / 2))
      linarith
    · have := (min_le_right (δ i + δ j) _).trans
        (min_le_right ((δ k + δ j - angle z (v i)) / 2) ((δ k + δ i - angle z x) / 2))
      linarith
  obtain ⟨z', hz', hz1', hz2'⟩ := exists_angle_eq_and_angle_eq_abs_sub hV
    (norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero)) hyn hη0.le (by linarith)
  rw [angle_comm z y, hz2, abs_of_nonneg (by linarith)] at hz2'
  have ht1 := angle_le_angle_add_angle z' z (v i)
  have ht2 := angle_le_angle_add_angle z' z x
  rw [angle_comm z' z, hz1'] at ht1 ht2
  set ρ := max (angle z' (v i) + δ i) (max (angle z' x + δ j) (angle z' y + δ k)) with hρ
  have h1 := h.sum_le_of_forall_angle_add_le hV hsub (w := z') (ρ := ρ)
    (norm_ne_zero_iff.1 (by rw [hz']; exact one_ne_zero))
    ((add_nonneg (angle_nonneg _ _) hi0.le).trans (le_max_left _ _)) (by
      intro l hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl | rfl
      · exact Or.inl (le_max_left _ _)
      · have h2 : angle z' x + δ l ≤ ρ := (le_max_left _ _).trans (le_max_right _ _)
        rcases hx with rfl | rfl
        exacts [Or.inl h2, Or.inr h2]
      · have h2 : angle z' y + δ l ≤ ρ := (le_max_right _ _).trans (le_max_right _ _)
        rcases hy with rfl | rfl
        exacts [Or.inl h2, Or.inr h2])
  rw [hsum] at h1
  rw [angle_comm y z'] at hz2'
  rcases le_max_iff.1 h1 with h2 | h2
  · linarith
  · rcases le_max_iff.1 h2 with h2 | h2 <;> linarith

/-! ### The lines are coplanar and ordered -/

end IsTightCover

theorem sum_succ_sub_castSucc {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0 := by
  have h1 := Fin.sum_univ_succ f
  have h2 := Fin.sum_univ_castSucc f
  rw [Finset.sum_sub_distrib]
  linarith

theorem sum_castSucc_add_succ {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (f i.castSucc + f i.succ) = 2 * ∑ i, f i - (f (Fin.last n) + f 0) := by
  have h1 := Fin.sum_univ_succ f
  have h2 := Fin.sum_univ_castSucc f
  rw [Finset.sum_add_distrib]
  linarith

namespace IsTightCover

variable {κ : Type*} {s : Finset κ} {v : κ → V} {δ : κ → ℝ}

/-- If the normal lines lie in one plane, then neighbouring lines in the cyclic order of this plane
enclose the sum of the half-widths. -/
theorem exists_order (hV : 2 ≤ finrank ℝ V) (h : IsTightCover s v δ) (hs : s.Nonempty) {a b : V}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0)
    (hvab : ∀ k ∈ s, v k ∈ Submodule.span ℝ {a, b}) :
    ∃ (n : ℕ) (e : Fin (n + 1) ≃ s) (φ : Fin (n + 1) → ℝ),
      (∀ i, v (e i) = planeVector a b (φ i) ∨ v (e i) = -planeVector a b (φ i)) ∧
      (∀ i : Fin n, φ i.succ = φ i.castSucc + (δ (e i.castSucc) + δ (e i.succ))) ∧
      φ 0 + Real.pi = φ (Fin.last n) + (δ (e (Fin.last n)) + δ (e 0)) := by
  choose φ₀ h0 hπ hφ₀ using fun k : s =>
    exists_eq_planeVector_or_eq_neg ha hb hab (h.norm_eq k k.2) (hvab k k.2)
  -- the inequalities for two lines
  have hpair : ∀ p q : s, p ≠ q → δ p + δ q ≤ |φ₀ p - φ₀ q| ∧
      |φ₀ p - φ₀ q| ≤ Real.pi - (δ p + δ q) := by
    intro p q hpq
    have hpq' : (p : κ) ≠ q := fun h1 => hpq (Subtype.ext h1)
    have h1 : |φ₀ p - φ₀ q| ≤ Real.pi :=
      abs_le.2 ⟨by linarith [h0 p, hπ q], by linarith [h0 q, hπ p]⟩
    have h2 := angle_planeVector ha hb hab h1
    have h3 := h.add_le_angle hV p.2 q.2 hpq' (Or.inl rfl)
    have h4 := h.add_le_angle hV p.2 q.2 hpq' (Or.inr rfl)
    rw [angle_neg_right] at h4
    rcases hφ₀ p with h5 | h5 <;> rcases hφ₀ q with h6 | h6 <;> rw [h5, h6] at h3 h4 <;>
      simp only [angle_neg_left, angle_neg_right, h2] at h3 h4 <;> constructor <;> linarith
  obtain ⟨n, hn⟩ : ∃ n, s.card = n + 1 := ⟨s.card - 1, by have := hs.card_pos; omega⟩
  set e₀ : Fin (n + 1) ≃ s := (finCongr hn.symm).trans s.equivFin.symm
  set e : Fin (n + 1) ≃ s := (Tuple.sort (φ₀ ∘ e₀)).trans e₀ with he
  have hmono : Monotone fun i => φ₀ (e i) := Tuple.monotone_sort (φ₀ ∘ e₀)
  have hsum : ∑ i, δ (e i) = Real.pi / 2 := by
    rw [e.sum_comp fun k : s => δ k, Finset.sum_coe_sort, h.sum_eq]
  have h1 := sum_succ_sub_castSucc fun i => φ₀ (e i)
  have h2 := sum_castSucc_add_succ fun i => δ (e i)
  rw [hsum] at h2
  have h3 : ∀ i ∈ Finset.univ, δ (e i.castSucc) + δ (e i.succ) ≤
      φ₀ (e i.succ) - φ₀ (e (Fin.castSucc i)) := by
    intro i _
    have h4 := (hpair (e i.succ) (e i.castSucc)
      (e.injective.ne (Fin.castSucc_lt_succ).ne')).1
    rw [abs_of_nonneg (sub_nonneg.2 (hmono (Fin.castSucc_lt_succ).le))] at h4
    linarith
  have h4 : φ₀ (e (Fin.last n)) - φ₀ (e 0) ≤
      Real.pi - (δ (e (Fin.last n)) + δ (e 0)) := by
    by_cases hn0 : Fin.last n = 0
    · obtain rfl : n = 0 := by simpa using hn0
      rw [Fin.sum_univ_one] at hsum
      simp only [hn0]
      linarith
    · exact (le_abs_self _).trans (hpair _ _ (e.injective.ne hn0)).2
  have h5 := Finset.sum_le_sum h3
  have h6 := (Finset.sum_eq_sum_iff_of_le h3).1 (by linarith)
  refine ⟨n, e, fun i => φ₀ (e i), fun i => hφ₀ (e i), fun i => ?_, ?_⟩
  · linarith [h6 i (Finset.mem_univ i)]
  · linarith

/-- The normal lines of a tight cover lie in one plane. -/
theorem exists_plane (hV : 2 ≤ finrank ℝ V) (h : IsTightCover s v δ) (hs : s.Nonempty) :
    ∃ a b : V, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ⟪a, b⟫ = 0 ∧ ∀ k ∈ s, v k ∈ Submodule.span ℝ {a, b} := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, s.card = n + 1 := ⟨s.card - 1, by have := hs.card_pos; omega⟩
  clear hs
  induction n generalizing s v δ with
  | zero =>
    obtain ⟨k, rfl⟩ := Finset.card_eq_one.1 hn
    obtain ⟨b, hb, hab⟩ := exists_norm_eq_one_inner_eq_zero hV (v k)
    refine ⟨v k, b, h.norm_eq k (by simp), hb, hab, fun l hl => ?_⟩
    rw [Finset.mem_singleton.1 hl]
    exact Submodule.subset_span (by simp)
  | succ n ih =>
    obtain ⟨i, hi, j, hj, hij, x, hx, hix⟩ := h.exists_angle_eq_add hV (by omega)
    have hi0 := h.pos i hi
    have hj0 := h.pos j hj
    have hxn : ‖x‖ = 1 := by rcases hx with rfl | rfl <;> simp [h.norm_eq j hj]
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · -- two zones have orthogonal normal lines
      have hs2 : s = {i, j} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset hi (Finset.singleton_subset_iff.2 hj))
        (by rw [hn, Finset.card_pair hij])).symm
      have h1 := h.sum_eq
      rw [hs2, Finset.sum_pair hij, ← hix] at h1
      refine ⟨v i, x, h.norm_eq i hi, hxn, (inner_eq_zero_iff_angle_eq_pi_div_two _ _).2 h1, ?_⟩
      intro k hk
      rw [hs2, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact Submodule.subset_span (by simp)
      · rcases hx with rfl | rfl
        · exact Submodule.subset_span (by simp)
        · exact (Submodule.neg_mem_iff _).1 (Submodule.subset_span (by simp))
    -- replace the two zones by one
    obtain ⟨w, hw, hw1, hw2⟩ := exists_angle_eq_and_angle_eq_abs_sub hV (h.ne_zero hi) hxn hj0.le
      (by linarith [angle_le_pi (v i) x])
    rw [hix, add_sub_cancel_right, abs_of_pos hi0, angle_comm] at hw2
    have hiS : i ∈ s.erase j := Finset.mem_erase.2 ⟨hij, hi⟩
    have h' : IsTightCover (s.erase j) (Function.update v i w)
        (Function.update δ i (δ i + δ j)) := by
      constructor
      · intro k hk
        by_cases hki : k = i
        · rw [hki, Function.update_self, hw]
        · rw [Function.update_of_ne hki, h.norm_eq k (Finset.mem_of_mem_erase hk)]
      · intro k hk
        by_cases hki : k = i
        · rw [hki, Function.update_self]
          linarith
        · rw [Function.update_of_ne hki]
          exact h.pos k (Finset.mem_of_mem_erase hk)
      · intro z hz
        obtain ⟨k, hk, hkz⟩ := h.cover z hz
        by_cases hki : k = i
        · refine ⟨i, hiS, ?_⟩
          rw [Function.update_self, Function.update_self]
          rw [hki] at hkz
          have h1 := abs_angle_sub_angle_le z w (v i)
          rw [angle_comm z w, angle_comm z (v i), angle_comm w (v i), hw1] at h1
          rw [abs_le] at *
          constructor <;> linarith
        by_cases hkj : k = j
        · refine ⟨i, hiS, ?_⟩
          rw [Function.update_self, Function.update_self]
          rw [hkj] at hkz
          have h1 := abs_angle_sub_angle_le z w x
          rw [angle_comm z w, angle_comm z x, hw2] at h1
          rcases hx with rfl | rfl
          · rw [abs_le] at *
            constructor <;> linarith
          · rw [angle_neg_left] at h1
            rw [abs_le] at *
            constructor <;> linarith
        · refine ⟨k, Finset.mem_erase.2 ⟨hkj, hk⟩, ?_⟩
          rwa [Function.update_of_ne hki, Function.update_of_ne hki]
      · rw [← h.sum_eq, ← Finset.sum_erase_add s δ hj, ← Finset.sum_erase_add _ _ hiS,
          ← Finset.sum_erase_add (s.erase j) δ hiS, Function.update_self]
        rw [Finset.sum_congr rfl fun k hk =>
          Function.update_of_ne (Finset.ne_of_mem_erase hk) (δ i + δ j) δ]
        ring
    obtain ⟨a, b, ha, hb, hab, hspan⟩ := ih h' (by rw [Finset.card_erase_of_mem hj]; omega)
    refine ⟨a, b, ha, hb, hab, ?_⟩
    have hwA : w ∈ Submodule.span ℝ {a, b} := by
      have := hspan i hiS
      rwa [Function.update_self] at this
    -- a neighbour of the line of the zone that replaces the two zones
    obtain ⟨m, e, φ, hφ, hφs, -⟩ := h'.exists_order hV ⟨i, hiS⟩ ha hb hab hspan
    have hm : m = n := by
      have h1 := Fintype.card_congr e
      rw [Fintype.card_fin, Fintype.card_coe, Finset.card_erase_of_mem hj] at h1
      omega
    obtain ⟨p, hp⟩ := e.surjective ⟨i, hiS⟩
    have hq : ∃ q, q ≠ p ∧ |φ p - φ q| =
        Function.update δ i (δ i + δ j) (e p) + Function.update δ i (δ i + δ j) (e q) := by
      have hpos : ∀ q, 0 < Function.update δ i (δ i + δ j) (e q) := fun q => h'.pos _ (e q).2
      induction p using Fin.cases with
      | zero =>
        obtain ⟨m, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
        refine ⟨Fin.succ 0, Fin.succ_ne_zero _, ?_⟩
        have h1 := hφs 0
        rw [Fin.castSucc_zero] at h1
        rw [h1, abs_sub_comm, add_sub_cancel_left]
        exact abs_of_pos (add_pos (hpos _) (hpos _))
      | succ p =>
        refine ⟨p.castSucc, (Fin.castSucc_lt_succ).ne, ?_⟩
        rw [hφs p, add_sub_cancel_left, abs_of_pos (add_pos (hpos _) (hpos _)), add_comm]
    obtain ⟨q, hqp, hq⟩ := hq
    have hki : ((e q : ↥(s.erase j)) : κ) ≠ i := fun h1 =>
      hqp (e.injective (by rw [hp]; exact Subtype.ext h1))
    have hkj : ((e q : ↥(s.erase j)) : κ) ≠ j := Finset.ne_of_mem_erase (e q).2
    have hks : ((e q : ↥(s.erase j)) : κ) ∈ s := Finset.mem_of_mem_erase (e q).2
    have hφp := hφ p
    have hφq := hφ q
    rw [hp] at hφp hq
    rw [Function.update_self] at hφp hq
    rw [Function.update_of_ne hki] at hφq hq
    generalize ((e q : ↥(s.erase j)) : κ) = k at *
    have hkπ : δ i + δ j + δ k ≤ Real.pi := by
      have h1 : ({i, j, k} : Finset κ) ⊆ s := by simp [Finset.insert_subset_iff, hi, hj, hks]
      have h2 := Finset.sum_le_sum_of_subset_of_nonneg h1 fun l hl _ => (h.pos l hl).le
      rw [h.sum_eq, Finset.sum_insert (by simp [hij, hki.symm]), Finset.sum_pair hkj.symm] at h2
      linarith [Real.pi_pos]
    have hang := angle_planeVector ha hb hab (hq.trans_le hkπ)
    rw [hq] at hang
    obtain ⟨y, hy, hwy⟩ : ∃ y, (y = v k ∨ y = -v k) ∧ angle w y = δ i + δ j + δ k := by
      rcases hφp with h1 | h1
      · refine ⟨planeVector a b (φ q), ?_, by rw [h1, hang]⟩
        rcases hφq with h2 | h2 <;> rw [h2] <;> simp
      · refine ⟨-planeVector a b (φ q), ?_, by rw [h1, angle_neg_neg, hang]⟩
        rcases hφq with h2 | h2 <;> rw [h2] <;> simp
    have hyA : y ∈ Submodule.span ℝ {a, b} := by
      have h1 : planeVector a b (φ q) ∈ Submodule.span ℝ {a, b} :=
        Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      rcases hy with rfl | rfl <;> rcases hφq with h2 | h2 <;> rw [h2] <;> simpa using h1
    have hle : Submodule.span ℝ {w, y} ≤ Submodule.span ℝ {a, b} :=
      Submodule.span_le.2 (Set.insert_subset hwA (Set.singleton_subset_iff.2 hyA))
    obtain ⟨h1, h2⟩ := h.mem_span_of_angle_eq hV hi hj hks hij hki.symm hkj.symm hx hy hw hix hw1
      hw2 hwy
    intro l hl
    by_cases hli : l = i
    · exact hli ▸ hle h1
    by_cases hlj : l = j
    · rcases hx with rfl | rfl
      · exact hlj ▸ hle h2
      · exact hlj ▸ (Submodule.neg_mem_iff _).1 (hle h2)
    · have := hspan l (Finset.mem_erase.2 ⟨hlj, hl⟩)
      rwa [Function.update_of_ne hli] at this

end IsTightCover

/-! ### The case of equality -/

/-- For `0 ≤ δ ≤ π / 2` a unit vector `x` lies in the zone of a unit vector `u` if and only if the
inner product is at most `sin δ` in absolute value. -/
theorem abs_angle_sub_pi_div_two_le_iff {u x : V} (hu : ‖u‖ = 1) (hx : ‖x‖ = 1) {δ : ℝ}
    (h0 : 0 ≤ δ) (hπ : δ ≤ Real.pi / 2) :
    |angle u x - Real.pi / 2| ≤ δ ↔ |⟪u, x⟫| ≤ Real.sin δ := by
  have h1 : ⟪u, x⟫ = Real.sin (Real.pi / 2 - angle u x) := by
    rw [Real.sin_pi_div_two_sub, cos_angle, hu, hx]
    simp
  have h2 := angle_nonneg u x
  have h3 := angle_le_pi u x
  have hm : Real.pi / 2 - angle u x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith, by linarith⟩
  rw [h1, abs_sub_comm, abs_le, abs_le, ← Real.sin_neg]
  rw [Real.strictMonoOn_sin.le_iff_le ⟨by linarith, by linarith⟩ hm,
    Real.strictMonoOn_sin.le_iff_le hm ⟨by linarith, hπ⟩]

/-- Consecutive intervals of lengths `2 d i` around `φ i` cover the interval between the first and
the last end point. -/
theorem exists_abs_sub_le_of_consecutive {n : ℕ} (φ d : Fin (n + 1) → ℝ)
    (h : ∀ i : Fin n, φ i.succ = φ i.castSucc + (d i.castSucc + d i.succ)) {t : ℝ}
    (h0 : φ 0 - d 0 ≤ t) (h1 : t ≤ φ (Fin.last n) + d (Fin.last n)) : ∃ i, |t - φ i| ≤ d i := by
  have key : ∀ i : Fin (n + 1), t ≤ φ i + d i → ∃ i, |t - φ i| ≤ d i := by
    intro i
    induction i using Fin.induction with
    | zero => exact fun h2 => ⟨0, abs_le.2 ⟨by linarith, by linarith⟩⟩
    | succ i ih =>
      intro h2
      by_cases h3 : φ i.succ - d i.succ ≤ t
      · exact ⟨i.succ, abs_le.2 ⟨by linarith, by linarith⟩⟩
      · exact ih (by linarith [h i])
  exact key _ h1

/-- **The case of equality in the zone theorem.** Let `V` be a Euclidean space of dimension at least
two, and consider finitely many zones of positive widths `2 δ k` on its unit sphere, given by the
normal vectors `v k` of their central hyperplanes. The zones cover the sphere and have total width
`π` if and only if, after reordering, the normal lines lie in one plane with an orthonormal basis
`a, b`, they are spanned there by the vectors `cos (φ i) • a + sin (φ i) • b` with increasing angles
`φ 0 < … < φ n`, neighbouring angles satisfy `φ (i + 1) - φ i = δ i + δ (i + 1)`, and the angle from
the last line to the first one, which is reached at `φ 0 + π`, is `δ n + δ 0`. This is the second
part of Theorem 1 of Z. Jiang, A. Polyanskii, *Proof of László Fejes Tóth's zone conjecture*,
arXiv:1703.10550. -/
theorem sphere_subset_zones_and_sum_width_eq_pi_iff (hV : 2 ≤ finrank ℝ V) {κ : Type*} [Fintype κ]
    (v : κ → V) (δ : κ → ℝ) (hv : ∀ k, v k ≠ 0) (hδ : ∀ k, 0 < δ k) :
    ((∀ x : V, ‖x‖ = 1 → ∃ k, ∃ y, ‖y‖ = 1 ∧ ⟪v k, y⟫ = 0 ∧ angle x y ≤ δ k) ∧
      ∑ k, 2 * δ k = Real.pi) ↔
    ∃ (n : ℕ) (e : Fin (n + 1) ≃ κ) (a b : V) (φ : Fin (n + 1) → ℝ),
      ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ⟪a, b⟫ = 0 ∧ (∀ i, v (e i) ∈ ℝ ∙ planeVector a b (φ i)) ∧
      (∀ i : Fin n, φ i.succ = φ i.castSucc + (δ (e i.castSucc) + δ (e i.succ))) ∧
      φ 0 + Real.pi = φ (Fin.last n) + (δ (e (Fin.last n)) + δ (e 0)) := by
  have hzone : ∀ k (x : V), ‖x‖ = 1 → ((∃ y, ‖y‖ = 1 ∧ ⟪v k, y⟫ = 0 ∧ angle x y ≤ δ k) ↔
      |angle (v k) x - Real.pi / 2| ≤ δ k) := by
    intro k x hx
    rw [exists_angle_eq_iff_abs_angle_sub_le hV (hv k) hx (by simp), zero_div, Real.arccos_zero]
  constructor
  · rintro ⟨hcov, hsum⟩
    have h : IsTightCover Finset.univ (fun k => ‖v k‖⁻¹ • v k) δ := by
      refine ⟨fun k _ => ?_, fun k _ => hδ k, fun x hx => ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hv k))]
      · obtain ⟨k, hk⟩ := hcov x hx
        refine ⟨k, Finset.mem_univ k, ?_⟩
        rw [angle_smul_left_of_pos _ _ (inv_pos.2 (norm_pos_iff.2 (hv k)))]
        exact (hzone k x hx).1 hk
      · rw [← Finset.mul_sum] at hsum
        linarith
    have hne : (Finset.univ : Finset κ).Nonempty := by
      by_contra h1
      have := h.sum_eq
      rw [Finset.not_nonempty_iff_eq_empty.1 h1, Finset.sum_empty] at this
      linarith [Real.pi_pos]
    obtain ⟨a, b, ha, hb, hab, hspan⟩ := h.exists_plane hV hne
    obtain ⟨n, e, φ, h1, h2, h3⟩ := h.exists_order hV hne ha hb hab hspan
    refine ⟨n, e.trans (Equiv.subtypeUnivEquiv Finset.mem_univ), a, b, φ, ha, hb, hab, ?_, h2, h3⟩
    intro i
    have h4 : v (e i) = ‖v (e i)‖ • ‖v (e i)‖⁻¹ • v (e i) := by
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hv _)), one_smul]
    change v (e i) ∈ _
    rw [h4]
    refine Submodule.smul_mem _ _ ?_
    rcases h1 i with h5 | h5 <;> rw [h5]
    · exact Submodule.mem_span_singleton_self _
    · exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self _)
  · rintro ⟨n, e, a, b, φ, ha, hb, hab, hvφ, h2, h3⟩
    have hsum : ∑ k, 2 * δ k = Real.pi := by
      have h4 := sum_succ_sub_castSucc φ
      have h5 := sum_castSucc_add_succ fun i => δ (e i)
      rw [e.sum_comp δ] at h5
      rw [Finset.sum_congr rfl fun i _ => sub_eq_iff_eq_add'.2 (h2 i), h5] at h4
      rw [← Finset.mul_sum]
      linarith
    refine ⟨fun x hx => ?_, hsum⟩
    have hδπ : ∀ k, δ k ≤ Real.pi / 2 := by
      intro k
      have h4 := Finset.single_le_sum (fun l _ => (mul_pos two_pos (hδ l)).le) (Finset.mem_univ k)
      rw [hsum] at h4
      linarith
    -- polar coordinates of the projection of `x`
    obtain ⟨r, θ, hr0, hr1, hxa, hxb⟩ : ∃ r θ : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ ⟪a, x⟫ = r * Real.cos θ ∧
        ⟪b, x⟫ = r * Real.sin θ := by
      refine ⟨‖(⟨⟪a, x⟫, ⟪b, x⟫⟩ : ℂ)‖, Complex.arg ⟨⟪a, x⟫, ⟪b, x⟫⟩, norm_nonneg _, ?_,
        (Complex.norm_mul_cos_arg ⟨⟪a, x⟫, ⟪b, x⟫⟩).symm,
        (Complex.norm_mul_sin_arg ⟨⟪a, x⟫, ⟪b, x⟫⟩).symm⟩
      have h4 : 0 ≤ ‖x - (⟪a, x⟫ • a + ⟪b, x⟫ • b)‖ ^ 2 := sq_nonneg _
      rw [← real_inner_self_eq_norm_sq] at h4
      simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, real_inner_self_eq_norm_sq, ha, hb, hx, hab, real_inner_comm a b,
        real_inner_comm a x, real_inner_comm b x, RCLike.conj_to_real] at h4
      rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_mk]
      nlinarith
    set t := toIcoMod Real.pi_pos (φ 0 - δ (e 0)) (θ - Real.pi / 2) with ht
    have ht1 := toIcoMod_mem_Ico Real.pi_pos (φ 0 - δ (e 0)) (θ - Real.pi / 2)
    rw [← ht] at ht1
    obtain ⟨i, hi⟩ := exists_abs_sub_le_of_consecutive φ (fun i => δ (e i)) h2 ht1.1
      (by linarith [ht1.2])
    refine ⟨e i, (hzone _ x hx).2 ?_⟩
    have hθ : θ = t + Real.pi / 2 + toIcoDiv Real.pi_pos (φ 0 - δ (e 0)) (θ - Real.pi / 2) *
        Real.pi := by
      have := toIcoMod_add_toIcoDiv_zsmul Real.pi_pos (φ 0 - δ (e 0)) (θ - Real.pi / 2)
      rw [← ht, zsmul_eq_mul] at this
      linarith
    have h4 : |⟪planeVector a b (φ i), x⟫| ≤ Real.sin (δ (e i)) := by
      have h5 : ⟪planeVector a b (φ i), x⟫ = r * Real.cos (θ - φ i) := by
        simp only [planeVector, inner_add_left, inner_smul_left, hxa, hxb, RCLike.conj_to_real,
          Real.cos_sub]
        ring
      have h6 : |Real.cos (θ - φ i)| = |Real.sin (t - φ i)| := by
        rw [hθ, show t + Real.pi / 2 + (toIcoDiv Real.pi_pos (φ 0 - δ (e 0))
          (θ - Real.pi / 2) : ℝ) * Real.pi - φ i = t - φ i + Real.pi / 2 +
          (toIcoDiv Real.pi_pos (φ 0 - δ (e 0)) (θ - Real.pi / 2) : ℝ) * Real.pi by ring,
          Real.cos_add_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul, Real.cos_add_pi_div_two,
          abs_neg]
      have h7 : |Real.sin (t - φ i)| ≤ Real.sin (δ (e i)) := by
        have h8 := abs_le.1 hi
        have h9 := hδπ (e i)
        rw [abs_le, ← Real.sin_neg]
        exact ⟨Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h8.1,
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h9 h8.2⟩
      rw [h5, abs_mul, h6, abs_of_nonneg hr0]
      nlinarith [abs_nonneg (Real.sin (t - φ i))]
    rw [← abs_angle_sub_pi_div_two_le_iff (norm_planeVector ha hb hab _) hx (hδ _).le (hδπ _)] at h4
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hvφ i)
    rw [← hc]
    rcases lt_trichotomy c 0 with h5 | h5 | h5
    · rw [angle_smul_left_of_neg _ _ h5, angle_neg_left, abs_sub_comm]
      convert h4 using 2
      ring
    · exact absurd (by rw [← hc, h5, zero_smul]) (hv (e i))
    · rwa [angle_smul_left_of_pos _ _ h5]

end TopComb.PolynomialPlanks
