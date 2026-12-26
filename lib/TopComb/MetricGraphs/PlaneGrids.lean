module

public import TopComb.MetricGraphs.CayleyExamples

/-!
# Grids in the plane as Cayley graphs of `ℤ²`

For `ω ∈ ℂ` that is not real the group `ℤ²` is embedded in the plane by `(a, b) ↦ a + b ω`. If the
generators have length `1` in the plane and the segments from the points of the lattice to their
translates by the generators have disjoint interiors, then the union of the segments, with the
intrinsic metric, is isometric to the Cayley graph (`exists_isometryEquiv_lattice`).

* `exists_isometryEquiv_square`: the generators `(1, 0)`, `(0, 1)` give the grid of the lines
  `x = n` and `y = n`, `n ∈ ℤ`.
* `exists_isometryEquiv_triangle`: the generators `(1, 0)`, `(0, 1)`, `(1, 1)` give the lines
  `x = n`, `y = n` and `x - y = n`, `n ∈ ℤ`, where `x`, `y` are the coordinates with respect to
  the basis `1`, `ω = exp (2 π i / 3)`. These lines divide the plane into regular triangles with
  sides of length `1`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Exercise 3.2.19.
-/

@[expose] public section

noncomputable section

open Set TauCeti Metric Multiplicative TopComb.LengthStructures TopComb.MetricGluing
open scoped ENNReal NNReal Topology

namespace TopComb.MetricGraphs

/-- The point `x + y ω` of the plane. -/
def latticePoint (ω : ℂ) (x y : ℝ) : ℂ := x + y * ω

variable {ω : ℂ}

theorem latticePoint_inj (hω : ω.im ≠ 0) {x y x' y' : ℝ} :
    latticePoint ω x y = latticePoint ω x' y' ↔ x = x' ∧ y = y' := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have h1 := congrArg Complex.im h
  have h2 := congrArg Complex.re h
  simp only [latticePoint, Complex.add_im, Complex.add_re, Complex.ofReal_im, Complex.ofReal_re,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, zero_add] at h1 h2
  obtain rfl := mul_right_cancel₀ hω h1
  exact ⟨add_right_cancel h2, rfl⟩

private theorem finite_int (C : ℝ) : {n : ℤ | |(n : ℝ)| ≤ C}.Finite := by
  refine (finite_Icc (-⌈C⌉) ⌈C⌉).subset fun n hn => ?_
  have h1 := abs_le.1 (show |(n : ℝ)| ≤ C from hn)
  have h2 := Int.le_ceil C
  refine ⟨?_, ?_⟩
  · have : ((-⌈C⌉ : ℤ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  · have : ((n : ℤ) : ℝ) ≤ ⌈C⌉ := by linarith
    exact_mod_cast this

private theorem finite_near (hω : ω.im ≠ 0) (z : ℂ) :
    {p : ℤ × ℤ | dist z (latticePoint ω p.1 p.2) < 2}.Finite := by
  set B := (2 + |z.im|) / |ω.im| with hB
  refine ((finite_int (2 + |z.re| + B * |ω.re|)).prod (finite_int B)).subset fun p hp => ?_
  have hω' : 0 < |ω.im| := abs_pos.2 hω
  rw [mem_ofPred_eq, dist_eq_norm] at hp
  have h1 := (Complex.abs_im_le_norm _).trans_lt hp
  have h2 := (Complex.abs_re_le_norm _).trans_lt hp
  simp only [latticePoint, Complex.sub_im, Complex.sub_re, Complex.add_im, Complex.add_re,
    Complex.ofReal_im, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    zero_add] at h1 h2
  have h3 : |(p.2 : ℝ)| ≤ B := by
    rw [hB, le_div_iff₀ hω', ← abs_mul]
    have := abs_sub_abs_le_abs_sub ((p.2 : ℝ) * ω.im) z.im
    rw [abs_sub_comm] at this
    linarith
  refine ⟨?_, h3⟩
  have h4 : |(p.2 : ℝ) * ω.re| ≤ B * |ω.re| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
  change |(p.1 : ℝ)| ≤ _
  rw [abs_le] at h4 ⊢
  rw [abs_lt] at h2
  constructor <;> linarith [neg_abs_le z.re, le_abs_self z.re]

/-- **Cayley graphs of `ℤ²` in the plane.** Let `ω` be a complex number that is not real, and let
`S` be a finite set of vectors `(a, b)` in `ℤ²` with `‖a + b ω‖ = 1`. If the segments from the
points of the lattice `ℤ + ℤ ω` to their translates by the vectors in `S` do not meet each other or
the lattice except at their ends, then the union `K` of these segments with the intrinsic metric is
isometric to the Cayley graph of `ℤ²` with the generators `S`. The points of the lattice correspond
to the elements of the group. -/
theorem exists_isometryEquiv_lattice (hω : ω.im ≠ 0) {S : Set (Multiplicative (ℤ × ℤ))}
    (hS : S.Finite) (hnorm : ∀ s ∈ S, ‖latticePoint ω s.toAdd.1 s.toAdd.2‖ = 1) {K : Set ℂ}
    (hK : ∀ z, z ∈ K ↔ ∃ e : Multiplicative (ℤ × ℤ) × S, ∃ t ∈ Icc (0 : ℝ) 1,
      latticePoint ω (e.1.toAdd.1 + t * e.2.1.toAdd.1) (e.1.toAdd.2 + t * e.2.1.toAdd.2) = z)
    (hinj : ∀ e e' : Multiplicative (ℤ × ℤ) × S, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
      (e.1.toAdd.1 : ℝ) + s * e.2.1.toAdd.1 = e'.1.toAdd.1 + t * e'.2.1.toAdd.1 →
      (e.1.toAdd.2 : ℝ) + s * e.2.1.toAdd.2 = e'.1.toAdd.2 + t * e'.2.1.toAdd.2 → e = e' ∧ s = t)
    (hdisj : ∀ e : Multiplicative (ℤ × ℤ) × S, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ a b : ℤ,
      (e.1.toAdd.1 : ℝ) + s * e.2.1.toAdd.1 = a → (e.1.toAdd.2 : ℝ) + s * e.2.1.toAdd.2 ≠ b)
    (hne : S.Nonempty) :
    ∃ Φ : CayleySpace S ≃ᵢ IntrinsicSpace K, ∀ g, ((toIntrinsicSpace.symm
      (Φ (CayleySpace.vertex S g)) : K) : ℂ) = latticePoint ω g.toAdd.1 g.toAdd.2 := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨s₀, hs₀⟩ := hne
  have hΛK (g : Multiplicative (ℤ × ℤ)) : latticePoint ω g.toAdd.1 g.toAdd.2 ∈ K :=
    (hK _).2 ⟨(g, ⟨s₀, hs₀⟩), 0, h01, by simp⟩
  let P : Multiplicative (ℤ × ℤ) × S → ℝ → ℂ := fun e t =>
    latticePoint ω (e.1.toAdd.1 + t * e.2.1.toAdd.1) (e.1.toAdd.2 + t * e.2.1.toAdd.2)
  let c : Multiplicative (ℤ × ℤ) × S → ℝ → K := fun e t =>
    ⟨P e (projIcc 0 1 zero_le_one t), (hK _).2 ⟨e, _, (projIcc 0 1 zero_le_one t).2, rfl⟩⟩
  have hc (e) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (c e t : ℂ) = P e t := by
    simp only [c, projIcc_of_mem zero_le_one ht]
  have hP (e) (s t : ℝ) : dist (P e s) (P e t) = |s - t| := by
    have h1 : P e s - P e t = ((s - t : ℝ) : ℂ) * latticePoint ω e.2.1.toAdd.1 e.2.1.toAdd.2 := by
      simp only [P, latticePoint]
      push_cast
      ring
    rw [dist_eq_norm, h1, norm_mul, hnorm _ e.2.2, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hcL (e) : LipschitzWith 1 (c e) := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    rw [Subtype.dist_eq, hP, NNReal.coe_one, one_mul, ← Real.dist_eq, ← Subtype.dist_eq]
    simpa using (LipschitzWith.projIcc (zero_le_one' ℝ)).dist_le_mul s t
  have hγ (e) : LipschitzWith 1 (toIntrinsicSpace ∘ c e) :=
    lipschitzWith_toIntrinsicSpace_comp one_ne_zero (hcL e)
  have hcoe {x y : K} (h : toIntrinsicSpace x = toIntrinsicSpace y) : (x : ℂ) = y :=
    congrArg Subtype.val (toIntrinsicSpace.injective h)
  refine (exists_isometryEquiv_cayleySpace (X := IntrinsicSpace K) hS
    (Λ := fun g => toIntrinsicSpace ⟨_, hΛK g⟩) (γ := fun e => toIntrinsicSpace ∘ c e)
    (fun g g' h => ?_) (fun e => (hγ e).continuous.continuousOn) (fun e => ?_) (fun e => ?_)
    (fun e => le_antisymm ?_ ?_) (fun e e' s hs t ht h => ?_) (fun e s hs g h => ?_) (fun x => ?_)
    (fun x => ?_)).imp fun Φ h g => ?_
  · have h1 := (latticePoint_inj hω).1 (hcoe h)
    exact toAdd.injective (Prod.ext (Int.cast_injective h1.1) (Int.cast_injective h1.2))
  · refine congrArg toIntrinsicSpace (Subtype.ext ((hc e h01).trans ?_))
    simp [P]
  · refine congrArg toIntrinsicSpace (Subtype.ext ((hc e h11).trans ?_))
    simp [P]
  · refine (((hγ e).lipschitzOnWith (s := univ)).comp_eVariationOn_le (g := id) (s := Icc 0 1)
      (mapsTo_univ _ _)).trans_eq ?_
    rw [eVariationOn_id_Icc]
    simp
  · refine le_trans ?_ (eVariationOn.edist_le _ h01 h11)
    rw [Function.comp_apply, Function.comp_apply, edist_toIntrinsicSpace]
    refine le_trans (le_of_eq ?_) (edist_le_intrinsicEDist _ _)
    rw [edist_dist, Subtype.dist_eq, hc e h01, hc e h11, hP]
    simp
  · have h1 := hcoe h
    rw [hc e (Ioo_subset_Icc_self hs), hc e' (Ioo_subset_Icc_self ht)] at h1
    have h2 := (latticePoint_inj hω).1 h1
    exact hinj e e' s hs t ht h2.1 h2.2
  · have h1 := hcoe h
    rw [hc e (Ioo_subset_Icc_self hs)] at h1
    have h2 := (latticePoint_inj hω).1 h1
    exact hdisj e s hs _ _ h2.1 h2.2
  · obtain ⟨x, rfl⟩ := toIntrinsicSpace.surjective x
    obtain ⟨e, t, ht, h⟩ := (hK x).1 x.2
    exact ⟨e, t, ht, congrArg toIntrinsicSpace (Subtype.ext ((hc e ht).trans h))⟩
  · obtain ⟨x, rfl⟩ := toIntrinsicSpace.surjective x
    refine ((finite_near hω (x : ℂ)).preimage toAdd.injective.injOn).subset fun g hg => ?_
    rw [mem_ofPred_eq, edist_toIntrinsicSpace] at hg
    have h1 := (edist_le_intrinsicEDist _ _).trans_lt hg
    rw [edist_dist, ← ENNReal.ofReal_ofNat, ENNReal.ofReal_lt_ofReal_iff two_pos] at h1
    exact h1
  · rw [h.1 g, Equiv.symm_apply_apply]

private theorem int_eq {a b : ℤ} {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (h : (a : ℝ) + s = b + t) : a = b ∧ s = t := by
  have h1 : (a : ℝ) < b + 1 := by linarith [hs.1, ht.2]
  have h2 : (b : ℝ) < a + 1 := by linarith [hs.2, ht.1]
  have h3 : a < b + 1 := by exact_mod_cast h1
  have h4 : b < a + 1 := by exact_mod_cast h2
  obtain rfl : a = b := by omega
  exact ⟨rfl, add_left_cancel h⟩

private theorem int_ne {a b : ℤ} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : (a : ℝ) + s ≠ b := by
  intro h
  have h1 : (a : ℝ) < b := by linarith [hs.1]
  have h2 : (b : ℝ) < a + 1 := by linarith [hs.2]
  have h3 : a < b := by exact_mod_cast h1
  have h4 : b < a + 1 := by exact_mod_cast h2
  omega

private theorem fract_mem (x : ℝ) : Int.fract x ∈ Icc (0 : ℝ) 1 :=
  ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩

/-- **The Cayley graph of `ℤ²`** with the generators `(1, 0)` and `(0, 1)` is the grid in the plane
that is formed by the lines `x = n` and `y = n`, `n ∈ ℤ`, with the intrinsic metric. -/
theorem exists_isometryEquiv_square :
    ∃ Φ : CayleySpace squareGenerators ≃ᵢ
        IntrinsicSpace {z : ℂ | (∃ n : ℤ, z.re = n) ∨ ∃ n : ℤ, z.im = n},
      ∀ g, ((toIntrinsicSpace.symm (Φ (CayleySpace.vertex _ g)) :
        {z : ℂ | (∃ n : ℤ, z.re = n) ∨ ∃ n : ℤ, z.im = n}) : ℂ) =
          g.toAdd.1 + g.toAdd.2 * Complex.I := by
  have h1 : ofAdd ((1, 0) : ℤ × ℤ) ∈ squareGenerators := .inl rfl
  have h2 : ofAdd ((0, 1) : ℤ × ℤ) ∈ squareGenerators := .inr rfl
  have hz (x y : ℝ) :
      (latticePoint Complex.I x y).re = x ∧ (latticePoint Complex.I x y).im = y := by
    simp [latticePoint]
  refine (exists_isometryEquiv_lattice (ω := Complex.I) (by simp) (S := squareGenerators)
    (by simp [squareGenerators]) ?_ (fun z => ⟨?_, ?_⟩) ?_ ?_ ⟨_, h1⟩).imp fun Φ h g => ?_
  · rintro s (rfl | rfl) <;> simp [latticePoint]
  · rintro (⟨n, hn⟩ | ⟨n, hn⟩)
    · refine ⟨(ofAdd (n, ⌊z.im⌋), ⟨_, h2⟩), Int.fract z.im, fract_mem _, ?_⟩
      apply Complex.ext
      · simp [latticePoint, hn]
      · simp [latticePoint]
    · refine ⟨(ofAdd (⌊z.re⌋, n), ⟨_, h1⟩), Int.fract z.re, fract_mem _, ?_⟩
      apply Complex.ext
      · simp [latticePoint]
      · simp [latticePoint, hn]
  · rintro ⟨⟨g, _, rfl | rfl⟩, t, -, rfl⟩
    · exact .inr ⟨g.toAdd.2, by rw [(hz _ _).2]; simp⟩
    · exact .inl ⟨g.toAdd.1, by rw [(hz _ _).1]; simp⟩
  · rintro ⟨g, _, rfl | rfl⟩ ⟨g', _, rfl | rfl⟩ s hs t ht h h' <;>
      simp only [toAdd_ofAdd, Int.cast_one, Int.cast_zero, mul_one, mul_zero, add_zero] at h h'
    · obtain ⟨h3, rfl⟩ := int_eq hs ht h
      obtain rfl : g = g' := toAdd.injective (Prod.ext h3 (Int.cast_injective h'))
      exact ⟨rfl, rfl⟩
    · exact absurd h (int_ne hs)
    · exact absurd h' (int_ne hs)
    · obtain ⟨h3, rfl⟩ := int_eq hs ht h'
      obtain rfl : g = g' := toAdd.injective (Prod.ext (Int.cast_injective h) h3)
      exact ⟨rfl, rfl⟩
  · rintro ⟨g, _, rfl | rfl⟩ s hs a b h h' <;>
      simp only [toAdd_ofAdd, Int.cast_one, Int.cast_zero, mul_one, mul_zero, add_zero] at h h'
    · exact int_ne hs h
    · exact int_ne hs h'
  · rw [h g, latticePoint]
    push_cast
    rfl

/-- The third root of unity `(-1 + √3 i) / 2`. -/
def cubeRoot : ℂ := ⟨-1 / 2, √3 / 2⟩

/-- The set of the points `x + y ω`, `ω = cubeRoot`, for which `x`, `y` or `x - y` is an integer.
It is the union of the sides of a decomposition of the plane into regular triangles with sides of
length `1`. -/
def triangularGrid : Set ℂ := {z | ∃ x y : ℝ, latticePoint cubeRoot x y = z ∧
  ((∃ n : ℤ, x = n) ∨ (∃ n : ℤ, y = n) ∨ ∃ n : ℤ, x - y = n)}

/-- **The Cayley graph of `ℤ²`** with the generators `(1, 0)`, `(0, 1)` and `(1, 1)` is the grid of
the lines `x = n`, `y = n` and `x - y = n`, `n ∈ ℤ`, in the coordinates in which the triangles are
regular with sides of length `1`, with the intrinsic metric. -/
theorem exists_isometryEquiv_triangle :
    ∃ Φ : CayleySpace triangleGenerators ≃ᵢ IntrinsicSpace triangularGrid,
      ∀ g, ((toIntrinsicSpace.symm (Φ (CayleySpace.vertex _ g)) : triangularGrid) : ℂ) =
        g.toAdd.1 + g.toAdd.2 * cubeRoot := by
  have h1 : ofAdd ((1, 0) : ℤ × ℤ) ∈ triangleGenerators := .inl rfl
  have h2 : ofAdd ((0, 1) : ℤ × ℤ) ∈ triangleGenerators := .inr (.inl rfl)
  have h3 : ofAdd ((1, 1) : ℤ × ℤ) ∈ triangleGenerators := .inr (.inr rfl)
  have h0 : √3 / 2 * (√3 / 2) = 3 / 4 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hnorm {z : ℂ} (h : z.re * z.re + z.im * z.im = 1) : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply, h, Real.sqrt_one]
  have hω : cubeRoot.im ≠ 0 := (div_pos (Real.sqrt_pos.2 three_pos) two_pos).ne'
  refine (exists_isometryEquiv_lattice hω (S := triangleGenerators)
    (by simp [triangleGenerators]) ?_ (fun z => ⟨?_, ?_⟩) ?_ ?_ ⟨_, h1⟩).imp fun Φ h g => ?_
  · rintro s (rfl | rfl | rfl)
    · simp [latticePoint]
    · refine hnorm ?_
      simp only [latticePoint, cubeRoot, toAdd_ofAdd, Int.cast_zero, Complex.ofReal_zero, zero_add,
        Int.cast_one, Complex.ofReal_one, one_mul, h0]
      norm_num
    · refine hnorm ?_
      simp only [latticePoint, cubeRoot, toAdd_ofAdd, Int.cast_one, Complex.ofReal_one, one_mul,
        Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, zero_add, h0]
      norm_num
  · rintro ⟨x, y, rfl, ⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨n, hn⟩⟩
    · refine ⟨(ofAdd (n, ⌊y⌋), ⟨_, h2⟩), Int.fract y, fract_mem _, ?_⟩
      simp
    · refine ⟨(ofAdd (⌊x⌋, n), ⟨_, h1⟩), Int.fract x, fract_mem _, ?_⟩
      simp
    · refine ⟨(ofAdd (n + ⌊y⌋, ⌊y⌋), ⟨_, h3⟩), Int.fract y, fract_mem _, ?_⟩
      obtain rfl : x = n + y := by linarith
      simp [add_assoc]
  · rintro ⟨⟨g, _, rfl | rfl | rfl⟩, t, -, rfl⟩
    · exact ⟨_, _, rfl, .inr (.inl ⟨g.toAdd.2, by simp⟩)⟩
    · exact ⟨_, _, rfl, .inl ⟨g.toAdd.1, by simp⟩⟩
    · exact ⟨_, _, rfl, .inr (.inr ⟨g.toAdd.1 - g.toAdd.2, by simp⟩)⟩
  · rintro ⟨g, _, rfl | rfl | rfl⟩ ⟨g', _, rfl | rfl | rfl⟩ s hs t ht h h' <;>
      simp only [toAdd_ofAdd, Int.cast_one, Int.cast_zero, mul_one, mul_zero, add_zero] at h h'
    · obtain ⟨h3, rfl⟩ := int_eq hs ht h
      obtain rfl : g = g' := toAdd.injective (Prod.ext h3 (Int.cast_injective h'))
      exact ⟨rfl, rfl⟩
    · exact absurd h (int_ne hs)
    · exact absurd h'.symm (int_ne ht)
    · exact absurd h' (int_ne hs)
    · obtain ⟨h3, rfl⟩ := int_eq hs ht h'
      obtain rfl : g = g' := toAdd.injective (Prod.ext (Int.cast_injective h) h3)
      exact ⟨rfl, rfl⟩
    · exact absurd h.symm (int_ne ht)
    · exact absurd h' (int_ne hs)
    · exact absurd h (int_ne hs)
    · obtain ⟨h3, rfl⟩ := int_eq hs ht h
      obtain rfl : g = g' := toAdd.injective (Prod.ext h3 (int_eq hs hs h').1)
      exact ⟨rfl, rfl⟩
  · rintro ⟨g, _, rfl | rfl | rfl⟩ s hs a b h h' <;>
      simp only [toAdd_ofAdd, Int.cast_one, Int.cast_zero, mul_one, mul_zero, add_zero] at h h'
    · exact int_ne hs h
    · exact int_ne hs h'
    · exact int_ne hs h
  · rw [h g, latticePoint]
    push_cast
    rfl

end TopComb.MetricGraphs
