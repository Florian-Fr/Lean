module

public import TopComb.BorsukUlamForms.GluedBalls

/-!
# Section 13: the spaces `X_{n,p}` and Theorem 13.8

A. Björner, *Topological methods*, p. 1865.

Let `p` be a prime number and `n ≥ 1`. The space `X_{n,p}` consists of `p` copies of the ball of
dimension `n(p - 1)` with identified boundaries. The point `(y, r, q)` is the point with the norm
`r` and the direction `y` in the ball with the number `q`; the numbers are the elements of `ℤ/p`. A
map `ν` of the boundary sphere to itself extends to `X_{n,p}` by `ν(y, r, q) = (ν(y), r, q + 1)`.
-/

public section

open Metric Function TopologicalSpace unitInterval TopComb.BorsukUlamForms

namespace TopologicalMethods

/-- The space `X_{n,p}` (p. 1865): `p` balls of dimension `n(p - 1)` with a common boundary. -/
abbrev BallSpace (n p : ℕ) : Type :=
  GluedBalls (ZMod p) (EuclideanSpace ℝ (Fin (n * (p - 1))))

/-- The sphere of dimension `n(p - 1) - 1`, the common boundary of the balls of `X_{n,p}`. -/
abbrev BoundarySphere (n p : ℕ) : Type :=
  sphere (0 : EuclideanSpace ℝ (Fin (n * (p - 1)))) 1

/-- The point `(y, r, q)` of `X_{n,p}` (p. 1865), with `y` in the sphere, `0 ≤ r ≤ 1` and `q` in
`ℤ/p`: the point `r y` of the ball with the number `q`. -/
@[expose] noncomputable def ballPoint {n p : ℕ} (y : BoundarySphere n p) (r : I) (q : ZMod p) :
    BallSpace n p :=
  GluedBalls.mk q (GluedBalls.scale r y)

/-- **Section 13, the space `X_{n,p}`** (p. 1865), for `n ≥ 1` and `p ≥ 2`: its points are the
triples `(y, r, q)`. Two triples are the same point if and only if they have the same `r`, the same
`y` or `r = 0`, and the same `q` or `r = 1`. The space is compact, Hausdorff, and
`(n(p - 1) - 1)`-connected. -/
theorem section_13_ball_space {n p : ℕ} (hn : 1 ≤ n) (hp : 2 ≤ p) :
    (∀ x : BallSpace n p, ∃ y r q, ballPoint y r q = x) ∧
      (∀ (y y' : BoundarySphere n p) (r r' : I) (q q' : ZMod p),
        ballPoint y r q = ballPoint y' r' q' ↔
          r = r' ∧ ((r : ℝ) = 0 ∨ y = y') ∧ (q = q' ∨ (r : ℝ) = 1)) ∧
      Continuous (fun a : BoundarySphere n p × I × ZMod p => ballPoint a.1 a.2.1 a.2.2) ∧
      CompactSpace (BallSpace n p) ∧ T2Space (BallSpace n p) ∧
      IsConnBelow (n * (p - 1)) (BallSpace n p) := by
  have : NeZero p := ⟨by omega⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin (n * (p - 1)))) := by
    refine Module.finrank_pos_iff (R := ℝ).1 ?_
    rw [finrank_euclideanSpace_fin]
    exact Nat.mul_pos hn (by omega)
  refine ⟨fun x => ?_, fun y y' r r' q q' => GluedBalls.mk_scale_eq_mk_scale, ?_, ?_,
    inferInstance, ?_⟩
  · obtain ⟨q, x, rfl⟩ := GluedBalls.exists_mk x
    obtain ⟨r, y, rfl⟩ := GluedBalls.exists_scale x
    exact ⟨y, r, q, rfl⟩
  · refine GluedBalls.continuous_mk.comp (continuous_snd.snd.prodMk (Continuous.subtype_mk ?_ _))
    exact (continuous_subtype_val.comp continuous_snd.fst).smul
      (continuous_subtype_val.comp continuous_fst)
  · exact inferInstanceAs (CompactSpace (Quotient (gluedBallsSetoid _ _)))
  · simpa using GluedBalls.isConnBelow (ι := ZMod p)
      (E := EuclideanSpace ℝ (Fin (n * (p - 1))))

/-- **Section 13, the map of the boundary sphere** (p. 1865): for a prime number `p` there is a map
`ν` of the sphere of dimension `n(p - 1) - 1` to itself without fixed points such that `νᵖ = id`. -/
theorem section_13_boundary_map {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ∃ ν : BoundarySphere n p → BoundarySphere n p,
      Continuous ν ∧ ν^[p] = id ∧ ∀ y, ν y ≠ y :=
  exists_sphere_map_of_prime hp n

/-- The map of `X_{n,p}` is determined by the map of the boundary sphere. -/
private theorem eq_shift {n p : ℕ} (hn : 1 ≤ n) (hp : 2 ≤ p)
    {ν₀ : BoundarySphere n p → BoundarySphere n p} {ν : BallSpace n p → BallSpace n p}
    (hν : ∀ y r q, ν (ballPoint y r q) = ballPoint (ν₀ y) r (q + 1)) :
    ν = GluedBalls.shift ν₀ := by
  funext x
  obtain ⟨y, r, q, rfl⟩ := (section_13_ball_space hn hp).1 x
  rw [hν]
  exact (GluedBalls.shift_mk_scale ν₀ q r y).symm

/-- **Section 13, the extension to `X_{n,p}`** (p. 1865): let `ν` be a map of the sphere of
dimension `n(p - 1) - 1` to itself without fixed points and with `νᵖ = id`, for `n ≥ 1` and `p ≥ 2`.
There is exactly one map of `X_{n,p}` to itself with `ν(y, r, q) = (ν(y), r, q + 1)`. It is
continuous, has no fixed points, and its `p`-th power is the identity. -/
theorem section_13_extended_map {n p : ℕ} (hn : 1 ≤ n) (hp : 2 ≤ p)
    {ν : BoundarySphere n p → BoundarySphere n p} (hν : Continuous ν) (h : ν^[p] = id)
    (hfix : ∀ y, ν y ≠ y) :
    (∃! ν' : BallSpace n p → BallSpace n p,
      ∀ y r q, ν' (ballPoint y r q) = ballPoint (ν y) r (q + 1)) ∧
      ∀ ν' : BallSpace n p → BallSpace n p,
        (∀ y r q, ν' (ballPoint y r q) = ballPoint (ν y) r (q + 1)) →
          Continuous ν' ∧ ν'^[p] = id ∧ ∀ x, ν' x ≠ x := by
  refine ⟨⟨GluedBalls.shift ν, fun y r q => GluedBalls.shift_mk_scale ν q r y,
    fun ν' h' => eq_shift hn hp h'⟩, fun ν' h' => ?_⟩
  rw [eq_shift hn hp h']
  exact ⟨GluedBalls.continuous_shift hν, GluedBalls.shift_iterate_eq_id h,
    GluedBalls.shift_ne_self (by omega) hfix⟩

/-- **Section 13, the case `p = 2`** (p. 1865): with the antipodal map on the boundary sphere,
`X_{n,2}` is the antipodality space `(Sⁿ, α)`, for `n ≥ 1`: there is a homeomorphism `X_{n,2} → Sⁿ`
that carries the extension of `y ↦ -y` to the antipodal map. -/
theorem section_13_two_balls {n : ℕ} (hn : 1 ≤ n) {ν : BallSpace n 2 → BallSpace n 2}
    (hν : ∀ y r q, ν (ballPoint y r q) = ballPoint (-y) r (q + 1)) :
    ∃ e : BallSpace n 2 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      ∀ x, e (ν x) = -e x := by
  rw [eq_shift hn le_rfl (ν₀ := fun y => -y) hν]
  have key : ∀ m, m = n → ∃ e : GluedBalls (ZMod 2) (EuclideanSpace ℝ (Fin m)) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      ∀ x, e (GluedBalls.shift (fun y => -y) x) = -e x := by
    rintro _ rfl
    exact ⟨GluedBalls.sphereHomeomorph, GluedBalls.sphereHomeomorph_shift⟩
  exact key _ (by omega)

/-- **Theorem 13.8** (Bárány, Shlosman and Szűcs, p. 1865): let `p` be a prime number, `n ≥ 1`, and
let `ν : X_{n,p} → X_{n,p}` be the extension of a map `ν` of the boundary sphere with `νᵖ = id`. For
every map `f : X_{n,p} → ℝⁿ` there is a point `x` with `f(x) = f(ν(x)) = … = f(νᵖ⁻¹(x))`. It is not
used that `ν` has no fixed points. -/
theorem theorem_13_8 {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    {ν₀ : BoundarySphere n p → BoundarySphere n p} (hν₀ : Continuous ν₀) (h : ν₀^[p] = id)
    {ν : BallSpace n p → BallSpace n p}
    (hν : ∀ y r q, ν (ballPoint y r q) = ballPoint (ν₀ y) r (q + 1))
    {f : BallSpace n p → EuclideanSpace ℝ (Fin n)} (hf : Continuous f) :
    ∃ x, ∀ i < p, f (ν^[i] x) = f x := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := GluedBalls.exists_forall_iterate_shift_eq hν₀ h ⟨f, hf⟩
  exact ⟨x, fun i _ => by rw [eq_shift hn hp.two_le hν]; exact hx i⟩

end TopologicalMethods
