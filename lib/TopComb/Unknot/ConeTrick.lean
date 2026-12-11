module

public import TopComb.Unknot.Glue

@[expose] public section

/-!
# `Sₙ` from `Pₙ₊₁` by coning

A `(q, n)` sphere pair `(S, T)` is the boundary of its cone `(a * S, a * T)` from an apex `a` in a
new direction, and that cone is a proper `(q+1, n+1)` ball pair of the same codimension. So `Pₙ₊₁`
makes the cone standard, and the boundary of a standard ball pair is a standard sphere pair, by the
definition of the latter. This gives `Sₙ` with **no ball-complement input** and no local flatness:
`TopComb.unknotSphereStmt_of_succ : UnknotBallStmt (n + 1) → UnknotSphereStmt n`.

Inside Zeeman's induction this does not replace E1. There `S_{n−1}` is needed to prove `Pₙ`
(local flatness, B3), so `Sₙ ← Pₙ₊₁` would be circular. For every consumer outside the induction
(U3, U3′, DS/LML), which assumes all `Pₘ`, it does replace E1.

## Main results

* `TopComb.plBoundary_coneSet`: the PL boundary of the cone on a PL sphere is the sphere.
* `TopComb.IsSpherePair.isStdSpherePair_of_unknotBall`, `TopComb.unknotSphereStmt_of_succ`.

## References

* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology* (1972), Ch. 1 (cones).
-/

noncomputable section

open Set TauCeti

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- A PL `m`-sphere is PL homeomorphic to the model sphere `crossSphere (m+1)`. -/
theorem IsPLSphere.nonempty_plEquiv_crossSphere {m : ℕ} {S : Set E} (hS : IsPLSphere m S) :
    Nonempty (PLEquiv (crossSphere (m + 1)) S) := by
  obtain ⟨e₀⟩ := isPLSphere_crossSphere m
  obtain ⟨e⟩ := hS
  exact ⟨e₀.symm.trans e⟩

/-- **The boundary of a cone on a PL sphere is the sphere.** -/
theorem plBoundary_coneSet {m : ℕ} {S : Set E} (hS : IsPLSphere m S) {a : E}
    (ha : IsConeInjective a S) : plBoundary (m + 1) (coneSet a S) = S := by
  obtain ⟨φ⟩ := hS.nonempty_plEquiv_crossSphere
  obtain ⟨Φ, -, hΦb, -⟩ := exists_coneExtension_model_zero φ ha
  rw [Φ.plBoundary_target (isPLBall_crossBall _), plBoundary_crossBall]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [hΦb x hx]
    exact Subtype.coe_prop _
  · intro hy
    refine ⟨⟨_, crossSphere_subset_crossBall (φ.toHomeomorph.symm ⟨y, hy⟩).2⟩,
      (φ.toHomeomorph.symm ⟨y, hy⟩).2, ?_⟩
    rw [hΦb _ (φ.toHomeomorph.symm ⟨y, hy⟩).2]
    simp

/-! ### The cone in a new direction -/

omit [FiniteDimensional ℝ E] in
/-- The apex `(0, 1)` sees every subset of `E × 0` injectively. -/
theorem isConeInjective_inl (X : Set E) :
    IsConeInjective ((0 : E), (1 : ℝ)) ((fun x => ((x : E), (0 : ℝ))) '' X) := by
  rintro _ ⟨y, -, rfl⟩ _ ⟨y', -, rfl⟩ t - t' - h
  have h2 := congrArg Prod.snd h
  have h1 := congrArg Prod.fst h
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, smul_eq_mul, mul_one] at h1 h2
  have htt : t = t' := by linarith
  subst htt
  rcases eq_or_ne t 0 with rfl | ht
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, by rw [smul_right_injective E ht h1]⟩

/-- The PL homeomorphism `X ≅ X × 0`. -/
def plEquivInl (X : Set E) : PLEquiv X ((fun x => ((x : E), (0 : ℝ))) '' X) :=
  PLEquiv.ofInverse (fun x => (x, (0 : ℝ))) Prod.fst
    (isPLOn_continuousAffineMap (ContinuousLinearMap.inl ℝ E ℝ).toContinuousAffineMap X)
    (isPLOn_continuousAffineMap (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap _)
    (mapsTo_image _ _) (by rintro _ ⟨x, hx, rfl⟩; exact hx) (fun _ _ => rfl)
    (by rintro _ ⟨x, -, rfl⟩; rfl)

omit [FiniteDimensional ℝ E] in
theorem plEquivInl_apply (X : Set E) (x : X) :
    ((plEquivInl X).toHomeomorph x : E × ℝ) = ((x : E), 0) :=
  rfl

/-- **`Sₙ` from `Pₙ₊₁`, for one sphere pair.** -/
theorem IsSpherePair.isStdSpherePair_of_unknotBall {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {q n : ℕ} (hP : UnknotBallStmt (n + 1))
    (hq : n + 3 ≤ q) {S T : Set E} (h : IsSpherePair q n S T) : IsStdSpherePair q n S T := by
  obtain ⟨hS, hT, hTS⟩ := h
  set ι : E → E × ℝ := fun x => (x, 0)
  set S' := ι '' S
  set T' := ι '' T
  have hT'S' : T' ⊆ S' := image_mono hTS
  set a : E × ℝ := ((0 : E), (1 : ℝ))
  have haS : IsConeInjective a S' := isConeInjective_inl S
  have haT : IsConeInjective a T' := isConeInjective_inl T
  have hS' : IsPLSphere q S' := hS.of_plEquiv (plEquivInl S)
  have hT' : IsPLSphere n T' := hT.of_plEquiv (plEquivInl T)
  set B := coneSet a S'
  set D := coneSet a T'
  have hDB : D ⊆ B := by
    rintro _ ⟨y, hy, t, ht, rfl⟩
    exact ⟨y, hT'S' hy, t, ht, rfl⟩
  have hbB : plBoundary (q + 1) B = S' := plBoundary_coneSet hS' haS
  have hbD : plBoundary (n + 1) D = T' := plBoundary_coneSet hT' haT
  -- `D ∩ S' = T'`
  have hDS : D ∩ S' = T' := by
    ext z
    constructor
    · rintro ⟨⟨y, hy, t, ht, rfl⟩, ⟨x, -, hx⟩⟩
      obtain ⟨w, hwT, rfl⟩ := hy
      have h2 := congrArg Prod.snd hx
      simp only [ι, a, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, smul_eq_mul,
        mul_one] at h2
      have ht1 : t = 1 := by linarith
      subst ht1
      have : (1 : ℝ) • ι w + (1 - 1 : ℝ) • a = ι w := by simp
      rw [this]
      exact ⟨w, hwT, rfl⟩
    · intro hz
      exact ⟨⟨z, hz, 1, ⟨zero_le_one, le_rfl⟩, by simp⟩, hT'S' hz⟩
  have hpair : IsProperBallPair (q + 1) (n + 1) B D :=
    ⟨⟨hS'.isPLBall_coneSet haS, hT'.isPLBall_coneSet haT, hDB⟩, by rw [hbB, hbD, hDS]⟩
  obtain ⟨-, -, e, he⟩ := hP (q + 1) (by omega) (E × ℝ) B D hpair
  -- the boundary of the standard pair
  have hs := e.mapsPair_crossSphere_plBoundary
  rw [hbB] at hs
  let b := e.restrictPair crossSphere_subset_crossBall
    (hbB ▸ plBoundary_subset (q + 1) B) hs
  have hb : b.MapsPair (coordSub (q + 1) (n + 1)) T' := fun x => by
    rw [PLEquiv.restrictPair_apply, ← he ⟨x, crossSphere_subset_crossBall x.2⟩]
    have hxS : (e.toHomeomorph ⟨x, crossSphere_subset_crossBall x.2⟩ : E × ℝ) ∈ S' :=
      (hs _).2 x.2
    constructor
    · intro hxT
      exact (hDS.ge hxT).1
    · intro hxD
      exact hDS.le ⟨hxD, hxS⟩
  have hinl : (plEquivInl S).MapsPair T T' := fun x => by
    rw [plEquivInl_apply]
    constructor
    · rintro ⟨w, hw, hw'⟩
      have : w = x := congrArg Prod.fst hw'
      exact this ▸ hw
    · intro hx
      exact ⟨x, hx, rfl⟩
  exact ⟨by omega, hTS, b.trans (plEquivInl S).symm, hb.trans hinl.symm⟩

/-- **`Sₙ` from `Pₙ₊₁`** (no ball-complement input). -/
theorem unknotSphereStmt_of_succ {n : ℕ} (hP : UnknotBallStmt (n + 1)) : UnknotSphereStmt n :=
  fun _ hq _ _ _ _ _ _ h => h.isStdSpherePair_of_unknotBall hP hq

end TopComb
