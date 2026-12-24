module

public import TopComb.TransformationGroups.KnotManifoldCells
public import TopComb.Cech.SmithFixed
public import TopComb.Cech.SmithGysin
public import TopComb.Cech.Finitistic

/-!
# Real and complex multiples: orbit spaces of the pairs of parallel vectors

The base cases of the vanishing theorem for the spaces `P(w, V)` of pairs of parallel vectors
(`TopComb.ParallelPairs`), used for Section V.11 of G. E. Bredon, *Introduction to Compact
Transformation Groups* (Academic Press, 1972). Let `w : Z → ℂ` be a map on a compact Hausdorff
space and `Q = {w = 0}`.

* `Cech.isAcyclicPair_of_involution`: for an involution on `X` with fixed set `F`, if
  `(X/G, F)` is acyclic mod 2, so is `(X, F)`; this follows from the Smith sequence.
* `Cech.isAcyclicPair_of_circle`: for a semifree action of the circle on `X` with fixed set `F`, if
  `(X/T, F)` is acyclic, so is `(X, F)`; this follows from the Smith–Gysin sequence.
* `TopComb.ParallelPairs.isAcyclicPair_real`: `P(w, ℝ)` is a double covering of `Z` branched along
  `Q`, so `(P(w, ℝ), Q)` is acyclic mod 2 if `(Z, Q)` is.
* `TopComb.ParallelPairs.isAcyclicPair_complex`: the circle acts semifreely on `P(w, ℂ)` with orbit
  space `Z` and fixed set `Q`, so `(P(w, ℂ), Q)` is acyclic if `(Z, Q)` is, for all coefficients.
-/

@[expose] public section

noncomputable section

open Set Metric Topology MulAction TopComb.Cech

namespace TopComb

universe u v

namespace Cech

theorem isAcyclicPair_fixedPoints {G : Type*} [Group G] {X : Type u} [TopologicalSpace X]
    [MulAction G X] {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) :
    IsAcyclicPair M (fixedPoints G X) (Subtype.val ⁻¹' fixedPoints G X) := fun i =>
  subsingleton_cohomology_of_eq_univ (eq_univ_of_forall fun x => x.2) .rel M i

/-- **Involutions**: if `(X/G, F)` is acyclic mod 2 for the fixed set `F` of a group `G` of order
two, so is `(X, F)`. -/
theorem isAcyclicPair_of_involution {G : Type*} [Group G] {X : Type u} [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] [ParacompactSpace X] [T2Space X]
    (hG : Nat.card G = 2) {M : ModuleCat.{u} (ZMod 2)}
    (h : IsAcyclicPair M (orbitRel.Quotient G X)
      (Quotient.mk (orbitRel G X) '' fixedPoints G X)) :
    IsAcyclicPair M X (fixedPoints G X) := fun n => by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact two_ne_zero)
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 (by rw [hG]; exact one_lt_two)
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hgen : ∀ x : G, x ∈ Subgroup.zpowers g := fun x => mem_zpowers_of_prime_card hG hg
  have hσ : Subsingleton (smithCohomology G X (A := fixedPoints G X) smul_fixedPoints_subset .rel 2
      g (2 - 1) M n) := by
    have := h n
    refine (smithSigmaOrbitCohomologyIso (A := fixedPoints G X) smul_fixedPoints_subset M hG hgen
      n).toLinearEquiv.toEquiv.subsingleton_congr.2 ?_
    rw [union_self]
    exact h n
  have hF := isAcyclicPair_fixedPoints (G := G) (X := X) M n
  have hc : IsClosed (fixedPoints G X) := by
    simp only [fixedPoints, ofPred_forall]
    exact isClosed_iInter fun g => isClosed_eq (continuous_const_smul g) continuous_id
  refine (cohomologyIsoCovering (G := G) .rel (fixedPoints G X) M
    n).toLinearEquiv.toEquiv.subsingleton_congr.1 (subsingleton_of_forall_eq 0 fun x => ?_)
  obtain ⟨y, rfl⟩ := (exact_smithCohomologyProjection_fixedInclusion X
    smul_fixedPoints_subset 2
    M hc hG hgen le_rfl le_rfl n x).1 (Prod.ext (Subsingleton.elim (α := smithCohomology G X
      (A := fixedPoints G X) smul_fixedPoints_subset .rel 2 g (2 - 1) M n) _ _)
      (Subsingleton.elim (α := cohomology PUnit.{1} (fixedPoints G X) _ M n) _ _))
  rw [Subsingleton.elim y 0, map_zero]

/-- **Semifree circle actions**: if `(X/T, F)` is acyclic for the fixed set `F` of a semifree
action of the circle on a compact space, so is `(X, F)`. -/
theorem isAcyclicPair_of_circle {X : Type u} [TopologicalSpace X] [MulAction Circle X]
    [ContinuousSMul Circle X] [CompactSpace X] [T2Space X] [T2Space (orbitRel.Quotient Circle X)]
    {R : Type v} [CommRing R] {M : ModuleCat.{max u v} R}
    (hfree : ∀ (g : Circle) (x : X), x ∉ fixedPoints Circle X → g • x = x → g = 1)
    (h : IsAcyclicPair M (orbitRel.Quotient Circle X)
      (orbitMk Circle X '' fixedPoints Circle X)) :
    IsAcyclicPair M X (fixedPoints Circle X) := by
  have hB : Finitistic (orbitRel.Quotient Circle X) := finitistic_of_compactSpace
  have hA := smul_fixedPoints_subset (G := Circle) (X := X)
  have hc : IsClosed (fixedPoints Circle X) := by
    simp only [fixedPoints, ofPred_forall]
    exact isClosed_iInter fun g => isClosed_eq (continuous_const_smul g) continuous_id
  have hO : ∀ n, Subsingleton (cohomology PUnit.{1} (orbitRel.Quotient Circle X)
      (orbitMk Circle X '' fixedPoints Circle X ∪ orbitMk Circle X '' fixedPoints Circle X)
        M n) := fun n => by
    rw [union_self]
    exact h n
  have hF := isAcyclicPair_fixedPoints (G := Circle) (X := X) M
  rintro (_ | n)
  · have := hF 0
    have := hO 0
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨y, rfl⟩ := (exact_smithGysinPullback_restrict_zero M hA hc
      (subsingleton_cohomology_orbitCylAug_union M hfree hB hA hc one_lt_two) x).1
      (Subsingleton.elim _ _)
    rw [Subsingleton.elim y 0, map_zero]
  · have := hF (n + 1)
    have := hO (n + 1)
    have := hO n
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨y, rfl⟩ := (exact_smithGysin₁ M hA hc (semifreeThomIso M hfree hB hA hc) n x).1
      (Subsingleton.elim _ _)
    rw [Subsingleton.elim y 0, map_zero]

end Cech

namespace ParallelPairs

variable {Z : Type} [TopologicalSpace Z] {w : C(Z, ℂ)} {𝕜 : Type} [RCLike 𝕜]

theorem add_mul_I_sq {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (p : ParallelPairs w V) {e : V} {α β : ℝ} (he : ‖e‖ = 1) (h₁ : p.1.2.1 = α • e)
    (h₂ : p.1.2.2 = β • e) : (α + β * Complex.I) ^ 2 = w p.1.1 := by
  have hn : ∀ γ : ℝ, ‖γ • e‖ ^ 2 = γ ^ 2 := fun γ => by
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
  obtain ⟨-, h₃, h₄⟩ := p.2
  rw [h₁, h₂, hn, hn] at h₃
  rw [h₁, h₂, ← add_smul, hn, hn, hn] at h₄
  refine Complex.ext ?_ ?_
  · rw [← h₃]
    simp [pow_two]
  · rw [← h₄]
    simp [pow_two]
    ring

/-- **The projection `P(w, 𝕜) → Z` is onto.** -/
theorem surjective_base : Function.Surjective (base w 𝕜) := fun z => by
  obtain ⟨s, hs⟩ := IsSquare.exists_sq (w z) (IsAlgClosed.isSquare _)
  have h : ‖w z‖ = s.re ^ 2 + s.im ^ 2 := by
    rw [hs, norm_pow, Complex.sq_norm, Complex.normSq_apply]
    ring
  refine ⟨⟨(z, (s.re : 𝕜), (s.im : 𝕜)), ?_, ?_, ?_⟩, rfl⟩
  · simp only [RCLike.norm_ofReal, sq_abs, h]
  · simp only [RCLike.norm_ofReal, sq_abs]
    rw [hs, pow_two s, Complex.mul_re]
    ring
  · simp only [← RCLike.ofReal_add, RCLike.norm_ofReal, sq_abs]
    rw [hs, pow_two s, Complex.mul_im]
    ring

/-- **The fibres of `P(w, 𝕜) → Z`** are the orbits of the group of scalars of norm one. -/
theorem exists_norm_eq_one_mul {p q : ParallelPairs w 𝕜} (h : p.1.1 = q.1.1) :
    ∃ c : 𝕜, ‖c‖ = 1 ∧ c * p.1.2.1 = q.1.2.1 ∧ c * p.1.2.2 = q.1.2.2 := by
  obtain ⟨e, α, β, he, h₁, h₂⟩ := exists_unit p
  obtain ⟨e', α', β', he', h₁', h₂'⟩ := exists_unit q
  have hsq := add_mul_I_sq p he h₁ h₂
  rw [h, ← add_mul_I_sq q he' h₁' h₂'] at hsq
  have he0 : e ≠ 0 := norm_ne_zero_iff.1 (he ▸ one_ne_zero)
  have hdiv : ‖e' / e‖ = 1 := by rw [norm_div, he, he', div_one]
  have key : ∀ γ : ℝ, e' / e * (γ • e) = γ • e' := fun γ => by
    rw [mul_smul_comm, div_mul_cancel₀ _ he0]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
  · have ha : α = α' := by simpa using congrArg Complex.re h
    have hb : β = β' := by simpa using congrArg Complex.im h
    exact ⟨e' / e, hdiv, by rw [h₁, h₁', key, ha], by rw [h₂, h₂', key, hb]⟩
  · have ha : α = -α' := by simpa using congrArg Complex.re h
    have hb : β = -β' := by simpa using congrArg Complex.im h
    exact ⟨-(e' / e), by rw [norm_neg, hdiv], by rw [h₁, h₁', neg_mul, key, ha, neg_smul, neg_neg],
      by rw [h₂, h₂', neg_mul, key, hb, neg_smul, neg_neg]⟩

/-- Multiplication of a pair by a scalar of norm one. -/
def rotate (c : 𝕜) (hc : ‖c‖ = 1) (p : ParallelPairs w 𝕜) : ParallelPairs w 𝕜 :=
  map (AddMonoidHom.mulLeft c) (fun x => by
    rw [AddMonoidHom.coe_mulLeft, norm_mul, hc, one_mul]) p

/-- The two-element group acts on `P(w, ℝ)` by signs. -/
instance : MulAction ℤˣ (ParallelPairs w ℝ) where
  smul ε p := rotate ((ε : ℤ) : ℝ) (by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp) p
  one_smul p := Subtype.ext (Prod.ext rfl (Prod.ext (by change ((1 : ℤ) : ℝ) * _ = _; simp)
    (by change ((1 : ℤ) : ℝ) * _ = _; simp)))
  mul_smul ε δ p := Subtype.ext (Prod.ext rfl (Prod.ext
    (by change (((ε * δ : ℤˣ) : ℤ) : ℝ) * _ = (ε : ℤ) * ((δ : ℤ) * _); push_cast; ring)
    (by change (((ε * δ : ℤˣ) : ℤ) : ℝ) * _ = (ε : ℤ) * ((δ : ℤ) * _); push_cast; ring)))

/-- The circle acts on `P(w, ℂ)` by multiplication. -/
instance : MulAction Circle (ParallelPairs w ℂ) where
  smul c p := rotate (c : ℂ) c.norm_coe p
  one_smul _ := Subtype.ext (Prod.ext rfl (Prod.ext (one_mul _) (one_mul _)))
  mul_smul _ _ _ := Subtype.ext (Prod.ext rfl (Prod.ext (mul_assoc _ _ _) (mul_assoc _ _ _)))

instance : ContinuousConstSMul ℤˣ (ParallelPairs w ℝ) where
  continuous_const_smul ε := by
    refine continuous_map (AddMonoidHom.mulLeft ((ε : ℤ) : ℝ)) (fun x => ?_) ?_
    · rw [AddMonoidHom.coe_mulLeft, norm_mul]
      rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
    · exact continuous_const.mul continuous_id

instance : ContinuousSMul Circle (ParallelPairs w ℂ) where
  continuous_smul := by
    have hv : Continuous fun p : Circle × ParallelPairs w ℂ => p.2.1 :=
      continuous_subtype_val.comp continuous_snd
    have hc : Continuous fun p : Circle × ParallelPairs w ℂ => (p.1 : ℂ) :=
      continuous_subtype_val.comp continuous_fst
    exact Continuous.subtype_mk ((continuous_fst.comp hv).prodMk
      ((hc.mul (continuous_fst.comp (continuous_snd.comp hv))).prodMk
        (hc.mul (continuous_snd.comp (continuous_snd.comp hv))))) _

section Orbit

variable {G : Type*} [Group G] [MulAction G (ParallelPairs w 𝕜)]

/-- **The orbit space is `Z`** for a group whose orbits are the fibres of `P(w, 𝕜) → Z`. -/
def orbitHomeomorph [CompactSpace Z] [T2Space Z] [ProperSpace 𝕜]
    (h : ∀ p q : ParallelPairs w 𝕜, p.1.1 = q.1.1 ↔ ∃ g : G, g • q = p) :
    orbitRel.Quotient G (ParallelPairs w 𝕜) ≃ₜ Z :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
    (Quotient.lift (base w 𝕜) fun p q hpq => (h p q).2 hpq) (by
      refine ⟨fun a b => ?_, fun z => ?_⟩
      · refine Quotient.inductionOn₂ a b fun p q hpq => Quotient.sound ((h p q).1 hpq)
      · obtain ⟨p, hp⟩ := surjective_base (w := w) (𝕜 := 𝕜) z
        exact ⟨Quotient.mk _ p, hp⟩))
    (Continuous.quotient_lift (continuous_base w 𝕜) _)

theorem isAcyclicPair_orbit [CompactSpace Z] [T2Space Z] [ProperSpace 𝕜] {R : Type v} [CommRing R]
    {M : ModuleCat.{v} R} (h : ∀ p q : ParallelPairs w 𝕜, p.1.1 = q.1.1 ↔ ∃ g : G, g • q = p)
    (hZ : IsAcyclicPair M Z {z | w z = 0}) :
    IsAcyclicPair M (orbitRel.Quotient G (ParallelPairs w 𝕜))
      (Quotient.mk (orbitRel G (ParallelPairs w 𝕜)) '' zeros w 𝕜) := by
  refine hZ.of_homeomorph (orbitHomeomorph h).symm ?_
  rw [Homeomorph.preimage_symm]
  ext z
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact hp
  · intro hz
    obtain ⟨p, rfl⟩ := surjective_base (w := w) (𝕜 := 𝕜) z
    exact ⟨_, ⟨p, hz, rfl⟩, rfl⟩

end Orbit

variable [CompactSpace Z] [T2Space Z]

omit [CompactSpace Z] [T2Space Z] in
theorem fixedPoints_real : fixedPoints ℤˣ (ParallelPairs w ℝ) = zeros w ℝ := by
  ext p
  refine ⟨fun h => ?_, fun h ε => ?_⟩
  · have h' : (-1 : ℤˣ) • p = p := h _
    have h₁ : ((-1 : ℤ) : ℝ) * p.1.2.1 = p.1.2.1 := congrArg (fun q => q.1.2.1) h'
    have h₂ : ((-1 : ℤ) : ℝ) * p.1.2.2 = p.1.2.2 := congrArg (fun q => q.1.2.2) h'
    push_cast at h₁ h₂
    have h₃ : p.1.2.1 = 0 := by linarith
    have h₄ : p.1.2.2 = 0 := by linarith
    refine norm_eq_zero.1 ?_
    rw [← p.2.1, h₃, h₄]
    simp
  · obtain ⟨h₁, h₂⟩ := eq_zero_of_mem_zeros h
    refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))
    · change ((ε : ℤ) : ℝ) * p.1.2.1 = p.1.2.1
      rw [h₁, mul_zero]
    · change ((ε : ℤ) : ℝ) * p.1.2.2 = p.1.2.2
      rw [h₂, mul_zero]

/-- **Double coverings**: `(P(w, ℝ), Q)` is acyclic mod 2 if `(Z, Q)` is. -/
theorem isAcyclicPair_real {M : ModuleCat.{0} (ZMod 2)} (hZ : IsAcyclicPair M Z {z | w z = 0}) :
    IsAcyclicPair M _ (zeros w ℝ) := by
  have h := isAcyclicPair_orbit (G := ℤˣ) (w := w) (𝕜 := ℝ) (fun p q => ⟨fun hpq => ?_, ?_⟩) hZ
  · rw [← fixedPoints_real] at h ⊢
    exact isAcyclicPair_of_involution (by rw [Nat.card_eq_fintype_card]; rfl) h
  · obtain ⟨c, hc, h₁, h₂⟩ := exists_norm_eq_one_mul hpq.symm
    rcases eq_or_eq_neg_of_abs_eq (b := (1 : ℝ)) hc with rfl | rfl
    · refine ⟨1, Subtype.ext (Prod.ext hpq.symm (Prod.ext ?_ ?_))⟩
      · rw [one_smul, ← h₁, one_mul]
      · rw [one_smul, ← h₂, one_mul]
    · refine ⟨-1, Subtype.ext (Prod.ext hpq.symm (Prod.ext ?_ ?_))⟩
      · rw [← h₁]
        change ((-1 : ℤ) : ℝ) * _ = _
        push_cast
        rfl
      · rw [← h₂]
        change ((-1 : ℤ) : ℝ) * _ = _
        push_cast
        rfl
  · rintro ⟨g, rfl⟩
    rfl

/-- **Circle actions**: `(P(w, ℂ), Q)` is acyclic if `(Z, Q)` is. -/
theorem isAcyclicPair_complex {R : Type v} [CommRing R] {M : ModuleCat.{v} R}
    (hZ : IsAcyclicPair M Z {z | w z = 0}) : IsAcyclicPair M _ (zeros w ℂ) := by
  have horb : ∀ p q : ParallelPairs w ℂ, p.1.1 = q.1.1 ↔ ∃ g : Circle, g • q = p := by
    refine fun p q => ⟨fun hpq => ?_, ?_⟩
    · obtain ⟨c, hc, h₁, h₂⟩ := exists_norm_eq_one_mul hpq.symm
      exact ⟨⟨c, mem_sphere_zero_iff_norm.2 hc⟩, Subtype.ext (Prod.ext hpq.symm (Prod.ext h₁ h₂))⟩
    · rintro ⟨g, rfl⟩
      rfl
  have h := isAcyclicPair_orbit horb hZ
  have hfree : ∀ (g : Circle) (p : ParallelPairs w ℂ), p ∉ zeros w ℂ → g • p = p → g = 1 := by
    intro g p hp hg
    have h₁ : (g : ℂ) * p.1.2.1 = p.1.2.1 := congrArg (fun q => q.1.2.1) hg
    have h₂ : (g : ℂ) * p.1.2.2 = p.1.2.2 := congrArg (fun q => q.1.2.2) hg
    by_contra hg1
    have hg1 : (g : ℂ) ≠ 1 := fun h => hg1 (Circle.ext h)
    refine hp (norm_eq_zero.1 ?_)
    have hz : ∀ x : ℂ, (g : ℂ) * x = x → x = 0 := fun x hx => by
      by_contra hx0
      exact hg1 (mul_right_cancel₀ hx0 (hx.trans (one_mul x).symm))
    rw [← p.2.1, hz _ h₁, hz _ h₂]
    simp
  have hfix : fixedPoints Circle (ParallelPairs w ℂ) = zeros w ℂ := by
    ext p
    refine ⟨fun h => ?_, fun h g => ?_⟩
    · by_contra hp
      have h1 := hfree (Circle.exp Real.pi) p hp (h _)
      have h2 := congrArg (fun c : Circle => (c : ℂ).re) h1
      norm_num [Circle.coe_exp] at h2
    · obtain ⟨h₁, h₂⟩ := eq_zero_of_mem_zeros h
      refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))
      · change (g : ℂ) * p.1.2.1 = p.1.2.1
        rw [h₁, mul_zero]
      · change (g : ℂ) * p.1.2.2 = p.1.2.2
        rw [h₂, mul_zero]
  have : T2Space (orbitRel.Quotient Circle (ParallelPairs w ℂ)) :=
    (orbitHomeomorph horb).symm.t2Space
  rw [← hfix] at h ⊢ hfree
  exact isAcyclicPair_of_circle hfree h

end ParallelPairs

end TopComb
