module

public import TopComb.Cohomology.BorelEulerFree
public import TopComb.Cohomology.BorelGradedLerayHirsch

/-!
# The fixed points of a cohomology sphere, in singular cohomology

Let `G = ℤ/p` act on a space `X` which is a cohomology sphere for singular cohomology with
coefficients in `𝔽_p`, and assume the hypotheses of the localization theorem for `X^G`.

* `TopComb.BorelEuler.transgression_eq_zero`: if there is a fixed point, the transgression of an
  orientation of `X` is zero, because the operators of the periodic resolution vanish on the
  cochains of the fixed point set;
* `TopComb.BorelEuler.isEmpty_or_sphereAction`: the fixed point set is empty or a cohomology sphere
  of a dimension `r ≤ n`. Hence the hypotheses `SphereAction` of the theory of Euler classes hold
  without an assumption on `X^G`;
* `TopComb.BorelEuler.SphereAction.even_sub`: for odd `p` the difference of the dimensions is even.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology

namespace TopComb.BorelEuler

open BorelCyclicDegrees Volovikov.Periodicity
open CyclicCohomologyRing (Coh)

variable {p : ℕ} [Fact p.Prime]

section Transgression

/-- On a space with trivial action the operators of the periodic resolution are zero. -/
lemma cyclicOp_eq_zero_of_trivial {D : TopCat.{0}} [MulAction (Cg p) D]
    [ContinuousConstSMul (Cg p) D] (hD : ∀ (g : Cg p) (x : D), g • x = x) (a : Bool) {n : ℕ}
    (x : Cc p D n) : cyclicOp a n x = 0 := by
  have hs (g : Cg p) : pbC (shift D g) x = x := by
    rw [show shift D g = 𝟙 D from TopCat.ext (hD g)]
    exact cochain_ext fun σ ↦ by rw [val_pbC, CategoryTheory.Functor.map_id]; rfl
  cases a
  · rw [cyclicOp_false, normC, Finset.sum_congr rfl fun g _ ↦ hs g, Finset.sum_const,
      Finset.card_univ, Fintype.card_multiplicative, ZMod.card, ← Nat.cast_smul_eq_nsmul (ZMod p),
      ZMod.natCast_self, zero_smul]
  · rw [cyclicOp_true, diff, hs, sub_self]

/-- On a space with trivial action a cochain transgresses only to zero. -/
lemma eq_zero_of_transgresses {D : TopCat.{0}} [MulAction (Cg p) D] [ContinuousConstSMul (Cg p) D]
    (hD : ∀ (g : Cg p) (x : D), g • x = x) {a : Bool} {n : ℕ} {x : Cc p D n} {z : Cc p D 0}
    (h : transgresses a n x z) : z = 0 := by
  induction n generalizing a with
  | zero => exact h.symm.trans (cyclicOp_eq_zero_of_trivial hD a x)
  | succ n ih =>
    obtain ⟨y, -, hy⟩ := h
    exact ih hy

variable {X : Type} [TopologicalSpace X] [MulAction (Cg p) X] [ContinuousConstSMul (Cg p) X] {n : ℕ}

/-- **The transgression vanishes if there is a fixed point.** -/
theorem transgression_eq_zero (h : IsSphere p X n) (hF : Nonempty (Fixed p X)) (x : Reduced p X n) :
    transgression h x = 0 := by
  obtain ⟨z, -, hz⟩ := transgression_spec h x
  let j : TopCat.of (Fixed p X) ⟶ TopCat.of X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  have h0 := eq_zero_of_transgresses (D := TopCat.of (Fixed p X)) (fixed_trivial p X)
    (hz.pull j fun g ↦ TopCat.ext fun x ↦ rfl)
  rw [show pbC j (transgression h x • one (TopCat.of X)) =
    transgression h x • pbC j (one (TopCat.of X)) from (pullC j 0).map_smul _ _, pbC_one] at h0
  refine (smul_eq_zero.1 h0).resolve_right fun h1 ↦ ?_
  have e := congrArg (fun v ↦ val v (TopCat.toSSetObj₀Equiv.symm hF.some)) h1
  simp only [val_one, val_zero] at e
  exact one_ne_zero e

/-- A cohomology sphere with a fixed point is totally non-homologous to zero in the Borel
construction. -/
theorem fiberRestriction_surjective_of_nonempty (h : IsSphere p X n) (hF : Nonempty (Fixed p X))
    (i : ℕ) : Function.Surjective (fiberRestriction p X i) :=
  have ⟨_, hx⟩ := h.exists_orientation
  surjective_of_transgression_zero h hx (transgression_eq_zero h hF _) i

end Transgression

section Betti

/-- A nonempty space whose Betti numbers have the sum two and vanish above `n` is a cohomology
sphere. -/
lemma exists_isSphere_of_bettiSum {Y : Type} [TopologicalSpace Y] [Nonempty Y] {n : ℕ}
    (hf : ∀ i, FiniteDimensional (ZMod p) (H p (TopCat.of Y) i))
    (hv : ∀ i, n < i → Subsingleton (H p (TopCat.of Y) i)) (hb : bettiSum p Y n = 2) :
    ∃ r ≤ n, IsSphere p Y r := by
  let f (i : ℕ) : ℕ := Module.finrank (ZMod p) (H p (TopCat.of Y) i)
  have h0 : 0 < f 0 := by
    have : Nontrivial (H p (TopCat.of Y) 0) := ⟨_, _, Volovikov.singularCohomologyZeroOne_ne_zero
      (F := ZMod p) (X := TopCat.of Y) (Classical.arbitrary Y)⟩
    exact Module.finrank_pos
  have hs (i : ℕ) (hi : f i = 0) : Subsingleton (H p (TopCat.of Y) i) :=
    Module.finrank_zero_iff.1 hi
  have hsum : f 0 + ∑ i ∈ Finset.range n, f (i + 1) = 2 := by
    rw [add_comm, ← Finset.sum_range_succ']
    exact hb
  by_cases h2 : f 0 = 2
  · have hz : ∑ i ∈ Finset.range n, f (i + 1) = 0 := by omega
    rw [Finset.sum_eq_zero_iff] at hz
    refine ⟨0, n.zero_le, h2, fun h ↦ absurd h (lt_irrefl 0), fun j hj _ ↦ ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    by_cases hjn : j < n
    · exact hs _ (hz j (Finset.mem_range.2 hjn))
    · exact hv _ (by omega)
  · have hz : ∑ i ∈ Finset.range n, f (i + 1) = 1 := by omega
    obtain ⟨r, hr, hr1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hz.trans_ne one_ne_zero)
    rw [← Finset.add_sum_erase _ _ hr] at hz
    have hz' : ∑ i ∈ (Finset.range n).erase r, f (i + 1) = 0 := by omega
    rw [Finset.sum_eq_zero_iff] at hz'
    refine ⟨r + 1, Finset.mem_range.1 hr, ?_, fun _ ↦ ?_, fun j hj hjr ↦ ?_⟩
    · change f 0 = _
      rw [ite_eq_right r.succ_ne_zero]
      omega
    · change f (r + 1) = 1
      omega
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      by_cases hjn : j < n
      · exact hs _ (hz' j (Finset.mem_erase.2 ⟨fun e ↦ hjr (congrArg _ e), Finset.mem_range.2 hjn⟩))
      · exact hv _ (by omega)

end Betti

section Fixed

variable {X : Type} [TopologicalSpace X] [MulAction (Cg p) X] [ContinuousConstSMul (Cg p) X]
  [T2Space X] {n r : ℕ}

/-- **The fixed points of a cohomology sphere** (P. A. Smith), in singular cohomology and under the
hypotheses of the localization theorem: the fixed point set of an action of `ℤ/p` on a cohomology
sphere of dimension `n` is empty or a cohomology sphere of a dimension `r ≤ n`. -/
theorem isEmpty_or_sphereAction (h : IsSphere p X n) {t : Coh p 2} (ht : t ≠ 0)
    (htaut : IsBorelTaut (Fp p) (fixedSetSubMulAction (Cg p) X))
    (hfin : IsFiniteSType (ZMod p) {a | BorelClass.Powers ⟨2, t⟩ a}
      (subMulActionCompl (fixedSetSubMulAction (Cg p) X))) :
    IsEmpty (Fixed p X) ∨ ∃ r ≤ n, SphereAction p X n r := by
  rcases isEmpty_or_nonempty (Fixed p X) with hF | hF
  · exact .inl hF
  have hb := (betti_eq_iff_surjective p X ht h.vanish h.finite htaut hfin).2
    (fiberRestriction_surjective_of_nonempty h hF)
  obtain ⟨r, hr, hS⟩ := exists_isSphere_of_bettiSum
    (dimension_fixed p X ht h.vanish h.finite htaut hfin).1
    (vanishing_fixed p X h.vanish ht htaut hfin) (hb.trans h.betti)
  exact .inr ⟨r, hr, h, hS, htaut, t, ht, hfin⟩

omit [MulAction (Cg p) X] [ContinuousConstSMul (Cg p) X] [T2Space X] in
/-- For odd `p` the odd part of the cohomology of a sphere vanishes exactly in even dimensions. -/
lemma IsSphere.ordinaryGrade_one_eq_zero_iff (hp : p ≠ 2) (h : IsSphere p X n) :
    ordinaryGrade p X 1 = 0 ↔ Even n := by
  constructor
  · intro h0
    by_contra hn
    have hn' := Nat.not_even_iff_odd.1 hn
    have : Nontrivial (H p (TopCat.of X) n) :=
      Module.nontrivial_of_finrank_pos (R := ZMod p) (by rw [h.2.1 hn'.pos]; exact one_pos)
    obtain ⟨x, hx⟩ := exists_ne (0 : H p (TopCat.of X) n)
    have h1 := LinearMap.congr_fun h0 (inclOrdinary p X n x)
    rw [ordinaryGrade_apply, gradeCoeff, degreeModTwo, ite_eq_right hp,
      ite_eq_left ((ZMod.natCast_eq_one_iff_odd).2 hn'), one_smul, LinearMap.zero_apply] at h1
    exact hx (DirectSum.of_injective (β := H p (TopCat.of X)) n (h1.trans (map_zero _).symm))
  · intro hn
    refine DirectSum.linearMap_ext _ fun i ↦ LinearMap.ext fun x ↦ ?_
    change ordinaryGrade p X 1 (inclOrdinary p X i x) = 0
    rw [ordinaryGrade_apply]
    rcases Nat.even_or_odd i with hi | hi
    · rw [gradeCoeff, degreeModTwo, ite_eq_right hp, (ZMod.natCast_eq_zero_iff_even).2 hi,
        ite_eq_right zero_ne_one, zero_smul]
    · have := h.2.2 i hi.pos (by rintro rfl; exact Nat.not_even_iff_odd.2 hi hn)
      rw [Subsingleton.elim x 0, map_zero, smul_zero]

/-- **For odd `p` the dimensions of a cohomology sphere and of its fixed point set differ by an even
number.** -/
theorem SphereAction.even_sub (h : SphereAction p X n r) (hp : p ≠ 2) : Even (n - r) := by
  obtain ⟨t, ht, hf⟩ := h.finiteType
  have : Nontrivial (Coh p 1) := Module.nontrivial_of_finrank_pos (R := ZMod p)
    (by rw [CyclicCohomologyRing.finrank_coh]; exact one_pos)
  obtain ⟨s, hs⟩ := exists_ne (0 : Coh p 1)
  obtain ⟨l, -, hb, hc⟩ := exists_graded_comparison p ht hs X h.taut hf h.sphere.finite
    h.sphere.vanish h.betti_eq
  have h1 : ordinaryGrade p X 1 = 0 ↔ ordinaryGrade p (Fixed p X) 1 = 0 := by
    constructor
    · intro h0
      have e := hc 1
      rw [h0, LinearMap.comp_zero] at e
      exact LinearMap.ext fun y ↦ by
        obtain ⟨y, rfl⟩ := hb.2 y
        exact (LinearMap.congr_fun e y).symm
    · intro h0
      have e := hc 1
      rw [h0, LinearMap.zero_comp] at e
      exact LinearMap.ext fun y ↦ hb.1 ((LinearMap.congr_fun e y).trans (map_zero _).symm)
  rw [h.sphere.ordinaryGrade_one_eq_zero_iff hp, h.fixed.ordinaryGrade_one_eq_zero_iff hp] at h1
  exact (Nat.even_sub h.le).2 h1

end Fixed

end TopComb.BorelEuler
