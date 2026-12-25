module

public import TopComb.StiefelWhitney.Classes
public import TopComb.Cohomology.Flags.RealCut
public import TopComb.Covering.Pullback

/-!
# The Whitney sum formula

For vector bundles `E`, `E'` over `X`, given as families of projections,
`w_n(E ⊕ E') = ∑_{i + j = n} w_i(E) w_j(E')` (`ProjectionBundle.HasRank.sw_sum`), or
`w(E ⊕ E') = w(E) w(E')` for the total classes (`ProjectionBundle.HasRank.totalSW_sum`).

The projective bundle `P(E ⊕ E')` is covered by the open sets of the lines spanned by `(v, v')` with
`v ≠ 0` and with `v' ≠ 0`. On the first set `(v, v') ↦ v` is a map to `P(E)` which pulls the class
`x` back to the class `x`, so the polynomial of the Stiefel–Whitney classes of `E` vanishes there;
likewise for `E'` and the second set. The product of the two polynomials vanishes at the class `x`
of `E ⊕ E'`, and uniqueness gives the formula. No splitting principle is needed. See A. Hatcher,
*Vector Bundles and K-Theory*, Theorem 3.1.
-/

@[expose] public section

noncomputable section

open Module Topology
open TopComb.Height TopComb.Height.DoubleCover
open TopComb.Postnikov (pull pull_comp)

namespace TopComb.ProjectionBundle

variable {X V W : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-! ### Partially defined maps of projective bundles -/

section Partial

variable {Y : Type} [TopologicalSpace Y] {S : ProjectionBundle X W} {E : ProjectionBundle Y V}
  {g : C(X, Y)}

/-- Let `L x` be a continuous family of linear maps from the fibres of `S` over `x` to the fibres of
`E` over `g x`, and let `U ⊆ P(S)` be a set of lines on which `L` is not zero. Then `L` induces a
map `U → P(E)` over `g` that pulls the class `x` of `E` back to the class `x` of `S`. -/
theorem exists_partial_projMap (L : C(X, W →L[ℝ] V))
    (hL : ∀ x, ∀ v ∈ S.fiber x, L x v ∈ E.fiber (g x)) (U : Set S.Projective)
    (hU : ∀ z : S.Sph, S.line z ∈ U → L z.pt z.vec ≠ 0) :
    ∃ ρ : C(U, E.Projective), E.toBase.comp ρ = (g.comp S.toBase).comp (.subtypeVal U) ∧
      pull ρ R 1 E.taut = pull (ContinuousMap.subtypeVal U) R 1 S.taut := by
  let i : C(U, S.Projective) := .subtypeVal U
  let D := ConnectedCover.Pull S.isCover i
  let s : C(D, S.Sph) := ConnectedCover.Pull.snd S.isCover i
  have hq := ConnectedCover.Pull.quotient S.isCover i
  have hs : ∀ a : D, S.line (s a) = i (ConnectedCover.Pull.fst S.isCover i a) :=
    fun a => a.2.symm
  have h0 : ∀ a : D, L (s a).pt (s a).vec ≠ 0 := fun a => hU _ (by
    rw [hs]
    exact Subtype.property _)
  have hc : Continuous fun a : D => L (s a).pt (s a).vec :=
    (L.continuous.comp (Sph.continuous_pt.comp s.continuous)).clm_apply
      (Sph.continuous_vec.comp s.continuous)
  let f : C(D, E.Sph) :=
    ⟨fun a => .of (g (s a).pt) (‖L (s a).pt (s a).vec‖⁻¹ • L (s a).pt (s a).vec)
      ((E.fiber _).smul_mem _ (hL _ _ (s a).vec_mem)) (norm_smul_inv_norm (h0 a)),
      Sph.continuous_iff.2 ⟨g.continuous.comp (Sph.continuous_pt.comp s.continuous),
        (hc.norm.inv₀ fun a => norm_ne_zero_iff.2 (h0 a)).smul hc⟩⟩
  have hf : ∀ a, f ((-1 : ℤˣ) • a) = (-1 : ℤˣ) • f a := fun a => by
    have h1 : s ((-1 : ℤˣ) • a) = (-1 : ℤˣ) • s a := rfl
    refine Sph.ext rfl ?_
    rw [Sph.vec_neg_one_smul]
    change ‖L (s ((-1 : ℤˣ) • a)).pt (s ((-1 : ℤˣ) • a)).vec‖⁻¹ •
      L (s ((-1 : ℤˣ) • a)).pt (s ((-1 : ℤˣ) • a)).vec =
        -(‖L (s a).pt (s a).vec‖⁻¹ • L (s a).pt (s a).vec)
    rw [h1, Sph.vec_neg_one_smul, Sph.pt_smul, map_neg, norm_neg, smul_neg]
  refine ⟨coverMap hq E.isCover f hf, ?_, ?_⟩
  · ext u
    obtain ⟨a, rfl⟩ := hq.surjective u
    rw [ContinuousMap.comp_apply, coverMap_apply, toBase_line]
    change g (s a).pt = g (S.toBase (i (ConnectedCover.Pull.fst S.isCover i a)))
    rw [← hs, toBase_line]
  · exact (pull_coverMap hq E.isCover f hf).trans
      (w₁_natural hq S.isCover s i hs fun _ => rfl).symm

/-- If a polynomial over `H*(X; 𝔽₂)` vanishes at the class `x` of `E`, then its value at the class
`x` of `S` restricts to zero on every set `U ⊆ P(S)` as in `exists_partial_projMap`. -/
theorem pullRing_eval₂_eq_zero {E : ProjectionBundle X V} (L : C(X, W →L[ℝ] V))
    (hL : ∀ x, ∀ v ∈ S.fiber x, L x v ∈ E.fiber x) (U : Set S.Projective)
    (hU : ∀ z : S.Sph, S.line z ∈ U → L z.pt z.vec ≠ 0) (q : Polynomial (HRing X))
    (hq : q.eval₂ (pullRing E.toBase) E.tautRing = 0) :
    pullRing (ContinuousMap.subtypeVal U) (q.eval₂ (pullRing S.toBase) S.tautRing) = 0 := by
  obtain ⟨ρ, h1, h2⟩ := exists_partial_projMap (g := .id X) L hL U hU
  have h3 : (pullRing (ContinuousMap.subtypeVal U)).comp (pullRing S.toBase) =
      (pullRing ρ).comp (pullRing E.toBase) := RingHom.ext fun z => by
    rw [RingHom.comp_apply, RingHom.comp_apply, ← pullRing_comp, ← pullRing_comp, h1]
    rfl
  rw [Polynomial.hom_eval₂, h3, tautRing, pullRing_cls, ← h2, ← pullRing_cls,
    ← Polynomial.hom_eval₂]
  exact (congrArg _ hq).trans (map_zero _)

end Partial

/-- The value of the polynomial `∑ w_i T^{r-i}` at classes of degree one is homogeneous of degree
`r`. -/
theorem HasRank.exists_eval₂_eq [FiniteDimensional ℝ V] {E : ProjectionBundle X V} {r : ℕ}
    (hr : E.HasRank r) {P : Type} [TopologicalSpace P] (f : C(P, X)) (t : H P 1) :
    ∃ e : H P r, hr.swPoly.eval₂ (pullRing f) (cls 1 t) = cls r e := by
  have h : hr.swPoly.eval₂ (pullRing f) (cls 1 t) ∈ LinearMap.range (cls (X := P) r) := by
    rw [swPoly, Polynomial.eval₂_finsetSum]
    refine Submodule.sum_mem _ fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    refine ⟨cup (show i + (r - i) = r by omega) (pull f R i (hr.sw i)) (mono t (r - i)), ?_⟩
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, pullRing_cls, ← cls_mono,
      cls_mul]
  obtain ⟨e, he⟩ := h
  exact ⟨e, he.symm⟩

section Sum

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] {E : ProjectionBundle X V}
  {E' : ProjectionBundle X W} {r s : ℕ}

omit [FiniteDimensional ℝ V] in
/-- The set of lines of `S` on which a continuous family of linear maps is not zero is open. -/
theorem isOpen_setOf_op_ne_zero {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (S : ProjectionBundle X V) (L : C(X, V →L[ℝ] U)) :
    IsOpen {y : S.Projective | ∃ z, S.line z = y ∧ L z.pt z.vec ≠ 0} := by
  have h : {y : S.Projective | ∃ z, S.line z = y ∧ L z.pt z.vec ≠ 0} =
      S.line '' {z | L z.pt z.vec ≠ 0} := by
    ext y
    exact exists_congr fun z => and_comm
  rw [h]
  exact S.isCover.isOpenQuotientMap.isOpenMap _ (isOpen_ne_fun
    ((L.continuous.comp Sph.continuous_pt).clm_apply Sph.continuous_vec) continuous_const)

omit [FiniteDimensional ℝ V] in
/-- A family of linear maps does not vanish at the representatives of the lines on which it is not
zero. -/
theorem op_ne_zero_of_mem {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (S : ProjectionBundle X V) (L : C(X, V →L[ℝ] U)) (z : S.Sph)
    (hz : S.line z ∈ {y : S.Projective | ∃ z, S.line z = y ∧ L z.pt z.vec ≠ 0}) :
    L z.pt z.vec ≠ 0 := by
  obtain ⟨z', h, h0⟩ := hz
  rcases (S.line_eq_line_iff.1 h) with ⟨h1, h2 | h2⟩
  · rwa [h1, h2] at h0
  · rw [h1, h2, map_neg] at h0
    exact neg_ne_zero.1 h0

/-- **The Whitney sum formula for the polynomials** `∑ w_i T^{r-i}`. -/
theorem HasRank.swPoly_sum (hr : E.HasRank r) (hs : E'.HasRank s) :
    (hr.sum hs).swPoly = hr.swPoly * hs.swPoly := by
  let S := E.sum E'
  let L : C(X, WithLp 2 (V × W) →L[ℝ] V) := .const X (WithLp.fstL 2 ℝ V W)
  let L' : C(X, WithLp 2 (V × W) →L[ℝ] W) := .const X (WithLp.sndL 2 ℝ V W)
  let U := {y : S.Projective | ∃ z, S.line z = y ∧ L z.pt z.vec ≠ 0}
  let U' := {y : S.Projective | ∃ z, S.line z = y ∧ L' z.pt z.vec ≠ 0}
  have hc : ∀ y, y ∈ U ∨ y ∈ U' := fun y => by
    obtain ⟨z, rfl⟩ := S.line_surjective y
    by_contra! h
    refine z.vec_ne_zero (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
    · exact not_not.1 fun h0 => h.1 ⟨z, rfl, h0⟩
    · exact not_not.1 fun h0 => h.2 ⟨z, rfl, h0⟩
  have h1 := pullRing_eval₂_eq_zero (S := S) (E := E) L (fun x v hv => (E.mem_fiber_sum.1 hv).1) U
    (S.op_ne_zero_of_mem L) hr.swPoly hr.eval₂_swPoly
  have h2 := pullRing_eval₂_eq_zero (S := S) (E := E') L' (fun x v hv => (E.mem_fiber_sum.1 hv).2)
    U' (S.op_ne_zero_of_mem L') hs.swPoly hs.eval₂_swPoly
  obtain ⟨e, he⟩ := hr.exists_eval₂_eq S.toBase S.taut
  obtain ⟨e', he'⟩ := hs.exists_eval₂_eq S.toBase S.taut
  rw [tautRing, he, pullRing_cls] at h1
  rw [tautRing, he', pullRing_cls] at h2
  refine ((hr.sum hs).eq_swPoly (Polynomial.natDegree_mul_le_of_le hr.natDegree_swPoly_le
    hs.natDegree_swPoly_le) ?_ ?_).symm
  · rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hr.natDegree_swPoly_le hs.natDegree_swPoly_le,
      hr.coeff_swPoly_rank, hs.coeff_swPoly_rank, mul_one]
  · rw [Polynomial.eval₂_mul]
    change hr.swPoly.eval₂ (pullRing S.toBase) (cls 1 S.taut) *
      hs.swPoly.eval₂ (pullRing S.toBase) (cls 1 S.taut) = 0
    rw [he, he', cls_mul rfl, cup_eq_zero_of_cover rfl (S.isOpen_setOf_op_ne_zero L)
      (S.isOpen_setOf_op_ne_zero L') (Set.eq_univ_of_forall hc) e e'
      (cls_injective _ (h1.trans (map_zero _).symm))
      (cls_injective _ (h2.trans (map_zero _).symm)), map_zero]

/-- **The Whitney sum formula** for the total classes, `w(E ⊕ E') = w(E) w(E')`. -/
theorem HasRank.totalSW_sum (hr : E.HasRank r) (hs : E'.HasRank s) :
    (hr.sum hs).totalSW = hr.totalSW * hs.totalSW := by
  rw [← eval_one_swPoly, swPoly_sum, Polynomial.eval_mul, eval_one_swPoly, eval_one_swPoly]

/-- **The Whitney sum formula** `w_n(E ⊕ E') = ∑_{i + j = n} w_i(E) ⌣ w_j(E')`. -/
theorem HasRank.sw_sum (hr : E.HasRank r) (hs : E'.HasRank s) (n : ℕ) :
    (hr.sum hs).sw n = ∑ p : {p : ℕ × ℕ // p ∈ Finset.antidiagonal n},
      cup (Finset.mem_antidiagonal.1 p.2) (hr.sw p.1.1) (hs.sw p.1.2) := by
  rw [← totalSW_apply, totalSW_sum hr hs, mul_apply_antidiagonal]
  exact Finset.sum_congr rfl fun p _ => congrArg₂ (fun a b => cup _ a b)
    (hr.totalSW_apply _) (hs.totalSW_apply _)

/-- Adding a trivial bundle does not change the Stiefel–Whitney classes. -/
theorem HasRank.sw_sum_trivial (hr : E.HasRank r) (hs : (trivial X W).HasRank s) (n : ℕ) :
    (hr.sum hs).sw n = hr.sw n := by
  rw [← totalSW_apply, totalSW_sum hr hs, totalSW_trivial, mul_one, totalSW_apply]

end Sum

end TopComb.ProjectionBundle
