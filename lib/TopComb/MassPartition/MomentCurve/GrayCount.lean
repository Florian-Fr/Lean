module

public import TopComb.MassPartition.MomentCurve.PolyCurve
public import TopComb.MassPartition.MomentCurve.GrayZeros

/-!
# Equipartitions of intervals on a moment curve and equiparting matrices

Theorem 1.3 of P. V. M. Blagojević, F. Frick, A. Haase, G. M. Ziegler, *Hyperplane mass partitions
via relative equivariant obstruction theory* (arXiv:1509.02959). Let `γ` be a polynomial curve in
`ℝ^d` (`PolyCurve d`, for instance the moment curve), `I_l = [a_l, b_l]` (`l < j`, `j ≥ 1`)
ordered disjoint parameter intervals carrying the masses `γ.intervalMass a_l b_l`, and
`q₁, …, q_ℓ` distinct parameters left of the intervals, with `k d = (2^k − 1) j + ℓ` and `ℓ ≤ d`.

`intervalEquiparts γ a b q` is the set of `k`-tuples `x` of oriented hyperplanes (points of
`S^d`) equiparting all interval masses, one of which passes through the points `γ(q_m)`; it is
invariant under the hyperoctahedral group `W_k`, which acts by renumbering and reorienting the
hyperplanes (`instMulActionWkSphereTuple`). The sign matrix `curveSignMatrix γ a b x` records the
sides of the hyperplanes along the dyadic subdivisions of the intervals into `2^k` pieces.

* `isEquipartingMatrix_curveSignMatrix` (**Lemma 4.2**): the sign matrix of an equipartition is an
  `ℓ`-equiparting matrix;
* `exists_mem_intervalEquiparts` (**Lemma 4.1**): every `ℓ`-equiparting matrix is the sign matrix
  of an equipartition;
* `curveSignMatrix_injOn`, `curveSignMatrix_smul`: an equipartition is determined by its sign
  matrix, and the sign matrix is `W_k`-equivariant;
* `intervalEquipartsEquiv`: hence a `W_k`-equivariant bijection between the equipartitions and
  the `ℓ`-equiparting matrices;
* `card_orbits_intervalEquiparts` (**Theorem 1.3**): the number of equipartitions up to
  renumbering and reorientation of the hyperplanes is the number `numEquiparting j k d ℓ` of
  non-equivalent `ℓ`-equiparting matrices.
-/

@[expose] public section

noncomputable section

open Finset Polynomial MeasureTheory
open TopComb.Products TopComb.GrayCode

namespace TopComb.MassPartition

variable {j k d ℓ : ℕ}

/-! ### The action of `W_k` on `k`-tuples of oriented hyperplanes -/

/-- `W_k` acts on `k`-tuples of oriented hyperplanes by `wkAct`: it renumbers the hyperplanes and
reverses the orientation of some of them. -/
instance instMulActionWkSphereTuple : MulAction (Wk k) (Fin k → Examples.Sphere d) where
  smul := wkAct
  one_smul := isGroupAct_wkAct.one
  mul_smul := isGroupAct_wkAct.mul

theorem wk_smul_sphereTuple (g : Wk k) (x : Fin k → Examples.Sphere d) : g • x = wkAct g x := rfl

theorem coe_signFlip_sphere (b : ZMod 2) (v : Examples.Sphere d) :
    ((signFlip b v : Examples.Sphere d) : EuclideanSpace ℝ (Fin (d + 1))) =
      signFlip b (v : EuclideanSpace ℝ (Fin (d + 1))) := by
  rcases zmod_two_eq_zero_or_one b with rfl | rfl <;> simp

theorem walshSign_mul_hypValue_signFlip (b c : ZMod 2) (v : EuclideanSpace ℝ (Fin (d + 1)))
    (y : E d) : walshSign b * hypValue (signFlip c v) y = walshSign (b + c) * hypValue v y := by
  rcases zmod_two_eq_zero_or_one c with rfl | rfl
  · simp
  · simp [hypValue_neg, walshSign_add, walshSign_one]

/-- The orthants of renumbered and reoriented hyperplanes. -/
theorem orthant_wk_smul (g : Wk k) (x : Fin k → Examples.Sphere d) (β : Fin k → ZMod 2) :
    orthant (fun i => ((g • x) i : EuclideanSpace ℝ (Fin (d + 1)))) β =
      orthant (fun i => (x i : EuclideanSpace ℝ (Fin (d + 1))))
        ((β + Multiplicative.toAdd g.left) ∘ g.right) := by
  ext y
  simp only [orthant, Set.mem_ofPred_eq, wk_smul_sphereTuple, wkAct, coe_signFlip_sphere,
    walshSign_mul_hypValue_signFlip, Function.comp_apply, Pi.add_apply]
  constructor
  · intro h i
    simpa using h (g.right i)
  · intro h i
    simpa using h (g.right.symm i)

/-! ### Equipartitions of intervals -/

/-- The `k`-tuples of oriented hyperplanes that equipart the masses of the parameter intervals
`[a_l, b_l]` along `γ`, one of which passes through the points `γ(q_m)`. -/
def intervalEquiparts (γ : PolyCurve d) (a b : Fin j → ℝ) (q : Fin ℓ → ℝ) :
    SubMulAction (Wk k) (Fin k → Examples.Sphere d) where
  carrier := {x | (∀ l β, γ.intervalMass (a l) (b l)
      (orthant (fun i => (x i : EuclideanSpace ℝ (Fin (d + 1)))) β) = (2 ^ k)⁻¹) ∧
    ∃ r, ∀ m, hypValue (x r : EuclideanSpace ℝ (Fin (d + 1))) (γ.point (q m)) = 0}
  smul_mem' g x hx := by
    obtain ⟨hmass, r, hr⟩ := hx
    refine ⟨fun l β => ?_, g.right r, fun m => ?_⟩
    · rw [orthant_wk_smul]
      exact hmass l _
    · simp only [wk_smul_sphereTuple, wkAct, Equiv.symm_apply_apply, coe_signFlip_sphere]
      rcases zmod_two_eq_zero_or_one (Multiplicative.toAdd g.left (g.right r)) with h | h <;>
        simp [h, hypValue_neg, hr m]

theorem mem_intervalEquiparts {γ : PolyCurve d} {a b : Fin j → ℝ} {q : Fin ℓ → ℝ}
    {x : Fin k → Examples.Sphere d} :
    x ∈ intervalEquiparts γ a b q ↔
      (∀ l β, γ.intervalMass (a l) (b l)
        (orthant (fun i => (x i : EuclideanSpace ℝ (Fin (d + 1)))) β) = (2 ^ k)⁻¹) ∧
      ∃ r, ∀ m, hypValue (x r : EuclideanSpace ℝ (Fin (d + 1))) (γ.point (q m)) = 0 :=
  Iff.rfl

/-- The sign matrix of a `k`-tuple of oriented hyperplanes on the intervals `[a_l, b_l]` along
`γ`. -/
def curveSignMatrix (γ : PolyCurve d) (a b : Fin j → ℝ) (x : Fin k → Examples.Sphere d) :
    Fin j → Fin (2 ^ k) → Fin k → ZMod 2 :=
  signMatrix (fun i => γ.valPoly (x i)) a b

section Intervals

variable {γ : PolyCurve d} {a b : Fin j → ℝ} {q : Fin ℓ → ℝ}

theorem card_image_points (hq : Function.Injective q) :
    ((univ : Finset (Fin ℓ)).image q).card = ℓ := by
  rw [Finset.card_image_of_injective _ hq, Finset.card_univ, Fintype.card_fin]

theorem image_points_le (hqa : ∀ m l, q m ≤ a l) :
    ∀ z ∈ (univ : Finset (Fin ℓ)).image q, ∀ l, z ≤ a l := by
  intro z hz l
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hz
  exact hqa m l

/-- **Lemma 4.2 of arXiv:1509.02959, zero structure.** The polynomials of an equipartition have
the zero structure `GrayZeros`, and the blocks of its sign matrix are injective. -/
theorem grayZeros_of_mem_intervalEquiparts (hI : Intervals a b) (hq : Function.Injective q)
    (hqa : ∀ m l, q m ≤ a l) (hd : k * d = (2 ^ k - 1) * j + ℓ) {x : Fin k → Examples.Sphere d}
    (hx : x ∈ intervalEquiparts γ a b q) :
    ∃ r, GrayZeros (fun i => γ.valPoly (x i)) a b ((univ : Finset (Fin ℓ)).image q) r d ∧
      ∀ l, Function.Injective (curveSignMatrix γ a b x l) := by
  obtain ⟨hmass, r, hr⟩ := hx
  refine ⟨r, GrayZeros.of_measureReal_signRegion hI (fun i => γ.valPoly_ne_zero (sphere_ne_zero _))
    (fun i => γ.natDegree_valPoly_le _) (image_points_le hqa) (fun z hz => ?_)
    (by rw [card_image_points hq]; exact hd)
    (fun l β => (γ.intervalMass_orthant_eq_iff (hI.lt l) _ β).mp (hmass l β))⟩
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hz
  rw [← γ.hypValue_point]
  exact hr m

/-- **Lemma 4.2 of arXiv:1509.02959.** The sign matrix of an equipartition of the intervals, one
of whose hyperplanes passes through the `ℓ` points `γ(q_m)`, is an `ℓ`-equiparting matrix. -/
theorem isEquipartingMatrix_curveSignMatrix (hI : Intervals a b) (hq : Function.Injective q)
    (hqa : ∀ m l, q m ≤ a l) (hd : k * d = (2 ^ k - 1) * j + ℓ) {x : Fin k → Examples.Sphere d}
    (hx : x ∈ intervalEquiparts γ a b q) :
    IsEquipartingMatrix d ℓ (curveSignMatrix γ a b x) := by
  obtain ⟨r, hG, hinj⟩ := grayZeros_of_mem_intervalEquiparts hI hq hqa hd hx
  have := hG.isEquipartingMatrix_signMatrix hI (image_points_le hqa) hinj
  rwa [card_image_points hq] at this

theorem signVec_smul_pos {P : Fin k → ℝ[X]} {c : Fin k → ℝ} (hc : ∀ i, 0 < c i) (u : ℝ) :
    signVec (fun i => c i • P i) u = signVec P u := by
  funext i
  simp only [signVec, eval_smul, smul_eq_mul, signBit, mul_pos_iff_of_pos_left (hc i)]

theorem signRegion_smul_pos {P : Fin k → ℝ[X]} {c : Fin k → ℝ} (hc : ∀ i, 0 < c i) (s t : ℝ)
    (β : Fin k → ZMod 2) : signRegion (fun i => c i • P i) s t β = signRegion P s t β := by
  ext u
  simp only [signRegion, Set.mem_ofPred_eq, eval_smul, smul_eq_mul]
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  rw [mul_left_comm, mul_pos_iff_of_pos_left (hc i)]

/-- **Lemma 4.1 of arXiv:1509.02959.** Every `ℓ`-equiparting matrix is the sign matrix of an
equipartition of the intervals, one of whose hyperplanes passes through the `ℓ` points
`γ(q_m)`. -/
theorem exists_mem_intervalEquiparts (hI : Intervals a b) (hq : Function.Injective q)
    (hqa : ∀ m l, q m ≤ a l) (hℓ : ℓ ≤ d) {A : Fin j → Fin (2 ^ k) → Fin k → ZMod 2}
    (hA : IsEquipartingMatrix d ℓ A) :
    ∃ x ∈ intervalEquiparts γ a b q, curveSignMatrix γ a b x = A := by
  classical
  set Q := (univ : Finset (Fin ℓ)).image q
  have hQ : Q.card = ℓ := card_image_points hq
  have hQa := image_points_le hqa
  obtain ⟨hgray, hchain, r₀, hr₀, hr⟩ := hA
  have hcount : ∀ i, transitionCount A i + (if i = r₀ then Q.card else 0) = d := by
    intro i
    split_ifs with hi
    · subst hi; rw [hr₀, hQ]; omega
    · rw [hr i hi]; simp
  obtain ⟨hG, hsign⟩ := grayZeros_matrixPoly hI hQa hgray hchain hcount
  set P := matrixPoly a b A Q r₀
  choose p hp using fun i => γ.exists_valPoly_eq (P := P i) (hG.natDegree_eq i).le
  have hp0 : ∀ i, p i ≠ 0 := fun i h0 =>
    hG.ne_zero i (by rw [← hp i, h0]; exact map_zero γ.valPolyₗ)
  have hn : ∀ i, 0 < ‖p i‖⁻¹ := fun i => inv_pos.mpr (norm_pos_iff.mpr (hp0 i))
  let x : Fin k → Examples.Sphere d := fun i => ⟨‖p i‖⁻¹ • p i, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hp0 i))]⟩
  have hxP : (fun i => γ.valPoly (x i)) = fun i => ‖p i‖⁻¹ • P i := by
    funext i
    change γ.valPoly (‖p i‖⁻¹ • p i) = _
    rw [γ.valPoly_smul, hp i]
  have hinj : ∀ l, Function.Injective (signMatrix P a b l) := fun l => by
    rw [hsign]; exact (hgray l).1.1
  refine ⟨x, ⟨fun l β => ?_, r₀, fun m => ?_⟩, ?_⟩
  · rw [γ.intervalMass_orthant_eq_iff (hI.lt l), hxP, signRegion_smul_pos hn]
    exact hG.measureReal_signRegion hI hQa hinj l β
  · rw [γ.hypValue_point, congrFun hxP r₀, eval_smul, smul_eq_mul,
      hG.root_of_mem _ (Finset.mem_image_of_mem q (mem_univ m)), mul_zero]
  · rw [curveSignMatrix, hxP]
    funext l c
    simp only [signMatrix, signVec_smul_pos hn]
    exact congrFun (congrFun hsign l) c

/-- **The sign matrix is equivariant**: renumbering and reorienting the hyperplanes of an
equipartition permutes and inverts the rows of its sign matrix. -/
theorem curveSignMatrix_smul (hI : Intervals a b) (hq : Function.Injective q)
    (hqa : ∀ m l, q m ≤ a l) (hd : k * d = (2 ^ k - 1) * j + ℓ) {x : Fin k → Examples.Sphere d}
    (hx : x ∈ intervalEquiparts γ a b q) (g : Wk k) :
    curveSignMatrix γ a b (g • x) = g • curveSignMatrix γ a b x := by
  obtain ⟨r, hG, -⟩ := grayZeros_of_mem_intervalEquiparts hI hq hqa hd hx
  funext l c i
  change signBit _ = Multiplicative.toAdd g.left i + signBit _
  simp only [wk_smul_sphereTuple, wkAct, coe_signFlip_sphere]
  have hne := hG.eval_dyadicMid_ne_zero hI (image_points_le hqa) l c.isLt (g.right.symm i)
  rcases zmod_two_eq_zero_or_one (Multiplicative.toAdd g.left i) with h | h <;> rw [h]
  · simp
  · rw [signFlip_one, γ.valPoly_neg, eval_neg, signBit_neg hne, add_comm]

/-- **An equipartition is determined by its sign matrix.** -/
theorem curveSignMatrix_injOn (hI : Intervals a b) (hq : Function.Injective q)
    (hqa : ∀ m l, q m ≤ a l) (hd : k * d = (2 ^ k - 1) * j + ℓ) (hj : 1 ≤ j) :
    Set.InjOn (curveSignMatrix γ a b)
      (intervalEquiparts (k := k) γ a b q : Set (Fin k → Examples.Sphere d)) := by
  intro x hx y hy hxy
  obtain ⟨r, hG, -⟩ := grayZeros_of_mem_intervalEquiparts hI hq hqa hd hx
  obtain ⟨r', hG', -⟩ := grayZeros_of_mem_intervalEquiparts hI hq hqa hd hy
  set Q := (univ : Finset (Fin ℓ)).image q
  have hQa := image_points_le hqa
  set A := curveSignMatrix γ a b x
  -- the prescribed roots agree
  have hroots : ∀ i, matrixRoots a b A Q r i = matrixRoots a b A Q r' i := by
    by_cases hQ0 : Q.card = 0
    · intro i
      rw [Finset.card_eq_zero.mp hQ0]
      simp [matrixRoots]
    · have hrr : r = r' := by
        by_contra hne
        have h1 := hG.transitionCount_signMatrix hI hQa r
        have h2 := hG'.transitionCount_signMatrix hI hQa r
        simp only [↓reduceIte] at h1
        simp only [hne, ↓reduceIte] at h2
        change transitionCount A r = _ at h1
        rw [show signMatrix (fun i => γ.valPoly (y i)) a b = A from hxy.symm] at h2
        have hd0 : 0 < d := by
          rcases Nat.eq_zero_or_pos d with h0 | h0
          · rw [h0, mul_zero] at hd
            have : 1 ≤ 2 ^ k - 1 := by
              rcases Nat.eq_zero_or_pos k with hk | hk
              · subst hk; exact absurd r.isLt (Nat.not_lt_zero _)
              · have := Nat.one_lt_two_pow (Nat.pos_iff_ne_zero.mp hk); omega
            have : 1 ≤ (2 ^ k - 1) * j := Nat.one_le_iff_ne_zero.mpr
              (Nat.mul_ne_zero (by omega) (by omega))
            omega
          · exact h0
        omega
      intro i; rw [hrr]
  funext i
  have e1 := hG.roots_eq hI hQa i
  have e2 := hG'.roots_eq hI hQa i
  rw [show signMatrix (fun i => γ.valPoly (y i)) a b = A from hxy.symm, ← hroots i] at e2
  have hP := hG.eq_C_mul_rootPoly i
  have hP' := hG'.eq_C_mul_rootPoly i
  rw [e1] at hP
  rw [e2] at hP'
  set u := γ.valPoly (x i)
  set v := γ.valPoly (y i)
  have hlu : u.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (hG.ne_zero i)
  have hlv : v.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (hG'.ne_zero i)
  set c := v.leadingCoeff / u.leadingCoeff
  have hvu : v = c • u := by
    rw [hP', hP, smul_eq_C_mul, ← mul_assoc, ← C_mul]
    congr 2
    exact (div_mul_cancel₀ _ hlu).symm
  -- the factor is positive: the signs at the first gap midpoint agree
  set z := dyadicMid (a ⟨0, hj⟩) (b ⟨0, hj⟩) k 0
  have hz0 := hG.eval_dyadicMid_ne_zero hI hQa ⟨0, hj⟩ (Nat.two_pow_pos k) i
  have hz0' := hG'.eval_dyadicMid_ne_zero hI hQa ⟨0, hj⟩ (Nat.two_pow_pos k) i
  have hsame : signBit (v.eval z) = signBit (u.eval z) := by
    have := congrFun (congrFun (congrFun hxy ⟨0, hj⟩) ⟨0, Nat.two_pow_pos k⟩) i
    exact this.symm
  rw [signBit_eq_iff_mul_pos hz0' hz0] at hsame
  change 0 < v.eval z * u.eval z at hsame
  rw [hvu, eval_smul, smul_eq_mul, mul_assoc] at hsame
  have hc : 0 < c := by
    by_contra hc
    push Not at hc
    nlinarith [sq_nonneg (u.eval z), mul_self_pos.mpr hz0]
  -- hence `y i` is a positive multiple of `x i`, both of norm `1`
  have hyx : (y i : EuclideanSpace ℝ (Fin (d + 1))) = c • (x i : EuclideanSpace ℝ (Fin (d + 1))) :=
    γ.valPoly_injective (by rw [γ.valPoly_smul]; exact hvu)
  have hnorm := congrArg norm hyx
  rw [norm_smul, Real.norm_of_nonneg hc.le, (mem_sphere_zero_iff_norm.mp (y i).2),
    (mem_sphere_zero_iff_norm.mp (x i).2), mul_one] at hnorm
  apply Subtype.ext
  rw [hyx, ← hnorm, one_smul]

variable (γ a b q)

/-- **The `W_k`-equivariant bijection** between the equipartitions of the intervals, one of
whose hyperplanes passes through the points `γ(q_m)`, and the `ℓ`-equiparting matrices, given by
the sign matrix. -/
def intervalEquipartsEquiv (hI : Intervals a b) (hq : Function.Injective q)
    (hqa : ∀ m l, q m ≤ a l) (hd : k * d = (2 ^ k - 1) * j + ℓ) (hℓ : ℓ ≤ d) (hj : 1 ≤ j) :
    intervalEquiparts (k := k) γ a b q ≃ equipartingMatrices j k d ℓ :=
  Equiv.ofBijective (fun x => ⟨curveSignMatrix γ a b x,
      isEquipartingMatrix_curveSignMatrix hI hq hqa hd x.2⟩)
    ⟨fun x y h => Subtype.ext (curveSignMatrix_injOn hI hq hqa hd hj x.2 y.2
      (congrArg Subtype.val h)), fun A => by
        obtain ⟨x, hx, hxA⟩ := exists_mem_intervalEquiparts hI hq hqa hℓ A.2
        exact ⟨⟨x, hx⟩, Subtype.ext hxA⟩⟩

theorem intervalEquipartsEquiv_smul (hI : Intervals a b) (hq : Function.Injective q)
    (hqa : ∀ m l, q m ≤ a l) (hd : k * d = (2 ^ k - 1) * j + ℓ) (hℓ : ℓ ≤ d) (hj : 1 ≤ j)
    (g : Wk k) (x : intervalEquiparts (k := k) γ a b q) :
    intervalEquipartsEquiv γ a b q hI hq hqa hd hℓ hj (g • x) =
      g • intervalEquipartsEquiv γ a b q hI hq hqa hd hℓ hj x :=
  Subtype.ext (curveSignMatrix_smul hI hq hqa hd x.2 g)

/-- **Theorem 1.3 of arXiv:1509.02959.** Let `γ` be a polynomial curve in `ℝ^d` (such as the
moment curve), `[a_l, b_l]` (`l < j`, `j ≥ 1`) ordered disjoint parameter intervals carrying their
normalized Lebesgue masses, and `q₁, …, q_ℓ` distinct parameters left of the intervals, with
`k d = (2^k − 1) j + ℓ` and `ℓ ≤ d`. The number of `k`-tuples of oriented hyperplanes equiparting
the intervals, one of which passes through the points `γ(q_m)`, up to renumbering and reorientation
of the hyperplanes (the orbits of `W_k`), is the number of non-equivalent `ℓ`-equiparting
matrices. -/
theorem card_orbits_intervalEquiparts (hI : Intervals a b) (hq : Function.Injective q)
    (hqa : ∀ m l, q m ≤ a l) (hd : k * d = (2 ^ k - 1) * j + ℓ) (hℓ : ℓ ≤ d) (hj : 1 ≤ j) :
    Nat.card (MulAction.orbitRel.Quotient (Wk k) (intervalEquiparts (k := k) γ a b q)) =
      numEquiparting j k d ℓ := by
  set e := intervalEquipartsEquiv γ a b q hI hq hqa hd hℓ hj
  refine Nat.card_congr (Quotient.congr e fun x y => ?_)
  change x ∈ MulAction.orbit (Wk k) y ↔ e x ∈ MulAction.orbit (Wk k) (e y)
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g, (intervalEquipartsEquiv_smul γ a b q hI hq hqa hd hℓ hj g y).symm⟩
  · rintro ⟨g, hg⟩
    refine ⟨g, e.injective ?_⟩
    rw [intervalEquipartsEquiv_smul]
    exact hg

end Intervals

end TopComb.MassPartition
