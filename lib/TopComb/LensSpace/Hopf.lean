module

public import TopComb.LensSpace.Cells
public import TopComb.LensSpace.MapDegree
public import TopComb.GCW.HopfTheorem.Classification
import TopComb.GCW.HopfTheorem.Conjugation
import TopComb.GCW.HopfTheorem.DegreePullback

/-!
# The equivariant Hopf theorem for spheres of free representations of `ℤ/m`

Let `n = k + 1 ≥ 2`. The equivariant Hopf theorem (T. tom Dieck, *Transformation Groups*, II(4.11))
applies to the `ℤ/m`-spheres `S(r₁, …, rₙ)` and `S(s₁, …, sₙ)`: the action is free, the sphere is a
`ℤ/m`-complex of dimension `2n - 1`, and the translations have degree `1`. We obtain for the
degree of `ℤ/m`-maps `S(r) → S(s)`:

* `TopComb.LensSphere.degree_modEq_of_one_le`: any two degrees are congruent modulo `m`;
* `TopComb.LensSphere.exists_degree_eq_of_one_le`: every integer in this class is a degree;
* `TopComb.LensSphere.isGHomotopic_of_one_le`: `ℤ/m`-maps with the same degree are
  `ℤ/m`-homotopic.

The case `n = 1` is in `TopComb.LensSpace.Circle`.
-/

@[expose] public section

noncomputable section

open Metric Module TauCeti Set

namespace TopComb

namespace LensSphere

variable {m k : ℕ} [NeZero m] {ℓ r s : Fin (k + 1) → (ZMod m)ˣ}

local notation "Γ" => Multiplicative (ZMod m)

variable (ℓ) in
/-- The fixed point set of the trivial group. -/
def fixedHomeomorph {H : Subgroup Γ} (hH : H = ⊥) :
    LensSphere m ℓ ≃ₜ MulAction.fixedPoints H (LensSphere m ℓ) where
  toFun x := ⟨x, fun h ↦ by
    obtain rfl : h = 1 := Subtype.ext ((Subgroup.eq_bot_iff_forall H).1 hH h h.2)
    exact one_smul _ x⟩
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl

theorem mem_isotropyTypes_iff {H : Subgroup Γ} :
    H ∈ isotropyTypes Γ (LensSphere m ℓ) ↔ H = ⊥ := by
  constructor
  · rintro ⟨x, rfl⟩
    exact stabilizer_eq_bot x
  · rintro rfl
    exact ⟨(toSphere ℓ).symm (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype.some,
      stabilizer_eq_bot _⟩

theorem fixedAbove_bot : fixedAbove (⊥ : Subgroup Γ) (LensSphere m ℓ) = ∅ :=
  eq_empty_of_forall_notMem fun x hx ↦ hx.2 (stabilizer_eq_bot x)

section Dimension

variable {j : ℕ} {ℓ r s : Fin (j + 1 + 1) → (ZMod m)ˣ}

omit [NeZero m] in
theorem finrank_eq (j : ℕ) : finrank ℝ (EuclideanSpace ℂ (Fin (j + 1 + 1))) = 2 * j + 1 + 3 := by
  rw [finrank_real_euclideanSpace_complex]
  ring

theorem mem_hopfSupport_iff {H : Subgroup Γ} :
    H ∈ hopfSupport (LensSphere m r) (LensSphere m s) (fun _ : Subgroup Γ ↦ 2 * j + 1 + 2) ↔
      H = ⊥ := by
  refine ⟨fun h ↦ mem_isotropyTypes_iff.1 h.1, fun h ↦ ⟨mem_isotropyTypes_iff.2 h, ?_⟩⟩
  let y : LensSphere m s :=
    (toSphere s).symm (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype.some
  refine ⟨fixedHomeomorph s h y, ?_⟩
  obtain ⟨i⟩ := nonempty_sphere_homotopyGroup_mulEquiv (finrank_eq j) (toSphere s y)
  have : Nontrivial (HomotopyGroup (Fin (2 * j + 1 + 2)) (LensSphere m s) y) :=
    (HomotopyGroup.homeomorphMulEquiv (toSphere s) y |>.trans i).toEquiv.nontrivial
  exact (HomotopyGroup.homeomorphEquiv (fixedHomeomorph s h) y).symm.nontrivial

/-- The assumptions of the equivariant Hopf theorem for `S(r₁, …, rₙ)` and `S(s₁, …, sₙ)`,
`n ≥ 2`. -/
theorem hopfAssumptions (r s : Fin (j + 1 + 1) → (ZMod m)ˣ) :
    HopfAssumptions (gcwComplex r) (LensSphere m s) fun _ : Subgroup Γ ↦ 2 * j + 1 + 2 where
  dim_le H _ := (subset_univ _).trans (gcwComplex_skeletonLT_eq_univ (ℓ := r)).symm.subset
  nonempty H hH := ⟨fixedHomeomorph s (mem_isotropyTypes_iff.1 hH)
    ((toSphere s).symm (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype.some)⟩
  connected H hH q hq y := by
    let e := (fixedHomeomorph s (mem_isotropyTypes_iff.1 hH)).symm.trans (toSphere s)
    have := subsingleton_homotopyGroup_sphere_of_lt (finrank_eq j) (N := Fin q) (by simpa using hq)
      (e y)
    exact (HomotopyGroup.homeomorphEquiv e y).subsingleton
  cohomology H hH _ := by
    obtain ⟨o⟩ := nonempty_sphere_cohomologyOrientation (finrank_eq j)
    exact ⟨CohomologyOrientation.congr (U := LensSphere m r) o
      (fixedHomeomorph r (mem_hopfSupport_iff.1 hH))⟩
  homotopy_equiv H hH q hq y := by
    obtain rfl : q = 2 * j + 1 + 1 := (Nat.succ_injective hq).symm
    let e := (fixedHomeomorph s (mem_hopfSupport_iff.1 hH)).symm.trans (toSphere s)
    obtain ⟨i⟩ := nonempty_sphere_homotopyGroup_mulEquiv (finrank_eq j) (e y)
    exact ⟨(HomotopyGroup.homeomorphMulEquiv e y).trans i⟩
  behaviour H hH _ := by
    have hH' := mem_hopfSupport_iff.1 hH
    obtain ⟨o⟩ := nonempty_sphere_cohomologyOrientation (finrank_eq j)
    let oX := CohomologyOrientation.congr (U := LensSphere m r) o (fixedHomeomorph r hH')
    let oY := CohomologyOrientation.congr (U := LensSphere m s) o (fixedHomeomorph s hH')
    refine ⟨oY.trans oX.symm, fun w v ↦ ?_⟩
    have key {ℓ : Fin (j + 1 + 1) → (ZMod m)ˣ} (w : NormalizerQuotient H) :
        (translation (MulAction.fixedPoints H (LensSphere m ℓ)) w).Homotopic
          (ContinuousMap.id _) := by
      induction w using QuotientGroup.induction_on with | H g =>
      let e : C(LensSphere m ℓ, MulAction.fixedPoints H (LensSphere m ℓ)) :=
        fixedHomeomorph ℓ hH'
      let e' : C(MulAction.fixedPoints H (LensSphere m ℓ), LensSphere m ℓ) :=
        (fixedHomeomorph ℓ hH').symm
      exact ((ContinuousMap.Homotopic.refl e).comp (smul_homotopic_id (ℓ := ℓ) (g : Γ))).comp
        (ContinuousMap.Homotopic.refl e')
    rw [integralPullback_eq_of_homotopic (key w), integralPullback_eq_of_homotopic (key w),
      integralPullback_id, integralPullback_id]

/-- The orientations of the fixed point sets induced by an orientation of the sphere. -/
def hopfOrientation (r s : Fin (j + 1 + 1) → (ZMod m)ˣ)
    (o : CohomologyOrientation (sphere (0 : EuclideanSpace ℂ (Fin (j + 1 + 1))) 1)
      (2 * j + 1 + 2)) :
    HopfOrientation Γ (LensSphere m r) (LensSphere m s) fun _ : Subgroup Γ ↦ 2 * j + 1 + 2 where
  source _ hH _ := CohomologyOrientation.congr (U := LensSphere m r) o
    (fixedHomeomorph r (mem_hopfSupport_iff.1 hH))
  target _ hH _ := CohomologyOrientation.congr (U := LensSphere m s) o
    (fixedHomeomorph s (mem_hopfSupport_iff.1 hH))

/-- The degree of the equivariant Hopf theorem, for the same orientation on both spheres, is the
degree of the map of spheres. -/
theorem hopfOrientation_degree
    (o : CohomologyOrientation (sphere (0 : EuclideanSpace ℂ (Fin (j + 1 + 1))) 1)
      (2 * j + 1 + 2)) {H : Subgroup Γ}
    (hH : H ∈ hopfSupport (LensSphere m r) (LensSphere m s) fun _ : Subgroup Γ ↦ 2 * j + 1 + 2)
    (h0 : 0 < 2 * j + 1 + 2) (f : GMap Γ (LensSphere m r) (LensSphere m s)) :
    (hopfOrientation r s o).degree hH h0 f = degree f.1 :=
  (mapDegree_congr (U := LensSphere m r) (V := LensSphere m s) o o _ _ f.1 (f.fixed H)
    fun _ ↦ rfl).trans (mapDegree_eq_sphereDegree (finrank_eq j) o f.1)

end Dimension

omit [NeZero m] in
theorem card_group : Nat.card (NormalizerQuotient (⊥ : Subgroup Γ)) = m := by
  rw [card_normalizerQuotient_bot]
  exact (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod m)

/-- For `n = k + 1 ≥ 2` the degrees of two `ℤ/m`-maps `S(r) → S(s)` are congruent modulo `m`. -/
theorem degree_modEq_of_one_le (hk : 1 ≤ k) (f g : GMap Γ (LensSphere m r) (LensSphere m s)) :
    degree f.1 ≡ degree g.1 [ZMOD m] := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨o⟩ := nonempty_sphere_cohomologyOrientation (finrank_eq j)
  have hH : (⊥ : Subgroup Γ) ∈ hopfSupport (LensSphere m r) (LensSphere m s)
    (fun _ : Subgroup Γ ↦ 2 * j + 1 + 2) := mem_hopfSupport_iff.2 rfl
  have h := (hopfAssumptions r s).degree_modEq (hopfOrientation r s o) hH (by omega) f g
    (fun p ↦ f.fixed ⊥ p.2) (by fun_prop)
    (fun _ _ x hx ↦ ((Set.ext_iff.1 fixedAbove_bot _).1 hx).elim) (fun _ _ ↦ rfl)
    (fun x hx ↦ ((Set.ext_iff.1 fixedAbove_bot _).1 hx).elim)
  rwa [hopfOrientation_degree, hopfOrientation_degree, card_group] at h

/-- For `n = k + 1 ≥ 2` every integer congruent to the degree of a `ℤ/m`-map `S(r) → S(s)` is the
degree of such a map. -/
theorem exists_degree_eq_of_one_le (hk : 1 ≤ k) (f : GMap Γ (LensSphere m r) (LensSphere m s))
    {d : ℤ} (hd : d ≡ degree f.1 [ZMOD m]) :
    ∃ g : GMap Γ (LensSphere m r) (LensSphere m s), degree g.1 = d := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨o⟩ := nonempty_sphere_cohomologyOrientation (finrank_eq j)
  have hH : (⊥ : Subgroup Γ) ∈ hopfSupport (LensSphere m r) (LensSphere m s)
    (fun _ : Subgroup Γ ↦ 2 * j + 1 + 2) := mem_hopfSupport_iff.2 rfl
  obtain ⟨g, hg, -⟩ := (hopfAssumptions r s).exists_degree_eq (hopfOrientation r s o) hH (by omega)
    (by rw [fixedAbove_bot]; exact empty_subset _) f (d := d)
    (by rwa [hopfOrientation_degree, card_group])
  exact ⟨g, (hopfOrientation_degree o hH _ g).symm.trans hg⟩

/-- For `n = k + 1 ≥ 2` two `ℤ/m`-maps `S(r) → S(s)` of the same degree are `ℤ/m`-homotopic. -/
theorem isGHomotopic_of_one_le (hk : 1 ≤ k) (f g : GMap Γ (LensSphere m r) (LensSphere m s))
    (h : degree f.1 = degree g.1) : IsGHomotopic Γ f.1 g.1 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨o⟩ := nonempty_sphere_cohomologyOrientation (finrank_eq j)
  refine ((hopfAssumptions r s).isGHomotopic_iff (hopfOrientation r s o) (fun H hH ↦ ?_)
    (fun _ _ ↦ by omega) f g).2 fun H hH ↦ ?_
  · obtain rfl := mem_hopfSupport_iff.1 hH
    exact ⟨by omega, by rw [fixedAbove_bot]; exact empty_subset _⟩
  · rw [hopfOrientation_degree, hopfOrientation_degree, h]

end LensSphere

end TopComb
