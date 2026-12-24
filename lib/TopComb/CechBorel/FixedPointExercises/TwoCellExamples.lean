module

public import TopComb.Cech.DiskRotation
public import TopComb.CechBorel.FixedPointExercises.CollapsedProducts
public import TopComb.CechBorel.FixedPointExercises.SquareRestrictions
public import TopComb.CechBorel.ProjectiveIntegral

/-!
# Actions on spaces with the cohomology of a wedge of two spheres

* `Cech.IsIntCohomologyWedge X a b`: the ring `Ȟ^*(X; ℤ)` is isomorphic to `H^*(Sᵃ ∨ Sᵇ; ℤ)`.
* `CechBorel.exists_circle_wedge_four_six`: a semifree circle action on the join `S¹ * ℂP²`, which
  has the integral cohomology ring of `S⁴ ∨ S⁶`, with fixed set `ℂP²`.
* `CechBorel.exists_involution_wedge_three_five`: an involution on the suspension of `ℂP²`, which
  has the integral cohomology ring of `S³ ∨ S⁵`, with fixed set `ℂP²`.
* `CechBorel.not_homotopyEquiv_wedge_three_five`: a compact space with these properties does not
  have the homotopy type of `S³ ∨ S⁵`: the operation `Sq²` is nonzero on `Ȟ²(ℂP²; ℤ₂)`, hence on
  `Ȟ³(X; ℤ₂)`, and it is zero on `Ȟ³(S³ ∨ S⁵; ℤ₂)`.

These are Exercises VII.3 and VII.12 of G. E. Bredon, *Introduction to Compact Transformation
Groups* (Academic Press, 1972), pp. 429 and 430.
-/

@[expose] public section

noncomputable section

open CategoryTheory MulAction Module Set TopComb.Smith
open TauCeti (ComplexProjectiveSpace)

universe u

namespace TopComb

namespace Cech

/-- **The integral cohomology ring of a wedge of two spheres** `Sᵃ ∨ Sᵇ`, `a, b ≥ 1`: `Ȟⁱ(X; ℤ)` is
free of rank `[i = 0] + [i = a] + [i = b]`, and the product of two classes of positive degree is
zero. -/
structure IsIntCohomologyWedge (X : Type u) [TopologicalSpace X] (a b : ℕ) : Prop where
  /-- the groups -/
  nonempty_equiv : ∀ i, Nonempty (CohomologyGroup ℤ X i ≃ₗ[ℤ]
    (Fin ((if i = 0 then 1 else 0) + ((if i = a then 1 else 0) + if i = b then 1 else 0)) → ℤ))
  /-- the products -/
  cup_eq_zero : ∀ {i j : ℕ}, 0 < i → 0 < j → ∀ (x : CohomologyGroup ℤ X i)
    (y : CohomologyGroup ℤ X j), ringCup (rfl : i + j = i + j) x y = 0

section Wedge

variable {X : Type u} [TopologicalSpace X] {a b : ℕ}

/-- The groups with the ranks of `Sᵃ ∨ Sᵇ` give the ring, if `a ≥ 1`, `b ≠ 2a` and `a ≠ 2b`. -/
theorem IsIntCohomologyWedge.of_groups (ha : 0 < a) (hab : b ≠ 2 * a)
    (hba : a ≠ 2 * b) (h : ∀ i, Nonempty (CohomologyGroup ℤ X i ≃ₗ[ℤ]
      (Fin ((if i = 0 then 1 else 0) + ((if i = a then 1 else 0) + if i = b then 1 else 0)) →
        ℤ))) : IsIntCohomologyWedge X a b := by
  have hz : ∀ i, i ≠ 0 → i ≠ a → i ≠ b → Subsingleton (CohomologyGroup ℤ X i) := fun i h0 h1 h2 =>
    by
      have e := (h i).some
      rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, add_zero, add_zero] at e
      exact e.toEquiv.subsingleton
  refine ⟨h, fun {i j} hi hj x y => ?_⟩
  by_cases h1 : i = a ∨ i = b
  · by_cases h2 : j = a ∨ j = b
    · have := hz (i + j) (by omega) (by omega) (by omega)
      exact Subsingleton.elim _ _
    · have := hz j (by omega) (by tauto) (by tauto)
      rw [Subsingleton.elim y 0, map_zero]
  · have := hz i (by omega) (by tauto) (by tauto)
    rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]

/-- The groups given degree by degree. -/
theorem IsIntCohomologyWedge.of_degrees (ha : 0 < a) (hab : a < b) (hb : b ≠ 2 * a)
    (h : ∀ i, i = 0 ∨ i = a ∨ i = b → Nonempty (CohomologyGroup ℤ X i ≃ₗ[ℤ] fieldCoeff.{0, u} ℤ))
    (h' : ∀ i, ¬(i = 0 ∨ i = a ∨ i = b) → Subsingleton (CohomologyGroup ℤ X i)) :
    IsIntCohomologyWedge X a b := by
  refine .of_groups ha hb (by omega) fun i => ?_
  by_cases hi : i = 0 ∨ i = a ∨ i = b
  · rw [show (if i = 0 then 1 else 0) + ((if i = a then 1 else 0) + if i = b then 1 else 0) = 1 by
      split_ifs <;> omega]
    exact ⟨(h i hi).some.trans (ULift.moduleEquiv.trans (LinearEquiv.funUnique (Fin 1) ℤ ℤ).symm)⟩
  · have := h' i hi
    rw [show (if i = 0 then 1 else 0) + ((if i = a then 1 else 0) + if i = b then 1 else 0) = 0 by
      split_ifs <;> omega]
    exact ⟨0, 0, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩

/-- The ranks over a prime field of a space with the integral cohomology of `Sᵃ ∨ Sᵇ`. -/
theorem IsIntCohomologyWedge.rankENat_mod (h : IsIntCohomologyWedge X a b) (q : ℕ)
    [Fact q.Prime] (i : ℕ) :
    rankENat (ZMod q) (CohomologyGroup (ZMod q) X i) =
      (((if i = 0 then 1 else 0) + ((if i = a then 1 else 0) + if i = b then 1 else 0) : ℕ) :
        ℕ∞) := by
  have hfg : CohomologyFG X ∅ intCoeff.{u} := by
    refine ⟨fun i => Module.Finite.equiv (h.nonempty_equiv i).some.symm, a + b, fun i hi => ?_⟩
    have e := (h.nonempty_equiv i).some
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), add_zero,
      add_zero] at e
    exact e.toEquiv.subsingleton
  have := (gradedFG_cohomology_mod q hfg).1 i
  have htf : ∀ i (x : CohomologyGroup ℤ X i), q • x = 0 → x = 0 := fun i x hx => by
    have e := (h.nonempty_equiv i).some
    have h1 : q • e x = 0 := by rw [← map_nsmul, hx, map_zero]
    exact e.injective (((smul_eq_zero_iff_right (Fact.out : q.Prime).ne_zero).1 h1).trans
      (map_zero e).symm)
  rw [rankENat_eq_finrank, finrank_mod_eq_finrank_int q hfg htf i,
    (h.nonempty_equiv i).some.finrank_eq, Module.finrank_fin_fun]

end Wedge

end Cech

namespace CechBorel

open Cech

/-- The action of the circle on the unit disk of `ℂ` by rotations. -/
@[reducible] def diskAction : MulAction Circle Disk where
  smul := circleSmulDisk
  one_smul w := Subtype.ext (one_smul ℂ (w : ℂ))
  mul_smul g h w := Subtype.ext (mul_smul (g : ℂ) (h : ℂ) (w : ℂ))

/-- **A semifree circle action with fixed set `ℂP²` on a space with the integral cohomology ring of
`S⁴ ∨ S⁶`** (Bredon, *Introduction to Compact Transformation Groups*, Exercise VII.3, p. 429): the
join `S¹ * ℂP²`, on which the circle acts by rotations of `S¹`. -/
theorem exists_circle_wedge_four_six : ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X)
    (_ : T2Space X) (_ : MulAction Circle X) (_ : ContinuousSMul Circle X),
    IsIntCohomologyWedge X 4 6 ∧ (∀ x ∉ fixedPoints Circle X, ∀ g : Circle, g • x = x → g = 1) ∧
      Nonempty (fixedPoints Circle X ≃ₜ ComplexProjectiveSpace 2) := by
  let := diskAction
  have : ContinuousSMul Circle Disk := ⟨continuous_circleSmulDisk⟩
  have hρ : ∀ (g : Circle) (w : Disk), CollapsedProduct.diskGap (g • w) =
      CollapsedProduct.diskGap w := fun g w => by
    change 1 - ‖(g : ℂ) * (w : ℂ)‖ = 1 - ‖(w : ℂ)‖
    rw [norm_mul, Circle.norm_coe, one_mul]
  have hfree : ∀ (g : Circle) (w : Disk), (w : ℂ) ≠ 0 → g • w = w → g = 1 := fun g w hw h => by
    have h1 : (g : ℂ) * (w : ℂ) = (w : ℂ) := congrArg Subtype.val h
    exact Circle.ext ((mul_eq_right₀ hw).1 h1)
  have hfix : fixedPoints Circle Disk = {⟨0, by simp⟩} := by
    ext w
    rw [mem_singleton_iff]
    constructor
    · intro h
      by_contra h0
      have h1 := hfree (Circle.exp Real.pi) w (fun h2 => h0 (Subtype.ext h2)) (h _)
      have h2 := congrArg (fun g : Circle => (g : ℂ)) h1
      norm_num [Circle.coe_exp, Complex.exp_pi_mul_I] at h2
    · rintro rfl g
      exact Subtype.ext (mul_zero (g : ℂ))
  let Z := ComplexProjectiveSpace 2
  let := CollapsedProduct.mulAction (Z := Z) CollapsedProduct.diskGap hρ
  refine ⟨CollapsedProduct Z CollapsedProduct.diskGap, inferInstance, inferInstance,
    inferInstance, inferInstance, CollapsedProduct.continuousSMul _ hρ, ?_, fun x hx g h => ?_,
    CollapsedProduct.nonempty_fixedPoints_homeomorph _ hρ (b₀ := ⟨0, by simp⟩)
      (by simp [CollapsedProduct.diskGap]) hfix⟩
  · obtain ⟨h0, h1, h2, h3⟩ :=
      CollapsedProduct.join_cohomology (Z := Z) (fieldCoeff.{0, 0} ℤ)
    have hc := fun i => cohomology_complexProjectiveSpace 2 (fieldCoeff.{0, 0} ℤ) i
    refine .of_degrees (by omega) (by omega) (by omega) ?_ fun i hi => ?_
    · rintro i (rfl | rfl | rfl)
      · exact h0
      · exact ⟨(h3 1).some.trans ((hc 2).1 (by decide)).some⟩
      · exact ⟨(h3 3).some.trans ((hc 4).1 (by decide)).some⟩
    · match i with
      | 0 => omega
      | 1 => exact h1
      | 2 => exact h2
      | i + 3 =>
        have := (hc (i + 1)).2 fun h => by
          obtain ⟨⟨j, hj⟩, h⟩ := h
          omega
        exact (h3 i).some.toEquiv.subsingleton
  · refine hfree g (CollapsedProduct.proj _ x) (fun h0 => hx fun g' => ?_)
      ((CollapsedProduct.smul_eq_iff _ hρ g x).1 h)
    refine (CollapsedProduct.smul_eq_iff _ hρ g' x).2 ?_
    exact Subtype.ext ((congrArg (_ * ·) h0).trans ((mul_zero _).trans h0.symm))

/-- **An involution with fixed set `ℂP²` on a space with the integral cohomology ring of
`S³ ∨ S⁵`** (Bredon, *Introduction to Compact Transformation Groups*, Exercise VII.12, p. 430): the
suspension of `ℂP²` and the reflection of the suspension coordinate. -/
theorem exists_involution_wedge_three_five : ∃ (X : Type) (_ : TopologicalSpace X)
    (_ : CompactSpace X) (_ : T2Space X) (T : X → X), Continuous T ∧ Function.Involutive T ∧
      IsIntCohomologyWedge X 3 5 ∧ Nonempty ({x | T x = x} ≃ₜ ComplexProjectiveSpace 2) := by
  let τ : Seg → Seg := fun t => ⟨-t, neg_le_neg t.2.2, neg_le.1 t.2.1⟩
  have hτ : Function.Involutive τ := fun t => Subtype.ext (neg_neg _)
  have hτc : Continuous τ := (continuous_neg.comp continuous_subtype_val).subtype_mk _
  let := involutionAction τ hτ
  have := continuousConstSMul_involutionAction τ hτ hτc
  have hρ : ∀ (g : ℤˣ) (t : Seg), CollapsedProduct.segGap (g • t) =
      CollapsedProduct.segGap t := fun g t => by
    rcases Int.units_eq_one_or g with rfl | rfl
    · rw [one_smul]
    · rw [involutionAction_neg_one_smul]
      exact congrArg (1 - ·) (abs_neg (t : ℝ))
  have hfix : fixedPoints ℤˣ Seg = {⟨0, by norm_num⟩} := by
    ext t
    rw [mem_fixedPoints_involutionAction, mem_singleton_iff, Subtype.ext_iff, Subtype.ext_iff]
    exact neg_eq_self
  let Z := ComplexProjectiveSpace 2
  let := CollapsedProduct.mulAction (Z := Z) CollapsedProduct.segGap hρ
  have := CollapsedProduct.continuousConstSMul (Z := Z) CollapsedProduct.segGap hρ
  refine ⟨CollapsedProduct Z CollapsedProduct.segGap, inferInstance, inferInstance,
    inferInstance, fun x => (-1 : ℤˣ) • x, continuous_const_smul _, fun x => ?_, ?_, ?_⟩
  · exact (smul_smul _ _ _).trans ((congrArg (· • x) (by decide)).trans (one_smul ℤˣ x))
  · obtain ⟨h0, h1, h2⟩ :=
      CollapsedProduct.suspension_cohomology (Z := Z) (fieldCoeff.{0, 0} ℤ)
    have hc := fun i => cohomology_complexProjectiveSpace 2 (fieldCoeff.{0, 0} ℤ) i
    refine .of_degrees (by omega) (by omega) (by omega) ?_ fun i hi => ?_
    · rintro i (rfl | rfl | rfl)
      · exact h0
      · exact ⟨(h2 1).some.trans ((hc 2).1 (by decide)).some⟩
      · exact ⟨(h2 3).some.trans ((hc 4).1 (by decide)).some⟩
    · match i with
      | 0 => omega
      | 1 => exact h1
      | i + 2 =>
        have := (hc (i + 1)).2 fun h => by
          obtain ⟨⟨j, hj⟩, h⟩ := h
          omega
        exact (h2 i).some.toEquiv.subsingleton
  · obtain ⟨e⟩ := CollapsedProduct.nonempty_fixedPoints_homeomorph (Z := Z)
      CollapsedProduct.segGap hρ (b₀ := ⟨0, by norm_num⟩) (by simp [CollapsedProduct.segGap]) hfix
    refine ⟨(Homeomorph.setCongr (Set.ext fun x => ?_)).trans e⟩
    refine ⟨fun h g => ?_, fun h => h _⟩
    rcases Int.units_eq_one_or g with rfl | rfl
    · exact one_smul _ _
    · exact h

end CechBorel

section Wedge

open Cech

/-- The one-point union `A ∨ B` of the pointed spaces `(A, a₀)` and `(B, b₀)`, as the subspace
`A × {b₀} ∪ {a₀} × B` of `A × B`. -/
abbrev PointedWedge {A B : Type u} (a₀ : A) (b₀ : B) : Type u :=
  {p : A × B // p.2 = b₀ ∨ p.1 = a₀}

variable {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] [CompactSpace A] [CompactSpace B]
  [T2Space A] [T2Space B] (a₀ : A) (b₀ : B)

/-- **Squares on a one-point union**: if `Ȟⁿ(B; ℤ₂) = 0` and `Ȟⁿ⁺ᵏ(A; ℤ₂) = 0`, then
`Sqᵏ` is zero on `Ȟⁿ(A ∨ B; ℤ₂)`. -/
theorem sq_pointedWedge_eq_zero {n k m : ℕ} (h : k + n = m)
    (hB : Subsingleton (CohomologyGroup (ZMod 2) B n))
    (hA : Subsingleton (CohomologyGroup (ZMod 2) A m)) :
    Cech.sq (∅ : Set (PointedWedge a₀ b₀)) k n m h = 0 := by
  have hW : IsClosed {p : A × B | p.2 = b₀ ∨ p.1 = a₀} :=
    (isClosed_singleton.preimage continuous_snd).union (isClosed_singleton.preimage continuous_fst)
  have : CompactSpace (PointedWedge a₀ b₀) := isCompact_iff_compactSpace.1 hW.isCompact
  let N := fieldCoeff.{0, u} (ZMod 2)
  let S : Set (PointedWedge a₀ b₀) := {p | p.1.2 = b₀}
  have hS : IsClosed S := isClosed_singleton.preimage (continuous_snd.comp continuous_subtype_val)
  -- the pair `(A ∨ B, A)` has the cohomology of `(B, b₀)`
  let π : PointedWedge a₀ b₀ → B := fun p => p.1.2
  have hπ : Continuous π := continuous_snd.comp continuous_subtype_val
  have h1 := bijective_cohomologyMap_of_isClosedMap N n hπ hπ.isClosedMap
    (fun b => ⟨⟨(a₀, b), Or.inr rfl⟩, rfl⟩) (A := S) (B := {b₀}) rfl (fun p hp q hq hpq =>
      Subtype.ext (Prod.ext ((p.2.resolve_left hp).trans (q.2.resolve_left hq).symm) hpq))
  have h2 : Subsingleton (cohomology PUnit.{1} B {b₀} N n) :=
    (injective_ofSubset_singleton N b₀ n).subsingleton
  have h3 : Subsingleton (cohomology PUnit.{1} (PointedWedge a₀ b₀) S N n) :=
    h1.2.subsingleton
  -- the retraction to `A`
  let ι : A → PointedWedge a₀ b₀ := fun a => ⟨(a, b₀), Or.inl rfl⟩
  have hι : Continuous ι := (continuous_id.prodMk continuous_const).subtype_mk _
  let ρ : PointedWedge a₀ b₀ → A := fun p => p.1.1
  have hρ : Continuous ρ := continuous_fst.comp continuous_subtype_val
  have h4 : ∀ x : CohomologyGroup (ZMod 2) (PointedWedge a₀ b₀) n,
      groupMap hρ n (groupMap hι n x) = x := fun x => by
    have hσ : Continuous (Subtype.val : S → PointedWedge a₀ b₀) := continuous_subtype_val
    have h5 : Function.Injective (groupMap (R := ZMod 2) hσ n) :=
      (injective_iff_map_eq_zero _).2 fun y hy => by
        obtain ⟨w, rfl⟩ := (exact_closedPair₁ S N n hS y).1 hy
        rw [Subsingleton.elim w 0, map_zero]
    have e1 : ((ι ∘ ρ) ∘ Subtype.val : S → PointedWedge a₀ b₀) = Subtype.val :=
      funext fun p => Subtype.ext (Prod.ext rfl p.2.symm)
    refine h5 ?_
    rw [← groupMap_comp hρ hι (hι.comp hρ), ← groupMap_comp hσ (hι.comp hρ)
      ((hι.comp hρ).comp hσ)]
    congr 2
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  rw [← h4 x]
  refine (Cech.cohomologyMap_sq hρ (Set.empty_subset _) k n m h _).symm.trans ?_
  rw [Subsingleton.elim ((Cech.sq (∅ : Set A) k n m h).hom (groupMap hι n x)) 0]
  exact map_zero _

end Wedge

namespace CechBorel

open Cech

/-- The base point of the sphere `Sᵈ`. -/
def sphereBase (d : ℕ) : UnitSphere (d + 1) :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-- **The one-point union of two spheres** `Sᵃ ∨ Sᵇ`. -/
abbrev SphereWedge (a b : ℕ) : Type := PointedWedge (sphereBase a) (sphereBase b)

/-- **Involutions on a space with the cohomology of `S³ ∨ S⁵` with fixed set `ℂP²`** (Bredon,
*Introduction to Compact Transformation Groups*, Exercise VII.12, p. 430): such a compact space does
not have the homotopy type of `S³ ∨ S⁵`. -/
theorem not_homotopyEquiv_wedge_three_five {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {T : X → X} (hT : Continuous T) (hT' : Function.Involutive T)
    (hX : IsIntCohomologyWedge X 3 5) (hF : Nonempty ({x | T x = x} ≃ₜ ComplexProjectiveSpace 2)) :
    ¬ Nonempty (ContinuousMap.HomotopyEquiv X (SphereWedge 3 5)) := by
  rintro ⟨e⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let := involutionAction T hT'
  have := continuousConstSMul_involutionAction T hT' hT
  obtain ⟨φ⟩ := hF
  let ψ : fixedPoints ℤˣ X ≃ₜ ComplexProjectiveSpace 2 :=
    (Homeomorph.setCongr (Set.ext fun x => mem_fixedPoints_involutionAction T hT')).trans φ
  let N := fieldCoeff.{0, 0} (ZMod 2)
  -- the ranks of the fixed set
  have hr₂ : ∀ i, rankENat (ZMod 2) (CohomologyGroup (ZMod 2) (fixedPoints ℤˣ X) i) =
      (((if i = 0 then 1 else 0) + ((if i = 2 then 1 else 0) + if i = 2 + 2 then 1 else 0) : ℕ) :
        ℕ∞) := fun i => by
    rw [← rankENat_congr (cohomologyIsoOfHomeomorph .rel N i ψ preimage_empty).toLinearEquiv]
    obtain ⟨h1, h2⟩ := cohomology_complexProjectiveSpace 2 N i
    by_cases h : Even i ∧ i ≤ 2 * 2
    · have h3 : i = 0 ∨ i = 2 ∨ i = 4 := by
        obtain ⟨⟨j, hj⟩, h⟩ := h
        omega
      rw [rankENat_congr ((h1 h).some.trans ULift.moduleEquiv)]
      have : (if i = 0 then 1 else 0) + ((if i = 2 then 1 else 0) + if i = 2 + 2 then 1 else 0) =
        1 := by split_ifs <;> omega
      rw [this]
      simp [rankENat]
    · have := h2 h
      have h3 : ¬(i = 0 ∨ i = 2 ∨ i = 4) := fun h3 => h (by
        rcases h3 with rfl | rfl | rfl <;> decide)
      rw [rankENat_eq_zero, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
      rfl
  have h1 := sq_fixed_eq_zero_iff nat_card_units_int finitistic_of_compactSpace (n := 3) (k := 2)
    (q := 2) (r := 2) (hX.rankENat_mod 2) hr₂ (by omega) (by omega) (by omega) rfl
  -- `Sq²` is not zero on the fixed set
  have h2 : Cech.sq (∅ : Set (fixedPoints ℤˣ X)) 2 2 4 rfl ≠ 0 := fun h0 => by
    refine sq_two_complexProjectiveSpace_ne_zero le_rfl
      (ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
    refine (cohomologyIsoOfHomeomorph .rel N 4 ψ preimage_empty).toLinearEquiv.injective ?_
    refine (cohomologyMap_sq ψ.continuous (empty_subset _) 2 2 4 rfl x).trans ?_
    rw [h0]
    exact (map_zero (cohomologyIsoOfHomeomorph .rel N 4 ψ preimage_empty).toLinearEquiv).symm
  -- `Sq²` is zero on the one-point union
  have hs : ∀ {d i : ℕ}, i ≠ 0 → i ≠ d → Subsingleton (CohomologyGroup (ZMod 2)
      (UnitSphere (d + 1)) i) := fun h0 h1 =>
    subsingleton_cohomology_sphere N finrank_euclideanSpace_fin h0 h1
  have h3 : Cech.sq (∅ : Set (SphereWedge 3 5)) 2 3 5 rfl = 0 :=
    sq_pointedWedge_eq_zero _ _ rfl (hs (by omega) (by omega)) (hs (by omega) (by omega))
  have hW : IsClosed {p : UnitSphere (3 + 1) × UnitSphere (5 + 1) |
      p.2 = sphereBase 5 ∨ p.1 = sphereBase 3} :=
    (isClosed_singleton.preimage continuous_snd).union (isClosed_singleton.preimage continuous_fst)
  have : CompactSpace (SphereWedge 3 5) := isCompact_iff_compactSpace.1 hW.isCompact
  refine h2 (h1.2 (ModuleCat.hom_ext (LinearMap.ext fun x => ?_)))
  obtain ⟨y, rfl⟩ := (cohomologyIsoOfHomotopyEquiv .rel N 3 e).toLinearEquiv.surjective x
  have h4 := cohomologyMap_sq e.toFun.continuous (empty_subset _) 2 3 5 rfl y
  rw [h3] at h4
  exact h4.symm.trans (map_zero (cohomologyIsoOfHomotopyEquiv .rel N 5 e).toLinearEquiv)

end CechBorel

end TopComb
