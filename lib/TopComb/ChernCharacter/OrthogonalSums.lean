module

public import TopComb.ChernClasses.MultiplicativeClasses

/-!
# Orthogonal decompositions of complex vector bundles

Let `E` be a complex vector bundle over `X`, given as a family of projections of `V`. An orthogonal
decomposition of `E` is a finite family of bundles `F i` in the same space `V` whose fibres are
orthogonal to each other and have the fibres of `E` as their sums.

* `ComplexProjectionBundle.IsOrthogonalSum`: the decompositions;
* `IsOrthogonalSum.chernPoly_eq`, `IsOrthogonalSum.evenPowerSum_eq`,
  `IsOrthogonalSum.classSeries_eq`: the Chern polynomial of `E` is the product of those of the
  summands, its power sums are the sums, and its multiplicative classes are the products;
* `IsOrthogonalSum.tensor`: the decomposition of a tensor product;
* `IsLineSum`: decompositions into line bundles, with `IsLineSum.chernPoly_eq`,
  `IsLineSum.evenPowerSum_eq` and `IsLineSum.classSeries_eq`: the first Chern classes `y i` of the
  summands are the roots of the bundle, so `C_E(T) = ∏ (T + y i)`, `s_k(E) = ∑ (y i)^k`, and the
  class with the characteristic series `f` is `∏ f(y i)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module
open scoped TensorProduct ComplexInnerProductSpace

namespace TopComb.ComplexProjectionBundle

/-! ### The names of the rank -/

section Congr

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] {E : ComplexProjectionBundle X V} {r s : ℕ} (K : Type) [CommRing K]

theorem subsingleton_evenCohomology_of_isEmpty [IsEmpty X] :
    Subsingleton (EvenCohomology K (TopCat.of X)) := by
  have : IsEmpty (TopCat.of X) := ‹IsEmpty X›
  refine ⟨fun x y ↦ EvenCohomology.ext fun i ↦ ?_⟩
  have : Subsingleton (CohomologyGroup K (TopCat.of X) (2 * i)) :=
    ModuleCat.subsingleton_of_isZero (TauCeti.isZero_singularCohomology_of_isEmpty _ _ _ _ _)
  exact Subsingleton.elim _ _

/-- The Chern polynomial does not depend on the name of the rank. -/
theorem HasRank.chernPoly_congr (hr : E.HasRank r) (hs : E.HasRank s) :
    hr.chernPoly K = hs.chernPoly K := by
  rcases isEmpty_or_nonempty X with h | ⟨⟨x⟩⟩
  · have := subsingleton_evenCohomology_of_isEmpty (X := X) K
    exact Subsingleton.elim _ _
  · obtain rfl : r = s := (hr x).symm.trans (hs x)
    rfl

/-- Two bundles of the same rank with a fibrewise injective map over the identity have the same
Chern polynomial. -/
theorem FiberMap.chernPoly_eq_of_id {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {E' : ComplexProjectionBundle X W} (φ : FiberMap (.id X) E E')
    (hr : E.HasRank r) (hr' : E'.HasRank r) : hr.chernPoly K = hr'.chernPoly K := by
  rw [φ.chernPoly_eq K hr hr']
  have h : (evenMap (K := K) (TopCat.ofHom (ContinuousMap.id X))).toRingHom = RingHom.id _ :=
    RingHom.ext fun x ↦ evenMap_id x
  rw [h, Polynomial.map_id]

end Congr

/-! ### Decompositions -/

section Decomposition

variable {X V W : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **Orthogonal decompositions.** The projections onto the bundles `F i` annihilate each other, and
their sum is the projection onto `E`. -/
structure IsOrthogonalSum (E : ComplexProjectionBundle X V) {n : ℕ}
    (F : Fin n → ComplexProjectionBundle X V) : Prop where
  orth : ∀ i j, i ≠ j → ∀ x v, (F i).pr x ((F j).pr x v) = 0
  pr_eq : ∀ x v, E.pr x v = ∑ i, (F i).pr x v

/-- The bundle with the sums of the fibres of orthogonal bundles as fibres. -/
def orthogonalSum {n : ℕ} (F : Fin n → ComplexProjectionBundle X V)
    (h : ∀ i j, i ≠ j → ∀ x v, (F i).pr x ((F j).pr x v) = 0) : ComplexProjectionBundle X V where
  pr := ∑ i, (F i).pr
  idem x v := by
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, _root_.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hj ↦ h j i hj x v) fun hi ↦ (hi (Finset.mem_univ i)).elim,
      (F i).idem]
  symm x v w := by
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, _root_.sum_apply, sum_inner,
      inner_sum, (F _).symm]

theorem isOrthogonalSum_orthogonalSum {n : ℕ} (F : Fin n → ComplexProjectionBundle X V)
    (h : ∀ i j, i ≠ j → ∀ x v, (F i).pr x ((F j).pr x v) = 0) :
    IsOrthogonalSum (orthogonalSum F h) F where
  orth := h
  pr_eq x v := by
    change (∑ i, (F i).pr) x v = _
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, _root_.sum_apply]

/-- The complement of a bundle `F` in a bundle `E` that contains it. -/
def diff (E F : ComplexProjectionBundle X V) (h : ∀ x, F.fiber x ≤ E.fiber x) :
    ComplexProjectionBundle X V where
  pr := E.pr - F.pr
  idem x v := by
    have h₁ (w : V) : E.pr x (F.pr x w) = F.pr x w := E.mem_fiber.1 (h x (F.pr_mem x w))
    have h₂ (w : V) : F.pr x (E.pr x w) = F.pr x w := ext_inner_right ℂ fun u ↦ by
      rw [F.symm, E.symm, h₁, ← F.symm]
    change (E.pr x (E.pr x v - F.pr x v)) - F.pr x (E.pr x v - F.pr x v) = E.pr x v - F.pr x v
    rw [map_sub, map_sub, E.idem, h₁, h₂, F.idem, sub_self, sub_zero]
  symm x v w := by
    change ⟪E.pr x v - F.pr x v, w⟫ = ⟪v, E.pr x w - F.pr x w⟫
    rw [inner_sub_left, inner_sub_right, E.symm, F.symm]

theorem diff_pr {E F : ComplexProjectionBundle X V} (h : ∀ x, F.fiber x ≤ E.fiber x) (x : X)
    (v : V) : (E.diff F h).pr x v = E.pr x v - F.pr x v := rfl

namespace IsOrthogonalSum

variable {E : ComplexProjectionBundle X V} {n : ℕ} {F : Fin n → ComplexProjectionBundle X V}

theorem pullback (h : IsOrthogonalSum E F) {Y : Type} [TopologicalSpace Y] (g : C(Y, X)) :
    IsOrthogonalSum (E.pullback g) fun i ↦ (F i).pullback g where
  orth i j hij y := h.orth i j hij (g y)
  pr_eq y := h.pr_eq (g y)

theorem fiber_le (h : IsOrthogonalSum E F) (i : Fin n) (x : X) : (F i).fiber x ≤ E.fiber x :=
  fun v hv ↦ E.mem_fiber.2 (by
    rw [h.pr_eq, Finset.sum_eq_single i (fun j _ hj ↦ ?_) fun hi ↦ (hi (Finset.mem_univ i)).elim,
      (F i).mem_fiber.1 hv]
    rw [← (F i).mem_fiber.1 hv, h.orth j i hj])

/-- The last summands of a decomposition. -/
theorem tail {F : Fin (n + 1) → ComplexProjectionBundle X V} (h : IsOrthogonalSum E F) :
    IsOrthogonalSum (E.diff (F 0) (h.fiber_le 0)) fun i ↦ F i.succ where
  orth i j hij := h.orth _ _ fun h ↦ hij (Fin.succ_injective _ h)
  pr_eq x v := by rw [diff_pr, h.pr_eq, Fin.sum_univ_succ, add_sub_cancel_left]

/-- The decomposition `E = F ⊕ (E ⊖ F)`, refined by a decomposition of the complement. -/
theorem cons {F₀ : ComplexProjectionBundle X V} (h₀ : ∀ x, F₀.fiber x ≤ E.fiber x)
    (h : IsOrthogonalSum (E.diff F₀ h₀) F) :
    IsOrthogonalSum E (Fin.cons F₀ F : Fin (n + 1) → ComplexProjectionBundle X V) := by
  have h₁ (x : X) (i : Fin n) (v : V) : F₀.pr x ((F i).pr x v) = 0 := by
    have h₂ := (E.diff F₀ h₀).mem_fiber.1 (h.fiber_le i x ((F i).pr_mem x v))
    have h₃ := E.mem_fiber.1 (h₀ x (F₀.pr_mem x ((F i).pr x v)))
    have h₄ (w : V) : F₀.pr x (E.pr x w) = F₀.pr x w := ext_inner_right ℂ fun u ↦ by
      rw [F₀.symm, E.symm, E.mem_fiber.1 (h₀ x (F₀.pr_mem x u)), ← F₀.symm]
    rw [← h₂, diff_pr, map_sub, h₄, F₀.idem, sub_self]
  refine ⟨fun i j hij x v ↦ ?_, fun x v ↦ ?_⟩
  · cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (hij rfl).elim
      | succ j => exact h₁ x j v
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        refine ext_inner_right ℂ fun u ↦ ?_
        change ⟪(F i).pr x (F₀.pr x v), u⟫ = _
        rw [(F i).symm, F₀.symm, h₁, inner_zero_right, inner_zero_left]
      | succ j => exact h.orth i j (fun h ↦ hij (congrArg _ h)) x v
  · rw [Fin.sum_univ_succ]
    change _ = F₀.pr x v + ∑ i, (F i).pr x v
    rw [← h.pr_eq, diff_pr, add_sub_cancel]

/-- The map `F 0 ⊕ (E ⊖ F 0) → E`. -/
theorem exists_fiberMap {F₀ : ComplexProjectionBundle X V} (h₀ : ∀ x, F₀.fiber x ≤ E.fiber x) :
    Nonempty (FiberMap (.id X) (F₀.sum (E.diff F₀ h₀)) E) := by
  have h₄ (x : X) (w : V) : F₀.pr x (E.pr x w) = F₀.pr x w := ext_inner_right ℂ fun u ↦ by
    rw [F₀.symm, E.symm, E.mem_fiber.1 (h₀ x (F₀.pr_mem x u)), ← F₀.symm]
  refine ⟨FiberMap.addMap h₀ (fun x v hv ↦ E.mem_fiber.2 ?_) fun x v hv ↦ ?_⟩
  · rw [← (mem_fiber _).1 hv, diff_pr, map_sub, E.idem, E.mem_fiber.1 (h₀ x (F₀.pr_mem x v))]
  · rw [← (mem_fiber _).1 hv, diff_pr, map_sub, h₄, F₀.idem, sub_self]

variable [FiniteDimensional ℂ V]

omit [NormedAddCommGroup W] [InnerProductSpace ℂ W] in
theorem _root_.TopComb.ComplexProjectionBundle.trace_pr (E : ComplexProjectionBundle X V) (x : X) :
    LinearMap.trace ℂ V (E.pr x).toLinearMap = (finrank ℂ (E.fiber x) : ℂ) :=
  LinearMap.IsProj.trace ⟨fun v ↦ E.mem_fiber.2 (E.idem x v), fun _ hv ↦ E.mem_fiber.1 hv⟩

/-- The rank of a sum. -/
theorem hasRank (h : IsOrthogonalSum E F) {m : Fin n → ℕ} (hF : ∀ i, (F i).HasRank (m i)) :
    E.HasRank (∑ i, m i) := fun x ↦ by
  have h₁ : (E.pr x).toLinearMap = ∑ i, ((F i).pr x).toLinearMap :=
    LinearMap.ext fun v ↦ by
      rw [LinearMap.sum_apply]
      exact h.pr_eq x v
  have h₂ := E.trace_pr x
  rw [h₁, map_sum] at h₂
  simp only [trace_pr, hF _ x] at h₂
  exact_mod_cast h₂.symm

/-- The complement has the complementary rank. -/
theorem _root_.TopComb.ComplexProjectionBundle.HasRank.diff {r s : ℕ}
    {F₀ : ComplexProjectionBundle X V} (hr : E.HasRank (r + s)) (hs : F₀.HasRank r)
    (h₀ : ∀ x, F₀.fiber x ≤ E.fiber x) :
    (E.diff F₀ h₀).HasRank s := fun x ↦ by
  have h₂ := (E.diff F₀ h₀).trace_pr x
  have h₁ : ((E.diff F₀ h₀).pr x).toLinearMap = (E.pr x).toLinearMap - (F₀.pr x).toLinearMap := rfl
  rw [h₁, map_sub, trace_pr, trace_pr, hr x, hs x, Nat.cast_add, add_sub_cancel_left] at h₂
  exact_mod_cast h₂.symm

/-! ### Characteristic classes -/

variable (K : Type) [CommRing K]

/-- **The Chern polynomial of a sum** is the product of the Chern polynomials of the summands. -/
theorem chernPoly_eq (h : IsOrthogonalSum E F) {m : Fin n → ℕ} (hF : ∀ i, (F i).HasRank (m i))
    {r : ℕ} (hr : E.HasRank r) : hr.chernPoly K = ∏ i, (hF i).chernPoly K := by
  rw [hr.chernPoly_congr K (h.hasRank hF)]
  clear hr
  induction n generalizing E with
  | zero =>
    rw [Fin.prod_univ_zero]
    refine ((h.hasRank hF).eq_chernPoly ?_ ?_).symm
    · rw [IsMonicOfRank, Finset.univ_eq_empty, Finset.sum_empty, pow_zero, sub_self,
        Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    · have : IsEmpty E.Projective := HasRank.isEmpty_projective (h.hasRank hF)
      have := subsingleton_evenCohomology_of_isEmpty (X := E.Projective) K
      exact Subsingleton.elim _ _
  | succ n ih =>
    obtain ⟨φ⟩ := exists_fiberMap (E := E) (F₀ := F 0) (h.fiber_le 0)
    have h₁ := h.tail.hasRank fun i ↦ hF i.succ
    have h₂ : E.HasRank (m 0 + ∑ i : Fin n, m i.succ) := by
      rw [← Fin.sum_univ_succ]
      exact h.hasRank hF
    rw [Fin.prod_univ_succ, ← ih h.tail fun i ↦ hF i.succ, ← (hF 0).chernPoly_sum K h₁,
      φ.chernPoly_eq_of_id K ((hF 0).sum h₁) h₂]
    exact HasRank.chernPoly_congr K _ _

/-- **The power sums of a sum** are the sums of the power sums. -/
theorem evenPowerSum_eq (h : IsOrthogonalSum E F) {m : Fin n → ℕ} (hF : ∀ i, (F i).HasRank (m i))
    {r : ℕ} (hr : E.HasRank r) (k : ℕ) :
    hr.evenPowerSum K k = ∑ i, (hF i).evenPowerSum K k := by
  have key (t : Finset (Fin n)) : (∏ i ∈ t, (hF i).chernPoly K).Monic ∧
      CircleSigns.powerSum (∏ i ∈ t, (hF i).chernPoly K) k = ∑ i ∈ t, (hF i).evenPowerSum K k := by
    rcases subsingleton_or_nontrivial (EvenCohomology K (TopCat.of X)) with h' | h'
    · exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    classical
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨Polynomial.monic_one, ?_⟩
      have h₁ := CircleSigns.powerSum_prod (A := EvenCohomology K (TopCat.of X)) 0 k
      simpa using h₁
    | insert a t ha ih =>
      have h₁ := ((hF a).isMonicOfRank_chernPoly K).monic
      rw [Finset.prod_insert ha, Finset.sum_insert ha, CircleSigns.powerSum_mul h₁ ih.1, ih.2]
      exact ⟨h₁.mul ih.1, rfl⟩
  rw [HasRank.evenPowerSum, h.chernPoly_eq K hF hr]
  exact (key _).2

/-- **The multiplicative class of a sum** is the product of the classes of the summands. -/
theorem classSeries_eq [Algebra ℚ K] {f : PowerSeries K}
    (hf : IsUnit (PowerSeries.constantCoeff f)) (h : IsOrthogonalSum E F) {m : Fin n → ℕ}
    (hF : ∀ i, (F i).HasRank (m i)) {r : ℕ} (hr : E.HasRank r) :
    hr.classSeries K f = ∏ i, (hF i).classSeries K f := by
  let _ := EvenCohomology.algebraRat K (TopCat.of X)
  have hf' := isUnit_constantCoeff_map (algebraMap K (EvenCohomology K (TopCat.of X))) hf
  have key (t : Finset (Fin n)) : (∏ i ∈ t, (hF i).chernPoly K).Monic ∧
      CircleSigns.classSeries (PowerSeries.map (algebraMap K _) f)
        (∏ i ∈ t, (hF i).chernPoly K) = ∏ i ∈ t, (hF i).classSeries K f := by
    classical
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨Polynomial.monic_one, ?_⟩
      have h₁ := CircleSigns.map_classSeries_eq_prod (RingHom.id _) hf' Polynomial.monic_one
        (s := 0) (by simp)
      rw [Multiset.map_zero, Multiset.prod_zero, PowerSeries.map_id] at h₁
      exact h₁
    | insert a t ha ih =>
      have h₁ := ((hF a).isMonicOfRank_chernPoly K).monic
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        CircleSigns.classSeries_mul_poly hf' h₁ ih.1, ih.2]
      exact ⟨h₁.mul ih.1, rfl⟩
  rw [HasRank.classSeries, h.chernPoly_eq K hF hr]
  exact (key _).2

omit [FiniteDimensional ℂ V] in
/-- The decomposition of a tensor product by a decomposition of the first factor. -/
theorem tensor [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] (h : IsOrthogonalSum E F)
    (G : ComplexProjectionBundle X W) : IsOrthogonalSum (E.tensor G) fun i ↦ (F i).tensor G where
  orth i j hij x t := by
    change TensorProduct.map ((F i).pr x).toLinearMap (G.pr x).toLinearMap
      (TensorProduct.map ((F j).pr x).toLinearMap (G.pr x).toLinearMap t) = 0
    induction t using TensorProduct.inductionOn with
    | tmul v w =>
      refine (congrArg₂ (· ⊗ₜ[ℂ] ·) (h.orth i j hij x v) (G.idem x w)).trans ?_
      exact TensorProduct.zero_tmul _ _
    | add s t hs ht => rw [map_add, map_add, hs, ht, add_zero]
  pr_eq x t := by
    change TensorProduct.map (E.pr x).toLinearMap (G.pr x).toLinearMap t =
      ∑ i, TensorProduct.map ((F i).pr x).toLinearMap (G.pr x).toLinearMap t
    induction t using TensorProduct.inductionOn with
    | tmul v w =>
      refine (congrArg (· ⊗ₜ[ℂ] G.pr x w) (h.pr_eq x v)).trans ?_
      exact TensorProduct.sum_tmul _ _ _
    | add s t hs ht => simp only [map_add, hs, ht, Finset.sum_add_distrib]

end IsOrthogonalSum

/-! ### Sums of line bundles -/

/-- **Decompositions into line bundles.** The bundle `E` is the orthogonal sum of the line bundles
`L i`. The first Chern classes of the `L i` are the roots of `E`. -/
structure IsLineSum (E : ComplexProjectionBundle X V) {n : ℕ}
    (L : Fin n → ComplexProjectionBundle X V) : Prop extends IsOrthogonalSum E L where
  hasRank_one : ∀ i, (L i).HasRank 1

namespace IsLineSum

variable {E : ComplexProjectionBundle X V} {n : ℕ} {L : Fin n → ComplexProjectionBundle X V}

theorem pullback (h : IsLineSum E L) {Y : Type} [TopologicalSpace Y] (g : C(Y, X)) :
    IsLineSum (E.pullback g) fun i ↦ (L i).pullback g where
  toIsOrthogonalSum := h.toIsOrthogonalSum.pullback g
  hasRank_one i := (h.hasRank_one i).pullback g

variable [FiniteDimensional ℂ V] (K : Type) [CommRing K] {r : ℕ} (hr : E.HasRank r)

/-- **The Chern polynomial in terms of the roots**: `C_E(T) = ∏ (T + y i)`. -/
theorem chernPoly_eq (h : IsLineSum E L) : hr.chernPoly K =
    ∏ i, (Polynomial.X + Polynomial.C ((h.hasRank_one i).evenChern K 1)) := by
  rw [h.toIsOrthogonalSum.chernPoly_eq K h.hasRank_one hr]
  exact Finset.prod_congr rfl fun i _ ↦ (h.hasRank_one i).chernPoly_of_line K

/-- **The power sums in terms of the roots**: `s_k(E) = ∑ (y i)^k`. -/
theorem evenPowerSum_eq (h : IsLineSum E L) (k : ℕ) :
    hr.evenPowerSum K k = ∑ i, (h.hasRank_one i).evenChern K 1 ^ k := by
  rw [h.toIsOrthogonalSum.evenPowerSum_eq K h.hasRank_one hr]
  exact Finset.sum_congr rfl fun i _ ↦ (h.hasRank_one i).evenPowerSum_of_line K k

/-- **The multiplicative class in terms of the roots** is `∏ f(y i x)`. -/
theorem classSeries_eq [Algebra ℚ K] {f : PowerSeries K}
    (hf : IsUnit (PowerSeries.constantCoeff f)) (h : IsLineSum E L) :
    hr.classSeries K f = ∏ i, PowerSeries.rescale ((h.hasRank_one i).evenChern K 1)
      (PowerSeries.map (algebraMap K (EvenCohomology K (TopCat.of X))) f) := by
  rw [h.toIsOrthogonalSum.classSeries_eq K hf h.hasRank_one hr]
  refine Finset.prod_congr rfl fun i _ ↦ PowerSeries.ext fun k ↦ ?_
  rw [(h.hasRank_one i).coeff_classSeries_of_line K hf, PowerSeries.coeff_rescale,
    PowerSeries.coeff_map, Algebra.smul_def, mul_comm]

end IsLineSum

end Decomposition

end TopComb.ComplexProjectionBundle
