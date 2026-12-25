module

public import TopComb.StageLocalization.WeightSplitting
public import TopComb.StageLocalization.StageChern
public import TopComb.ChernClasses.Conjugate

/-!
# Parts of a complex vector bundle given by orthogonal projections

Let `E` be a complex vector bundle in `V` and let `P` be an orthogonal projection of `V` that maps
every fibre of `E` into itself. Then the spaces `P(E_x)` form a vector bundle. If finitely many such
projections `P_j` add up to the identity, then `E` is the direct sum of these bundles, and the Chern
polynomial of `E` is the product of their Chern polynomials.

* `TopComb.StageTangent.compress`: the bundle with the fibres `P(E_x)`;
* `TopComb.StageTangent.polyOf`: the Chern polynomial of a bundle of constant rank;
* `TopComb.StageTangent.polyOf_eq_prod_compress`: the product formula.
-/

@[expose] public section

noncomputable section

open Set Function Module

open scoped InnerProductSpace ComplexConjugate

namespace TopComb.StageTangent

open ComplexProjectionBundle StageLocalization

section Compress

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- An orthogonal projection of `V` that maps every fibre of `E` into itself. -/
structure IsPart (E : ComplexProjectionBundle X V) (P : V →L[ℂ] V) : Prop where
  idem : ∀ v, P (P v) = P v
  symm : ∀ v w, ⟪P v, w⟫_ℂ = ⟪v, P w⟫_ℂ
  mem : ∀ x, ∀ v ∈ E.fiber x, P v ∈ E.fiber x

variable {E : ComplexProjectionBundle X V} {P : V →L[ℂ] V}

/-- The projection commutes with the projections to the fibres. -/
theorem IsPart.comm (h : IsPart E P) (x : X) (v : V) : E.pr x (P v) = P (E.pr x v) := by
  have h₁ (w : V) : E.pr x (P (E.pr x w)) = P (E.pr x w) :=
    E.mem_fiber.1 (h.mem x _ (E.pr_mem x w))
  refine ext_inner_right ℂ fun w ↦ ?_
  rw [E.symm, h.symm, ← h₁, ← E.symm, ← h.symm, ← E.symm, h₁]

/-- **The bundle with the fibres** `P(E_x)`. -/
def compress (E : ComplexProjectionBundle X V) (P : V →L[ℂ] V) (h : IsPart E P) :
    ComplexProjectionBundle X V where
  pr := ⟨fun x ↦ P.comp (E.pr x), continuous_const.clm_comp E.pr.continuous⟩
  idem x v := by
    change P (E.pr x (P (E.pr x v))) = P (E.pr x v)
    rw [h.comm, E.idem, h.idem]
  symm x v w := by
    change ⟪P (E.pr x v), w⟫_ℂ = ⟪v, P (E.pr x w)⟫_ℂ
    rw [h.symm, E.symm, h.comm]

theorem mem_fiber_compress (h : IsPart E P) {x : X} {v : V} :
    v ∈ (compress E P h).fiber x ↔ v ∈ E.fiber x ∧ P v = v := by
  rw [ComplexProjectionBundle.mem_fiber]
  change P (E.pr x v) = v ↔ _
  constructor
  · intro hv
    refine ⟨?_, ?_⟩
    · rw [← hv]
      exact h.mem x _ (E.pr_mem x v)
    · rw [← hv, h.idem]
  · rintro ⟨h₁, h₂⟩
    rw [E.mem_fiber.1 h₁, h₂]

theorem apply_mem_compress (h : IsPart E P) {x : X} {v : V} (hv : v ∈ E.fiber x) :
    P v ∈ (compress E P h).fiber x := (mem_fiber_compress h).2 ⟨h.mem x v hv, h.idem v⟩

end Compress

section Poly

variable {X V W : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (K : Type) [CommRing K]

open Classical in
/-- **The Chern polynomial** of a bundle of constant rank, without reference to the rank; it is `1`
if the rank is not constant. -/
def polyOf (E : ComplexProjectionBundle X V) : Polynomial (EvenCohomology K (TopCat.of X)) :=
  if h : ∃ r, E.HasRank r then h.choose_spec.chernPoly K else 1

theorem polyOf_eq [Nonempty X] {E : ComplexProjectionBundle X V} {r : ℕ} (hr : E.HasRank r) :
    polyOf K E = hr.chernPoly K := by
  have h : ∃ r, E.HasRank r := ⟨r, hr⟩
  rw [polyOf, dite_eq_left h]
  obtain ⟨x⟩ := ‹Nonempty X›
  have h₁ : h.choose = r := (h.choose_spec x).symm.trans (hr x)
  generalize_proofs h₂
  revert h₂
  generalize h.choose = s at h₁
  subst h₁
  exact fun _ ↦ rfl

/-- A map of bundles of the same rank that is injective on the fibres pulls back the Chern
polynomial. -/
theorem polyOf_fiberMap [Nonempty X] {Y : Type} [TopologicalSpace Y] {g : C(X, Y)}
    {E : ComplexProjectionBundle X V} {E' : ComplexProjectionBundle Y W} (φ : FiberMap g E E')
    {r : ℕ} (hr : E.HasRank r) (hr' : E'.HasRank r) :
    polyOf K E = (polyOf K E').map (evenMap (TopCat.ofHom g)).toRingHom := by
  have : Nonempty Y := ‹Nonempty X›.map g
  rw [polyOf_eq K hr, polyOf_eq K hr', φ.chernPoly_eq K hr hr']

theorem evenMap_id_toRingHom : (evenMap (K := K) (TopCat.ofHom (.id X))).toRingHom = .id _ :=
  RingHom.ext fun a ↦ evenMap_id a

/-- Isomorphic bundles have the same Chern polynomial. -/
theorem polyOf_congr [Nonempty X] {E : ComplexProjectionBundle X V}
    {E' : ComplexProjectionBundle X W} (φ : FiberMap (.id X) E E') {r : ℕ} (hr : E.HasRank r)
    (hr' : E'.HasRank r) : polyOf K E = polyOf K E' := by
  rw [polyOf_fiberMap K φ hr hr', evenMap_id_toRingHom, Polynomial.map_id]

/-- The conjugate bundle has the Chern polynomial `(-1)ʳ C(-T)`. -/
theorem polyOf_conjugation [Nonempty X] {E : ComplexProjectionBundle X V}
    {E' : ComplexProjectionBundle X W} (φ : Conjugation E E') {r : ℕ} (hr : E.HasRank r)
    (hr' : E'.HasRank r) :
    polyOf K E = (-1) ^ r * (polyOf K E').comp (-Polynomial.X) := by
  rw [polyOf_eq K hr, polyOf_eq K hr', φ.chernPoly_eq K hr hr']

variable {ι : Type} [Fintype ι] {E : ComplexProjectionBundle X V} {P : ι → V →L[ℂ] V}
  (h : ∀ j, IsPart E (P j)) (h₁ : ∀ v, ∑ j, P j v = v) (h₂ : ∀ i j v, i ≠ j → P i (P j v) = 0)

include h₁ h₂ in
/-- The rank of `E` is the sum of the ranks of the parts. -/
theorem hasRank_of_compress {r : ι → ℕ} (hr : ∀ j, (compress E (P j) (h j)).HasRank (r j)) :
    E.HasRank (∑ j, r j) := fun x ↦ by
  let e : E.fiber x →ₗ[ℂ] ∀ j, (compress E (P j) (h j)).fiber x :=
    LinearMap.pi fun j ↦ ((P j).toLinearMap.comp (E.fiber x).subtype).codRestrict _
      fun v ↦ apply_mem_compress (h j) v.2
  have he : Bijective e := by
    refine ⟨fun v w hvw ↦ Subtype.ext ?_, fun w ↦ ⟨⟨∑ j, (w j : V), (E.fiber x).sum_mem fun j _ ↦
      ((mem_fiber_compress (h j)).1 (w j).2).1⟩, funext fun i ↦ Subtype.ext ?_⟩⟩
    · rw [← h₁ v, ← h₁ w]
      exact Finset.sum_congr rfl fun j _ ↦ congrArg Subtype.val (congrFun hvw j)
    · change P i (∑ j, (w j : V)) = w i
      rw [map_sum, Finset.sum_eq_single i]
      · exact ((mem_fiber_compress (h i)).1 (w i).2).2
      · intro j _ hij
        rw [← ((mem_fiber_compress (h j)).1 (w j).2).2, h₂ i j _ hij.symm]
      · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  rw [(LinearEquiv.ofBijective e he).finrank_eq, finrank_pi_fintype]
  exact Finset.sum_congr rfl fun j _ ↦ hr j x

/-- The splitting of a bundle in the direct sum of its parts. -/
def splitMap : FiberMap (.id X) E (piSum fun j ↦ compress E (P j) (h j)) where
  op := .const _ (LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun j ↦ P j v
      map_add' := fun v w ↦ by ext j; exact map_add _ _ _
      map_smul' := fun c v ↦ by ext j; exact map_smul _ _ _ })
  mem x v hv := mem_fiber_piSum.2 fun j ↦ apply_mem_compress (h j) hv
  inj x v hv h₀ := by
    rw [← h₁ v]
    exact Finset.sum_eq_zero fun j _ ↦ congrFun (congrArg WithLp.ofLp h₀) j

include h₁ h₂ in
/-- **The Chern polynomial of a bundle is the product of the Chern polynomials of its parts.** -/
theorem polyOf_eq_prod_compress [Nonempty X] {r : ι → ℕ}
    (hr : ∀ j, (compress E (P j) (h j)).HasRank (r j)) :
    polyOf K E = ∏ j, polyOf K (compress E (P j) (h j)) := by
  have hE := hasRank_of_compress h h₁ h₂ hr
  rw [polyOf_congr K (splitMap h h₁) hE (hasRank_piSum hr), polyOf_eq K (hasRank_piSum hr),
    chernPoly_piSum K hr]
  exact Finset.prod_congr rfl fun j _ ↦ (polyOf_eq K (hr j)).symm

end Poly

end TopComb.StageTangent
