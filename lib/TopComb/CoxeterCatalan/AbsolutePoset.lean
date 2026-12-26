module

public import TopComb.CoxeterCatalan.OrthogonalRep
public import TopComb.CoxeterCatalan.Shelling
public import TopComb.CohenMacaulay.Poset
public import TopComb.FaceNumbers.CohenMacaulay
public import TopComb.Nerve.FiberLemma
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra

/-!
# The absolute order of a Coxeter group, and its noncrossing partitions

The reflections of a Coxeter system are the conjugates of the simple reflections. The reflection
length `ℓ w` of an element `w` is the least number of reflections with product `w`, and the absolute
order is given by `u ≤ v` if `ℓ u + ℓ (u⁻¹ * v) = ℓ v`.

* `TopComb.CoxeterCatalan.reflectionLength cs`, `TopComb.CoxeterCatalan.AbsolutePoset cs`: the
  reflection length, and the group as a poset with the absolute order.
* `TopComb.CoxeterCatalan.AbsolutePoset.iicOrderIso`: for a finite Coxeter group and an orthogonal
  representation `ρ`, the interval `[1, c]` is isomorphic to the poset `NC ρ.range (ρ c)`.

Let the Coxeter group be finite, and let `c` be the product of all simple reflections in some order.

* `TopComb.CoxeterCatalan.AbsolutePoset.lattice`: **the interval `[1, c]` is a lattice.**
* `TopComb.CoxeterCatalan.AbsolutePoset.nonempty_orderIso_orderDual`: it is self-dual (this holds
  for every element `c`).
* `TopComb.CoxeterCatalan.AbsolutePoset.isShellable_orderComplex`: **its proper part is shellable.**
* `TopComb.CoxeterCatalan.AbsolutePoset.isHomotopyCohenMacaulay_orderComplex`,
  `TopComb.CoxeterCatalan.AbsolutePoset.nonempty_homotopyEquiv_sphereWedge`: the proper part is
  homotopy Cohen–Macaulay, and homotopy equivalent to a wedge of spheres of dimension `n - 2`, where
  `n` is the number of the simple reflections.
* `TopComb.CoxeterCatalan.AbsolutePoset.reflectionLength_wordProd`: `ℓ c = n`.

## References

* D. Bessis, *The dual braid monoid*, Ann. Sci. École Norm. Sup. 36 (2003), 647–683.
* T. Brady and C. Watt, *Non-crossing partition lattices in finite real reflection groups*,
  Trans. Amer. Math. Soc. 360 (2008), 1983–2005.
* C. A. Athanasiadis, T. Brady and C. Watt, *Shellability of noncrossing partition lattices*,
  Proc. Amer. Math. Soc. 135 (2007), 939–949.
* D. Armstrong, *Generalized noncrossing partitions and combinatorics of Coxeter groups*,
  arXiv:math/0611106.
-/

@[expose] public section

open Set TauCeti TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap

namespace TopComb.CoxeterCatalan

universe u₁ u₂

variable {B : Type u₁} {G : Type u₂} [Group G] {M : CoxeterMatrix B} (cs : CoxeterSystem M G)

/-! ### The absolute order -/

/-- The reflections generate the group as a monoid. -/
theorem mem_closure_isReflection (w : G) : w ∈ Submonoid.closure {t | cs.IsReflection t} := by
  induction w using cs.simple_induction with
  | simple i => exact Submonoid.subset_closure (cs.isReflection_simple i)
  | one => exact one_mem _
  | mul w w' h h' => exact mul_mem h h'

/-- **The reflection length**: the least number of reflections of a Coxeter system with product
`w`. -/
noncomputable def reflectionLength (w : G) : ℕ := Monoid.setWordLength {t | cs.IsReflection t} w

theorem reflectionLength_mul_le (u v : G) :
    reflectionLength cs (u * v) ≤ reflectionLength cs u + reflectionLength cs v :=
  Monoid.setWordLength_mul_le (mem_closure_isReflection cs u) (mem_closure_isReflection cs v)

@[simp] theorem reflectionLength_eq_zero_iff {w : G} : reflectionLength cs w = 0 ↔ w = 1 := by
  constructor
  · intro h
    obtain ⟨l, hl, hn⟩ := Monoid.exists_isWordOver_length_eq_setWordLength
      (mem_closure_isReflection cs w)
    have h₁ : l = [] := List.length_eq_zero_iff.1 (hn.trans h)
    rw [← hl.2, h₁, List.prod_nil]
  · rintro rfl
    exact Nat.le_zero.1 (Nat.sInf_le ⟨[], ⟨by simp, rfl⟩, rfl⟩)

/-- **The absolute order** of a Coxeter group: the group as a poset with `u ≤ v` if
`ℓ u + ℓ (u⁻¹ * v) = ℓ v` for the reflection length `ℓ`. -/
def AbsolutePoset (_ : CoxeterSystem M G) : Type _ := G

namespace AbsolutePoset

/-- An element of the group as an element of the absolute order. -/
def of : G ≃ AbsolutePoset cs := Equiv.refl _

variable {cs}

/-- The element of the group given by an element of the absolute order. -/
def val : AbsolutePoset cs ≃ G := Equiv.refl _

@[simp] theorem val_of (w : G) : val (of cs w) = w := rfl

instance : PartialOrder (AbsolutePoset cs) where
  le u v := reflectionLength cs (val u) + reflectionLength cs ((val u)⁻¹ * val v) =
    reflectionLength cs (val v)
  le_refl u := by rw [inv_mul_cancel, (reflectionLength_eq_zero_iff cs).2 rfl, add_zero]
  le_trans u v w h h' := by
    have h₁ := reflectionLength_mul_le cs ((val u)⁻¹ * val v) ((val v)⁻¹ * val w)
    have h₂ := reflectionLength_mul_le cs (val u) ((val u)⁻¹ * val w)
    rw [mul_assoc, mul_inv_cancel_left] at h₁
    rw [mul_inv_cancel_left] at h₂
    omega
  le_antisymm u v h h' := by
    have h₁ : reflectionLength cs ((val u)⁻¹ * val v) = 0 := by omega
    exact val.injective (inv_mul_eq_one.1 ((reflectionLength_eq_zero_iff cs).1 h₁))

theorem le_iff {u v : AbsolutePoset cs} : u ≤ v ↔
    reflectionLength cs (val u) + reflectionLength cs ((val u)⁻¹ * val v) =
      reflectionLength cs (val v) := Iff.rfl

instance : OrderBot (AbsolutePoset cs) where
  bot := of cs 1
  bot_le u := le_iff.2 (by
    rw [val_of, inv_one, one_mul, (reflectionLength_eq_zero_iff cs).2 rfl, zero_add])

@[simp] theorem val_bot : val (⊥ : AbsolutePoset cs) = 1 := rfl

/-! ### Comparison with reflection groups -/

section Rep

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {e : B → V} [Finite G]

theorem le_iff_absLE (h : IsOrthogonalRep cs ρ e) {u v : AbsolutePoset cs} :
    u ≤ v ↔ AbsLE (ρ (val u)) (ρ (val v)) := by
  rw [le_iff, reflectionLength, reflectionLength, reflectionLength, h.setWordLength_eq,
    h.setWordLength_eq, h.setWordLength_eq, map_mul, map_inv]
  rfl

/-- **Intervals of the absolute order.** For an orthogonal representation `ρ` of a finite Coxeter
group the interval `[1, c]` of the absolute order is isomorphic to the poset `NC ρ.range (ρ c)`. -/
noncomputable def iicOrderIso (h : IsOrthogonalRep cs ρ e) (c : G) :
    Iic (of cs c) ≃o NC ρ.range (ρ.rangeRestrict c) :=
  RelIso.ofSurjective
    { toFun := fun u => ⟨ρ (val u.1), ⟨val u.1, rfl⟩, (le_iff_absLE h).1 u.2⟩
      inj' := fun _ _ huv => Subtype.ext (val.injective (h.injective (congrArg Subtype.val huv)))
      map_rel_iff' := (le_iff_absLE h).symm }
    fun a => by
      obtain ⟨_, ⟨w, rfl⟩, hw⟩ := a
      exact ⟨⟨of cs w, (le_iff_absLE h).2 hw⟩, rfl⟩

end Rep

/-! ### The noncrossing partitions of a finite Coxeter group -/

section Finite

variable [Finite G]

/-- **The intervals `[1, c]` of the absolute order of a finite Coxeter group are self-dual.** -/
theorem nonempty_orderIso_orderDual [Finite B] (c : G) :
    Nonempty (Iic (of cs c) ≃o (Iic (of cs c))ᵒᵈ) := by
  have := Fintype.ofFinite B
  obtain ⟨ρ, e, h⟩ := exists_isOrthogonalRep cs
  let φ := iicOrderIso h c
  exact ⟨(φ.trans NC.kreweras).trans φ.symm.dual⟩

variable {ω : List B}

theorem finite_of_forall_mem (hω' : ∀ i, i ∈ ω) : Finite B :=
  Set.finite_univ_iff.1 (ω.finite_toSet.subset fun i _ => hω' i)

/-- The reflection length of the product of all simple reflections in any order is their number. -/
theorem reflectionLength_wordProd (hω : ω.Nodup) (hω' : ∀ i, i ∈ ω) :
    reflectionLength cs (cs.wordProd ω) = Nat.card B := by
  have := finite_of_forall_mem hω'
  have := Fintype.ofFinite B
  obtain ⟨ρ, e, h⟩ := exists_isOrthogonalRep cs
  rw [reflectionLength, h.setWordLength_eq, movedRank,
    (h.isCoxeterElement_wordProd hω hω').movedSpace_eq]
  have h₁ : Submodule.span ℝ (roots ρ.range) = ⊤ := by
    rw [eq_top_iff, ← h.span_eq_top]
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    exact h.mem_roots_basis i
  rw [h₁, finrank_top, finrank_euclideanSpace, Nat.card_eq_fintype_card]

theorem exists_isGLB (hω : ω.Nodup) (hω' : ∀ i, i ∈ ω) (a b : Iic (of cs (cs.wordProd ω))) :
    ∃ d, IsGLB {a, b} d := by
  have := finite_of_forall_mem hω'
  have := Fintype.ofFinite B
  obtain ⟨ρ, e, h⟩ := exists_isOrthogonalRep cs
  have : Finite ρ.range := Set.finite_range ρ
  let φ := iicOrderIso h (cs.wordProd ω)
  obtain ⟨d, hd⟩ := IsCoxeterElement.exists_isGLB (c := ρ.rangeRestrict (cs.wordProd ω))
    h.isReflectionGroup (h.isCoxeterElement_wordProd hω hω') (φ a) (φ b)
  exact ⟨φ.symm d, φ.isGLB_image.1 (by rw [image_pair]; exact hd)⟩

theorem exists_isLUB (hω : ω.Nodup) (hω' : ∀ i, i ∈ ω) (a b : Iic (of cs (cs.wordProd ω))) :
    ∃ d, IsLUB {a, b} d := by
  have := finite_of_forall_mem hω'
  obtain ⟨φ⟩ := nonempty_orderIso_orderDual (cs := cs) (cs.wordProd ω)
  obtain ⟨d, hd⟩ := exists_isGLB hω hω' (OrderDual.ofDual (φ a)) (OrderDual.ofDual (φ b))
  exact ⟨φ.symm (OrderDual.toDual d), φ.isLUB_image.1 (by rw [image_pair]; exact hd.dual)⟩

/-- **The noncrossing partition lattice of a finite Coxeter group.** Let `c` be the product of all
simple reflections in some order. Then the interval `[1, c]` of the absolute order is a lattice.
(D. Bessis, *The dual braid monoid*, 2003; T. Brady and C. Watt, *Non-crossing partition lattices in
finite real reflection groups*, 2008.) -/
@[instance_reducible]
noncomputable def lattice (hω : ω.Nodup) (hω' : ∀ i, i ∈ ω) :
    Lattice (Iic (of cs (cs.wordProd ω))) where
  __ := (inferInstance : PartialOrder (Iic (of cs (cs.wordProd ω))))
  inf a b := (exists_isGLB hω hω' a b).choose
  inf_le_left a b := (exists_isGLB hω hω' a b).choose_spec.1 (mem_insert _ _)
  inf_le_right a b := (exists_isGLB hω hω' a b).choose_spec.1 (mem_insert_of_mem _ rfl)
  le_inf a b d h₁ h₂ := (exists_isGLB hω hω' b d).choose_spec.2 (by
    rintro e (rfl | rfl)
    · exact h₁
    · exact h₂)
  sup a b := (exists_isLUB hω hω' a b).choose
  le_sup_left a b := (exists_isLUB hω hω' a b).choose_spec.1 (mem_insert _ _)
  le_sup_right a b := (exists_isLUB hω hω' a b).choose_spec.1 (mem_insert_of_mem _ rfl)
  sup_le a b d h₁ h₂ := (exists_isLUB hω hω' a b).choose_spec.2 (by
    rintro e (rfl | rfl)
    · exact h₁
    · exact h₂)

/-- An isomorphism of the proper part of `[1, c]` with the one of the reflection group. -/
theorem exists_orderIso_properPart [Fintype B] (hω : ω.Nodup) (hω' : ∀ i, i ∈ ω) :
    ∃ (W : Subgroup (EuclideanSpace ℝ B ≃ₗᵢ[ℝ] EuclideanSpace ℝ B)) (_ : Finite W) (c : W),
      IsReflectionGroup W ∧ IsCoxeterElement W c.1 ∧ movedRank c.1 = Nat.card B ∧
      Nonempty (Iic (of cs (cs.wordProd ω)) ≃o NC W c) ∧
      Nonempty ({a : Iic (of cs (cs.wordProd ω)) // a ≠ ⊥ ∧ a ≠ ⊤} ≃o
        {a : NC W c // a ≠ ⊥ ∧ a ≠ ⊤}) := by
  obtain ⟨ρ, e, h⟩ := exists_isOrthogonalRep cs
  let φ := iicOrderIso h (cs.wordProd ω)
  refine ⟨ρ.range, Set.finite_range ρ, ρ.rangeRestrict (cs.wordProd ω), h.isReflectionGroup,
    h.isCoxeterElement_wordProd hω hω', ?_, ⟨φ⟩,
    ⟨{ φ.toEquiv.subtypeEquiv fun a => ?_ with map_rel_iff' := φ.map_rel_iff }⟩⟩
  · exact (h.setWordLength_eq _).symm.trans (reflectionLength_wordProd hω hω')
  · exact and_congr (not_congr (map_eq_bot_iff φ).symm)
      (not_congr (map_eq_top_iff φ).symm)

/-- **The proper part of the noncrossing partition lattice of a finite Coxeter group is shellable**
of dimension `n - 2`, where `n = d + 2` is the number of the simple reflections. (C. A.
Athanasiadis, T. Brady and C. Watt, *Shellability of noncrossing partition lattices*, 2007.) -/
theorem isShellable_orderComplex (hω : ω.Nodup) (hω' : ∀ i, i ∈ ω) {d : ℕ}
    (hd : Nat.card B = d + 2) : (orderComplex {a : Iic (of cs (cs.wordProd ω)) //
      a ≠ ⊥ ∧ a ≠ ⊤}).toPreAbstractSimplicialComplex.IsShellable d := by
  classical
  have := finite_of_forall_mem hω'
  have := Fintype.ofFinite B
  obtain ⟨W, _, c, hW, hc, hr, -, ⟨φ⟩⟩ := exists_orderIso_properPart (cs := cs) hω hω'
  have h := hc.isShellable_orderComplex hW (hr.trans hd)
  rw [isShellable_iff_isNonpureShellable] at h ⊢
  refine ⟨(isNonpureShellable_orderComplex_congr φ).2 h.1, ?_⟩
  refine (FaceNumbers.isPure_map_iff _ φ.toEquiv.toEmbedding).1 ?_
  exact (map_orderComplex_orderIso φ).symm ▸ h.2

open Classical in
/-- The proper part of the noncrossing partition lattice of a finite Coxeter group is homotopy
Cohen–Macaulay. -/
theorem isHomotopyCohenMacaulay_orderComplex (hω : ω.Nodup) (hω' : ∀ i, i ∈ ω)
    (hn : 2 ≤ Nat.card B) :
    IsHomotopyCohenMacaulay (orderComplex {a : Iic (of cs (cs.wordProd ω)) //
      a ≠ ⊥ ∧ a ≠ ⊤}).toPreAbstractSimplicialComplex := by
  have := finite_of_forall_mem hω'
  have := Fintype.ofFinite B
  obtain ⟨W, _, c, hW, hc, hr, -, ⟨φ⟩⟩ := exists_orderIso_properPart (cs := cs) hω hω'
  exact (isHomotopyCohenMacaulay_orderComplex_congr φ).2
    (hc.isHomotopyCohenMacaulay_orderComplex hW (hr.symm ▸ hn))

/-- **The homotopy type of the noncrossing partition lattice of a finite Coxeter group** with
`n ≥ 2` simple reflections: its proper part is homotopy equivalent to a wedge of spheres of
dimension `n - 2`, and the number of the spheres is the absolute value of the Möbius number
`μ 1 c`. -/
theorem nonempty_homotopyEquiv_sphereWedge (hω : ω.Nodup) (hω' : ∀ i, i ∈ ω)
    (hn : 2 ≤ Nat.card B) [LocallyFiniteOrder (Iic (of cs (cs.wordProd ω)))]
    [DecidableEq (Iic (of cs (cs.wordProd ω)))] :
    Nonempty (Nerve.Poly (orderComplex {a : Iic (of cs (cs.wordProd ω)) //
      a ≠ ⊥ ∧ a ≠ ⊤}).toPreAbstractSimplicialComplex ≃ₕ
        TopCat.sphereWedge.{u₁} fun _ : ULift.{u₁}
          (Fin (IncidenceAlgebra.mu ℤ (⊥ : Iic (of cs (cs.wordProd ω))) ⊤).natAbs) =>
            Nat.card B - 2) := by
  classical
  have := finite_of_forall_mem hω'
  have := Fintype.ofFinite B
  obtain ⟨W, _, c, hW, hc, hr, ⟨ψ⟩, ⟨φ⟩⟩ := exists_orderIso_properPart (cs := cs) hω hω'
  have : Fintype (NC W c) := Fintype.ofFinite _
  let _ : LocallyFiniteOrder (NC W c) := Fintype.toLocallyFiniteOrder
  obtain ⟨χ⟩ := hc.nonempty_homotopyEquiv_sphereWedge hW (hr.symm ▸ hn)
  have hmu : IncidenceAlgebra.mu ℤ (⊥ : NC W c) ⊤ =
      IncidenceAlgebra.mu ℤ (⊥ : Iic (of cs (cs.wordProd ω))) ⊤ := by
    rw [← ψ.mu_map, ψ.map_bot, ψ.map_top]
  rw [hmu, hr] at χ
  let E := ((Nerve.realizationHomeomorph _).symm.trans
    (Nerve.orderComplexHomeomorphOfOrderIso φ)).trans (Nerve.realizationHomeomorph _)
  exact ⟨E.toHomotopyEquiv.trans χ⟩

end Finite

end AbsolutePoset

end TopComb.CoxeterCatalan
