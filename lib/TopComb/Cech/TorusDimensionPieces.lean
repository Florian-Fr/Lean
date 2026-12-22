module

public import TopComb.Cech.TorusDimensionOrbit
public import TopComb.Cech.TorusDimensionUnion
public import TopComb.Cohomology.BorelFormulaTorus

/-!
# The fixed pieces of the orbit space

Choose a circle image `S` with fixed set the stationary set `F`. In `X/S`
the fixed pieces are disjoint away from `F`. We apply the existing
orbit calculation for actions without stationary points only on this open
complement. The cohomology calculation takes place on closed subspaces of
the original orbit space, relative to the image of `F`.
-/

@[expose] public section

noncomputable section

namespace TopComb.Cech.TorusDimension

open Set MulAction BorelFormula
open scoped QuotientAction

universe u

variable {k : ℕ}

section Geometry

variable (k) (X : Type u) [MulAction (Fin k → Circle) X]

/-- The invariant open complement of the stationary points. -/
def moving : SubMulAction (Fin k → Circle) X where
  carrier := (fixedPoints (Fin k → Circle) X)ᶜ
  smul_mem' g x hx h := hx (by
    have he : g • x = x := by
      apply MulAction.injective g
      exact h g
    rwa [← he])

/-- A codimension-one subtorus has an active piece when its fixed set
contains a point outside the stationary set. -/
def Active (H : Subtorus k) : Prop :=
  ∃ x ∈ fixedPoints H.val X, x ∉ fixedPoints (Fin k → Circle) X

variable {k X}

theorem moving_fixed (H : Subgroup (Fin k → Circle)) (x : moving k X) :
    x ∈ fixedPoints H (moving k X) ↔ x.val ∈ fixedPoints H X :=
  ⟨fun h t => congrArg Subtype.val (h t), fun h t => Subtype.ext (h t)⟩

theorem moving_active (H : Subtorus k) :
    (fixedPoints H.val (moving k X)).Nonempty ↔ Active k X H := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x.val, (moving_fixed _ x).mp hx, x.property⟩
  · rintro ⟨x, hx, hn⟩
    exact ⟨⟨x, hn⟩, (moving_fixed _ _).mpr hx⟩

theorem not_active_iff (H : Subtorus k) :
    ¬ Active k X H ↔ fixedPoints H.val X = fixedPoints (Fin k → Circle) X := by
  constructor
  · intro h
    ext x
    exact ⟨fun hx => by_contra fun hn => h ⟨x, hx, hn⟩, fun hx g => hx g⟩
  · rintro he ⟨x, hx, hn⟩
    exact hn (he ▸ hx)

variable (c : Fin k → ℤ)

theorem circle_fixed_eq (h : fixedPoints (torusCircle c).range (moving k X) = ∅) :
    fixedPoints (torusCircle c).range X = fixedPoints (Fin k → Circle) X := by
  ext x
  refine ⟨fun hx => ?_, fun hx g => hx g⟩
  by_contra hn
  have : (⟨x, hn⟩ : moving k X) ∈ fixedPoints (torusCircle c).range (moving k X) :=
    (moving_fixed _ _).mpr hx
  rw [h] at this
  exact this

theorem moving_stabilizers (hfin : (range fun x : X => stabilizer (Fin k → Circle) x).Finite) :
    (range fun x : moving k X => stabilizer (Fin k → Circle) x).Finite := by
  refine hfin.subset ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨x.val, (SubMulAction.stabilizer_of_subMul x).symm⟩

variable [TopologicalSpace X] [T2Space X] [ContinuousSMul (Fin k → Circle) X]

/-- There is a circle image with no fixed points outside the stationary set. -/
theorem exists_circle (hfin : (range fun x : X => stabilizer (Fin k → Circle) x).Finite) :
    ∃ c : Fin k → ℤ, fixedPoints (torusCircle c).range (moving k X) = ∅ := by
  apply exists_torusCircle_fixedPoints_eq_empty (moving_stabilizers hfin)
  exact eq_empty_of_forall_notMem fun x h => x.property fun g => congrArg Subtype.val (h g)

/-- Only finitely many subtori have a fixed point outside `F`. -/
theorem finite_active (hfin : (range fun x : X => stabilizer (Fin k → Circle) x).Finite) :
    {H : Subtorus k | Active k X H}.Finite := by
  obtain ⟨c, hc⟩ := exists_circle hfin
  have h := finite_codimOneSubtori_nonempty c hc (moving_stabilizers hfin)
  apply Set.Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
  refine h.subset ?_
  rintro _ ⟨H, hH, rfl⟩
  exact ⟨H.property, (moving_active H).mpr hH⟩

omit [T2Space X] [ContinuousSMul (Fin k → Circle) X] in
theorem moving_orbit_fixed (x : moving k X) :
    orbitMk (torusCircle c).range (moving k X) x ∈
      fixedPoints (Fin k → Circle) (orbitRel.Quotient (torusCircle c).range (moving k X)) ↔
      orbitMk (torusCircle c).range X x.val ∈
        fixedPoints (Fin k → Circle) (orbitRel.Quotient (torusCircle c).range X) := by
  rw [orbitMk_mem_fixedPoints_iff_forall, orbitMk_mem_fixedPoints_iff_forall]
  exact ⟨fun h g => (h g).imp fun _ he => congrArg Subtype.val he,
    fun h g => (h g).imp fun _ he => Subtype.ext he⟩

/-- The relative subspace in the orbit space. -/
abbrev core (X : Type u) [TopologicalSpace X] [MulAction (Fin k → Circle) X] :
    Set (orbitRel.Quotient (torusCircle c).range X) :=
  orbitMk (torusCircle c).range X '' fixedPoints (torusCircle c).range X

/-- The piece indexed by a codimension-one subtorus. -/
abbrev piece (X : Type u) [TopologicalSpace X] [MulAction (Fin k → Circle) X] (H : Subtorus k) :
    Set (orbitRel.Quotient (torusCircle c).range X) :=
  orbitMk (torusCircle c).range X '' fixedPoints H.val X

omit [T2Space X] [ContinuousSMul (Fin k → Circle) X] in
theorem orbit_image_iff (H : Subgroup (Fin k → Circle)) (x : X) :
    orbitMk (torusCircle c).range X x ∈ orbitMk (torusCircle c).range X '' fixedPoints H X ↔
      x ∈ fixedPoints H X := by
  constructor
  · rintro ⟨y, hy, he⟩
    obtain ⟨s, hs⟩ := (orbitMk_eq_orbitMk_iff _).mp he
    have hxy : x = (s⁻¹ : (torusCircle c).range) • y := by rw [← hs, inv_smul_smul]
    rw [hxy]
    exact (((s⁻¹ : (torusCircle c).range) : Fin k → Circle) • (⟨y, hy⟩ : fixedPoints H X)).property
  exact fun hx => ⟨x, hx, rfl⟩

theorem closed_core : IsClosed (core c X) := isClosed_image_fixedPoints c (torusCircle c).range

omit [T2Space X] [ContinuousSMul (Fin k → Circle) X] in
theorem stationary_core (hc : fixedPoints (torusCircle c).range (moving k X) = ∅) :
    core c X ⊆ fixedPoints (Fin k → Circle) (orbitRel.Quotient (torusCircle c).range X) := by
  rintro _ ⟨x, hx, rfl⟩ g
  rw [circle_fixed_eq c hc] at hx
  rw [smul_orbitMk_eq, hx g]

/-- Distinct active pieces meet only inside the relative subspace. -/
theorem piece_overlap (hc : fixedPoints (torusCircle c).range (moving k X) = ∅)
    (H J : Subtorus k) (hne : H ≠ J) :
    piece c X H ∩ piece c X J ⊆ core c X := by
  rintro _ ⟨⟨x, hx, rfl⟩, hx'⟩
  by_cases hs : x ∈ fixedPoints (torusCircle c).range X
  · exact ⟨x, hs, rfl⟩
  have hnot : x ∉ fixedPoints (Fin k → Circle) X := by rwa [← circle_fixed_eq c hc]
  let y : moving k X := ⟨x, hnot⟩
  have hj := (orbit_image_iff c J.val x).mp hx'
  exact (hne (Subtype.ext (eq_of_mem_fixedPoints_codimOneSubtori c hc H.property J.property
    ((moving_fixed _ y).mpr hx) ((moving_fixed _ y).mpr hj)))).elim

/-- The whole fixed subspace of the orbit space consists of the stationary
part together with the active pieces. -/
theorem fixed_orbit_union (hc : fixedPoints (torusCircle c).range (moving k X) = ∅)
    (s : Finset (Subtorus k)) (hs : ∀ H, H ∈ s ↔ Active k X H) :
    fixedPoints (Fin k → Circle) (orbitRel.Quotient (torusCircle c).range X) =
      core c X ∪ ⋃ H ∈ s, piece c X H := by
  ext ξ
  obtain ⟨x, rfl⟩ : ∃ x, orbitMk (torusCircle c).range X x = ξ := ⟨ξ.out, Quotient.out_eq ξ⟩
  by_cases h : x ∈ fixedPoints (torusCircle c).range X
  · have hx : orbitMk (torusCircle c).range X x ∈ core c X := ⟨x, h, rfl⟩
    exact iff_of_true (stationary_core c hc hx) (Or.inl hx)
  have hn : x ∉ fixedPoints (Fin k → Circle) X := by rwa [← circle_fixed_eq c hc]
  let y : moving k X := ⟨x, hn⟩
  rw [← moving_orbit_fixed c y, orbitMk_mem_fixedPoints_iff_exists_codimOneSubtori c hc]
  constructor
  · rintro ⟨H, hH, hy⟩
    have hx := (moving_fixed H y).mp hy
    exact Or.inr (mem_iUnion₂.mpr ⟨⟨H, hH⟩, (hs _).mpr ⟨x, hx, hn⟩, x, hx, rfl⟩)
  · rintro (hx | hx)
    · exact (h ((orbit_image_iff c (torusCircle c).range x).mp hx)).elim
    obtain ⟨H, _, hH⟩ := mem_iUnion₂.mp hx
    exact ⟨H.val, H.property, (moving_fixed _ y).mpr ((orbit_image_iff c H.val x).mp hH)⟩

end Geometry

end TopComb.Cech.TorusDimension
