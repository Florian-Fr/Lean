module

public import TopComb.StiefelWhitney.Family
public import TopComb.Cohomology.DoubleCover.Naturality
public import TopComb.Cohomology.Singular

/-!
# The projective bundle of a family of projections

Let `E` be a vector bundle over `X`, given as a family of projections of `V`.

* `ProjectionBundle.Sph`: the unit sphere bundle `S(E) ⊆ X × V`, with the antipodal action of `ℤˣ`;
* `ProjectionBundle.Projective`: the projective bundle `P(E) = S(E)/±1`, with the double cover
  `E.line : S(E) → P(E)` (`ProjectionBundle.isCover`) and the projection `E.toBase : P(E) → X`;
* `ProjectionBundle.taut`: the class `x ∈ H¹(P(E); 𝔽₂)` of this double cover.

For double covers `p : A → B` and `p' : A' → B'` an equivariant map `f : A → A'` induces a map
`coverMap : B → B'` of the bases, which pulls the class of `p'` back to the class of `p`
(`Height.DoubleCover.pull_coverMap`).
-/

@[expose] public section

noncomputable section

open Topology Module
open scoped RealInnerProductSpace
open TopComb.Height TopComb.Height.DoubleCover
open TopComb.Postnikov (pull pull_comp)

namespace TopComb

namespace Height.DoubleCover

variable {A B A' B' : Type} [TopologicalSpace A] [TopologicalSpace B] [MulAction ℤˣ A]
  [TopologicalSpace A'] [TopologicalSpace B'] [MulAction ℤˣ A']
  {p : C(A, B)} {p' : C(A', B')}

/-- Two points of a double cover lie over the same point if and only if they are equal or
opposite. -/
theorem apply_eq_iff (hp : IsQuotientCoveringMap p ℤˣ) {a b : A} :
    p a = p b ↔ a = b ∨ a = (-1 : ℤˣ) • b := by
  rw [hp.apply_eq_iff_mem_orbit]
  constructor
  · rintro ⟨g, rfl⟩
    rcases Int.units_eq_one_or g with rfl | rfl
    · exact Or.inl (one_smul _ b)
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨1, one_smul _ _⟩
    · exact ⟨-1, rfl⟩

/-- An equivariant map of double covers is compatible with the projections. -/
theorem factorsThrough (hp : IsQuotientCoveringMap p ℤˣ) (hq : IsQuotientCoveringMap p' ℤˣ)
    (f : C(A, A')) (hf : ∀ a, f ((-1 : ℤˣ) • a) = (-1 : ℤˣ) • f a) :
    Function.FactorsThrough (p'.comp f) p := fun a b h => by
  rcases (apply_eq_iff hp).1 h with rfl | rfl
  · rfl
  · exact (congrArg p' (hf b)).trans (hq.map_smul _)

/-- The map of the bases induced by an equivariant map of double covers. -/
def coverMap (hp : IsQuotientCoveringMap p ℤˣ) (hq : IsQuotientCoveringMap p' ℤˣ)
    (f : C(A, A')) (hf : ∀ a, f ((-1 : ℤˣ) • a) = (-1 : ℤˣ) • f a) : C(B, B') :=
  hp.toIsQuotientMap.lift (p'.comp f) (factorsThrough hp hq f hf)

variable (hp : IsQuotientCoveringMap p ℤˣ) (hq : IsQuotientCoveringMap p' ℤˣ)
  (f : C(A, A')) (hf : ∀ a, f ((-1 : ℤˣ) • a) = (-1 : ℤˣ) • f a)

@[simp] theorem coverMap_apply (a : A) : coverMap hp hq f hf (p a) = p' (f a) :=
  DFunLike.congr_fun (hp.toIsQuotientMap.lift_comp _ (factorsThrough hp hq f hf)) a

/-- The induced map pulls the class of the second double cover back to that of the first. -/
theorem pull_coverMap : pull (coverMap hp hq f hf) R 1 (w₁ hq) = w₁ hp :=
  w₁_natural hp hq f (coverMap hp hq f hf) (fun a => (coverMap_apply hp hq f hf a).symm) hf

end Height.DoubleCover

namespace ProjectionBundle

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (E : ProjectionBundle X V)

/-! ### The sphere bundle -/

/-- The unit sphere bundle of `E`. -/
def Sph : Type := {z : X × V // E.pr z.1 z.2 = z.2 ∧ ‖z.2‖ = 1}

instance : TopologicalSpace E.Sph := inferInstanceAs (TopologicalSpace {_z : X × V // _})

namespace Sph

variable {E}

/-- The base point of a unit vector. -/
def pt (z : E.Sph) : X := z.1.1

/-- The underlying vector. -/
def vec (z : E.Sph) : V := z.1.2

/-- A unit vector of the fibre over `x`, as a point of the sphere bundle. -/
def of (x : X) (v : V) (hv : v ∈ E.fiber x) (h : ‖v‖ = 1) : E.Sph :=
  ⟨(x, v), E.mem_fiber.1 hv, h⟩

@[simp] theorem pt_of (x : X) (v : V) (hv : v ∈ E.fiber x) (h : ‖v‖ = 1) : (of x v hv h).pt = x :=
  rfl

@[simp] theorem vec_of (x : X) (v : V) (hv : v ∈ E.fiber x) (h : ‖v‖ = 1) :
    (of x v hv h).vec = v := rfl

theorem vec_mem (z : E.Sph) : z.vec ∈ E.fiber z.pt := E.mem_fiber.2 z.2.1

@[simp] theorem norm_vec (z : E.Sph) : ‖z.vec‖ = 1 := z.2.2

theorem vec_ne_zero (z : E.Sph) : z.vec ≠ 0 := fun h => by
  have := z.norm_vec
  rw [h, norm_zero] at this
  exact zero_ne_one this

theorem ext {z z' : E.Sph} (h : z.pt = z'.pt) (h' : z.vec = z'.vec) : z = z' :=
  Subtype.ext (Prod.ext h h')

theorem continuous_pt : Continuous (pt : E.Sph → X) := continuous_fst.comp continuous_subtype_val

theorem continuous_vec : Continuous (vec : E.Sph → V) := continuous_snd.comp continuous_subtype_val

/-- Continuity of a map into the sphere bundle. -/
theorem continuous_iff {A : Type*} [TopologicalSpace A] {f : A → E.Sph} :
    Continuous f ↔ Continuous (fun a => (f a).pt) ∧ Continuous fun a => (f a).vec :=
  ⟨fun h => ⟨continuous_pt.comp h, continuous_vec.comp h⟩,
    fun h => Continuous.subtype_mk (h.1.prodMk h.2) _⟩

/-- The antipodal action. -/
instance : MulAction ℤˣ E.Sph where
  smul g z := ⟨(z.pt, g • z.vec), by
    change E.pr z.pt (g • z.vec) = g • z.vec
    rw [Units.smul_def, map_zsmul, E.mem_fiber.1 z.vec_mem], by
    change ‖g • z.vec‖ = 1
    rw [norm_units_zsmul, z.norm_vec]⟩
  one_smul z := Subtype.ext (Prod.ext rfl (one_smul ℤˣ z.vec))
  mul_smul g h z := Subtype.ext (Prod.ext rfl (mul_smul g h z.vec))

@[simp] theorem pt_smul (g : ℤˣ) (z : E.Sph) : (g • z).pt = z.pt := rfl

@[simp] theorem vec_smul (g : ℤˣ) (z : E.Sph) : (g • z).vec = g • z.vec := rfl

theorem vec_neg_one_smul (z : E.Sph) : ((-1 : ℤˣ) • z).vec = -z.vec := by
  rw [vec_smul, Units.neg_smul, one_smul]

/-- The sphere bundle over a compact space is compact. -/
instance [CompactSpace X] [FiniteDimensional ℝ V] : CompactSpace E.Sph := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  have h : IsCompact {z : X × V | E.pr z.1 z.2 = z.2 ∧ ‖z.2‖ = 1} := by
    refine (isCompact_univ.prod (isCompact_sphere (0 : V) 1)).of_isClosed_subset ?_ ?_
    · have h1 : Continuous fun z : X × V => E.pr z.1 z.2 :=
        (E.pr.continuous.comp continuous_fst).clm_apply continuous_snd
      exact (isClosed_eq h1 continuous_snd).inter (isClosed_eq continuous_snd.norm continuous_const)
    · exact fun z hz => ⟨Set.mem_univ _, mem_sphere_zero_iff_norm.2 hz.2⟩
  exact isCompact_iff_compactSpace.1 h

end Sph

/-! ### The projective bundle -/

/-- The projective bundle `P(E)`, the quotient of the unit sphere bundle by the antipodal
action. -/
def Projective : Type := MulAction.orbitRel.Quotient ℤˣ E.Sph

instance : TopologicalSpace E.Projective :=
  inferInstanceAs (TopologicalSpace (Quotient (MulAction.orbitRel ℤˣ E.Sph)))

instance [CompactSpace X] [FiniteDimensional ℝ V] : CompactSpace E.Projective :=
  inferInstanceAs (CompactSpace (Quotient (MulAction.orbitRel ℤˣ E.Sph)))

/-- The line spanned by a unit vector of a fibre. -/
def line : C(E.Sph, E.Projective) :=
  ⟨Quotient.mk (MulAction.orbitRel ℤˣ E.Sph), continuous_quot_mk⟩

/-- The map `S(E) → P(E)` is a principal double cover. -/
theorem isCover : IsQuotientCoveringMap E.line ℤˣ where
  toIsQuotientMap := isQuotientMap_quot_mk
  continuous_const_smul g := Sph.continuous_iff.2
    ⟨Sph.continuous_pt, Sph.continuous_vec.const_smul (g : ℤ)⟩
  apply_eq_iff_mem_orbit := Quotient.eq''.trans (MulAction.orbitRel_apply)
  disjoint z := by
    refine ⟨{y | 0 < ⟪z.vec, y.vec⟫}, (isOpen_lt continuous_const
      (continuous_const.inner Sph.continuous_vec)).mem_nhds ?_, fun g hg => ?_⟩
    · change 0 < ⟪z.vec, z.vec⟫
      rw [real_inner_self_eq_norm_sq, z.norm_vec]
      norm_num
    · rcases Int.units_eq_one_or g with rfl | rfl
      · rfl
      · obtain ⟨_, ⟨y, hy, rfl⟩, hy'⟩ := hg
        change 0 < ⟪z.vec, ((-1 : ℤˣ) • y).vec⟫ at hy'
        rw [Sph.vec_neg_one_smul, inner_neg_right] at hy'
        exact absurd (show 0 < ⟪z.vec, y.vec⟫ from hy) (by linarith)

theorem line_surjective : Function.Surjective E.line := E.isCover.surjective

/-- Two unit vectors span the same line if and only if they have the same base point and are equal
or opposite. -/
theorem line_eq_line_iff {z z' : E.Sph} :
    E.line z = E.line z' ↔ z.pt = z'.pt ∧ (z.vec = z'.vec ∨ z.vec = -z'.vec) := by
  rw [apply_eq_iff E.isCover]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨rfl, Or.inl rfl⟩
    · exact ⟨rfl, Or.inr (Sph.vec_neg_one_smul _)⟩
  · rintro ⟨h, h' | h'⟩
    · exact Or.inl (Sph.ext h h')
    · exact Or.inr (Sph.ext h (h'.trans (Sph.vec_neg_one_smul _).symm))

/-- The projection of the projective bundle onto the base. -/
def toBase : C(E.Projective, X) :=
  E.isCover.toIsQuotientMap.lift ⟨Sph.pt, Sph.continuous_pt⟩
    fun _ _ h => (E.line_eq_line_iff.1 h).1

@[simp] theorem toBase_line (z : E.Sph) : E.toBase (E.line z) = z.pt :=
  DFunLike.congr_fun (E.isCover.toIsQuotientMap.lift_comp ⟨Sph.pt, Sph.continuous_pt⟩
    fun _ _ h => (E.line_eq_line_iff.1 h).1) z

/-- The class `x ∈ H¹(P(E); 𝔽₂)` of the double cover `S(E) → P(E)`. -/
def taut : H E.Projective 1 := w₁ E.isCover

variable {E} in
/-- A bundle of rank zero has an empty projective bundle. -/
theorem HasRank.isEmpty_projective [FiniteDimensional ℝ V] (h : E.HasRank 0) :
    IsEmpty E.Projective := by
  refine ⟨fun y => ?_⟩
  obtain ⟨z, rfl⟩ := E.line_surjective y
  have h0 : E.fiber z.pt = ⊥ := Submodule.finrank_eq_zero.1 (h z.pt)
  exact z.vec_ne_zero ((Submodule.mem_bot ℝ).1 (h0 ▸ z.vec_mem))

variable {E} in
/-- The projective bundle of a bundle of positive rank maps onto the base. -/
theorem HasRank.toBase_surjective {r : ℕ} (h : E.HasRank (r + 1)) :
    Function.Surjective E.toBase := fun x => by
  have hne : E.fiber x ≠ ⊥ := fun h0 => by
    have := h x
    rw [h0, finrank_bot] at this
    omega
  obtain ⟨v, hv, hv0⟩ := (E.fiber x).ne_bot_iff.1 hne
  exact ⟨E.line (.of x (‖v‖⁻¹ • v) ((E.fiber x).smul_mem _ hv) (norm_smul_inv_norm hv0)),
    E.toBase_line _⟩

end ProjectionBundle

end TopComb
