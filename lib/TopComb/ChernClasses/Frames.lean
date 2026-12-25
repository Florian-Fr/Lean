module

public import TopComb.ChernClasses.FrameSpaces
public import TopComb.ChernClasses.Projective
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The frames of a complex vector bundle

Let `E` be a complex vector bundle of rank `r` over an arbitrary space `X`, given as a family of
projections of `V`.

* `HasRank.exists_frame`: local triviality;
* `ComplexProjectionBundle.Frame`: the space of the linear isomorphisms `A : ℂ^r → E_x`, `x ∈ X`,
  and `HasRank.frameSpace`: it is a frame space over `X` for the general linear group, which is path
  connected.
-/

@[expose] public section

noncomputable section

open CategoryTheory Topology Module Set
open scoped Ring ComplexInnerProductSpace

namespace TopComb

namespace ComplexProjectionBundle

section Frame

variable {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] {E : ComplexProjectionBundle X V} {r : ℕ}

/-- **Local triviality.** Near a point a bundle of rank `r` is isomorphic to the trivial bundle with
fibre `ℂ^r`. The operators `B x` are extended by zero to the orthogonal complement of the fibre. -/
theorem HasRank.exists_frame (hr : E.HasRank r) (x₀ : X) :
    ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧
      ∃ (A : C(U, EuclideanSpace ℂ (Fin r) →L[ℂ] V)) (B : C(U, V →L[ℂ] EuclideanSpace ℂ (Fin r))),
        (∀ (x : U) v, E.pr x (A x v) = A x v) ∧ (∀ x v, B x (A x v) = v) ∧
          ∀ (x : U) w, A x (B x w) = E.pr x w := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  let T : X → V →L[ℂ] V := fun x => E.pr x * E.pr x₀ + (1 - E.pr x) * (1 - E.pr x₀)
  let φ : E.fiber x₀ ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin r) :=
    ((stdOrthonormalBasis ℂ (E.fiber x₀)).reindex (finCongr (hr x₀))).repr
  let i : EuclideanSpace ℂ (Fin r) →L[ℂ] V :=
    (E.fiber x₀).subtypeL.comp φ.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let j : V →L[ℂ] EuclideanSpace ℂ (Fin r) :=
    φ.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((E.pr x₀).codRestrict (E.fiber x₀) (E.pr_mem x₀))
  have hi : ∀ v, E.pr x₀ (i v) = i v := fun v => E.mem_fiber.1 (φ.symm v).2
  have hji : ∀ v, j (i v) = v := fun v => by
    have h : (E.pr x₀).codRestrict (E.fiber x₀) (E.pr_mem x₀) (i v) = φ.symm v :=
      Subtype.ext (hi v)
    exact (congrArg φ h).trans (φ.apply_symm_apply v)
  have hij : ∀ w, i (j w) = E.pr x₀ w := fun w =>
    congrArg Subtype.val (φ.symm_apply_apply (((E.pr x₀).codRestrict (E.fiber x₀) (E.pr_mem x₀)) w))
  have hT : ∀ x v, T x v = E.pr x (E.pr x₀ v) + ((v - E.pr x₀ v) - E.pr x (v - E.pr x₀ v)) :=
    fun _ _ => rfl
  have hT₀ : ∀ x v, T x (E.pr x₀ v) = E.pr x (E.pr x₀ v) := fun x v => by
    rw [hT, E.idem, sub_self, map_zero, sub_zero, add_zero]
  have hpT : ∀ x v, E.pr x (T x v) = E.pr x (E.pr x₀ v) := fun x v => by
    rw [hT, map_add, E.idem, map_sub _ (v - E.pr x₀ v), E.idem, sub_self, add_zero]
  let U : Set X := {x | IsUnit (T x)}
  refine ⟨U, TauCeti.isOpen_setOf_isUnit_intertwiner E.pr.continuous x₀,
    ContinuousLinearMap.IsIdempotentElem.isUnit_mul_self_add_one_sub_mul_one_sub
      (E.isIdempotentElem x₀),
    ⟨fun x => (T x).comp i, ((TauCeti.continuous_intertwiner E.pr.continuous x₀).comp
      continuous_subtype_val).clm_comp continuous_const⟩,
    ⟨fun x => (j.comp (T x)⁻¹ʳ).comp (E.pr x), (continuous_const.clm_comp
      (TauCeti.continuousOn_inverse_intertwiner E.pr.continuous x₀).domRestrict).clm_comp
        (E.pr.continuous.comp continuous_subtype_val)⟩, ?_, ?_, ?_⟩
  · intro x v
    change E.pr x (T x (i v)) = T x (i v)
    rw [← hi, hT₀, E.idem]
  · intro x v
    change j ((T x)⁻¹ʳ (E.pr x (T x (i v)))) = v
    have h : (T x)⁻¹ʳ (T x (i v)) = i v :=
      DFunLike.congr_fun (Ring.inverse_mul_cancel (T x) x.2) (i v)
    rw [hpT, ← hT₀, hi, h, hji]
  · intro x w
    change T x (i (j ((T x)⁻¹ʳ (E.pr x w)))) = E.pr x w
    have h : T x ((T x)⁻¹ʳ (E.pr x w)) = E.pr x w :=
      DFunLike.congr_fun (Ring.mul_inverse_cancel (T x) x.2) (E.pr x w)
    rw [hij, hT₀, ← hpT, h, E.idem]

end Frame

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (E : ComplexProjectionBundle X V) (r : ℕ)

/-! ### The space of frames -/

/-- The frames of the fibres of `E`: the points `x` with a linear isomorphism `A : ℂ^r → E_x` and
its inverse, extended by zero to an operator `B : V → ℂ^r`. -/
def Frame : Type :=
  {z : X × (EuclideanSpace ℂ (Fin r) →L[ℂ] V) × (V →L[ℂ] EuclideanSpace ℂ (Fin r)) //
    (∀ v, E.pr z.1 (z.2.1 v) = z.2.1 v) ∧ (∀ v, z.2.2 (z.2.1 v) = v) ∧
      ∀ w, z.2.1 (z.2.2 w) = E.pr z.1 w}

instance : TopologicalSpace (E.Frame r) := inferInstanceAs (TopologicalSpace {_z : _ × _ // _})

namespace Frame

variable {E r}

/-- The base point. -/
def pt (z : E.Frame r) : X := z.1.1

/-- The linear isomorphism from `ℂ^r` onto the fibre. -/
def lin (z : E.Frame r) : EuclideanSpace ℂ (Fin r) →L[ℂ] V := z.1.2.1

/-- The inverse, extended by zero. -/
def inv (z : E.Frame r) : V →L[ℂ] EuclideanSpace ℂ (Fin r) := z.1.2.2

theorem lin_mem (z : E.Frame r) (v) : z.lin v ∈ E.fiber z.pt := E.mem_fiber.2 (z.2.1 v)

@[simp] theorem inv_lin (z : E.Frame r) (v) : z.inv (z.lin v) = v := z.2.2.1 v

theorem lin_inv (z : E.Frame r) (w) : z.lin (z.inv w) = E.pr z.pt w := z.2.2.2 w

theorem lin_inv_of_mem (z : E.Frame r) {w} (hw : w ∈ E.fiber z.pt) : z.lin (z.inv w) = w :=
  (z.lin_inv w).trans (E.mem_fiber.1 hw)

theorem inv_pr (z : E.Frame r) (w) : z.inv (E.pr z.pt w) = z.inv w := by
  rw [← lin_inv, inv_lin]

@[fun_prop] theorem continuous_pt : Continuous (pt : E.Frame r → X) :=
  continuous_fst.comp continuous_subtype_val

@[fun_prop] theorem continuous_lin : Continuous (lin : E.Frame r → _) :=
  (continuous_fst.comp continuous_snd).comp continuous_subtype_val

@[fun_prop] theorem continuous_inv : Continuous (inv : E.Frame r → _) :=
  (continuous_snd.comp continuous_snd).comp continuous_subtype_val

theorem ext {z z' : E.Frame r} (h : z.pt = z'.pt) (h' : ∀ v, z.lin v = z'.lin v) : z = z' := by
  have h₁ : z.lin = z'.lin := ContinuousLinearMap.ext h'
  refine Subtype.ext (Prod.ext h (Prod.ext h₁ (ContinuousLinearMap.ext fun w ↦ ?_)))
  change z.inv w = z'.inv w
  rw [← z'.inv_lin (z.inv w), ← h', lin_inv, h, inv_pr]

end Frame

/-- The general linear group of `ℂ^r`. -/
abbrev FrameGroup (r : ℕ) : Type := (EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r))ˣ

/-- An operator of `ℂ^r` has finitely many eigenvalues. -/
theorem finite_spectrum_operator {r : ℕ}
    (a : EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r)) : (spectrum ℂ a).Finite := by
  have h := Matrix.finite_spectrum
    ((Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℂ)).toAlgEquiv.symm a)
  rwa [AlgEquiv.spectrum_eq] at h

/-- An invertible element with finite spectrum is joined to one by a path in the units: the elements
`1 + z (g - 1)` are invertible for all complex numbers `z` with finitely many exceptions. -/
theorem joined_one_units {A : Type*} [NormedRing A] [CompleteSpace A] [NormedAlgebra ℂ A] (g : Aˣ)
    (hg : (spectrum ℂ g.1).Finite) : Joined 1 g := by
  let S : Set ℂ := {z | ¬IsUnit (1 + z • (g.1 - 1))}
  have hS : S.Finite := by
    refine (hg.image fun w ↦ (1 - w)⁻¹).subset fun z hz ↦ ?_
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact hz (by rw [zero_smul, add_zero]; exact isUnit_one)
    refine ⟨1 - z⁻¹, fun h ↦ hz ?_, (congrArg (·⁻¹) (sub_sub_cancel 1 z⁻¹)).trans (inv_inv z)⟩
    have h₁ : (1 + z • (g.1 - 1)) = (-z) • (algebraMap ℂ A (1 - z⁻¹) - g.1) := by
      rw [Algebra.algebraMap_eq_smul_one, smul_sub, smul_sub, smul_smul, neg_mul, mul_sub, mul_one,
        mul_inv_cancel₀ hz0]
      module
    rw [h₁]
    exact h.smul (Units.mk0 (-z) (neg_ne_zero.2 hz0))
  have hr : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact_mod_cast one_lt_two
  have h0 : (0 : ℂ) ∈ Sᶜ := fun h ↦ h (by rw [zero_smul, add_zero]; exact isUnit_one)
  have h1 : (1 : ℂ) ∈ Sᶜ := fun h ↦ h (by rw [one_smul, add_sub_cancel]; exact g.isUnit)
  obtain ⟨γ, hγ⟩ := (hS.countable.isPathConnected_compl_of_one_lt_rank hr).joinedIn 0 h0 1 h1
  have hu (t) : IsUnit (1 + γ t • (g.1 - 1)) := not_not.1 (hγ t)
  have hc : Continuous fun t : unitInterval ↦ 1 + γ t • (g.1 - 1) :=
    continuous_const.add (γ.continuous.smul continuous_const)
  have hc' : Continuous fun t : unitInterval ↦ (hu t).unit :=
    (Units.isOpenEmbedding_val (R := A)).isEmbedding.continuous_iff.2 hc
  refine ⟨⟨⟨fun t ↦ (hu t).unit, hc'⟩, ?_, ?_⟩⟩
  · refine Units.ext ?_
    change 1 + γ 0 • (g.1 - 1) = 1
    rw [γ.source, zero_smul, add_zero]
  · refine Units.ext ?_
    change 1 + γ 1 • (g.1 - 1) = g.1
    rw [γ.target, one_smul, add_sub_cancel]

/-- **The general linear group of `ℂ^r` is path connected.** -/
instance (r : ℕ) : PathConnectedSpace (FrameGroup r) :=
  ⟨⟨1⟩, fun a b ↦ (joined_one_units a (finite_spectrum_operator a.1)).symm.trans
    (joined_one_units b (finite_spectrum_operator b.1))⟩

variable {E r} [FiniteDimensional ℂ V]

/-- **The frame space** of a bundle of rank `r`: the general linear group operates on the frames by
composition, simply transitively on the frames of each fibre. -/
def HasRank.frameSpace (hr : E.HasRank r) : FrameSpace (FrameGroup r) (E.Frame r) X where
  proj := ⟨Frame.pt, by fun_prop⟩
  smul := ⟨fun z ↦ ⟨(z.2.pt, z.2.lin.comp z.1.1, (z.1⁻¹).1.comp z.2.inv),
      fun v ↦ E.mem_fiber.1 (z.2.lin_mem _), fun v ↦ by
        change (z.1⁻¹).1 (z.2.inv (z.2.lin (z.1.1 v))) = v
        rw [Frame.inv_lin]
        exact DFunLike.congr_fun z.1.inv_mul v, fun w ↦ by
        change z.2.lin (z.1.1 ((z.1⁻¹).1 (z.2.inv w))) = _
        rw [show z.1.1 ((z.1⁻¹).1 (z.2.inv w)) = z.2.inv w from DFunLike.congr_fun z.1.mul_inv _,
          Frame.lin_inv]⟩, by
    refine Continuous.subtype_mk ?_ _
    exact (Frame.continuous_pt.comp continuous_snd).prodMk
      (((Frame.continuous_lin.comp continuous_snd).clm_comp
        (Units.continuous_val.comp continuous_fst)).prodMk
          ((Units.continuous_val.comp (continuous_inv.comp continuous_fst)).clm_comp
            (Frame.continuous_inv.comp continuous_snd)))⟩
  proj_smul _ _ := rfl
  div := ⟨fun z ↦
      { val := z.1.1.inv.comp z.1.2.lin
        inv := z.1.2.inv.comp z.1.1.lin
        val_inv := ContinuousLinearMap.ext fun v ↦ by
          have h : z.1.1.pt = z.1.2.pt := z.2
          change z.1.1.inv (z.1.2.lin (z.1.2.inv (z.1.1.lin v))) = v
          rw [z.1.2.lin_inv_of_mem (h ▸ z.1.1.lin_mem v), Frame.inv_lin]
        inv_val := ContinuousLinearMap.ext fun v ↦ by
          have h : z.1.1.pt = z.1.2.pt := z.2
          change z.1.2.inv (z.1.1.lin (z.1.1.inv (z.1.2.lin v))) = v
          rw [z.1.1.lin_inv_of_mem (h ▸ z.1.2.lin_mem v), Frame.inv_lin] }, by
    refine Units.continuous_iff.2 ⟨?_, ?_⟩
    · exact (Frame.continuous_inv.comp (continuous_fst.comp continuous_subtype_val)).clm_comp
        (Frame.continuous_lin.comp (continuous_snd.comp continuous_subtype_val))
    · exact (Frame.continuous_inv.comp (continuous_snd.comp continuous_subtype_val)).clm_comp
        (Frame.continuous_lin.comp (continuous_fst.comp continuous_subtype_val))⟩
  smul_div z := by
    have h : z.1.1.pt = z.1.2.pt := z.2
    exact Frame.ext h fun v ↦ z.1.1.lin_inv_of_mem (h ▸ z.1.2.lin_mem v)
  div_smul g s := Units.ext (ContinuousLinearMap.ext fun v ↦ s.inv_lin _)
  exists_section x := by
    obtain ⟨U, hU, hx, A, B, hA, hBA, hAB⟩ := hr.exists_frame x
    exact ⟨U, hU, hx, ⟨fun u ↦ ⟨(u.1, A u, B u), hA u, hBA u, hAB u⟩,
      Continuous.subtype_mk (by fun_prop) _⟩, fun _ ↦ rfl⟩

@[simp] theorem HasRank.frameSpace_proj (hr : E.HasRank r) (s : E.Frame r) :
    hr.frameSpace.proj s = s.pt := rfl

/-- The tautological map from the trivial bundle with fibre `ℂ^r` over the space of frames. -/
def Frame.linMap (E : ComplexProjectionBundle X V) (r : ℕ) :
    FiberMap ⟨Frame.pt, Frame.continuous_pt⟩ (trivial (E.Frame r) (EuclideanSpace ℂ (Fin r)))
      E where
  op := ⟨Frame.lin, Frame.continuous_lin⟩
  mem s v _ := s.lin_mem v
  inj s v _ h := (s.inv_lin v).symm.trans ((congrArg s.inv h).trans (map_zero _))

/-- The inverse of the tautological map. -/
def Frame.invMap (E : ComplexProjectionBundle X V) (r : ℕ) :
    FiberMap (.id _) (E.pullback ⟨Frame.pt, Frame.continuous_pt⟩)
      (trivial (E.Frame r) (EuclideanSpace ℂ (Fin r))) :=
  .toTrivial _ ⟨Frame.inv, Frame.continuous_inv⟩ fun s _ hw h ↦
    (s.lin_inv_of_mem hw).symm.trans ((congrArg s.lin h).trans (map_zero _))

end ComplexProjectionBundle

end TopComb
