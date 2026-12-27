module

public import TopComb.Expanders.EdgeExpansion
public import TauCeti.GroupTheory.PropertyT.KazhdanPair
public import TauCeti.GroupTheory.PropertyT.SpecialLinear

/-!
# Spectral gaps from relative property (T)

Let `(F, δ)` be a Kazhdan pair for a subgroup `Λ` of a group `Γ`, and let `Γ` act on a finite set
`X` such that `Λ` is transitive. In the space of the functions on `X` with sum zero there is no
nonzero `Λ`-invariant vector, and so every unit vector is moved by at least `δ` by some element of
`F`. Hence the graph on `X` with the edges `{x, g x}`, `g ∈ F`, has a spectral gap that depends on
`δ` only. By a theorem of Kazhdan and Margulis the subgroup `ℤ²` of `ℤ² ⋊ SL(2, ℤ)` has relative
property (T), and the affine actions on `(ℤ / m)²` give graphs of bounded degree on `m²` vertices
with a common spectral gap.

## Main definitions

* `actionGraph φ F`: the graph of the action `φ` with the edges `{x, g x}`, `g ∈ F`.
* `affineAction m`: the action of `ℤ² ⋊ SL(2, ℤ)` on `(ℤ / m)²` by affine maps.

## Main results

* `ncard_neighborSet_actionGraph_le`: the degrees are at most `2 |F|`.
* `lapGap_actionGraph`: the lower bound `δ² / 2` for the Laplace matrix.
* `exists_lapGap_of_affineAction`: numbers `Δ` and `β > 0` such that for all `m ≥ 1` there is a
  graph on `(ℤ / m)²` with degrees at most `Δ` and with `β ‖x‖² ≤ xᵀ L x` for all `x` with sum zero.

## References

* G. A. Margulis, *Explicit constructions of expanders*, Problemy Peredači Informacii 9 (1973).
* J. Matoušek, *Lectures on Discrete Geometry* (2002), Section 15.5.
-/

@[expose] public section

noncomputable section

open Finset
open scoped MatrixGroups

namespace TopComb.Expanders

open Laplacian

variable {Γ : Type*} [Group Γ] {X : Type} [Fintype X]

/-! ### Functions with sum zero -/

/-- The unitary representation on the functions on a finite set `X` that belongs to an action
on `X`. -/
def functionRep (φ : Γ →* Equiv.Perm X) : ContRepresentation ℂ Γ (EuclideanSpace ℂ X) where
  toMonoidHom :=
    { toFun := fun g =>
        ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (φ g)).toContinuousLinearEquiv :
          EuclideanSpace ℂ X →L[ℂ] EuclideanSpace ℂ X)
      map_one' := by
        ext f x
        change f ((φ 1).symm x) = f x
        rw [map_one]
        rfl
      map_mul' := fun g h => by
        ext f x
        change f ((φ (g * h)).symm x) = f ((φ h).symm ((φ g).symm x))
        rw [map_mul]
        rfl }

theorem functionRep_apply (φ : Γ →* Equiv.Perm X) (g : Γ) (f : EuclideanSpace ℂ X) (x : X) :
    functionRep φ g f x = f ((φ g).symm x) := rfl

variable (X) in
/-- The functions on `X` with sum zero. -/
def sumZero : Submodule ℂ (EuclideanSpace ℂ X) where
  carrier := {f | ∑ x, f x = 0}
  add_mem' := fun {f g} (hf : _ = _) (hg : _ = _) => by
    change ∑ x, (f x + g x) = 0
    rw [Finset.sum_add_distrib, hf, hg, add_zero]
  zero_mem' := by simp
  smul_mem' := fun c f (hf : _ = _) => by
    change ∑ x, c * f x = 0
    rw [← Finset.mul_sum, hf, mul_zero]

theorem mem_sumZero {f : EuclideanSpace ℂ X} : f ∈ sumZero X ↔ ∑ x, f x = 0 := Iff.rfl

theorem functionRep_mem_sumZero (φ : Γ →* Equiv.Perm X) (g : Γ) (f : EuclideanSpace ℂ X)
    (hf : f ∈ sumZero X) : functionRep φ g f ∈ sumZero X := by
  rw [mem_sumZero] at hf ⊢
  simp only [functionRep_apply]
  rw [Equiv.sum_comp (φ g).symm fun x => f x, hf]

/-- **Displacement by a Kazhdan pair.** Let `(F, δ)` be a Kazhdan pair for `Λ`, and let `Λ` act
transitively on the finite set `X`. Then every function on `X` with sum zero is moved by some
element of `F` by at least `δ` times its norm. -/
theorem exists_mul_sum_sq_le_of_isKazhdanPair {Λ : Subgroup Γ} {F : Finset Γ} {δ : ℝ}
    (h : Λ.IsKazhdanPair.{0} F δ) (hδ : 0 < δ) (φ : Γ →* Equiv.Perm X)
    (htrans : ∀ x y, ∃ g ∈ Λ, φ g x = y) {f : X → ℝ} (hf : ∑ x, f x = 0) (hf0 : f ≠ 0) :
    ∃ g ∈ F, δ ^ 2 * ∑ x, f x ^ 2 ≤ ∑ x, (f (φ g x) - f x) ^ 2 := by
  by_contra! hlt
  set S := ∑ x, f x ^ 2 with hS
  have hS0 : 0 < S := by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hf0
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨x, Finset.mem_univ x, by
      have : f x ≠ 0 := hx
      positivity⟩
  -- the normalized function
  let ξ : EuclideanSpace ℂ X := WithLp.toLp 2 fun x => ((f x / √S : ℝ) : ℂ)
  have hξ : ξ ∈ sumZero X := by
    rw [mem_sumZero]
    change ∑ x, ((f x / √S : ℝ) : ℂ) = 0
    rw [← Complex.ofReal_sum, ← Finset.sum_div, hf, zero_div, Complex.ofReal_zero]
  have hρ : (functionRep φ).IsUnitary :=
    (ContRepresentation.isUnitary_iff_norm_map _).2 fun g v =>
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (φ g)).norm_map v
  have hex : ∃ ζ : sumZero X, ‖ζ‖ = 1 ∧ ∀ g ∈ F, ‖(functionRep φ).subrepresentation (sumZero X)
      (functionRep_mem_sumZero φ) g ζ - ζ‖ < δ := by
    refine ⟨⟨ξ, hξ⟩, ?_, fun g hg => ?_⟩
    · change ‖ξ‖ = 1
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
      change ∑ x, ‖((f x / √S : ℝ) : ℂ)‖ ^ 2 = 1
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hS0.le]
      rw [← Finset.sum_div, div_self hS0.ne']
    · rw [← Submodule.norm_coe, Submodule.coe_sub, ContRepresentation.coe_subrepresentation_apply]
      change ‖functionRep φ g ξ - ξ‖ < δ
      rw [EuclideanSpace.norm_eq, Real.sqrt_lt' hδ]
      have h1 : ∀ x, ‖(functionRep φ g ξ - ξ) x‖ ^ 2 =
          (f ((φ g).symm x) - f x) ^ 2 / S := fun x => by
        change ‖((f ((φ g).symm x) / √S : ℝ) : ℂ) - ((f x / √S : ℝ) : ℂ)‖ ^ 2 = _
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← sub_div, div_pow,
          Real.sq_sqrt hS0.le]
      simp only [h1]
      rw [← Finset.sum_div, div_lt_iff₀ hS0, ← Equiv.sum_comp (φ g)]
      refine lt_of_eq_of_lt (Finset.sum_congr rfl fun x _ => ?_) (hlt g hg)
      rw [Equiv.symm_apply_apply]
      ring
  obtain ⟨v, hv0, hv⟩ := (Subgroup.isKazhdanPair_def Λ F δ).1 h (sumZero X) _
    (hρ.subrepresentation (functionRep_mem_sumZero φ)) hex
  -- an invariant function is constant
  refine hv0 (Subtype.ext ?_)
  have h1 : ∀ x y, v.1 x = v.1 y := fun x y => by
    obtain ⟨g, hg, rfl⟩ := htrans x y
    have h2 : functionRep φ g v.1 = v.1 := by
      rw [← ContRepresentation.coe_subrepresentation_apply (hW := functionRep_mem_sumZero φ)]
      exact congr_arg Subtype.val (hv ⟨g, hg⟩)
    have h3 : v.1 ((φ g).symm (φ g x)) = v.1 (φ g x) := by
      rw [← functionRep_apply, h2]
    rwa [Equiv.symm_apply_apply] at h3
  ext x
  have h2 := mem_sumZero.1 v.2
  rw [Finset.sum_congr rfl fun y _ => h1 y x, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_eq_zero] at h2
  refine h2.resolve_left ?_
  have : Nonempty X := ⟨x⟩
  exact_mod_cast Fintype.card_ne_zero

/-! ### The graph of an action -/

/-- The graph on `X` with the edges `{x, g x}` for `g ∈ F` and `g x ≠ x`. -/
def actionGraph (φ : Γ →* Equiv.Perm X) (F : Finset Γ) : SimpleGraph X :=
  SimpleGraph.fromRel fun x y => ∃ g ∈ F, φ g x = y

omit [Fintype X] in
theorem ncard_neighborSet_actionGraph_le (φ : Γ →* Equiv.Perm X) (F : Finset Γ) (x : X) :
    ((actionGraph φ F).neighborSet x).ncard ≤ 2 * #F := by
  classical
  have h1 : (actionGraph φ F).neighborSet x ⊆
      ((F.image fun g => φ g x) ∪ F.image fun g => (φ g).symm x : Finset X) := by
    rintro y ⟨-, ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩⟩
    · exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hg))
    · refine Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image.2 ⟨g, hg, ?_⟩))
      rw [Equiv.symm_apply_apply]
  refine (Set.ncard_le_ncard h1 (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset, two_mul]
  exact (Finset.card_union_le _ _).trans
    (add_le_add Finset.card_image_le Finset.card_image_le)

/-- **The spectral gap of the graph of an action**: if `(F, δ)` is a Kazhdan pair for a subgroup
that acts transitively on `X`, then `(δ² / 2) ‖x‖² ≤ xᵀ L x` for all `x` with sum zero. -/
theorem lapGap_actionGraph {Λ : Subgroup Γ} {F : Finset Γ} {δ : ℝ}
    (h : Λ.IsKazhdanPair.{0} F δ) (hδ : 0 < δ) (φ : Γ →* Equiv.Perm X)
    (htrans : ∀ x y, ∃ g ∈ Λ, φ g x = y) : LapGap (actionGraph φ F) (δ ^ 2 / 2) := by
  classical
  intro f hf
  by_cases hf0 : f = 0
  · simp only [hf0, Pi.zero_apply]
    simpa using energy_nonneg _ _
  obtain ⟨g, hg, hle⟩ := exists_mul_sum_sq_le_of_isKazhdanPair h hδ φ htrans hf hf0
  have h1 : ∑ x, (f (φ g x) - f x) ^ 2 ≤
      ∑ x, ∑ y, if (actionGraph φ F).Adj x y then (f x - f y) ^ 2 else 0 := by
    refine Finset.sum_le_sum fun x _ => ?_
    have h0 : ∀ y, 0 ≤ if (actionGraph φ F).Adj x y then (f x - f y) ^ 2 else 0 := fun y => by
      split_ifs <;> positivity
    by_cases hx : φ g x = x
    · rw [hx, sub_self, sq, zero_mul]
      exact Finset.sum_nonneg fun y _ => h0 y
    · have hadj : (actionGraph φ F).Adj x (φ g x) :=
        (SimpleGraph.fromRel_adj _ _ _).2 ⟨Ne.symm hx, .inl ⟨g, hg, rfl⟩⟩
      refine le_trans (le_of_eq ?_)
        (Finset.single_le_sum (fun y _ => h0 y) (Finset.mem_univ (φ g x)))
      rw [ite_eq_left hadj]
      ring
  have h2 : (∑ x, ∑ y, if (actionGraph φ F).Adj x y then (f x - f y) ^ 2 else 0) =
      2 * Spectral.energy (actionGraph φ F) f := by
    rw [Spectral.energy, mul_div_cancel₀ _ two_ne_zero]
  rw [h2] at h1
  linarith

/-! ### The affine actions on `(ℤ / m)²` -/

/-- The group `ℤ² ⋊ SL(2, ℤ)`. -/
abbrev AffineSL2Z : Type := Multiplicative (Fin 2 → ℤ) ⋊[TauCeti.slTwoAction] SL(2, ℤ)

/-- The translations of `(ℤ / m)²` by integer vectors. -/
def translationAction (m : ℕ) : Multiplicative (Fin 2 → ℤ) →* Equiv.Perm (Fin 2 → ZMod m) where
  toFun v := Equiv.addLeft fun i => ((v.toAdd i : ℤ) : ZMod m)
  map_one' := by
    ext x i
    simp
  map_mul' v w := by
    ext x i
    simp [add_assoc]

/-- The action of `SL(2, ℤ)` on `(ℤ / m)²` by matrices modulo `m`. -/
def matrixAction (m : ℕ) : SL(2, ℤ) →* Equiv.Perm (Fin 2 → ZMod m) :=
  (MulAction.toPermHom SL(2, ZMod m) (Fin 2 → ZMod m)).comp
    (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod m)))

theorem translationAction_slTwoAction (m : ℕ) (g : SL(2, ℤ)) :
    (translationAction m).comp (TauCeti.slTwoAction g).toMonoidHom =
      (MulAut.conj (matrixAction m g)).toMonoidHom.comp (translationAction m) := by
  refine MonoidHom.ext fun v => ?_
  change _ = matrixAction m g * translationAction m v * (matrixAction m g)⁻¹
  rw [eq_mul_inv_iff_mul_eq]
  ext x i
  simp [translationAction, matrixAction, Matrix.SpecialLinearGroup.smul_def,
    Matrix.smul_eq_mulVec, Matrix.mulVec, dotProduct]

/-- The action of `ℤ² ⋊ SL(2, ℤ)` on `(ℤ / m)²` by affine maps. -/
def affineAction (m : ℕ) : AffineSL2Z →* Equiv.Perm (Fin 2 → ZMod m) :=
  SemidirectProduct.lift (translationAction m) (matrixAction m) (translationAction_slTwoAction m)

/-- **Graphs of bounded degree with a common spectral gap.** There are numbers `Δ` and `β > 0` such
that for every `m ≥ 1` there is a graph on the `m²` elements of `(ℤ / m)²` with degrees at most `Δ`
and with `β ‖x‖² ≤ xᵀ L x` for all `x` with sum zero (G. A. Margulis, *Explicit constructions of
expanders*). -/
theorem exists_lapGap_of_affineAction : ∃ (Δ : ℕ) (β : ℝ), 0 < β ∧ ∀ (m : ℕ) [NeZero m],
    ∃ G : SimpleGraph (Fin 2 → ZMod m),
      (∀ v, (G.neighborSet v).ncard ≤ Δ) ∧ LapGap G β := by
  obtain ⟨F, δ, hδ, hF⟩ := (Subgroup.relativePropertyT_iff_exists_isKazhdanPair.{0, 0} _).1
    TauCeti.relativePropertyT_inl_slTwo.{0}
  refine ⟨2 * #F, δ ^ 2 / 2, by positivity, fun m _ => ⟨actionGraph (affineAction m) F,
    ncard_neighborSet_actionGraph_le _ F, lapGap_actionGraph hF hδ _ fun x y => ?_⟩⟩
  refine ⟨SemidirectProduct.inl (Multiplicative.ofAdd fun i => ((y i - x i).val : ℤ)), ⟨_, rfl⟩, ?_⟩
  rw [affineAction, SemidirectProduct.lift_inl]
  ext i
  simp [translationAction]

end TopComb.Expanders
