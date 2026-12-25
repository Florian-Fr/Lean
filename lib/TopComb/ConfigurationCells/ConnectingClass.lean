module

public import TopComb.ConfigurationCells.ConvexLink
public import TopComb.Cohomology.PeriodicExtensions.TransferInvariants
public import Mathlib.Analysis.Convex.Contractible

@[expose] public section

/-!
# Classes from the Mayer–Vietoris connecting map

Let `U`, `V` be open sets that cover a space `Z`. The connecting map `Hⁱ(U ∩ V) → Hⁱ⁺¹(Z)` with
coefficients in `𝔽₂` is natural (`pull_connecting`). If `U` and `V` are contractible, it vanishes
only on the classes that come from a point (`isConstant_of_connecting_eq_zero`).

* `IsConstant`: the classes that come from a point;
* `exists_not_isConstant_sphere`: the sphere of dimension `i` has a class of degree `i` that does
  not come from a point; for `i = 0` it takes two values;
* `unitVector`, `exists_direction_section`: a continuous map without zeros gives a map to the unit
  sphere; for a linear map on an open set with a zero this map has a section;
* `exists_transfer`: the transfer of a finite quotient covering;
* `isQuotientCoveringMap_restrictPreimage`: the restriction of a quotient covering to an open set;
* `sum_ne_zero_iff_odd`: a sum in a one-dimensional space over `𝔽₂` is not zero if and only if the
  number of its nonzero terms is odd.
-/

noncomputable section

namespace TopComb.ConfigurationCells

open CategoryTheory Module Topology Metric TauCeti
open TopComb.Height (F R H)
open TopComb.Postnikov (pull pull_comp pull_id)

variable {X Y Z Z' : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace Z']

/-! ### Classes that come from a point -/

/-- A class that is the pull-back of a class of a point. -/
def IsConstant {i : ℕ} (x : H X i) : Prop :=
  ∃ u : H Unit i, pull (ContinuousMap.const X ()) R i u = x

theorem IsConstant.pull {i : ℕ} {y : H Y i} (h : IsConstant y) (f : C(X, Y)) :
    IsConstant (pull f R i y) := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨u, pull_comp f (ContinuousMap.const Y ()) R i u⟩

theorem IsConstant.sub {i : ℕ} {x y : H X i} (hx : IsConstant x) (hy : IsConstant y) :
    IsConstant (x - y) := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  exact ⟨u - v, map_sub _ u v⟩

theorem isConstant_of_contractibleSpace [ContractibleSpace X] {i : ℕ} (x : H X i) :
    IsConstant x := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit X
  exact ⟨(pullHomotopyEquiv e i).symm x, (pullHomotopyEquiv e i).apply_symm_apply x⟩

/-- The sphere of dimension `i` has a class of degree `i` that does not come from a point. -/
theorem exists_not_isConstant_sphere {ι : Type} [Fintype ι] {i : ℕ} (h : Fintype.card ι = i + 1) :
    ∃ s : H (sphere (0 : EuclideanSpace ℝ ι) 1) i, ¬ IsConstant s := by
  by_contra! hs
  have hL : IsLink (i + 1) (sphere (0 : EuclideanSpace ℝ ι) 1) := by
    obtain ⟨e⟩ := nonempty_convexLinkEquiv (P := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι))
      (s := ContinuousLinearMap.id ℝ _) (fun _ ↦ rfl) convex_univ isOpen_univ (Set.mem_univ 0) rfl
    exact (isLink_convex (P := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι))
      (s := ContinuousLinearMap.id ℝ _) (fun _ ↦ rfl) convex_univ isOpen_univ (Set.mem_univ 0) rfl
      h).of_homotopyEquiv e.symm
  have hu := finrank_of_contractibleSpace (X := Unit) i
  have := hu.1
  have hle := LinearMap.finrank_le_finrank_of_surjective
    (f := (pull (ContinuousMap.const (sphere (0 : EuclideanSpace ℝ ι) 1) ()) R i).hom) hs
  rw [hL.finrank_eq, hu.2] at hle
  simp only [linkDim, ite_true] at hle
  omega

/-! ### The connecting map -/

section Connecting

variable {U V : Set Z} (hU : IsOpen U) (hV : IsOpen V) (h : U ∪ V = Set.univ)

/-- The connecting map of the Mayer–Vietoris sequence of an open cover by two sets. -/
def connecting (i : ℕ) : H ↥(U ∩ V) i →ₗ[F] H Z (i + 1) :=
  (TopCat.singularCohomologyMayerVietorisδ (X := TopCat.of Z) (U := U) (V := V)
    (ModuleCat.of F F) F R hU hV h i (i + 1) rfl).hom

/-- The classes of the image of the connecting map vanish on `U`. -/
theorem pull_subtypeVal_connecting {i : ℕ} (x : H ↥(U ∩ V) i) :
    pull (ContinuousMap.subtypeVal U) R (i + 1) (connecting hU hV h i x) = 0 :=
  congrArg Prod.fst ((exact_δ_baseToProd (Y := TopCat.of Z) (M := R) hU hV h i).apply_apply_eq_zero
    x)

/-- If `U` and `V` are contractible, the kernel of the connecting map consists of classes that come
from a point. -/
theorem isConstant_of_connecting_eq_zero [ContractibleSpace U] [ContractibleSpace V] {i : ℕ}
    {x : H ↥(U ∩ V) i} (hx : connecting hU hV h i x = 0) : IsConstant x := by
  obtain ⟨⟨u, v⟩, rfl⟩ := (exact_baseFromProd_δ (Y := TopCat.of Z) (M := R) hU hV h i x).mp hx
  have h₁ := (isConstant_of_contractibleSpace u).pull
    (ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V)))
  have h₂ := (isConstant_of_contractibleSpace v).pull
    (ContinuousMap.inclusion (Set.inter_subset_right (s := U) (t := V)))
  have h₃ := h₁.sub h₂
  rw [sub_eq_add_neg] at h₃
  exact h₃

variable {U' V' : Set Z'} (hU' : IsOpen U') (hV' : IsOpen V') (h' : U' ∪ V' = Set.univ)

/-- The connecting map is natural. -/
theorem pull_connecting (f : C(Z', Z)) (hfU : Set.MapsTo f U' U) (hfV : Set.MapsTo f V' V) {i : ℕ}
    (x : H ↥(U ∩ V) i) :
    pull f R (i + 1) (connecting hU hV h i x) = connecting hU' hV' h' i
      (pull ⟨(hfU.inter_inter hfV).restrict, f.continuous.restrict (hfU.inter_inter hfV)⟩ R i x) :=
  ConcreteCategory.congr_hom (TopCat.singularCohomologyMayerVietorisδ_naturality
    (ModuleCat.of F F) F R hU' hV' h' hU hV h (TopCat.ofHom f) hfU hfV i (i + 1) rfl) x

end Connecting

/-! ### Directions -/

section Direction

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem inv_norm_smul_mem_sphere {e : E} (h : e ≠ 0) : ‖e‖⁻¹ • e ∈ sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

/-- The map to the unit sphere given by a continuous map without zeros. -/
def unitVector (φ : C(X, E)) (h : ∀ x, φ x ≠ 0) : C(X, sphere (0 : E) 1) :=
  ⟨fun x ↦ ⟨‖φ x‖⁻¹ • φ x, inv_norm_smul_mem_sphere (h x)⟩,
    ((φ.continuous.norm.inv₀ fun x ↦ norm_ne_zero_iff.mpr (h x)).smul φ.continuous).subtype_mk _⟩

variable {V : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]

/-- Let `P : V → E` be linear with a linear section and let `W` be open with `P p = 0` for some
`p ∈ W`. There is a map from the unit sphere of `E` to `W` that `P` maps to positive multiples. -/
theorem exists_direction_section {P : V →L[ℝ] E} {s : E →L[ℝ] V} (hs : ∀ e, P (s e) = e)
    {W : Set V} (hW : IsOpen W) {p : V} (hp : p ∈ W) (hPp : P p = 0) :
    ∃ (g : C(sphere (0 : E) 1, V)) (ρ : ℝ), 0 < ρ ∧ ∀ u, g u ∈ W ∧ P (g u) = ρ • u.1 := by
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ball (0 : E) ε ⊆ (fun e ↦ p + s e) ⁻¹' W :=
    Metric.isOpen_iff.mp (hW.preimage (by fun_prop)) 0 (by simpa using hp)
  refine ⟨⟨fun u ↦ p + s ((ε / 2) • u.1), by fun_prop⟩, ε / 2, half_pos hε, fun u ↦ ⟨hball ?_, ?_⟩⟩
  · rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs,
      abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  · change P (p + s ((ε / 2) • u.1)) = _
    rw [map_add, hPp, zero_add, hs]

theorem unitVector_eq {φ : C(X, E)} (h : ∀ x, φ x ≠ 0) {x : X} {u : sphere (0 : E) 1} {ρ : ℝ}
    (hρ : 0 < ρ) (hx : φ x = ρ • u.1) : unitVector φ h x = u := Subtype.ext <| by
  change ‖φ x‖⁻¹ • φ x = u.1
  rw [hx, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, abs_of_pos hρ, smul_smul,
    inv_mul_cancel₀ hρ.ne', one_smul]

end Direction

/-! ### Finite quotient coverings -/

section Transfer

variable {G : Type} [Group G]

/-- For a finite quotient covering `p : X → Y` every class `y` of `X` has a transfer `c`, a class
of `Y` such that `p^* c` is the sum of the translates of `y`. -/
theorem exists_transfer [Fintype G] [MulAction G X] {p : C(X, Y)} (hp : IsQuotientCoveringMap p G)
    {i : ℕ} (y : H X i) : ∃ c : H Y i,
      pull p R i c = ∑ g : G, pull ⟨(g • ·), hp.continuous_const_smul g⟩ R i y :=
  ⟨PeriodicExtensions.transfer (E := TopCat.of X) (B := TopCat.of Y) (p := TopCat.ofHom p) hp
      (ModuleCat.of F F) R i y,
    PeriodicExtensions.map_transfer (E := TopCat.of X) (B := TopCat.of Y) (p := TopCat.ofHom p) hp
      (ModuleCat.of F F) R i y⟩

/-- The action on the preimage of a set under the projection of a quotient covering. -/
abbrev preimageAction [MulAction G X] {p : X → Y} (hp : IsQuotientCoveringMap p G) (B : Set Y) :
    MulAction G (p ⁻¹' B) where
  smul g x := ⟨g • x.1, by
    have : p (g • x.1) = p x.1 := hp.apply_eq_iff_mem_orbit.mpr ⟨g, rfl⟩
    exact (congrArg (· ∈ B) this).mpr x.2⟩
  one_smul x := Subtype.ext (one_smul G x.1)
  mul_smul g g' x := Subtype.ext (mul_smul g g' x.1)

/-- The restriction of a quotient covering to an open subset of the base. -/
theorem isQuotientCoveringMap_restrictPreimage [MulAction G X] {p : X → Y}
    (hp : IsQuotientCoveringMap p G) {B : Set Y} (hB : IsOpen B) :
    letI := preimageAction hp B
    IsQuotientCoveringMap (B.restrictPreimage p) G := by
  let := preimageAction hp B
  refine { hp.toIsQuotientMap.restrictPreimage_isOpen hB with
    continuous_const_smul := fun g ↦
      ((hp.continuous_const_smul g).comp continuous_subtype_val).subtype_mk _
    apply_eq_iff_mem_orbit := fun {x y} ↦ ?_
    disjoint := fun x ↦ ?_ }
  · refine Subtype.ext_iff.trans (hp.apply_eq_iff_mem_orbit.trans ⟨?_, ?_⟩)
    · exact fun ⟨g, hg⟩ ↦ ⟨g, Subtype.ext hg⟩
    · exact fun ⟨g, hg⟩ ↦ ⟨g, congrArg Subtype.val hg⟩
  · obtain ⟨U, hU, h⟩ := hp.disjoint x.1
    refine ⟨Subtype.val ⁻¹' U, continuous_subtype_val.continuousAt hU, fun g ⟨z, hz⟩ ↦ h g ?_⟩
    obtain ⟨⟨w, hw, rfl⟩, hz⟩ := hz
    exact ⟨g • w.1, ⟨w.1, hw, rfl⟩, hz⟩

end Transfer

/-! ### Sums over the field with two elements -/

open Classical in
/-- In a one-dimensional space over `𝔽₂` a sum is not zero if and only if the number of its nonzero
terms is odd. -/
theorem sum_ne_zero_iff_odd {V ι : Type*} [AddCommGroup V] [Module F V] [Fintype ι]
    (h : finrank F V = 1) (f : ι → V) :
    ∑ i, f i ≠ 0 ↔ Odd (Finset.univ.filter fun i ↦ f i ≠ 0).card := by
  have : Module.Finite F V := Module.finite_of_finrank_eq_succ h
  let e : V ≃ₗ[F] F := LinearEquiv.ofFinrankEq V F (h.trans (finrank_self F).symm)
  have h₁ (i) : e (f i) = if f i ≠ 0 then 1 else 0 := by
    split_ifs with hi
    · exact Fin.eq_one_of_ne_zero _ (e.map_ne_zero_iff.mpr hi)
    · rw [not_not.mp hi, map_zero]
  rw [← e.map_ne_zero_iff, map_sum, Finset.sum_congr rfl fun i _ ↦ h₁ i, Finset.sum_boole]
  exact ZMod.natCast_ne_zero_iff_odd

end TopComb.ConfigurationCells
