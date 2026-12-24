module

public import TopComb.LensSpace.Sphere
public import Mathlib.Topology.Homotopy.Lifting
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected

/-!
# Maps of lens spaces and their lifts to the spheres

Let `p : S(ℓ₁, …, ℓₙ) → L(ℓ₁, …, ℓₙ)`, `n = k + 1`, be the projection to the lens space, a covering
with group `ℤ/m` (T. tom Dieck, *Transformation Groups*, p. 128).

* `TopComb.LensSphere.proj`: the projection.
* `TopComb.LensSphere.descend`, `TopComb.LensSphere.homotopic_descend`: a map `F : S(r) → S(s)` with
  `F(ax) ∈ ℤ/m · F(x)` induces a map of the lens spaces, and similarly for homotopies.
* `TopComb.LensSphere.exists_lift`: for `n ≥ 2` every map `L(r) → L(s)` lifts to `S(r) → S(s)`.
* `TopComb.LensSphere.exists_smul_eq_of_proj_eq`: two lifts differ by an element of `ℤ/m`.
* `TopComb.LensSphere.exists_twist`: for a lift `F` there is `c ∈ ℤ/m` with `F(ax) = (ca) F(x)`.
* `TopComb.LensSphere.lift_homotopy`: if `F : S(ℓ) → S(ℓ)` lifts a map homotopic to the identity of
  `L(ℓ)`, then `F` is homotopic to the identity and commutes with the action of `ℤ/m`.
-/

@[expose] public section

noncomputable section

open Metric Module TauCeti unitInterval

namespace TopComb

namespace LensSphere

variable {m k : ℕ} [NeZero m] {ℓ r s : Fin (k + 1) → (ZMod m)ˣ}

local notation "Γ" => Multiplicative (ZMod m)

variable (ℓ) in
/-- The projection `S(ℓ₁, …, ℓₙ) → L(ℓ₁, …, ℓₙ)`. -/
def proj : C(LensSphere m ℓ, LensSpace m ℓ) :=
  ⟨fun x ↦ LensSpace.mk m ℓ (toSphere ℓ x),
    (LensSpace.continuous_mk m ℓ).comp (toSphere ℓ).continuous⟩

theorem proj_surjective : Function.Surjective (proj ℓ) :=
  (LensSpace.mk_surjective m ℓ).comp (toSphere ℓ).surjective

/-- Two points have the same image in the lens space if and only if they are in the same orbit. -/
theorem proj_eq_iff {x y : LensSphere m ℓ} : proj ℓ x = proj ℓ y ↔ ∃ a : Γ, a • y = x := by
  refine (LensSpace.mk_eq_mk_iff m ℓ _ _).trans (exists_congr fun a ↦ ?_)
  rw [← (toSphere ℓ).injective.eq_iff, toSphere_smul, ← Subtype.coe_inj,
    LinearIsometryEquiv.coe_smul_unitSphere]

@[simp]
theorem proj_smul (a : Γ) (x : LensSphere m ℓ) : proj ℓ (a • x) = proj ℓ x :=
  proj_eq_iff.2 ⟨a, rfl⟩

theorem isCoveringMap_proj : IsCoveringMap (proj ℓ) :=
  (LensSpace.isCoveringMap_mk m ℓ).comp_homeomorph (toSphere ℓ)

theorem isOpenQuotientMap_proj : IsOpenQuotientMap (proj ℓ) :=
  (LensSpace.isOpenQuotientMap_mk m ℓ).comp (toSphere ℓ).isOpenQuotientMap

section Descend

theorem factorsThrough_proj (F : C(LensSphere m r, LensSphere m s))
    (hF : ∀ (a : Γ) x, ∃ b : Γ, b • F x = F (a • x)) :
    Function.FactorsThrough ((proj s).comp F) (proj r) := fun x y h ↦ by
  obtain ⟨a, rfl⟩ := proj_eq_iff.1 h
  exact proj_eq_iff.2 (hF a y)

/-- The map of lens spaces induced by a map `F : S(r) → S(s)` which sends orbits to orbits. -/
def descend (F : C(LensSphere m r, LensSphere m s))
    (hF : ∀ (a : Γ) x, ∃ b : Γ, b • F x = F (a • x)) : C(LensSpace m r, LensSpace m s) :=
  isOpenQuotientMap_proj.isQuotientMap.lift ((proj s).comp F) (factorsThrough_proj F hF)

@[simp]
theorem descend_proj (F : C(LensSphere m r, LensSphere m s))
    (hF : ∀ (a : Γ) x, ∃ b : Γ, b • F x = F (a • x)) (x : LensSphere m r) :
    descend F hF (proj r x) = proj s (F x) :=
  ContinuousMap.congr_fun (isOpenQuotientMap_proj.isQuotientMap.lift_comp ((proj s).comp F)
    (factorsThrough_proj F hF)) x

/-- A homotopy `S(r) → S(s)` which sends orbits to orbits induces a homotopy between the maps of
lens spaces. -/
theorem homotopic_descend (H : C(I × LensSphere m r, LensSphere m s))
    (hH : ∀ (a : Γ) t x, ∃ b : Γ, b • H (t, x) = H (t, a • x))
    {f g : C(LensSpace m r, LensSpace m s)}
    (hf : ∀ x, f (proj r x) = proj s (H (0, x))) (hg : ∀ x, g (proj r x) = proj s (H (1, x))) :
    f.Homotopic g := by
  have hq := ((IsOpenQuotientMap.id (X := I)).prodMap
    (isOpenQuotientMap_proj (ℓ := r))).isQuotientMap
  let q : C(I × LensSphere m r, I × LensSpace m r) := ⟨Prod.map id (proj r), by fun_prop⟩
  have hc : Function.FactorsThrough ((proj s).comp H) q := by
    rintro ⟨t, x⟩ ⟨t', y⟩ h
    obtain rfl : t = t' := congrArg Prod.fst h
    obtain ⟨a, rfl⟩ := proj_eq_iff.1 (congrArg Prod.snd h)
    exact proj_eq_iff.2 (hH a t y)
  let L : C(I × LensSpace m r, LensSpace m s) :=
    Topology.IsQuotientMap.lift (f := q) hq ((proj s).comp H) hc
  have hL (t : I) (x : LensSphere m r) : L (t, proj r x) = proj s (H (t, x)) :=
    ContinuousMap.congr_fun (Topology.IsQuotientMap.lift_comp (f := q) hq ((proj s).comp H) hc)
      (t, x)
  refine ⟨⟨L, fun y ↦ ?_, fun y ↦ ?_⟩⟩
  · obtain ⟨x, rfl⟩ := proj_surjective y
    exact (hL 0 x).trans (hf x).symm
  · obtain ⟨x, rfl⟩ := proj_surjective y
    exact (hL 1 x).trans (hg x).symm

end Descend

section Lift

omit [NeZero m] in
theorem pathConnectedSpace : PathConnectedSpace (LensSphere m ℓ) := by
  refine isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere ?_ 0 zero_le_one)
  rw [← finrank_eq_rank, finrank_real_euclideanSpace_complex, Nat.one_lt_cast]
  omega

/-- Two maps to `S(s)` with the same composition with the projection differ by an element of
`ℤ/m`. -/
theorem exists_smul_eq_of_proj_eq {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    [Nonempty A]
    {F F' : A → LensSphere m s} (hF : Continuous F) (hF' : Continuous F')
    (h : ∀ x, proj s (F x) = proj s (F' x)) : ∃ a : Γ, ∀ x, F x = a • F' x := by
  obtain ⟨x₀⟩ := ‹Nonempty A›
  obtain ⟨a, ha⟩ := proj_eq_iff.1 (h x₀)
  refine ⟨a, fun x ↦ congrFun ((isCoveringMap_proj (ℓ := s)).eq_of_comp_eq hF
    (hF'.const_smul a) (funext fun x ↦ ?_) x₀ ha.symm) x⟩
  exact (h x).trans (proj_smul a _).symm

/-- For a map `F : S(r) → S(s)` which induces a map of the lens spaces, there is `c ∈ ℤ/m` with
`F(ax) = (ca) F(x)`. -/
theorem exists_twist (F : C(LensSphere m r, LensSphere m s)) (h : C(LensSpace m r, LensSpace m s))
    (hF : ∀ x, proj s (F x) = h (proj r x)) :
    ∃ c : ZMod m, ∀ (a : Γ) x, F (a • x) = Multiplicative.ofAdd (c * a.toAdd) • F x := by
  have : PathConnectedSpace (LensSphere m r) := pathConnectedSpace
  have h1 (a : Γ) : ∃ b : Γ, ∀ x, F (a • x) = b • F x :=
    exists_smul_eq_of_proj_eq (F := fun x ↦ F (a • x)) (by fun_prop) F.continuous fun x ↦ by
      rw [hF, hF, proj_smul]
  choose α hα using h1
  obtain ⟨x₀⟩ : Nonempty (LensSphere m r) := inferInstance
  have hfree {b b' : Γ} (h : b • F x₀ = b' • F x₀) : b = b' := by
    refine (inv_mul_eq_one.1 (eq_one_of_smul_eq (x := F x₀) ?_)).symm
    rw [mul_smul, h, inv_smul_smul]
  let φ : ZMod m →+ ZMod m :=
    { toFun a := (α (Multiplicative.ofAdd a)).toAdd
      map_zero' := congrArg Multiplicative.toAdd (hfree (b := α 1) (b' := 1) (by
        rw [← hα, one_smul, one_smul]))
      map_add' a a' := congrArg Multiplicative.toAdd (hfree
        (b := α (Multiplicative.ofAdd a * Multiplicative.ofAdd a'))
        (b' := α (Multiplicative.ofAdd a) * α (Multiplicative.ofAdd a')) (by
          rw [← hα, mul_smul, hα, hα, mul_smul])) }
  refine ⟨φ 1, fun a x ↦ (hα a x).trans (congrArg (· • F x) ?_)⟩
  have h2 : φ a.toAdd = φ 1 * a.toAdd := by
    have h3 : a.toAdd = a.toAdd.val • (1 : ZMod m) := by simp
    conv_lhs => rw [h3, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
  exact congrArg Multiplicative.ofAdd h2

/-- **Lifting.** For `n = k + 1 ≥ 2` every map `L(r₁, …, rₙ) → L(s₁, …, sₙ)` lifts to a map
`S(r₁, …, rₙ) → S(s₁, …, sₙ)`. -/
theorem exists_lift (hk : 1 ≤ k) (h : C(LensSpace m r, LensSpace m s)) :
    ∃ F : C(LensSphere m r, LensSphere m s), ∀ x, proj s (F x) = h (proj r x) := by
  have : Fact (finrank ℝ (EuclideanSpace ℂ (Fin (k + 1))) = 2 * k + 1 + 1) :=
    ⟨by rw [finrank_real_euclideanSpace_complex]; ring⟩
  have : SimplyConnectedSpace (LensSphere m r) :=
    simplyConnectedSpace_sphere_euclideanSpace_complex hk
  have : LocallyPathConnectedSpace (LensSphere m r) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin (2 * k + 1)))
      (sphere (0 : EuclideanSpace ℂ (Fin (k + 1))) 1)
  obtain ⟨x₀⟩ : Nonempty (LensSphere m r) := inferInstance
  obtain ⟨e₀, he⟩ := proj_surjective (h (proj r x₀))
  obtain ⟨F, ⟨-, hF⟩, -⟩ := (isCoveringMap_proj (ℓ := s)).existsUnique_continuousMap_lifts
    (h.comp (proj r)) x₀ e₀ he
  exact ⟨F, fun x ↦ congrFun hF x⟩

/-- Let `F : S(ℓ) → S(ℓ)` be a lift of a map of `L(ℓ)` which is homotopic to the identity. Then `F`
is homotopic to the identity, and `F(ax) = (ca) F(x)` only holds for `c = 1`. -/
theorem lift_homotopy (F : C(LensSphere m ℓ, LensSphere m ℓ)) {h : C(LensSpace m ℓ, LensSpace m ℓ)}
    (hF : ∀ x, proj ℓ (F x) = h (proj ℓ x)) (hh : h.Homotopic (ContinuousMap.id _)) :
    F.Homotopic (ContinuousMap.id _) ∧
      ∀ c : ZMod m, (∀ (a : Γ) x, F (a • x) = Multiplicative.ofAdd (c * a.toAdd) • F x) →
        c = 1 := by
  have : PathConnectedSpace (LensSphere m ℓ) := pathConnectedSpace
  obtain ⟨H⟩ := hh
  let H' : C(I × LensSphere m ℓ, LensSpace m ℓ) := ⟨fun p ↦ H (p.1, proj ℓ p.2), by fun_prop⟩
  have hH0 (x : LensSphere m ℓ) : H' (0, x) = proj ℓ (F x) := (H.apply_zero _).trans (hF x).symm
  let L := (isCoveringMap_proj (ℓ := ℓ)).liftHomotopy H' F hH0
  have hL (t : I) (x : LensSphere m ℓ) : proj ℓ (L (t, x)) = H (t, proj ℓ x) :=
    congrFun ((isCoveringMap_proj (ℓ := ℓ)).liftHomotopy_lifts H' F hH0) (t, x)
  have hL0 (x : LensSphere m ℓ) : L (0, x) = F x :=
    (isCoveringMap_proj (ℓ := ℓ)).liftHomotopy_zero H' F hH0 x
  obtain ⟨b, hb⟩ := exists_smul_eq_of_proj_eq (F := fun x ↦ L (1, x)) (F' := fun x ↦ x)
    (by fun_prop) continuous_id fun x ↦ (hL 1 x).trans (H.apply_one _)
  constructor
  · have h1 : F.Homotopic ⟨fun x ↦ b • x, continuous_const_smul b⟩ :=
      ⟨⟨L, hL0, hb⟩⟩
    exact h1.trans (smul_homotopic_id b)
  · intro c hc
    obtain ⟨x₀⟩ : Nonempty (LensSphere m ℓ) := inferInstance
    let a : Γ := Multiplicative.ofAdd 1
    let a' : Γ := Multiplicative.ofAdd (c * a.toAdd)
    have h1 : (fun t ↦ L (t, a • x₀)) = fun t ↦ a' • L (t, x₀) := by
      refine (isCoveringMap_proj (ℓ := ℓ)).eq_of_comp_eq (by fun_prop)
        ((by fun_prop : Continuous fun t ↦ L (t, x₀)).const_smul a') (funext fun t ↦ ?_) 0 ?_
      · change proj ℓ (L (t, a • x₀)) = proj ℓ (a' • L (t, x₀))
        rw [proj_smul, hL, hL, proj_smul]
      · rw [hL0, hL0, hc]
    have h2 : b • a • x₀ = a' • b • x₀ := (hb _).symm.trans ((congrFun h1 1).trans (by rw [hb]))
    rw [smul_smul, smul_smul, mul_comm b a] at h2
    have h3 : a = a' := by
      have h4 : (a' * b)⁻¹ * (a * b) = 1 := eq_one_of_smul_eq (x := x₀) (by
        rw [mul_smul, h2, inv_smul_smul])
      exact (mul_right_cancel (inv_mul_eq_one.1 h4)).symm
    have h4 := congrArg Multiplicative.toAdd h3
    simpa [a, a'] using h4.symm

end Lift

end LensSphere

end TopComb
