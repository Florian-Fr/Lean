module

public import Mathlib.LinearAlgebra.Determinant
public import TopComb.EquivariantHomotopy.HomotopyRep.JoinSpheres
public import TopComb.EquivariantHomotopy.HomotopyRep.SuspensionIso

/-!
# Degrees of self-maps of homotopy spheres

For a homotopy `(n - 1)`-sphere `X`, with `X` empty for `n = 0`, the group `H^n(CX, X; ℤ)` is
infinite cyclic (tom Dieck, *Transformation Groups*, II §10, p. 168). A self-map of `X` acts on
it by an integer, its degree. Degrees are multiplicative under the join of maps.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory TauCeti
open ContinuousMap (HomotopyEquiv)
open scoped unitInterval

universe u

namespace TopComb.ConeCohomology

open PairJoin HomotopySphere

/-- The integers as an object in the universe of the spaces. -/
abbrev Coeff : ModuleCat.{u} ℤ := ModuleCat.of ℤ (ULift.{u} ℤ)

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The integral cohomology `H^n(CX, X; ℤ)` of the cone relative to its base. -/
abbrev ConeH (X : Type u) [TopologicalSpace X] (n : ℕ) : ModuleCat ℤ :=
  (conePair X).singularCohomology Coeff.{u} ℤ Coeff.{u} n

/-- The map `f^*` on `H^n(CX, X; ℤ)`. -/
def pull (f : C(X, Y)) (n : ℕ) : ConeH Y n →ₗ[ℤ] ConeH X n :=
  (TopPair.singularCohomologyMap (R := Coeff.{u}) (k := ℤ) (M := Coeff.{u}) (coneMap f) n).hom

theorem pull_id (n : ℕ) : pull (ContinuousMap.id X) n = LinearMap.id := by
  rw [pull, coneMap_id, TopPair.singularCohomologyMap_id]
  rfl

theorem pull_comp (g : C(Y, Z)) (f : C(X, Y)) (n : ℕ) :
    pull (g.comp f) n = pull f n ∘ₗ pull g n := by
  rw [pull, coneMap_comp, TopPair.singularCohomologyMap_comp]
  rfl

theorem pull_homotopic {f g : C(X, Y)} (h : f.Homotopic g) (n : ℕ) : pull f n = pull g n := by
  obtain ⟨H⟩ := coneMap_homotopy h
  rw [pull, pull, H.congr_singularCohomologyMap]

/-- A homotopy equivalence induces an isomorphism on `H^n(CX, X; ℤ)`. -/
def pullEquiv (e : HomotopyEquiv X Y) (n : ℕ) : ConeH Y n ≃ₗ[ℤ] ConeH X n :=
  LinearEquiv.ofLinearMap (pull e.toFun n) (pull e.invFun n)
    (by rw [← pull_comp, pull_homotopic e.left_inv, pull_id])
    (by rw [← pull_comp, pull_homotopic e.right_inv, pull_id])

@[simp] theorem pullEquiv_apply (e : HomotopyEquiv X Y) (n : ℕ) (x : ConeH Y n) :
    pullEquiv e n x = pull e.toFun n x := rfl

/-- The suspension isomorphism as a linear equivalence. -/
def suspend (X : Type u) [TopologicalSpace X] (n : ℕ) :
    ConeH X n ≃ₗ[ℤ] ConeH (PairJoin X Bool) (n + 1) :=
  (suspensionIso X (C := ModuleCat.{u} ℤ) Coeff.{u} ℤ Coeff.{u} n).toLinearEquiv

theorem suspend_pull (f : C(X, Y)) (n : ℕ) (x : ConeH Y n) :
    suspend X n (pull f n x) = pull (map f (ContinuousMap.id Bool)) (n + 1) (suspend Y n x) :=
  ConcreteCategory.congr_hom (suspensionIso_naturality (C := ModuleCat.{u} ℤ) Coeff.{u} ℤ
    Coeff.{u} f n) x

/-! ### The groups of homotopy spheres -/

theorem nonempty_equiv_int_of_isEmpty [IsEmpty X] : Nonempty (ConeH X 0 ≃ₗ[ℤ] ℤ) := by
  let : Unique (TopCat.of (PairJoin X Unit)) :=
    { default := ⟨0, fun h => (lt_irrefl _ h).elim, fun _ => ()⟩
      uniq := fun (p : PairJoin X Unit) => by
        have h0 : p.wt = 0 := by_contra fun h =>
          isEmptyElim (p.fst (unitInterval.pos_iff_ne_zero.mpr h))
        exact PairJoin.ext h0 (fun h _ => isEmptyElim (p.fst h)) fun _ _ => rfl }
  have : IsEmpty (conePair X).snd := ‹IsEmpty X›
  have : IsIso ((conePair X).singularCohomologyπ Coeff.{u} ℤ Coeff.{u} 0) :=
    TopPair.isIso_singularCohomologyπ_of_isEmpty _ _ _ _ _
  let e₁ : ConeH X 0 ≅ (TopCat.of (PairJoin X Unit)).singularCohomology Coeff.{u} ℤ Coeff.{u} 0 :=
    @asIso _ _ _ _ ((conePair X).singularCohomologyπ Coeff.{u} ℤ Coeff.{u} 0) this
  let e₂ := singularCohomologyPointZeroIso Coeff.{u} ℤ Coeff.{u} (TopCat.of (PairJoin X Unit))
  let u : ULift.{u} ℤ ≃ₗ[ℤ] ℤ := ULift.moduleEquiv
  exact ⟨((e₁ ≪≫ e₂).toLinearEquiv.trans (ModuleCat.homLinearEquiv (S := ℤ))).trans
    (((LinearEquiv.arrowCongr u u)).trans (LinearMap.ringLmapEquivSelf ℤ ℤ ℤ))⟩

theorem hasIndex_bool : HasIndex Bool 1 := by
  let c : Bool → ℝ := fun b => bif b then 1 else -1
  let f : Bool → Model 1 := fun b => ⟨EuclideanSpace.single 0 (c b), by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one]
    cases b <;> simp [c]⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      have h1 : c a = c b := by
        have h2 := congrArg (fun z : Model 1 => z.1 0) h
        simpa [f] using h2
      revert h1
      cases a <;> cases b <;> norm_num [c]
    · rintro ⟨z, hz⟩
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs,
        sq_abs, Real.sqrt_sq_eq_abs] at hz
      rcases eq_or_eq_neg_of_abs_eq hz with h | h
      · refine ⟨true, Subtype.ext ?_⟩
        ext i
        rw [Subsingleton.elim i 0]
        simp [f, c, h]
      · refine ⟨false, Subtype.ext ?_⟩
        ext i
        rw [Subsingleton.elim i 0]
        simp [f, c, h]
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
    continuous_of_discreteTopology).toHomotopyEquiv⟩

/-- The homotopy sphere of index `n + 1` as a suspension. -/
theorem exists_suspension {n : ℕ} (h : HasIndex X (n + 1)) :
    Nonempty (HomotopyEquiv X (PairJoin (ULift.{u} (Model n)) Bool)) := by
  have h₁ : HasIndex (ULift.{u} (Model n)) n := ⟨Homeomorph.ulift.toHomotopyEquiv⟩
  exact ⟨h.some.trans (h₁.join hasIndex_bool).some.symm⟩

/-- `H^n(CX, X; ℤ)` is infinite cyclic for a homotopy `(n - 1)`-sphere `X`. -/
theorem nonempty_equiv_int {n : ℕ} (h : HasIndex X n) : Nonempty (ConeH X n ≃ₗ[ℤ] ℤ) := by
  induction n generalizing X with
  | zero =>
    have := h.zero_iff.mp rfl
    exact nonempty_equiv_int_of_isEmpty
  | succ n ih =>
    obtain ⟨e⟩ := exists_suspension h
    obtain ⟨a⟩ := ih (X := ULift.{u} (Model n)) ⟨Homeomorph.ulift.toHomotopyEquiv⟩
    exact ⟨((pullEquiv e (n + 1)).symm.trans (suspend _ n).symm).trans a⟩

/-! ### Degrees -/

/-- The degree of a self-map `f`: the determinant of `f^*` on `H^n(CX, X; ℤ)`. -/
def degree (n : ℕ) (f : C(X, X)) : ℤ := LinearMap.det (pull f n)

theorem degree_id (n : ℕ) : degree n (ContinuousMap.id X) = 1 := by
  rw [degree, pull_id, LinearMap.det_id]

theorem degree_comp (n : ℕ) (f g : C(X, X)) : degree n (g.comp f) = degree n g * degree n f := by
  rw [degree, pull_comp, LinearMap.det_comp, mul_comm]
  rfl

theorem degree_homotopic (n : ℕ) {f g : C(X, X)} (h : f.Homotopic g) :
    degree n f = degree n g := by rw [degree, degree, pull_homotopic h]

/-- The degree is the integer by which `f^*` acts, whatever generator is used. -/
theorem pull_eq_smul {n : ℕ} (h : HasIndex X n) (f : C(X, X)) (x : ConeH X n) :
    pull f n x = degree n f • x := by
  obtain ⟨a⟩ := nonempty_equiv_int h
  have h₁ : ∀ φ : ℤ →ₗ[ℤ] ℤ, ∀ m, φ m = LinearMap.det φ • m := fun φ m => by
    have h2 : φ = φ 1 • LinearMap.id := by ext; simp
    rw [h2, LinearMap.det_smul]
    simp
  have h₂ := h₁ (a.toLinearMap ∘ₗ pull f n ∘ₗ a.symm.toLinearMap) (a x)
  rw [LinearMap.det_conj] at h₂
  apply a.injective
  rw [map_zsmul]
  rw [degree]
  simpa using h₂

/-- Degrees are the same for self-maps which agree under a homotopy equivalence. -/
theorem degree_conj (n : ℕ) (e : HomotopyEquiv X Y) (f : C(X, X)) (g : C(Y, Y))
    (h : (e.toFun.comp f).Homotopic (g.comp e.toFun)) : degree n f = degree n g := by
  have h₁ := pull_homotopic h n
  rw [pull_comp, pull_comp] at h₁
  have h₂ : pull f n = (pullEquiv e n).toLinearMap ∘ₗ pull g n ∘ₗ
      (pullEquiv e n).symm.toLinearMap := by
    ext x
    have h₃ := LinearMap.congr_fun h₁ ((pullEquiv e n).symm x)
    rw [LinearMap.comp_apply, ← pullEquiv_apply, LinearEquiv.apply_symm_apply] at h₃
    exact h₃
  rw [degree, h₂, LinearMap.det_conj]
  rfl

theorem degree_suspend (n : ℕ) (f : C(X, X)) :
    degree (n + 1) (map f (ContinuousMap.id Bool)) = degree n f := by
  have h : pull (map f (ContinuousMap.id Bool)) (n + 1) = (suspend X n).toLinearMap ∘ₗ
      pull f n ∘ₗ (suspend X n).symm.toLinearMap := by
    ext x
    change _ = suspend X n (pull f n ((suspend X n).symm x))
    rw [suspend_pull, LinearEquiv.apply_symm_apply]
  rw [degree, h, LinearMap.det_conj]
  rfl

/-- The degree of the join of a map with the identity of a homotopy sphere. -/
theorem degree_map_id {n : ℕ} (hY : HasIndex Y n) (m : ℕ) (f : C(X, X)) :
    degree (m + n) (map f (ContinuousMap.id Y)) = degree m f := by
  induction n generalizing Y with
  | zero =>
    have := hY.zero_iff.mp rfl
    exact degree_conj m (emptyRight X Y).toHomotopyEquiv _ _ (ContinuousMap.Homotopic.refl _)
  | succ n ih =>
    obtain ⟨e⟩ := exists_suspension hY
    have h₁ : HasIndex (ULift.{u} (Model n)) n := ⟨Homeomorph.ulift.toHomotopyEquiv⟩
    refine Eq.trans ?_ ((degree_suspend (m + n) _).trans (ih h₁))
    refine (degree_conj _ (homotopyEquiv (.refl X) e) (map f (ContinuousMap.id Y))
      (map f (ContinuousMap.id (PairJoin (ULift.{u} (Model n)) Bool)))
      (ContinuousMap.Homotopic.refl _)).trans ?_
    exact (degree_conj _ (assoc X (ULift.{u} (Model n)) Bool).toHomotopyEquiv
      (map (map f (ContinuousMap.id _)) (ContinuousMap.id Bool)) _
      (ContinuousMap.Homotopic.refl _)).symm

theorem degree_id_map {m : ℕ} (hX : HasIndex X m) (n : ℕ) (g : C(Y, Y)) :
    degree (m + n) (map (ContinuousMap.id X) g) = degree n g := by
  rw [← degree_map_id hX n g, Nat.add_comm m n]
  exact degree_conj _ (comm X Y).toHomotopyEquiv _ _ (ContinuousMap.Homotopic.refl _)

/-- **Degrees are multiplicative under joins.** -/
theorem degree_map {m n : ℕ} (hX : HasIndex X m) (hY : HasIndex Y n) (f : C(X, X)) (g : C(Y, Y)) :
    degree (m + n) (map f g) = degree m f * degree n g := by
  have h : map f g = (map f (ContinuousMap.id Y)).comp (map (ContinuousMap.id X) g) := rfl
  rw [h, degree_comp, degree_map_id hY, degree_id_map hX]

end TopComb.ConeCohomology
