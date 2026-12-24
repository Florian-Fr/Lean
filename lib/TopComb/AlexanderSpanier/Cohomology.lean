module

public import TopComb.AlexanderSpanier.Cochains
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.LocallyConstant.Algebra

/-!
# Alexander–Spanier cohomology

Let `X` be a topological space and `M` a module over a commutative ring `R`. The
Alexander–Spanier cochains of degree `n` are the functions `φ : X^{n+1} → M`, modulo the functions
that vanish in a neighbourhood of the diagonal, with the coboundary
`(δφ)(x₀, …, xₙ₊₁) = ∑ᵢ (-1)ⁱ φ(x₀, …, x̂ᵢ, …, xₙ₊₁)`. The cohomology groups of this complex are
the Alexander–Spanier cohomology groups `H̄ⁿ(X; M)` (E. H. Spanier, *Algebraic Topology*,
Section 6.4; W. S. Massey, *Homology and Cohomology Theory*). There is no condition on `X`.

* `AlexanderSpanier.IsCocycle`: `δφ` vanishes near the diagonal; `AlexanderSpanier.IsCoboundary`:
  `φ` agrees near the diagonal with some `δψ`, or with `0` in degree `0`;
* `AlexanderSpanier.Cohomology R X M n`: the `R`-module `H̄ⁿ(X; M)`;
* `AlexanderSpanier.map`: the map `H̄ⁿ(Y; M) → H̄ⁿ(X; M)` of a continuous map `X → Y`;
* `AlexanderSpanier.mapEquiv`: the isomorphism of a homeomorphism;
* `AlexanderSpanier.zeroEquiv`: `H̄⁰(X; M)` consists of the locally constant functions `X → M`.

A function vanishes near the diagonal if every point `x` has a neighbourhood `U` such that the
function is zero on `Uⁿ⁺¹`; this is expressed with the neighbourhood filters of the diagonal
points `(x, …, x)` (`AlexanderSpanier.eventually_diagonal_iff`).
-/

@[expose] public section

open Topology Filter Set

namespace TopComb.AlexanderSpanier

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A property holds near the diagonal point `(x, …, x)` if and only if it holds for all tuples of
points of some open neighbourhood of `x`. -/
theorem eventually_diagonal_iff {n : ℕ} {x : X} {p : (Fin n → X) → Prop} :
    (∀ᶠ v in 𝓝 (fun _ : Fin n => x), p v) ↔
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ v : Fin n → X, (∀ i, v i ∈ U) → p v := by
  constructor
  · intro h
    rw [nhds_pi, Filter.eventually_iff, Filter.mem_pi'] at h
    obtain ⟨I, t, ht, hp⟩ := h
    have hI : ⋂ i, t i ∈ 𝓝 x := Filter.iInter_mem.2 ht
    obtain ⟨U, hU, hUo, hx⟩ := mem_nhds_iff.1 hI
    exact ⟨U, hUo, hx, fun v hv => hp fun i _ => mem_iInter.1 (hU (hv i)) i⟩
  · rintro ⟨U, hUo, hx, h⟩
    have : ∀ᶠ v in 𝓝 (fun _ : Fin n => x), ∀ i, v i ∈ U := by
      rw [Filter.eventually_all]
      exact fun i => (continuous_apply i).continuousAt.eventually (hUo.mem_nhds hx)
    exact this.mono h

/-- A property of the points holds for all coordinates near the diagonal. -/
theorem eventually_diagonal_forall {n : ℕ} {x : X} {p : X → Prop} (h : ∀ᶠ y in 𝓝 x, p y) :
    ∀ᶠ v in 𝓝 (fun _ : Fin n => x), ∀ i, p (v i) := by
  rw [Filter.eventually_all]
  exact fun i => (continuous_apply i).continuousAt.eventually h

theorem tendsto_comp_diagonal {n : ℕ} {f : X → Y} (hf : Continuous f) (x : X) :
    Tendsto (fun v : Fin n → X => f ∘ v) (𝓝 fun _ => x) (𝓝 fun _ => f x) := by
  have : Continuous fun v : Fin n → X => f ∘ v :=
    continuous_pi fun i => hf.comp (continuous_apply i)
  exact this.tendsto (fun _ => x)

theorem tendsto_face_diagonal {n : ℕ} (i : Fin (n + 1)) (x : X) :
    Tendsto (fun v : Fin (n + 1) → X => v ∘ i.succAbove) (𝓝 fun _ => x) (𝓝 fun _ => x) := by
  have : Continuous fun v : Fin (n + 1) → X => v ∘ i.succAbove :=
    continuous_pi fun j => continuous_apply (i.succAbove j)
  exact this.tendsto (fun _ => x)

omit [TopologicalSpace X] in
theorem eq_const_of_one (v : Fin 1 → X) : v = fun _ => v 0 :=
  funext fun i => congrArg v (Subsingleton.elim i 0)

variable {M : Type*} [AddCommGroup M]

/-- If two functions agree near a diagonal point, then so do their coboundaries. -/
theorem coboundary_eventuallyEq {n : ℕ} {φ ψ : (Fin n → X) → M} {x : X}
    (h : φ =ᶠ[𝓝 fun _ => x] ψ) : coboundary φ =ᶠ[𝓝 fun _ => x] coboundary ψ := by
  have : ∀ᶠ v in 𝓝 (fun _ : Fin (n + 1) => x), ∀ i : Fin (n + 1),
      φ (v ∘ i.succAbove) = ψ (v ∘ i.succAbove) := by
    rw [Filter.eventually_all]
    exact fun i => (tendsto_face_diagonal i x).eventually h
  exact this.mono fun v hv => coboundary_congr hv

/-- **Cocycles**: functions of `n + 1` variables whose coboundary vanishes near the diagonal. -/
def IsCocycle {n : ℕ} (φ : (Fin (n + 1) → X) → M) : Prop :=
  ∀ x, ∀ᶠ v in 𝓝 (fun _ : Fin (n + 2) => x), coboundary φ v = 0

/-- **Coboundaries**: functions of `n + 1` variables that agree near the diagonal with `δψ` for a
function `ψ` of `n` variables. In degree `n = 0` this means that `φ` vanishes near the diagonal, as
there are no cochains of negative degree. -/
def IsCoboundary {n : ℕ} (φ : (Fin (n + 1) → X) → M) : Prop :=
  ∃ ψ : (Fin n → X) → M, (n = 0 → ψ = 0) ∧ ∀ x, φ =ᶠ[𝓝 fun _ => x] coboundary ψ

theorem IsCoboundary.isCocycle {n : ℕ} {φ : (Fin (n + 1) → X) → M} (h : IsCoboundary φ) :
    IsCocycle φ := by
  obtain ⟨ψ, -, hψ⟩ := h
  intro x
  filter_upwards [coboundary_eventuallyEq (hψ x)] with v hv
  rw [hv, coboundary_coboundary]
  rfl

theorem isCoboundary_of_eventuallyEq_zero {n : ℕ} {φ : (Fin (n + 1) → X) → M}
    (h : ∀ x, φ =ᶠ[𝓝 fun _ => x] 0) : IsCoboundary φ :=
  ⟨0, fun _ => rfl, fun x => by rw [coboundary_zero]; exact h x⟩

theorem isCoboundary_zero_iff {φ : (Fin 1 → X) → M} : IsCoboundary φ ↔ φ = 0 := by
  constructor
  · rintro ⟨ψ, h₀, h⟩
    rw [h₀ rfl, coboundary_zero] at h
    funext v
    rw [eq_const_of_one v]
    exact (h (v 0)).self_of_nhds
  · rintro rfl
    exact isCoboundary_of_eventuallyEq_zero fun x => EventuallyEq.rfl

/-- In positive degrees there is no condition on `ψ`. -/
theorem isCoboundary_succ_iff {n : ℕ} {φ : (Fin (n + 2) → X) → M} : IsCoboundary φ ↔
    ∃ ψ : (Fin (n + 1) → X) → M, ∀ x, φ =ᶠ[𝓝 fun _ => x] coboundary ψ :=
  ⟨fun ⟨ψ, _, h⟩ => ⟨ψ, h⟩, fun ⟨ψ, h⟩ => ⟨ψ, fun h => absurd h (Nat.succ_ne_zero n), h⟩⟩

theorem IsCocycle.pull {n : ℕ} {φ : (Fin (n + 1) → Y) → M} (h : IsCocycle φ) {f : X → Y}
    (hf : Continuous f) : IsCocycle (pull f φ) := fun x => by
  rw [coboundary_pull]
  exact (tendsto_comp_diagonal hf x).eventually (h (f x))

theorem IsCoboundary.pull {n : ℕ} {φ : (Fin (n + 1) → Y) → M} (h : IsCoboundary φ) {f : X → Y}
    (hf : Continuous f) : IsCoboundary (pull f φ) := by
  obtain ⟨ψ, h₀, h⟩ := h
  refine ⟨AlexanderSpanier.pull f ψ, fun hn => by rw [h₀ hn]; rfl, fun x => ?_⟩
  rw [coboundary_pull]
  exact (tendsto_comp_diagonal hf x).eventually (h (f x))

section Module

variable (R : Type*) [CommRing R] [Module R M] (X M)

/-- The `R`-module of cocycles of degree `n`. -/
def cocycles (n : ℕ) : Submodule R ((Fin (n + 1) → X) → M) where
  carrier := {φ | IsCocycle φ}
  add_mem' {φ ψ} hφ hψ x := by
    filter_upwards [hφ x, hψ x] with v h₁ h₂
    rw [coboundary_add, Pi.add_apply, h₁, h₂, add_zero]
  zero_mem' x := by simp
  smul_mem' r φ hφ x := by
    filter_upwards [hφ x] with v h
    rw [coboundary_smul, Pi.smul_apply, h, smul_zero]

/-- The `R`-module of coboundaries of degree `n`. -/
def coboundaries (n : ℕ) : Submodule R ((Fin (n + 1) → X) → M) where
  carrier := {φ | IsCoboundary φ}
  add_mem' := by
    rintro φ φ' ⟨ψ, h₀, h⟩ ⟨ψ', h₀', h'⟩
    refine ⟨ψ + ψ', fun hn => by rw [h₀ hn, h₀' hn, add_zero], fun x => ?_⟩
    rw [coboundary_add]
    exact (h x).add (h' x)
  zero_mem' := isCoboundary_of_eventuallyEq_zero fun _ => EventuallyEq.rfl
  smul_mem' := by
    rintro r φ ⟨ψ, h₀, h⟩
    refine ⟨r • ψ, fun hn => by rw [h₀ hn, smul_zero], fun x => ?_⟩
    rw [coboundary_smul]
    exact (h x).const_smul r

/-- **Alexander–Spanier cohomology** `H̄ⁿ(X; M)`: cocycles modulo coboundaries. -/
def Cohomology (n : ℕ) : Type _ :=
  cocycles X M R n ⧸ (coboundaries X M R n).comap (cocycles X M R n).subtype

noncomputable instance (n : ℕ) : AddCommGroup (Cohomology X M R n) :=
  inferInstanceAs (AddCommGroup
    (cocycles X M R n ⧸ (coboundaries X M R n).comap (cocycles X M R n).subtype))

noncomputable instance (n : ℕ) : Module R (Cohomology X M R n) :=
  inferInstanceAs (Module R
    (cocycles X M R n ⧸ (coboundaries X M R n).comap (cocycles X M R n).subtype))

variable {X M} {n : ℕ}

/-- The class of a cocycle. -/
def cls (φ : (Fin (n + 1) → X) → M) (h : IsCocycle φ) : Cohomology X M R n :=
  Submodule.Quotient.mk ⟨φ, h⟩

theorem exists_cls (c : Cohomology X M R n) :
    ∃ (φ : (Fin (n + 1) → X) → M) (h : IsCocycle φ), cls R φ h = c := by
  obtain ⟨⟨φ, h⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact ⟨φ, h, rfl⟩

theorem cls_eq_cls_iff {φ ψ : (Fin (n + 1) → X) → M} {hφ : IsCocycle φ} {hψ : IsCocycle ψ} :
    cls R φ hφ = cls R ψ hψ ↔ IsCoboundary (φ - ψ) :=
  Submodule.Quotient.eq _

theorem cls_eq_zero_iff {φ : (Fin (n + 1) → X) → M} {hφ : IsCocycle φ} :
    cls R φ hφ = 0 ↔ IsCoboundary φ :=
  Submodule.Quotient.mk_eq_zero _

/-- **The map in cohomology** `f^* : H̄ⁿ(Y; M) → H̄ⁿ(X; M)` of a continuous map `f : X → Y`. -/
def map (f : C(X, Y)) : Cohomology Y M R n →ₗ[R] Cohomology X M R n :=
  Submodule.mapQ _ _
    { toFun := fun φ => ⟨pull f φ.1, φ.2.pull f.continuous⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    fun φ (h : IsCoboundary φ.1) => (h.pull f.continuous : IsCoboundary (pull f φ.1))

@[simp] theorem map_cls (f : C(X, Y)) (φ : (Fin (n + 1) → Y) → M) (h : IsCocycle φ) :
    map R f (cls R φ h) = cls R (pull f φ) (h.pull f.continuous) := rfl

@[simp] theorem map_id : map (M := M) (n := n) R (ContinuousMap.id X) = LinearMap.id := by
  refine LinearMap.ext fun c => ?_
  obtain ⟨φ, h, rfl⟩ := exists_cls R c
  rfl

theorem map_comp (g : C(Y, Z)) (f : C(X, Y)) :
    map (M := M) (n := n) R (g.comp f) = (map R f).comp (map R g) := by
  refine LinearMap.ext fun c => ?_
  obtain ⟨φ, h, rfl⟩ := exists_cls R c
  rfl

theorem map_map (g : C(Y, Z)) (f : C(X, Y)) (c : Cohomology Z M R n) :
    map R f (map R g c) = map R (g.comp f) c := by rw [map_comp]; rfl

/-- The isomorphism in cohomology of a homeomorphism. -/
noncomputable def mapEquiv (f : X ≃ₜ Y) : Cohomology Y M R n ≃ₗ[R] Cohomology X M R n :=
  LinearEquiv.ofLinearMap (map R (f : C(X, Y))) (map R (f.symm : C(Y, X)))
    (by rw [← map_comp]; convert map_id R; ext; simp)
    (by rw [← map_comp]; convert map_id R; ext; simp)

@[simp] theorem mapEquiv_apply (f : X ≃ₜ Y) (c : Cohomology Y M R n) :
    mapEquiv R f c = map R (f : C(X, Y)) c := rfl

/-- **`H̄⁰(X; M)`** consists of the locally constant functions `X → M`. -/
noncomputable def zeroEquiv : LocallyConstant X M ≃ₗ[R] Cohomology X M R 0 :=
  LinearEquiv.ofBijective
    { toFun := fun f => cls R (fun v => f (v 0)) fun x => by
        have h := eventually_diagonal_forall (n := 2)
          ((LocallyConstant.isLocallyConstant f).eventually_eq x)
        filter_upwards [h] with v hv
        obtain ⟨a, w, rfl⟩ : ∃ a w, v = Fin.cons a w :=
          ⟨v 0, Fin.tail v, (Fin.cons_self_tail v).symm⟩
        have h₀ : f a = f x := by simpa using hv 0
        have h₁ : f (w 0) = f x := by simpa using hv 1
        rw [coboundary_cons, coboundary_zero_apply, fixFirst_apply, Fin.cons_zero, h₀, h₁,
          sub_self]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    ⟨by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro f hf
      have h := isCoboundary_zero_iff.1 ((cls_eq_zero_iff R).1 hf)
      exact LocallyConstant.ext fun x => congrFun h fun _ => x, fun c => by
      obtain ⟨φ, h, rfl⟩ := exists_cls R c
      refine ⟨⟨fun x => φ fun _ => x, (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_⟩, ?_⟩
      · obtain ⟨U, hU, hx, hp⟩ := eventually_diagonal_iff.1 (h x)
        filter_upwards [hU.mem_nhds hx] with y hy
        have h₁ := hp (Fin.cons x fun _ => y) (Fin.cases hx fun _ => hy)
        rw [coboundary_cons, coboundary_zero_apply, fixFirst_apply, sub_eq_zero] at h₁
        rw [h₁]
        exact congrArg φ (eq_const_of_one (X := X) _)
      · refine (cls_eq_cls_iff R).2 (isCoboundary_zero_iff.2 (sub_eq_zero.2 ?_))
        exact funext fun v => congrArg φ (eq_const_of_one v).symm⟩

end Module

end TopComb.AlexanderSpanier
