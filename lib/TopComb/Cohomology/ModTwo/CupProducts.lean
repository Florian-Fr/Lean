module

public import TopComb.Cohomology.ModTwo.CupAction
public import TopComb.Cohomology.Powers
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero

@[expose] public section

/-!
# Products of degree-one mod-2 classes and covers

* `Height.one X`: the unit class of `H⁰(X; F₂)`; it is nonzero on a nonempty space and acts as
  the identity on total cohomology (`cupAction_one`).
* `Height.mono a n`: the power `aⁿ ∈ Hⁿ(X; F₂)` of `a ∈ H¹(X; F₂)`, with `a⁰ = 1`; it acts as
  the `n`-th power of the action of `a` (`cupAction_mono`) and is natural (`pull_mono`).
* `Height.prod a`: the product `a₀ ⌣ ⋯ ⌣ a_{N-1} ∈ H^N(X; F₂)` of `N` degree-one classes.
* `Height.prod_zero_of_cover`: if `X` is covered by open sets `U₀, …, U_{N-1}` and `aⱼ` restricts
  to zero on `Uⱼ` for every `j`, then `a₀ ⌣ ⋯ ⌣ a_{N-1} = 0` (relative cup products), the form
  of `Height.power_zero` for different classes.
-/

noncomputable section
open Set Topology
namespace TopComb.Height
open CategoryTheory Limits MonoidalCategory TauCeti
open TopologicalSpace
open TopComb.Postnikov (pull)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The unit class of `H⁰(X; F₂)`. -/
def one (X : Type) [TopologicalSpace X] : H X 0 := (TopCat.of X).singularCohomologyZeroOne

theorem cup_one_left {q : ℕ} (h : 0 + q = q) (b : H X q) : cup h (one X) b = b :=
  TopCat.singularCup_singularCohomologyZeroOne_left _ h b

theorem cup_one_right {p : ℕ} (h : p + 0 = p) (a : H X p) : cup h a (one X) = a :=
  TopCat.singularCup_singularCohomologyZeroOne_right _ h a

theorem pull_one (f : C(X,Y)) : pull f R 0 (one Y) = one X :=
  TauCeti.singularCohomologyMap_singularCohomologyZeroOne (TopCat.ofHom f)

/-- The unit class of a nonempty space is nonzero: it has the value `1` at every point. -/
theorem one_ne_zero [Nonempty X] : one X ≠ 0 := by
  intro h
  have := TauCeti.singularCohomologyZeroEval_singularCohomologyZeroOne (k := F)
    (X := TopCat.of X) (Classical.arbitrary X)
  rw [show (TopCat.of X).singularCohomologyZeroOne = one X from rfl, h, map_zero] at this
  exact zero_ne_one this

theorem cupAction_one : cupAction (one X) = 1 := by
  apply DirectSum.addHom_ext
  intro q b
  change cupAction (one X) (DirectSum.of (graded X) q b) = DirectSum.of (graded X) q b
  rw [cupAction_of (zero_add q) (one X) b, cup_one_left]

/-- The power `aⁿ ∈ Hⁿ(X; F₂)` of a degree-one class, with `a⁰ = 1`. -/
def mono (a : H X 1) : (n : ℕ) → H X n
  | 0 => one X
  | n+1 => power a n

theorem cupAction_mono (a : H X 1) (n : ℕ) : cupAction (mono a n) = cupAction a ^ n := by
  cases n with
  | zero => exact cupAction_one
  | succ n => exact cupAction_power a n

theorem pull_mono (f : C(X,Y)) (a : H Y 1) (n : ℕ) :
    pull f R n (mono a n) = mono (pull f R 1 a) n := by
  cases n with
  | zero => exact pull_one f
  | succ n => exact Geometry.height_map a f n

/-- The product `a₀ ⌣ ⋯ ⌣ a_{N-1}` of degree-one classes, with the empty product `1`. -/
def prod : {N : ℕ} → (Fin N → H X 1) → H X N
  | 0, _ => one X
  | N+1, a => cup (show 1 + N = N + 1 by omega) (a 0) (prod (Fin.tail a))

theorem prod_one (a : Fin 1 → H X 1) : prod a = a 0 :=
  cup_one_right (show 1 + 0 = 1 by omega) (a 0)

theorem cupAction_prod {N : ℕ} (a : Fin N → H X 1) :
    cupAction (prod a) = (List.ofFn fun j => cupAction (a j)).prod := by
  induction N with
  | zero => exact cupAction_one
  | succ N ih =>
    rw [prod, cupAction_product, ih, List.ofFn_succ, List.prod_cons]
    rfl

/-- Relative cup products lift a product of classes to the cohomology relative to the union of
open sets on which the factors restrict to zero. -/
theorem lift_prod {N : ℕ} (a : Fin (N+1) → H X 1) (U : Fin (N+1) → Opens X)
    (h : ∀ i, res (U i : Set X) (a i) = 0) : lifts (⋃ i, (U i : Set X)) (prod a) := by
  induction N with
  | zero =>
    have e : (⋃ i, (U i : Set X)) = U 0 := by ext x; simp [Fin.exists_fin_succ]
    rw [e, prod_one]; exact lift_one _ _ (h _)
  | succ n ih =>
    let A : Set X := U 0
    let B : Set X := ⋃ j : Fin (n+1), (U j.succ : Set X)
    have he : (⋃ i, (U i : Set X)) = A ∪ B := by
      ext x; simp only [B,mem_union,mem_iUnion,Fin.exists_fin_succ]; rfl
    rw [he]
    have hA : IsOpen ((↑) ⁻¹' A : Set ↥(A ∪ B)) := (U 0).isOpen.preimage continuous_subtype_val
    have hB : IsOpen ((↑) ⁻¹' B : Set ↥(A ∪ B)) :=
      (isOpen_iUnion fun j : Fin (n+1) => (U j.succ).isOpen).preimage continuous_subtype_val
    obtain ⟨x,hx⟩ := lift_one A (a 0) (h 0)
    obtain ⟨y,hy⟩ := ih (Fin.tail a) (fun i => U i.succ) (fun i => h i.succ)
    have H := TopCat.singularCohomologyπ_singularRelativeCup (X := TopCat.of X) F (λ_ R).inv
      (λ_ R).hom A B hA hB 1 (n+1) (n+1+1) (by omega) x y
    exact ⟨_,H.trans (congrArg₂ (fun a b => (TopCat.of X).singularCup F (λ_ R).inv (λ_ R).hom
      1 (n+1) (n+1+1) (by omega) a b) hx hy)⟩

/-- **Cover vanishing.** If `X` is covered by open sets `U₀, …, U_{N-1}` and every `aⱼ`
restricts to zero on `Uⱼ`, then `a₀ ⌣ ⋯ ⌣ a_{N-1} = 0`. -/
theorem prod_zero_of_cover {N : ℕ} (a : Fin N → H X 1) (U : Fin N → Opens X)
    (hc : ∀ x, ∃ j, x ∈ U j) (h : ∀ j, res (U j : Set X) (a j) = 0) : prod a = 0 := by
  cases N with
  | zero =>
    have : IsEmpty X := ⟨fun x => (hc x).elim fun j _ => j.elim0⟩
    have : Subsingleton (H X 0) := ModuleCat.subsingleton_of_isZero
      (isZero_singularCohomology_of_isEmpty R F R (TopCat.of X) 0)
    exact Subsingleton.elim _ _
  | succ N =>
    have he : (⋃ i, (U i : Set X)) = univ := eq_univ_of_forall (fun x => mem_iUnion.mpr (hc x))
    have hh := lift_prod a U h
    rw [he] at hh
    obtain ⟨z,hz⟩ := hh
    rw [← hz]
    exact ConcreteCategory.congr_hom (TopPair.singularCohomologyπ_ofSubset_univ _ _) z

end TopComb.Height
