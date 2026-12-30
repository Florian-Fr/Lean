module

public import TopComb.Index.InvolutionDegree.Homology
public import TopComb.SerreGeneralGroups.SimplexCochains

/-!
# Relative cochains modulo two and equivariant cocycles

Cochains with values in `ℤ/2` of a space `X` are functions on the singular simplices of `X`. The
cochains of a pair `(X, A)` are the functions that vanish on the simplices in `A`. For an involution
`t` of `X` that preserves `A`, the equivariant cocycles of degree `m` are the families `f₀, …, f_m`
of relative cochains, `f_q` of degree `q`, with `δ f_m = 0`, `δ f_q = (1 + t) f_{q+1}` and
`(1 + t) f₀ = 0`. They are the cocycles of degree `m` of the total complex
`Hom_G(P, C^*(X, A; ℤ/2))` for the periodic resolution `P` of the group `G` with two elements.

If the cohomology of `(X, A)` vanishes in degrees below `m`, then every relative cocycle of degree
`m` whose class is invariant is the component `f_m` of such a family
(`TopComb.EquivariantDiagonal.exists_isEquivCocycle`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Set TauCeti Simplicial Opposite TopComb TopComb.InvolutionDegree

namespace TopComb.EquivariantDiagonal

set_option backward.isDefEq.respectTransparency false

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {n : ℕ}

/-- The cochains with values in `ℤ/2`: the functions on the singular simplices. -/
abbrev Cochain (X : Type) [TopologicalSpace X] (n : ℕ) : Type := Simp X n → ZMod 2

/-- The coboundary of cochains modulo two. -/
abbrev cobd (n : ℕ) : Cochain X n →ₗ[ZMod 2] Cochain X (n + 1) :=
  simplexCobd (TopCat.toSSet.obj (TopCat.of X)) n

/-- The pullback of a cochain under a continuous map. -/
abbrev pull (f : C(X, Y)) (φ : Cochain Y n) : Cochain X n := fun σ => φ (Simp.push f σ)

/-- The singular simplices in a subset, as a subcomplex. -/
abbrev relSet (A : Set X) : (TopCat.toSSet.obj (TopCat.of X)).Subcomplex :=
  pairSub (TopPair.toSSetPair.obj (TopPair.ofSubset (X := TopCat.of X) A))

theorem mem_relSet {A : Set X} {σ : Simp X n} :
    σ ∈ (relSet A).obj (op ⦋n⦌) ↔ range σ.map ⊆ A := by
  refine (mem_pairSub (P := TopPair.toSSetPair.obj
    (TopPair.ofSubset (X := TopCat.of X) A)) (σ := σ)).trans ?_
  constructor
  · rintro ⟨τ, hτ⟩
    let τ' : Simp A n := τ
    have h : Simp.push (incl A) τ' = σ := hτ
    rw [← h, Simp.map_push]
    rintro _ ⟨x, rfl⟩
    exact (τ'.map x).2
  · intro h
    let ρ : C(Convexity.StdSimplex ℝ (Fin (n + 1)), A) :=
      ⟨codRestrict σ.map A fun x => h ⟨x, rfl⟩, σ.map.continuous.codRestrict _⟩
    let σ' : Simp A n := ((TopCat.of A).toSSetObjEquiv _).symm ρ
    have h6 : σ'.map = ρ := Equiv.apply_symm_apply _ _
    refine ⟨σ', ((TopCat.of X).toSSetObjEquiv _).injective ?_⟩
    change (Simp.push (incl A) σ').map = σ.map
    rw [Simp.map_push, h6]
    rfl

/-- The cochain vanishes on the simplices in `A`. -/
abbrev Van (A : Set X) (φ : Cochain X n) : Prop := VanishesOn (relSet A) φ

/-- The cochain is the coboundary of a cochain that vanishes on the simplices in `A`; in degree
zero it is zero. -/
abbrev Cob (A : Set X) (φ : Cochain X n) : Prop := IsRelCobd (relSet A) φ

theorem van_iff {A : Set X} {φ : Cochain X n} :
    Van A φ ↔ ∀ σ : Simp X n, range σ.map ⊆ A → φ σ = 0 :=
  forall_congr' fun _ => by rw [mem_relSet]

theorem cobd_pull (f : C(X, Y)) (φ : Cochain Y n) : cobd n (pull f φ) = pull f (cobd n φ) :=
  simplexCobd_comp (TopCat.toSSet.map (TopCat.ofHom f)) φ

theorem cobd_cobd (φ : Cochain X n) : cobd (n + 1) (cobd n φ) = 0 := simplexCobd_simplexCobd φ

theorem pull_add (f : C(X, Y)) (φ ψ : Cochain Y n) : pull f (φ + ψ) = pull f φ + pull f ψ := rfl

theorem pull_pull (f : C(X, Y)) (g : C(Y, Z)) (φ : Cochain Z n) :
    pull f (pull g φ) = pull (g.comp f) φ :=
  funext fun σ => congrArg φ (Simp.push_push g f σ)

theorem Van.pull {f : C(X, Y)} {A : Set X} {B : Set Y} (hf : MapsTo f A B) {φ : Cochain Y n}
    (h : Van B φ) : Van A (pull f φ) :=
  van_iff.2 fun σ hσ => van_iff.1 h _ (by
    rw [Simp.map_push]
    rintro _ ⟨x, rfl⟩
    exact hf (hσ ⟨x, rfl⟩))

theorem Cob.pull {f : C(X, Y)} {A : Set X} {B : Set Y} (hf : MapsTo f A B) {φ : Cochain Y n}
    (h : Cob B φ) : Cob A (pull f φ) := by
  cases n with
  | zero => exact congrArg (EquivariantDiagonal.pull f) (show φ = 0 from h)
  | succ n =>
    obtain ⟨w, hw, hd⟩ := h
    exact ⟨EquivariantDiagonal.pull f w, Van.pull hf hw,
      (cobd_pull f w).trans (congrArg (EquivariantDiagonal.pull f) hd)⟩

theorem cochain_add_self (φ : Cochain X n) : φ + φ = 0 := funext fun _ => CharTwo.add_self_eq_zero _

/-- Every relative cocycle of degree `n` is a relative coboundary. -/
def Acyclic (A : Set X) (n : ℕ) : Prop :=
  ∀ φ : Cochain X n, Van A φ → cobd n φ = 0 → Cob A φ

/-- The relative equivariant cocycles of degree `m` for an involution `t`: a family of cochains
`f_q`, `q ≤ m`, that vanish on the simplices in `A`, with `δ f_m = 0`, `δ f_q = (1 + t) f_{q+1}` and
`(1 + t) f₀ = 0`. The components of degree larger than `m` are not used. -/
structure IsEquivCocycle (t : C(X, X)) (A : Set X) (m : ℕ) (f : ∀ q, Cochain X q) : Prop where
  van : ∀ q ≤ m, Van A (f q)
  top : cobd m (f m) = 0
  step : ∀ q < m, cobd q (f q) = f (q + 1) + pull t (f (q + 1))
  bot : f 0 + pull t (f 0) = 0

variable {t : C(X, X)} {A : Set X}

theorem pull_involutive (ht : ∀ x, t (t x) = x) (φ : Cochain X n) : pull t (pull t φ) = φ :=
  funext fun σ => congrArg φ (push_involutive t ht n σ)

/-- **Extension of invariant classes.** Let the cohomology of `(X, A)` vanish in degrees below
`m`, and let `φ` be a relative cocycle of degree `m` such that `φ` and `t^* φ` are cohomologous.
Then `φ` is the component of degree `m` of a relative equivariant cocycle. -/
theorem exists_isEquivCocycle (ht : ∀ x, t (t x) = x) (htA : MapsTo t A A) {m : ℕ}
    (hA : ∀ j < m, Acyclic A j) {φ : Cochain X m} (hφ : Van A φ) (hd : cobd m φ = 0)
    (hinv : Cob A (φ + pull t φ)) : ∃ f, IsEquivCocycle t A m f ∧ f m = φ := by
  classical
  suffices h : ∀ k ≤ m, ∃ f : ∀ q, Cochain X q, (∀ q, k ≤ q → q ≤ m → Van A (f q)) ∧
      (∀ q, k ≤ q → q < m → cobd q (f q) = f (q + 1) + pull t (f (q + 1))) ∧ f m = φ ∧
      Cob A (f k + pull t (f k)) by
    obtain ⟨f, h1, h2, h3, h4⟩ := h 0 (Nat.zero_le _)
    exact ⟨f, ⟨fun q => h1 q (Nat.zero_le _), h3 ▸ hd, fun q => h2 q (Nat.zero_le _), h4⟩, h3⟩
  intro k hk
  induction hj : m - k generalizing k with
  | zero =>
    obtain rfl : k = m := by omega
    refine ⟨fun q => if h : q = k then h ▸ φ else 0, fun q h1 h2 => ?_, fun q h1 h2 => by omega,
      by simp, by simpa using hinv⟩
    obtain rfl : q = k := by omega
    simpa using hφ
  | succ j ih =>
    obtain ⟨f, h1, h2, h3, h4⟩ := ih (k + 1) (by omega) (by omega)
    obtain ⟨w, hw, hdw⟩ := h4
    have hdw' : cobd k w = f (k + 1) + pull t (f (k + 1)) := hdw
    let g : ∀ q, Cochain X q := fun q => if h : q = k then h ▸ w else f q
    have hgk : g k = w := by simp [g]
    have hg : ∀ q, q ≠ k → g q = f q := fun q hq => by simp [g, hq]
    refine ⟨g, fun q hq hqm => ?_, fun q hq hqm => ?_, ?_, ?_⟩
    · rcases eq_or_ne q k with rfl | hqk
      · rw [hgk]
        exact hw
      · rw [hg q hqk]
        exact h1 q (by omega) hqm
    · rw [hg (q + 1) (by omega)]
      rcases eq_or_ne q k with rfl | hqk
      · rw [hgk, hdw']
      · rw [hg q hqk]
        exact h2 q (by omega) hqm
    · rw [hg m (by omega), h3]
    · rw [hgk]
      refine hA k (by omega) _ (VanishesOn.add hw (Van.pull htA hw)) ?_
      rw [map_add, cobd_pull, hdw', pull_add, pull_involutive ht, add_comm (pull t _),
        cochain_add_self]

/-- The pullback of an equivariant cocycle under an equivariant map of pairs. -/
theorem IsEquivCocycle.pull {t' : C(Y, Y)} {B : Set Y} {h : C(X, Y)} (hA : MapsTo h A B)
    (ht : ∀ x, h (t x) = t' (h x)) {m : ℕ} {f : ∀ q, Cochain Y q}
    (hf : IsEquivCocycle t' B m f) : IsEquivCocycle t A m fun q => pull h (f q) := by
  have h1 : ∀ q, EquivariantDiagonal.pull t (EquivariantDiagonal.pull h (f q)) =
      EquivariantDiagonal.pull h (EquivariantDiagonal.pull t' (f q)) := fun q => by
    rw [pull_pull, pull_pull, show h.comp t = t'.comp h from ContinuousMap.ext ht]
  refine ⟨fun q hq => (hf.van q hq).pull hA, ?_, fun q hq => ?_, ?_⟩
  · rw [cobd_pull, hf.top]
    rfl
  · rw [cobd_pull, hf.step q hq, h1]
    rfl
  · rw [h1]
    exact congrArg (EquivariantDiagonal.pull h) hf.bot

/-! ### The diagonal of a space -/

/-- The exchange of the factors of the square of a space. -/
def swapMap (M : Type) [TopologicalSpace M] : C(M × M, M × M) := ⟨Prod.swap, continuous_swap⟩

/-- The complement of the diagonal in the square of a space. -/
abbrev offDiag (M : Type) : Set (M × M) := {z | z.1 ≠ z.2}

/-- The slice `y ↦ (x, y)` of the square of a space. -/
def slice {M : Type} [TopologicalSpace M] (x : M) : C(M, M × M) :=
  ⟨fun y => (x, y), Continuous.prodMk_right x⟩

/-- A cocycle modulo two of the pair `(M × M, (M × M) ∖ Δ)` whose restriction to the pair
`(M, M ∖ x)` under the map `y ↦ (x, y)` has a class that is not zero, for every point `x`. For a
manifold `M` of dimension `m` this says that the cocycle represents the class of the diagonal. -/
structure IsDiagonalCocycle {M : Type} [TopologicalSpace M] {m : ℕ} (φ : Cochain (M × M) m) :
    Prop where
  van : Van (offDiag M) φ
  cobd_eq : cobd m φ = 0
  slice : ∀ x : M, ¬ Cob {x}ᶜ (EquivariantDiagonal.pull (slice x) φ)

theorem mapsTo_swapMap (M : Type) [TopologicalSpace M] :
    MapsTo (swapMap M) (offDiag M) (offDiag M) := fun _ h h' => h h'.symm

theorem mapsTo_slice {M : Type} [TopologicalSpace M] (x : M) :
    MapsTo (slice x) {x}ᶜ (offDiag M) := fun _ h h' => h h'.symm

end TopComb.EquivariantDiagonal
