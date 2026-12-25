module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType

/-!
# Finite CW complexes and the Euler characteristic in different universes

The cells of a CW complex are indexed by types in the universe of its ambient space. A finite CW
complex `C` in a space `Y` gives a finite CW complex in `ULift Y` with the same cells and the
characteristic maps of `C`.

* `TopComb.exists_cwComplex_ulift`: the finite CW complex in `ULift Y`;
* `TopComb.eulerChar_eq_of_homotopyEquiv`, `TopComb.eulerChar_eq_of_homeomorph`: the Euler
  characteristic is a homotopy invariant for spaces in different universes.
-/

public section

open Set Metric Function Topology Topology.RelCWComplex TauCeti
open scoped ContinuousMap

universe u v

namespace TopComb

section Lift

variable {Y : Type v} [TopologicalSpace Y]

/-- The inclusion of `Y` into `ULift Y` as a partial equivalence. -/
private def upEquiv (Y : Type v) : PartialEquiv Y (ULift.{u} Y) := Equiv.ulift.symm.toPartialEquiv

omit [TopologicalSpace Y] in
private theorem image_trans_upEquiv {n : ℕ} (e : PartialEquiv (Fin n → ℝ) Y)
    (S : Set (Fin n → ℝ)) : (e.trans (upEquiv.{u} Y)) '' S = ULift.up '' (e '' S) := by
  rw [← image_comp]
  rfl

/-- **Lifting a finite CW complex to a larger universe.** The image of a finite CW complex `C ⊆ Y`
in `ULift Y` is a finite CW complex with the same alternating cell count. -/
theorem exists_cwComplex_ulift (C : Set Y) [CWComplex C] [RelCWComplex.Finite C] :
    ∃ (_ : CWComplex (ULift.down ⁻¹' C : Set (ULift.{u} Y)))
      (_ : RelCWComplex.Finite (ULift.down ⁻¹' C : Set (ULift.{u} Y))),
      cwEulerChar (ULift.down ⁻¹' C : Set (ULift.{u} Y)) = cwEulerChar C := by
  have hup : Injective (ULift.up : Y → ULift.{u} Y) := ULift.up_injective
  let c (n : ℕ) : Type (max u v) := ULift.{u} (cell C n)
  let φ (n : ℕ) (i : c n) : PartialEquiv (Fin n → ℝ) (ULift.{u} Y) :=
    (map n i.down).trans (upEquiv.{u} Y)
  have h0 : ∀ᶠ n in Filter.atTop, IsEmpty (c n) :=
    (FiniteDimensional.eventually_isEmpty_cell (C := C)).mono fun n (_ : IsEmpty (cell C n)) ↦
      inferInstanceAs (IsEmpty (ULift (cell C n)))
  have h1 (n : ℕ) : _root_.Finite (c n) := by
    have : _root_.Finite (cell C n) := FiniteType.finite_cell n
    exact inferInstanceAs (_root_.Finite (ULift (cell C n)))
  have h2 (n : ℕ) (i : c n) : (φ n i).source = ball 0 1 := by
    simp [φ, upEquiv, source_eq]
  have h3 (n : ℕ) (i : c n) : ContinuousOn (φ n i) (closedBall 0 1) :=
    continuous_uliftUp.comp_continuousOn (RelCWComplex.continuousOn n i.down)
  have h4 (n : ℕ) (i : c n) : ContinuousOn (φ n i).symm (φ n i).target := by
    refine (continuousOn_symm n i.down).comp continuous_uliftDown.continuousOn fun y hy ↦ ?_
    simpa [φ, upEquiv] using hy
  have h5 : (univ : Set (Σ n, c n)).PairwiseDisjoint (fun ni ↦ φ ni.1 ni.2 '' ball 0 1) := by
    rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
    simp only [Function.onFun, φ, image_trans_upEquiv]
    have h := pairwiseDisjoint (C := C) (mem_univ (⟨n, i.down⟩ : Σ n, cell C n))
      (mem_univ (⟨m, j.down⟩ : Σ n, cell C n)) fun h ↦ hne (by
        obtain ⟨i⟩ := i
        obtain ⟨j⟩ := j
        cases h
        rfl)
    exact (disjoint_image_iff hup).2 h
  have h6 (n : ℕ) (i : c n) :
      MapsTo (φ n i) (sphere 0 1) (⋃ (m < n) (j : c m), φ m j '' closedBall 0 1) := by
    intro s hs
    obtain ⟨I, hI⟩ := CWComplex.mapsTo n i.down
    have := hI hs
    simp only [mem_iUnion] at this ⊢
    obtain ⟨m, hm, j, -, t, ht, hts⟩ := this
    exact ⟨m, hm, ⟨j⟩, t, ht, congrArg ULift.up hts⟩
  have h7 : ⋃ (n : ℕ) (j : c n), φ n j '' closedBall 0 1 = ULift.down ⁻¹' C := by
    ext y
    have h := Set.ext_iff.1 (CWComplex.union (C := C)) y.down
    simp only [mem_iUnion, closedCell] at h
    simp only [mem_iUnion, mem_preimage, ← h]
    constructor
    · rintro ⟨n, j, t, ht, rfl⟩
      exact ⟨n, j.down, t, ht, rfl⟩
    · rintro ⟨n, j, t, ht, hty⟩
      exact ⟨n, ⟨j⟩, t, ht, congrArg ULift.up hty⟩
  let inst : CWComplex (ULift.down ⁻¹' C : Set (ULift.{u} Y)) :=
    CWComplex.mkFinite _ c φ h0 h1 h2 h3 h4 h5 h6 h7
  refine ⟨inst, CWComplex.finite_mkFinite _ c φ h0 h1 h2 h3 h4 h5 h6 h7, ?_⟩
  rw [cwEulerChar_def, cwEulerChar_def]
  exact finsum_congr fun n ↦ congrArg _ (congrArg _ (Nat.card_congr Equiv.ulift))

end Lift

/-- The homeomorphism between the lift of a subset and the subset. -/
private def liftHomeomorph {Y : Type v} [TopologicalSpace Y] (C : Set Y) :
    (ULift.down ⁻¹' C : Set (ULift.{u} Y)) ≃ₜ C where
  toFun y := ⟨y.1.down, y.2⟩
  invFun y := ⟨⟨y.1⟩, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- **Homotopy invariance of the Euler characteristic** for spaces of finite CW type in different
universes. -/
theorem eulerChar_eq_of_homotopyEquiv {X : Type u} {X' : Type v} [TopologicalSpace X]
    [TopologicalSpace X'] [h : FiniteCWType X] [h' : FiniteCWType X'] (e : X ≃ₕ X') :
    eulerChar X = eulerChar X' := by
  obtain ⟨Y, _, _, C, _, _, ⟨a⟩⟩ := h.exists_homotopyEquiv
  obtain ⟨Y', _, _, C', _, _, ⟨a'⟩⟩ := h'.exists_homotopyEquiv
  obtain ⟨_, _, hC⟩ := exists_cwComplex_ulift.{v} C
  obtain ⟨_, _, hC'⟩ := exists_cwComplex_ulift.{u} C'
  rw [eulerChar_eq_cwEulerChar a, eulerChar_eq_cwEulerChar a', ← hC, ← hC', ← eulerChar_cwComplex,
    ← eulerChar_cwComplex]
  exact (((liftHomeomorph.{v} C).toHomotopyEquiv.trans a.symm).trans
    (e.trans (a'.trans (liftHomeomorph.{u} C').symm.toHomotopyEquiv))).eulerChar_eq

/-- Homeomorphic spaces of finite CW type in different universes have the same Euler
characteristic. -/
theorem eulerChar_eq_of_homeomorph {X : Type u} {X' : Type v} [TopologicalSpace X]
    [TopologicalSpace X'] [FiniteCWType X] [FiniteCWType X'] (e : X ≃ₜ X') :
    eulerChar X = eulerChar X' :=
  eulerChar_eq_of_homotopyEquiv e.toHomotopyEquiv

end TopComb
