module

public import TopComb.PathResolution.Chain
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.Algebra.CharP.Two

/-!
# Coefficient spaces of free bipersistence modules

The two summands of the domain in diagram (7) of arXiv:2512.08652 are coordinate
subspaces. For each dimension the basis vectors available at a grade form a basis of
their direct sum, compatible under the structure maps.
-/

@[expose] public section

noncomputable section

open Module

namespace TopComb.PathResolution

open BigradedReduction PersistenceModules

variable {I J V : Type} [AddCommGroup V] [Module K V]

/-- Coordinates with finite support. -/
abbrev Vec (I : Type) := I →₀ K

/-- Unit vector. -/
def unit (a : I) : Vec I := Finsupp.single a 1

theorem sum_unit_support (S : Finset I) : (∑ a ∈ S, unit a).support = S := by
  classical
  ext a
  simp [Finsupp.mem_support_iff, Finsupp.finsetSum_apply, unit, Finsupp.single_apply]

/-- The linear map with prescribed columns. -/
def columns (f : I → V) : Vec I →ₗ[K] V := Finsupp.linearCombination K f

@[simp]
theorem columns_unit (f : I → V) (a : I) : columns f (unit a) = f a := by
  rw [columns, unit, Finsupp.linearCombination_single, one_smul]

theorem eq_of_unit {f g : Vec I →ₗ[K] V} (h : ∀ a, f (unit a) = g (unit a)) : f = g := by
  apply Finsupp.basisSingleOne.ext
  rwa [Finsupp.coe_basisSingleOne]

/-- A matrix preserves a support condition if its available columns do. -/
theorem map_supported (f : Vec I →ₗ[K] V) {S : Set I} {U : Submodule K V}
    (h : ∀ a ∈ S, f (unit a) ∈ U) {x : Vec I} (hx : x ∈ Finsupp.supported K K S) :
    f x ∈ U := by
  have hs : Finsupp.supported K K S ≤ U.comap f := by
    rw [Finsupp.supported_eq_span_single]
    apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, rfl⟩
    exact h a ha
  exact hs hx

theorem twice (x : V) : x + x = 0 := by
  rw [← one_smul K x, ← add_smul, CharTwo.add_self_eq_zero (1 : K), zero_smul]

theorem twice_left (x y : V) : x + (x + y) = y := by
  rw [← add_assoc, twice, zero_add]

theorem twice_right (x y : V) : x + y + y = x := by
  rw [add_assoc, twice, add_zero]

/-- Coordinates of degree `i` whose birth grades are at most `s`. -/
def available (d : I → ℤ) (b : I → Grade) (i : ℤ) (s : Grade) : Set I :=
  {a | d a = i ∧ b a ≤ s}

/-- A free coordinate subspace in degree `i` at grade `s`. -/
def piece (d : I → ℤ) (b : I → Grade) (i : ℤ) (s : Grade) : Submodule K (Vec I) :=
  Finsupp.supported K K (available d b i s)

theorem piece_mono (d : I → ℤ) (b : I → Grade) (i : ℤ) : Monotone (piece d b i) := by
  intro s t h
  exact Finsupp.supported_mono fun _ ha ↦ ⟨ha.1, ha.2.trans h⟩

theorem unit_mem_piece {d : I → ℤ} {b : I → Grade} {i : ℤ} {s : Grade} {a : I}
    (hd : d a = i) (hb : b a ≤ s) : unit a ∈ piece d b i s :=
  Finsupp.single_mem_supported K _ ⟨hd, hb⟩

section SumBasis

variable (d : I → ℤ) (e : J → ℤ) (b : I → Grade) (c : J → Grade) (i : ℤ)

/-- Indices of the two summands in one homological degree. -/
abbrev Labels := {a // d a = i} ⊕ {a // e a = i}

/-- Birth grades of those summands. -/
def sumBirth : Labels d e i → Grade := Sum.elim (fun a ↦ b a.1) (fun a ↦ c a.1)

/-- Available labels split according to their two summands. -/
def align (s : Grade) :
    {a // s ∈ Set.Ici (sumBirth d e b c i a)} ≃
      (↥(available d b i s) ⊕ ↥(available e c i s)) where
  toFun
    | ⟨.inl a, h⟩ => .inl ⟨a.1, a.2, h⟩
    | ⟨.inr a, h⟩ => .inr ⟨a.1, a.2, h⟩
  invFun
    | .inl a => ⟨.inl ⟨a.1, a.2.1⟩, a.2.2⟩
    | .inr a => ⟨.inr ⟨a.1, a.2.1⟩, a.2.2⟩
  left_inv := by rintro ⟨a | a, _⟩ <;> rfl
  right_inv := by rintro (a | a) <;> rfl

/-- The coordinate basis of the subspace supported on `S`. -/
def units (S : Set I) : Basis S K (Finsupp.supported K K S) :=
  Finsupp.basisSingleOne.map (Finsupp.supportedEquivFinsupp S).symm

theorem units_val (S : Set I) (a : S) : (units S a).val = unit a.val := by
  rw [units, Basis.map_apply, Finsupp.coe_basisSingleOne]
  exact Finsupp.supportedEquivFinsupp_symm_single _ _ _

/-- Product basis indexed by the labels available at `s`. -/
def joined (s : Grade) :
    Basis {a // s ∈ Set.Ici (sumBirth d e b c i a)} K
      ((piece d b i s).prod (piece e c i s)) :=
  (((units (available d b i s)).prod (units (available e c i s))).map
    (Submodule.prodEquiv _ _).symm).reindex (align d e b c i s).symm

private theorem joined_val (s : Grade) (a : Labels d e i)
    (ha : s ∈ Set.Ici (sumBirth d e b c i a)) :
    (joined d e b c i s ⟨a, ha⟩).val =
      Sum.elim (fun x ↦ (unit x.val, 0)) (fun x ↦ (0, unit x.val)) a := by
  unfold joined piece
  rw [Basis.reindex_apply, Basis.map_apply]
  cases a with
  | inl a =>
    let j : available d b i s := ⟨a.val, a.2, ha⟩
    let B := (units (available d b i s)).prod (units (available e c i s))
    change ((B (.inl j)).1.val, (B (.inl j)).2.val) = (unit a.val, 0)
    unfold B
    rw [Basis.prod_apply_inl_fst, Basis.prod_apply_inl_snd, units_val]
    rfl
  | inr a =>
    let j : available e c i s := ⟨a.val, a.2, ha⟩
    let B := (units (available d b i s)).prod (units (available e c i s))
    change ((B (.inr j)).1.val, (B (.inr j)).2.val) = (0, unit a.val)
    unfold B
    rw [Basis.prod_apply_inr_fst, Basis.prod_apply_inr_snd, units_val]
    rfl

private theorem transported_val (F : Chains (Vec I × Vec J)) (s : Grade)
    (h : F.space i s = (piece d b i s).prod (piece e c i s)) (a : Labels d e i)
    (ha : s ∈ Set.Ici (sumBirth d e b c i a)) :
    (((joined d e b c i s).map (LinearEquiv.ofEq _ _ h.symm)) ⟨a, ha⟩).val =
      Sum.elim (fun x ↦ (unit x.val, 0)) (fun x ↦ (0, unit x.val)) a := by
  rw [Basis.map_apply]
  exact joined_val d e b c i s a ha

/-- A product of the two coordinate pieces has a decomposition into principal upsets.
The decomposition uses the prescribed birth grade of every basis vector. -/
def sumDecomposition (F : Chains (Vec I × Vec J))
    (h : ∀ s, F.space i s = (piece d b i s).prod (piece e c i s)) :
    IntervalDecomposition (F.group i) fun a ↦ Set.Ici (sumBirth d e b c i a) where
  basis s := (joined d e b c i s).map (LinearEquiv.ofEq _ _ (h s).symm)
  map_basis_of_mem {s t} _ a hs ht := by
    exact Subtype.ext ((transported_val d e b c i F s (h s) a hs).trans
      (transported_val d e b c i F t (h t) a ht).symm)
  map_basis_of_notMem hst _ hs ht := (ht (le_trans hs hst)).elim

end SumBasis

end TopComb.PathResolution
