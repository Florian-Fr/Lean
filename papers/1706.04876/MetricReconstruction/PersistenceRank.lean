module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import PaperLib.AlgebraicTopology.PersistentHomology.Interleaving

public section

/-!
# Rank invariants of persistence modules

The rank invariant records the dimension of the image of each structure map.
Rank-nullity for the restriction of a structure map to an earlier image gives
the four-corner inequality, which makes the discrete barcode multiplicities
nonnegative. Interleaving morphisms factor sufficiently long structure maps
through a shifted map in the other persistence module.
-/

noncomputable section

open CategoryTheory
open scoped NNReal

namespace MetricReconstruction

variable {P : Type*} [Preorder P] {k : Type*} [Field k]

/-- The rank of the structure map from `s` to `t`. -/
@[expose] def persistenceRank (V : P ⥤ ModuleCat k) {s t : P} (h : s ≤ t) : ℕ :=
  Module.finrank k (LinearMap.range (V.map (homOfLE h)).hom)

@[simp] theorem persistenceRank_refl (V : P ⥤ ModuleCat k) (t : P) :
    persistenceRank V (le_refl t) = Module.finrank k (V.obj t) := by
  rw [persistenceRank, show homOfLE (le_refl t) = 𝟙 t from Subsingleton.elim _ _,
    V.map_id, ModuleCat.hom_id,
    LinearMap.range_id, finrank_top]

private theorem finrank_range_comp_le_left {U W Z : ModuleCat k} [Module.Finite k Z]
    (f : U ⟶ W) (g : W ⟶ Z) :
    Module.finrank k (LinearMap.range (f ≫ g).hom) ≤
      Module.finrank k (LinearMap.range g.hom) := by
  rw [ModuleCat.hom_comp]
  exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)

private theorem finrank_range_comp_le_right {U W Z : ModuleCat k} [Module.Finite k W]
    (f : U ⟶ W) (g : W ⟶ Z) :
    Module.finrank k (LinearMap.range (f ≫ g).hom) ≤
      Module.finrank k (LinearMap.range f.hom) := by
  rw [ModuleCat.hom_comp, LinearMap.range_comp]
  exact Submodule.finrank_map_le _ _

private theorem finrank_range_comp_le_middle {U V W Z : ModuleCat k}
    (f : U ⟶ V) (g : V ⟶ W) (h : W ⟶ Z) [Module.Finite k (LinearMap.range g.hom)] :
    Module.finrank k (LinearMap.range (f ≫ g ≫ h).hom) ≤
      Module.finrank k (LinearMap.range g.hom) := by
  let r := g.hom.rangeRestrict.comp f.hom
  let s := h.hom.comp (LinearMap.range g.hom).subtype
  change Module.finrank k (LinearMap.range (s.comp r)) ≤ _
  exact (Submodule.finrank_mono (LinearMap.range_comp_le_range r s)).trans s.finrank_range_le

/-- The rank cannot decrease when the source of a structure map moves to the right. -/
theorem persistenceRank_mono_source (V : P ⥤ ModuleCat k) [∀ t, Module.Finite k (V.obj t)]
    {a b c : P} (hab : a ≤ b) (hbc : b ≤ c) :
    persistenceRank V (hab.trans hbc) ≤ persistenceRank V hbc := by
  rw [persistenceRank, persistenceRank, ← homOfLE_comp hab hbc, Functor.map_comp]
  exact finrank_range_comp_le_left _ _

/-- The rank cannot increase when the target of a structure map moves to the right. -/
theorem persistenceRank_antitone_target (V : P ⥤ ModuleCat k) [∀ t, Module.Finite k (V.obj t)]
    {a b c : P} (hab : a ≤ b) (hbc : b ≤ c) :
    persistenceRank V (hab.trans hbc) ≤ persistenceRank V hab := by
  rw [persistenceRank, persistenceRank, ← homOfLE_comp hab hbc, Functor.map_comp]
  exact finrank_range_comp_le_right _ _

/-- The kernel dimension of a map restricted to a subspace increases with the subspace. -/
private theorem finrank_ker_restrict_mono {U W : Type*}
    [AddCommGroup U] [Module k U] [Module.Finite k U]
    [AddCommGroup W] [Module k W] (f : U →ₗ[k] W) {A B : Submodule k U} (hAB : A ≤ B) :
    Module.finrank k (LinearMap.ker (f.comp A.subtype)) ≤
      Module.finrank k (LinearMap.ker (f.comp B.subtype)) := by
  let i : LinearMap.ker (f.comp A.subtype) →ₗ[k] LinearMap.ker (f.comp B.subtype) :=
    (Submodule.inclusion hAB ∘ₗ (LinearMap.ker (f.comp A.subtype)).subtype).codRestrict _
      fun x => by exact x.2
  apply LinearMap.finrank_le_finrank_of_injective (f := i)
  intro x y he
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun z : LinearMap.ker (f.comp B.subtype) => (z.val : U)) he

/-- Four-corner inequality for ranks, expressing nonnegativity of persistence
multiplicities in a rectangle. -/
theorem persistenceRank_fourCorner (V : P ⥤ ModuleCat k) [∀ t, Module.Finite k (V.obj t)]
    {a b c d : P} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    persistenceRank V (hab.trans hbc) + persistenceRank V (hbc.trans hcd) ≤
      persistenceRank V hbc + persistenceRank V ((hab.trans hbc).trans hcd) := by
  let A := LinearMap.range (V.map (homOfLE (hab.trans hbc))).hom
  let B := LinearMap.range (V.map (homOfLE hbc)).hom
  let f := (V.map (homOfLE hcd)).hom
  have hAB : A ≤ B := by
    dsimp only [A, B]
    rw [← homOfLE_comp hab hbc, Functor.map_comp, ModuleCat.hom_comp]
    exact LinearMap.range_comp_le_range _ _
  have hA : Module.finrank k (LinearMap.range (f.comp A.subtype)) =
      persistenceRank V ((hab.trans hbc).trans hcd) := by
    rw [persistenceRank, ← homOfLE_comp (hab.trans hbc) hcd, Functor.map_comp, ModuleCat.hom_comp,
      LinearMap.range_comp, A.range_subtype, LinearMap.range_comp]
  have hB : Module.finrank k (LinearMap.range (f.comp B.subtype)) =
      persistenceRank V (hbc.trans hcd) := by
    rw [persistenceRank, ← homOfLE_comp hbc hcd, Functor.map_comp, ModuleCat.hom_comp,
      LinearMap.range_comp, B.range_subtype, LinearMap.range_comp]
  have hκ := finrank_ker_restrict_mono f hAB
  have ha := (f.comp A.subtype).finrank_range_add_finrank_ker
  have hb := (f.comp B.subtype).finrank_range_add_finrank_ker
  rw [hA] at ha
  rw [hB] at hb
  change _ + _ = persistenceRank V (hab.trans hbc) at ha
  change _ + _ = persistenceRank V hbc at hb
  omega

/-- An interleaving factors a structure map through a finite-dimensional image
in the other module, even if the fibers themselves are infinite-dimensional. -/
theorem persistenceRank_le_of_interleaving_of_finiteRange
    {V W : ℝ≥0 ⥤ ModuleCat k} {δ : ℝ≥0}
    (I : PaperLib.CategoryTheory.Interleaving V W (show 0 ≤ δ from zero_le))
    {s t : ℝ≥0} (h : s + δ ≤ t) [Module.Finite k (LinearMap.range (W.map (homOfLE h)).hom)] :
    persistenceRank V ((le_add_of_nonneg_right (zero_le : 0 ≤ δ)).trans
      (h.trans (le_add_of_nonneg_right (zero_le : 0 ≤ δ)))) ≤ persistenceRank W h := by
  have hfactor : I.φ s ≫ W.map (homOfLE h) ≫ I.ψ t =
      V.map (homOfLE ((le_add_of_nonneg_right (zero_le : 0 ≤ δ)).trans
        (h.trans (le_add_of_nonneg_right (zero_le : 0 ≤ δ))))) := by
    rw [I.naturality_ψ h, ← Category.assoc, I.φ_ψ, ← V.map_comp]
    rfl
  unfold persistenceRank
  rw [← hfactor]
  exact finrank_range_comp_le_middle (I.φ s) (W.map (homOfLE h)) (I.ψ t)

/-- The rank inequality for a pointwise finite-dimensional persistence module
compares endpoints shifted inward by the interleaving size. -/
theorem persistenceRank_le_of_interleaving
    {V W : ℝ≥0 ⥤ ModuleCat k} [∀ t, Module.Finite k (W.obj t)] {δ : ℝ≥0}
    (I : PaperLib.CategoryTheory.Interleaving V W (show 0 ≤ δ from zero_le))
    {s t : ℝ≥0} (h : s + δ ≤ t) :
    persistenceRank V ((le_add_of_nonneg_right (zero_le : 0 ≤ δ)).trans
      (h.trans (le_add_of_nonneg_right (zero_le : 0 ≤ δ)))) ≤ persistenceRank W h :=
  persistenceRank_le_of_interleaving_of_finiteRange I h

section Discrete

open scoped BigOperators Classical

variable {n : ℕ} (V : Fin n ⥤ ModuleCat k)

/-- The rank at `(a - 1, b)`, with a zero boundary before the first source or
after the last target. The first argument indexes prefixes of the birth indices. -/
def finitePersistencePrefixRank (a b : ℕ) : ℕ :=
  if h : 0 < a ∧ a ≤ b + 1 ∧ b < n then
    persistenceRank V (show (⟨a - 1, by omega⟩ : Fin n) ≤ ⟨b, h.2.2⟩ from
      show a - 1 ≤ b by omega)
  else 0

theorem finitePersistencePrefixRank_eq {a b : ℕ} (hab : a ≤ b) (hb : b < n) :
    finitePersistencePrefixRank V (a + 1) b =
      persistenceRank V (show (⟨a, hab.trans_lt hb⟩ : Fin n) ≤ ⟨b, hb⟩ from hab) := by
  rw [finitePersistencePrefixRank, dite_eq_left (show 0 < a + 1 ∧ a + 1 ≤ b + 1 ∧ b < n by omega)]

@[simp] theorem finitePersistencePrefixRank_zero_source (b : ℕ) :
    finitePersistencePrefixRank V 0 b = 0 := by simp [finitePersistencePrefixRank]

@[simp] theorem finitePersistencePrefixRank_end_target (a : ℕ) :
    finitePersistencePrefixRank V a n = 0 := by simp [finitePersistencePrefixRank]

/-- The finite barcode multiplicity for the interval with first index `a` and
last index `b`, computed by the discrete rank difference. -/
def finitePersistenceMultiplicity (a b : ℕ) : ℕ :=
  ((finitePersistencePrefixRank V (a + 1) b : ℤ) + finitePersistencePrefixRank V a (b + 1) -
    finitePersistencePrefixRank V a b - finitePersistencePrefixRank V (a + 1) (b + 1)).toNat

variable [∀ t, Module.Finite k (V.obj t)]

/-- On a valid interval, the four-corner difference is nonnegative and equals
the natural-number multiplicity. -/
theorem finitePersistenceMultiplicity_cast {a b : ℕ} (hab : a ≤ b) (hb : b < n) :
    (finitePersistenceMultiplicity V a b : ℤ) =
      (finitePersistencePrefixRank V (a + 1) b : ℤ) + finitePersistencePrefixRank V a (b + 1) -
        finitePersistencePrefixRank V a b - finitePersistencePrefixRank V (a + 1) (b + 1) := by
  apply Int.toNat_of_nonneg
  cases a with
  | zero =>
    rw [finitePersistencePrefixRank_zero_source, finitePersistencePrefixRank_zero_source,
      finitePersistencePrefixRank_eq V hab hb]
    by_cases hb' : b + 1 < n
    · rw [finitePersistencePrefixRank_eq V (show 0 ≤ b + 1 by omega) hb']
      have h := persistenceRank_antitone_target V (a := ⟨0, by omega⟩) (b := ⟨b, hb⟩)
        (c := ⟨b + 1, hb'⟩) (show 0 ≤ b from hab) (show b ≤ b + 1 by omega)
      omega
    · rw [show b + 1 = n by omega, finitePersistencePrefixRank_end_target]
      omega
  | succ a =>
    rw [finitePersistencePrefixRank_eq V hab hb,
      finitePersistencePrefixRank_eq V (show a ≤ b by omega) hb]
    by_cases hb' : b + 1 < n
    · rw [finitePersistencePrefixRank_eq V (show a ≤ b + 1 by omega) hb',
        finitePersistencePrefixRank_eq V (show a + 1 ≤ b + 1 by omega) hb']
      have h := persistenceRank_fourCorner V (a := ⟨a, by omega⟩) (b := ⟨a + 1, by omega⟩)
        (c := ⟨b, hb⟩) (d := ⟨b + 1, hb'⟩)
        (show a ≤ a + 1 by omega) hab (show b ≤ b + 1 by omega)
      omega
    · rw [show b + 1 = n by omega, finitePersistencePrefixRank_end_target,
        finitePersistencePrefixRank_end_target]
      have h := persistenceRank_mono_source V (a := ⟨a, by omega⟩) (b := ⟨a + 1, by omega⟩)
        (c := ⟨b, hb⟩) (show a ≤ a + 1 by omega) hab
      omega

/-- Summing the recovered multiplicities of the intervals that contain both
endpoints recovers the rank of the intervening structure map. -/
theorem sum_finitePersistenceMultiplicity {s t : Fin n} (h : s ≤ t) :
    (∑ a ∈ Finset.range (s.val + 1), ∑ b ∈ Finset.Ico t.val n,
      finitePersistenceMultiplicity V a b) = persistenceRank V h := by
  have hst : s.val ≤ t.val := h
  rw [← finitePersistencePrefixRank_eq V hst t.isLt]
  apply Int.ofNat_inj.mp
  push_cast
  let R (a b : ℕ) : ℤ := finitePersistencePrefixRank V a b
  calc
    _ = ∑ a ∈ Finset.range (s.val + 1), ∑ b ∈ Finset.Ico t.val n,
        ((R a (b + 1) - R (a + 1) (b + 1)) - (R a b - R (a + 1) b)) := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      have ha' := Finset.mem_range.mp ha
      obtain ⟨htb, hbn⟩ := Finset.mem_Ico.mp hb
      rw [finitePersistenceMultiplicity_cast V (show a ≤ b by omega) hbn]
      dsimp only [R]
      omega
    _ = ∑ a ∈ Finset.range (s.val + 1), (R (a + 1) t.val - R a t.val) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_Ico_sub (f := fun b => R a b - R (a + 1) b) t.isLt.le]
      simp [R]
    _ = _ := by
      rw [Finset.sum_range_sub (fun a => R a t.val)]
      simp [R]

end Discrete

end MetricReconstruction
