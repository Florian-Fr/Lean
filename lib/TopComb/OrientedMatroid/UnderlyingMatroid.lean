module

public import TopComb.OrientedMatroid.Duality
public import Mathlib.Combinatorics.Matroid.Circuit
public import Mathlib.Combinatorics.Matroid.Dual
public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.Combinatorics.Matroid.Map
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Data.Fintype.Order
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The underlying matroid of an oriented matroid

A set `I` is independent in an oriented matroid if for every `e ∈ I` there is a covector that is not
zero at `e` and vanishes on the other elements of `I`. On a finite ground set these are the
independent sets of a matroid.

## Main definitions

* `OrientedMatroid.toMatroid M`: the underlying matroid, a Mathlib `Matroid`, with ground set
  `Set.univ`.
* `OrientedMatroid.rank M`: the rank.
* `OrientedMatroid.corank M X`: the rank of `M` minus the rank of the zero set of `X`. For a
  covector `X` this is the rank of `X` in the poset of covectors.

## Main results

* `OrientedMatroid.mem_closure_toMatroid`: the closure of `A` consists of the common zeros of the
  covectors that vanish on `A`.
* `OrientedMatroid.isFlat_toMatroid_iff`: **the flats are the zero sets of the covectors.**
* `OrientedMatroid.dep_toMatroid_iff`, `OrientedMatroid.isCircuit_toMatroid_iff`: the dependent sets
  contain the support of a vector, and the circuits are the supports of the signed circuits.
* `OrientedMatroid.toMatroid_dual`: the underlying matroid of the dual is the dual matroid.
* `OrientedMatroid.toMatroid_restrict`: restriction.
* `OrientedMatroid.indep_toMatroid_ofVectors`: for a vector configuration the independent sets are
  the linearly independent ones.

## References

* A. Björner, M. Las Vergnas, B. Sturmfels, N. White, G. M. Ziegler, *Oriented Matroids*, Cambridge
  University Press, 1999.
-/

@[expose] public section

namespace TopComb

namespace OrientedMatroid

open SignVector

variable {E F : Type*} {M : OrientedMatroid E} {X Y Z : E → SignType} {e f : E} {A B I : Set E}

/-- The independent sets of an oriented matroid: for every `e ∈ I` there is a covector that is not
zero at `e` and vanishes on the other elements of `I`. -/
def Indep (M : OrientedMatroid E) (I : Set E) : Prop :=
  ∀ e ∈ I, ∃ X ∈ M.covectors, X e ≠ 0 ∧ ∀ f ∈ I, f ≠ e → X f = 0

theorem Indep.subset (h : M.Indep B) (hAB : A ⊆ B) : M.Indep A := fun e he =>
  let ⟨X, hX, h1, h2⟩ := h e (hAB he)
  ⟨X, hX, h1, fun f hf => h2 f (hAB hf)⟩

private theorem sep_or : ∀ a b : SignType, a ≠ 0 → b ≠ 0 → a = -b ∨ a = - -b := by decide

/-- If a covector vanishes on `I` and not at `e`, then the values at `e` of the other covectors can
be made zero without a change on `I`. -/
theorem exists_eq_on_of_vanishing (hX : X ∈ M.covectors) (hY : Y ∈ M.covectors)
    (hYI : ∀ f ∈ I, Y f = 0) (hYe : Y e ≠ 0) :
    ∃ Z ∈ M.covectors, Z e = 0 ∧ ∀ f ∈ I, Z f = X f := by
  by_cases hXe : X e = 0
  · exact ⟨X, hX, hXe, fun _ _ => rfl⟩
  have key : ∀ Y ∈ M.covectors, (∀ f ∈ I, Y f = 0) → X e = -Y e →
      ∃ Z ∈ M.covectors, Z e = 0 ∧ ∀ f ∈ I, Z f = X f := fun Y hY hYI h => by
    obtain ⟨Z, hZ, h1, h2⟩ := M.elim hX hY ⟨hXe, h⟩
    refine ⟨Z, hZ, h1, fun f hf => ?_⟩
    have h3 : f ∉ sep X Y := fun h => (mem_sep_comm.mp h).1 (hYI f hf)
    rw [h2 f h3]
    by_cases h4 : X f = 0
    · rw [comp_of_eq_zero h4, h4, hYI f hf]
    · exact comp_of_ne_zero h4
  rcases sep_or _ _ hXe hYe with h | h
  · exact key Y hY hYI h
  · exact key (-Y) (M.neg_mem hY) (fun f hf => by rw [Pi.neg_apply, hYI f hf, neg_zero]) h

theorem Indep.insert (h : M.Indep I) (hX : X ∈ M.covectors) (hXI : ∀ f ∈ I, X f = 0)
    (he : X e ≠ 0) : M.Indep (insert e I) := by
  rintro f (rfl | hf)
  · exact ⟨X, hX, he, fun g hg hgf => hXI g (hg.resolve_left hgf)⟩
  · obtain ⟨Y, hY, h1, h2⟩ := h f hf
    obtain ⟨Z, hZ, h3, h4⟩ := exists_eq_on_of_vanishing hY hX hXI he
    refine ⟨Z, hZ, h4 f hf ▸ h1, fun g hg hgf => ?_⟩
    rcases hg with rfl | hg
    · exact h3
    · rw [h4 g hg, h2 g hg hgf]

/-- The matroid of an oriented matroid, by its independent sets. -/
def indepMatroid [Finite E] (M : OrientedMatroid E) : IndepMatroid E :=
  IndepMatroid.ofBdd Set.univ M.Indep (fun _ h => h.elim) (fun _ _ h h' => h.subset h')
    (by
      intro I B hI hImax hB
      by_contra! hcon
      -- a covector that vanishes on `I` vanishes on `B`, and so it is zero
      have h1 : ∀ X ∈ M.covectors, (∀ f ∈ I, X f = 0) → X = 0 := fun X hX hXI => by
        have h2 : ∀ f ∈ B, X f = 0 := fun f hf => by
          by_contra h0
          by_cases hfI : f ∈ I
          · exact h0 (hXI f hfI)
          · exact hcon f ⟨hf, hfI⟩ (hI.insert hX hXI h0)
        funext f
        by_contra h0
        exact h0 (h2 f (hB.2 (hB.1.insert hX h2 h0) (Set.subset_insert f B) (Set.mem_insert f B)))
      refine hImax ⟨hI, fun J hJ hIJ e he => ?_⟩
      by_contra heI
      obtain ⟨X, hX, h2, h3⟩ := hJ e he
      exact h2 (congrFun (h1 X hX fun f hf => h3 f (hIJ hf) fun h => heI (h ▸ hf)) e))
    (fun _ _ => Set.subset_univ _)
    ⟨(Set.univ : Set E).ncard, fun I _ => by
      rw [Set.Finite.cast_ncard_eq Set.finite_univ]
      exact Set.encard_le_encard (Set.subset_univ I)⟩

/-- **The underlying matroid** of an oriented matroid on a finite set `E`. Its ground set is
`Set.univ`. -/
def toMatroid [Finite E] (M : OrientedMatroid E) : Matroid E := M.indepMatroid.matroid

section Finite

variable [Finite E]

@[simp]
theorem indep_toMatroid : M.toMatroid.Indep I ↔ M.Indep I := Iff.rfl

@[simp]
theorem ground_toMatroid (M : OrientedMatroid E) : M.toMatroid.E = Set.univ := rfl

instance (M : OrientedMatroid E) : M.toMatroid.Finite := ⟨Set.toFinite _⟩

/-! ### Closure and flats -/

/-- The closure of `A` in the underlying matroid consists of the common zeros of the covectors that
vanish on `A`. -/
theorem mem_closure_toMatroid : e ∈ M.toMatroid.closure A ↔
    ∀ X ∈ M.covectors, (∀ f ∈ A, X f = 0) → X e = 0 := by
  obtain ⟨I, hI⟩ := M.toMatroid.exists_isBasis A (Set.subset_univ A)
  rw [← hI.closure_eq_closure]
  have h1 : ∀ e, e ∈ M.toMatroid.closure I ↔
      ∀ X ∈ M.covectors, (∀ f ∈ I, X f = 0) → X e = 0 := fun e => by
    rw [hI.indep.mem_closure_iff', ground_toMatroid]
    constructor
    · rintro ⟨-, h⟩ X hX hXI
      by_contra h0
      exact h0 (hXI e (h (Indep.insert hI.indep hX hXI h0)))
    · refine fun h => ⟨Set.mem_univ e, fun h' => ?_⟩
      by_contra heI
      obtain ⟨X, hX, h2, h3⟩ := h' e (Set.mem_insert e I)
      exact h2 (h X hX fun f hf => h3 f (Or.inr hf) fun h => heI (h ▸ hf))
  rw [h1]
  refine forall₂_congr fun X hX => ⟨fun h h' => h fun f hf => h' f (hI.subset hf),
    fun h h' => h fun f hf => (h1 f).mp (hI.subset_closure hf) X hX h'⟩

/-- There is a covector whose zero set is the closure of `A`. -/
theorem exists_zeros_eq_closure (M : OrientedMatroid E) (A : Set E) :
    ∃ X ∈ M.covectors, zeros X = M.toMatroid.closure A := by
  obtain ⟨X, ⟨hX, hXA⟩, hmin⟩ := (Set.toFinite {X | X ∈ M.covectors ∧ ∀ f ∈ A, X f = 0}
    ).exists_minimalFor zeros _ ⟨0, M.zero_mem, fun _ _ => rfl⟩
  refine ⟨X, hX, Set.ext fun e => ?_⟩
  rw [mem_closure_toMatroid]
  refine ⟨fun he Y hY hYA => ?_, fun h => h X hX hXA⟩
  have h1 : X ∘ₛ Y ∈ {X | X ∈ M.covectors ∧ ∀ f ∈ A, X f = 0} :=
    ⟨M.comp_mem hX hY, fun f hf => comp_eq_zero_iff.mpr ⟨hXA f hf, hYA f hf⟩⟩
  exact (comp_eq_zero_iff.mp (hmin h1 (zeros_comp X Y ▸ Set.inter_subset_left) he)).2

theorem closure_zeros (hX : X ∈ M.covectors) : M.toMatroid.closure (zeros X) = zeros X :=
  Set.Subset.antisymm (fun _ he => mem_closure_toMatroid.mp he X hX fun _ h => h)
    (M.toMatroid.subset_closure _ (Set.subset_univ _))

/-- **The flats of the underlying matroid are the zero sets of the covectors.** -/
theorem isFlat_toMatroid_iff : M.toMatroid.IsFlat A ↔ ∃ X ∈ M.covectors, zeros X = A := by
  rw [Matroid.isFlat_iff_closure_eq]
  constructor
  · intro h
    obtain ⟨X, hX, h1⟩ := M.exists_zeros_eq_closure A
    exact ⟨X, hX, h1.trans h⟩
  · rintro ⟨X, hX, rfl⟩
    exact closure_zeros hX

/-- The loops are the elements where all covectors vanish. -/
theorem isLoop_toMatroid_iff : M.toMatroid.IsLoop e ↔ ∀ X ∈ M.covectors, X e = 0 := by
  rw [Matroid.isLoop_iff, Matroid.loops, mem_closure_toMatroid]
  exact forall₂_congr fun X _ => by simp

/-! ### Circuits and duality -/

/-- A set is dependent if and only if it contains the support of a vector different from zero. -/
theorem dep_toMatroid_iff : M.toMatroid.Dep A ↔ ∃ Y ∈ M.vectors, Y ≠ 0 ∧ ∀ e ∉ A, Y e = 0 := by
  rw [Matroid.dep_iff, ground_toMatroid, and_iff_left (Set.subset_univ A), indep_toMatroid]
  constructor
  · intro h
    simp only [Indep, not_forall] at h
    obtain ⟨e, he, h⟩ := h
    push Not at h
    rcases M.strongElim_covectors.exists_or_exists (σ := 1) (e := e) (P := ∅) (Z := A \ {e})
      (by simp) (fun _ h => h.elim) (Set.empty_disjoint _) (fun h => h.2 rfl) with
      ⟨X, hX, h1, -, h2⟩ | ⟨Y, hY, h1, -, h2⟩
    · obtain ⟨f, hf, hfe, h3⟩ := h X hX (by rw [h1]; simp)
      exact (h3 (h2 f ⟨hf, hfe⟩)).elim
    · refine ⟨Y, hY, fun h => ?_, fun f hf => h2 f (fun h => h.elim) (fun h => hf h.1)
        fun h => hf (h ▸ he)⟩
      rw [h] at h1
      simp at h1
  · rintro ⟨Y, hY, h0, hYA⟩ hA
    obtain ⟨e, he⟩ : ∃ e, Y e ≠ 0 := by
      by_contra! h
      exact h0 (funext h)
    obtain ⟨X, hX, h1, h2⟩ := hA e (by_contra fun h => he (hYA e h))
    have h3 : ∀ f, f ≠ e → X f * Y f = 0 := fun f hf => by
      by_cases hfA : f ∈ A
      · rw [h2 f hfA hf, zero_mul]
      · rw [hYA f hfA, mul_zero]
    have h4 : ∀ s : SignType, s ≠ 0 → ((∃ f, X f * Y f = s) ↔ X e * Y e = s) := fun s hs =>
      ⟨fun ⟨f, hf⟩ => by
        by_cases hfe : f = e
        · exact hfe ▸ hf
        · exact absurd ((h3 f hfe).symm.trans hf).symm hs, fun h => ⟨e, h⟩⟩
    have h5 := hY X hX
    rw [Orth, h4 1 (by decide), h4 (-1) (by decide)] at h5
    exact aux _ (mul_ne_zero h1 he) h5
where
  aux : ∀ a : SignType, a ≠ 0 → ¬(a = 1 ↔ a = -1) := by decide

/-- **The circuits of the underlying matroid are the supports of the signed circuits.** -/
theorem isCircuit_toMatroid_iff :
    M.toMatroid.IsCircuit A ↔ ∃ C ∈ M.circuits, (zeros C)ᶜ = A := by
  have h1 : ∀ {C B}, C ∈ M.circuits → M.toMatroid.Dep B → B ⊆ (zeros C)ᶜ → B = (zeros C)ᶜ := by
    intro C B hC hB hBC
    obtain ⟨Y, hY, hY0, hYB⟩ := dep_toMatroid_iff.mp hB
    refine hBC.antisymm fun e he => ?_
    by_contra h
    rw [← cocircuits_dual] at hC
    rcases eq_or_eq_neg_of_mem_cocircuits hC hY hY0
      (fun f hf => hYB f fun h => hBC h hf) with h2 | h2
    · exact he (h2 ▸ hYB e h)
    · exact he (by have := hYB e h; rw [h2] at this; simpa using this)
  constructor
  · intro hA
    obtain ⟨Y, hY, hY0, hYA⟩ := dep_toMatroid_iff.mp hA.dep
    obtain ⟨e, he⟩ : ∃ e, Y e ≠ 0 := by
      by_contra! h
      exact hY0 (funext h)
    obtain ⟨C, hC, h2, h3⟩ := exists_cocircuit_conforms (M := M.dual) hY he
    refine ⟨C, hC, hA.eq_of_dep_subset (dep_toMatroid_iff.mpr ⟨C, hC.1, hC.2.1, fun e he => ?_⟩)
      fun f hf => ?_⟩
    · exact not_not.mp he
    · by_contra h
      exact hf (h2.zeros_subset (hYA f h))
  · rintro ⟨C, hC, rfl⟩
    rw [Matroid.isCircuit_iff]
    exact ⟨dep_toMatroid_iff.mpr ⟨C, hC.1, hC.2.1, fun e he => not_not.mp he⟩,
      fun B hB hBC => h1 hC hB hBC⟩

/-- **The underlying matroid of the dual oriented matroid is the dual matroid.** -/
theorem toMatroid_dual (M : OrientedMatroid E) : M.dual.toMatroid = M.toMatroid✶ := by
  refine Matroid.ext_indep rfl fun I _ => ?_
  rw [← not_iff_not, Matroid.not_indep_iff, dep_toMatroid_iff, vectors_dual,
    ← Matroid.coindep_def, Matroid.coindep_iff_compl_spanning, Matroid.spanning_iff_closure_eq,
    ground_toMatroid, ← Set.compl_eq_univ_sdiff]
  obtain ⟨X, hX, h1⟩ := M.exists_zeros_eq_closure Iᶜ
  constructor
  · rintro ⟨Y, hY, hY0, hYI⟩ h
    exact hY0 (funext fun e => mem_closure_toMatroid.mp (h ▸ Set.mem_univ e) Y hY hYI)
  · refine fun h => ⟨X, hX, fun h0 => h (by rw [← h1, h0, zeros_zero]), fun e he => ?_⟩
    have : e ∈ zeros X := h1 ▸ M.toMatroid.subset_closure Iᶜ (Set.subset_univ _) he
    exact this

/-! ### Rank -/

/-- The rank of an oriented matroid. -/
noncomputable def rank (M : OrientedMatroid E) : ℕ := M.toMatroid.eRank.toNat

theorem coe_rank (M : OrientedMatroid E) : (M.rank : ℕ∞) = M.toMatroid.eRank :=
  ENat.natCast_toNat (Matroid.eRank_ne_top_iff _ |>.mpr inferInstance)

/-- The rank of a set in the underlying matroid, as a natural number. -/
noncomputable def rk (M : OrientedMatroid E) (A : Set E) : ℕ := (M.toMatroid.eRk A).toNat

theorem coe_rk (M : OrientedMatroid E) (A : Set E) : (M.rk A : ℕ∞) = M.toMatroid.eRk A :=
  ENat.natCast_toNat (Matroid.eRk_ne_top_iff.mpr (Matroid.RankFinite.isRkFinite A))

theorem rk_mono (M : OrientedMatroid E) (h : A ⊆ B) : M.rk A ≤ M.rk B := by
  have := M.toMatroid.eRk_mono h
  rwa [← coe_rk, ← coe_rk, Nat.cast_le] at this

theorem rk_le_rank (M : OrientedMatroid E) (A : Set E) : M.rk A ≤ M.rank := by
  have := M.toMatroid.eRk_le_eRank A
  rwa [← coe_rk, ← coe_rank, Nat.cast_le] at this

@[simp]
theorem rk_univ (M : OrientedMatroid E) : M.rk Set.univ = M.rank := by
  rw [rk, Matroid.eRk_univ_eq, rank]

theorem rk_closure (M : OrientedMatroid E) (A : Set E) : M.rk (M.toMatroid.closure A) = M.rk A := by
  rw [rk, Matroid.eRk_closure_eq, rk]

/-- An element outside the zero set of a covector raises the rank by one. -/
theorem rk_insert_zeros (hX : X ∈ M.covectors) (he : X e ≠ 0) :
    M.rk (insert e (zeros X)) = M.rk (zeros X) + 1 := by
  have := M.toMatroid.eRk_insert_eq_add_one (e := e) (X := zeros X)
    ⟨Set.mem_univ e, by rwa [closure_zeros hX]⟩
  rw [← coe_rk, ← coe_rk] at this
  exact_mod_cast this

/-- The rank is strictly monotone on the zero sets of the covectors. -/
theorem rk_zeros_lt (hX : X ∈ M.covectors) (h : zeros X ⊂ B) : M.rk (zeros X) < M.rk B := by
  obtain ⟨e, he, heX⟩ := Set.exists_of_ssubset h
  have h1 := rk_insert_zeros hX heX
  have h2 := M.rk_mono (Set.insert_subset he h.subset)
  omega

/-- The rank of `M` minus the rank of the zero set of `X`. For covectors this is the rank in the
poset of covectors. -/
noncomputable def corank (M : OrientedMatroid E) (X : E → SignType) : ℕ := M.rank - M.rk (zeros X)

@[simp]
theorem corank_zero (M : OrientedMatroid E) : M.corank 0 = 0 := by
  rw [corank, zeros_zero, rk_univ, Nat.sub_self]

theorem corank_add_rk (M : OrientedMatroid E) (X : E → SignType) :
    M.corank X + M.rk (zeros X) = M.rank := Nat.sub_add_cancel (M.rk_le_rank _)

theorem corank_congr (h : zeros X = zeros Y) : M.corank X = M.corank Y := by rw [corank, h, corank]

theorem corank_eq_zero_iff (hX : X ∈ M.covectors) : M.corank X = 0 ↔ X = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ M.corank_zero⟩
  by_contra h0
  have h1 := rk_zeros_lt hX (Set.ssubset_univ_iff.mpr fun h => h0 (zeros_eq_univ_iff.mp h))
  have h2 := M.corank_add_rk X
  rw [rk_univ] at h1
  omega

/-- The rank of an oriented matroid and of its dual add to the number of elements. -/
theorem rank_add_rank_dual (M : OrientedMatroid E) : M.rank + M.dual.rank = Nat.card E := by
  have h := M.toMatroid.eRank_add_eRank_dual
  rw [← toMatroid_dual, ← coe_rank, ← coe_rank, ground_toMatroid, Set.encard_univ,
    ENat.card_eq_coe_natCard] at h
  exact_mod_cast h

end Finite

/-! ### Restriction and vector configurations -/

/-- The underlying matroid of a restriction. -/
theorem toMatroid_restrict [Finite E] [Finite F] (M : OrientedMatroid E) (g : F → E) :
    (M.restrict g).toMatroid = M.toMatroid.comap g := by
  refine Matroid.ext_indep rfl fun I _ => ?_
  rw [indep_toMatroid, Matroid.comap_indep_iff, indep_toMatroid]
  constructor
  · intro h
    have hinj : Set.InjOn g I := fun a ha b hb hab => by
      by_contra hne
      obtain ⟨_, ⟨X, -, rfl⟩, h1, h2⟩ := h a ha
      exact h1 (by simpa [hab] using h2 b hb (Ne.symm hne))
    refine ⟨?_, hinj⟩
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨_, ⟨X, hX, rfl⟩, h1, h2⟩ := h a ha
    refine ⟨X, hX, h1, ?_⟩
    rintro _ ⟨b, hb, rfl⟩ hne
    exact h2 b hb fun h => hne (h ▸ rfl)
  · rintro ⟨h, hinj⟩ a ha
    obtain ⟨X, hX, h1, h2⟩ := h (g a) ⟨a, ha, rfl⟩
    exact ⟨_, ⟨X, hX, rfl⟩, h1, fun b hb hne => h2 _ ⟨b, hb, rfl⟩ fun h => hne (hinj hb ha h)⟩

/-- The independent sets of the oriented matroid of a vector configuration are the linearly
independent sets. -/
theorem indep_toMatroid_ofVectors [Finite E] {K V : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [AddCommGroup V] [Module K V] {v : E → V} :
    (ofVectors K v).toMatroid.Indep I ↔ LinearIndepOn K v I := by
  rw [indep_toMatroid, LinearIndepOn, linearIndependent_iff_notMem_span]
  constructor
  · intro h e he
    obtain ⟨X, ⟨φ, hφ⟩, h1, h2⟩ := h e e.2
    have h3 : Submodule.span K ((fun x : I => v x) '' (Set.univ \ {e})) ≤ LinearMap.ker φ := by
      rw [Submodule.span_le]
      rintro _ ⟨f, hf, rfl⟩
      exact sign_eq_zero_iff.mp ((hφ f).trans (h2 f f.2 fun h => hf.2 (Subtype.ext h)))
    exact h1 (by rw [← hφ, LinearMap.mem_ker.mp (h3 he), sign_zero])
  · intro h e he
    obtain ⟨φ, hφ, h1⟩ := Submodule.exists_le_ker_of_notMem (h ⟨e, he⟩)
    refine ⟨fun a => SignType.sign (φ (v a)), ⟨φ, fun _ => rfl⟩, by simpa using hφ,
      fun f hf hfe => ?_⟩
    have h2 : v f ∈ Submodule.span K ((fun x : I => v x) '' (Set.univ \ {⟨e, he⟩})) :=
      Submodule.subset_span ⟨⟨f, hf⟩, ⟨Set.mem_univ _, fun h => hfe (congrArg Subtype.val h)⟩, rfl⟩
    dsimp only
    rw [LinearMap.mem_ker.mp (h1 h2), sign_zero]

end OrientedMatroid

end TopComb
