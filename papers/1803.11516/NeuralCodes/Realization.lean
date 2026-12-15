module

public import NeuralCodes.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Contractible
public import TopComb.Nerve.MappingCylinder

/-!
# Realizations, convex and good-cover codes, local obstructions

A realization of a code `C` on `n` neurons in `ℝ^d` (Definition 2.1(2)) is a stimulus space
`X ⊆ ℝ^d` with sets `U_1, …, U_n ⊆ X` such that `σ ∈ C` exactly when some point of `X` lies in
exactly the sets `U_i`, `i ∈ σ`; this is condition (2.1), `U_σ ∖ ⋃_{j ∉ σ} U_j ≠ ∅`, with
`U_σ = ⋂_{i ∈ σ} U_i` and `U_∅ = X`.

A local obstruction of a realization by open sets (Definition 2.14) is a pair `(σ, τ)` with
`U_σ ⊆ ⋃_{i ∈ τ} U_i`, `τ ≠ ∅` and `Lk_σ(Δ(C)|_{σ ∪ τ})` not contractible; as in the paper's
setting, `σ` is a nonempty set with `U_σ ≠ ∅` and `σ ∩ τ = ∅`. The covering condition depends only
on the code (`NeuralCodes.Realization.inter_subset_iUnion_iff`): every codeword containing `σ`
meets `τ`. A code is locally good if no realization by open sets has a local obstruction.

Every code has a realization by open sets in `ℝ` (`NeuralCodes.exists_open_realization`), so a
code is locally good exactly when it has no local obstruction in the combinatorial sense
(`NeuralCodes.Code.locallyGood_iff`).

## Main definitions

* `NeuralCodes.Realization`: Definition 2.1(2).
* `NeuralCodes.Code.IsConvex`, `NeuralCodes.Code.IsGoodCover`: Definition 2.3(1), (2).
* `NeuralCodes.Realization.LocalObstruction`, `NeuralCodes.Code.LocallyGood`: Definition 2.14.
* `NeuralCodes.Code.IsLocalObstruction`: local obstructions in terms of the code.
-/

@[expose] public section

open Set PreAbstractSimplicialComplex

namespace NeuralCodes

/-- Euclidean space `ℝ^d`. -/
abbrev E (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- **Definition 2.1(2).** A realization of the code `C` in `ℝ^d`: a stimulus space `X` and sets
`U i ⊆ X` such that the codewords are exactly the sets `{i | x ∈ U i}` of the points `x ∈ X`. -/
structure Realization {n : ℕ} (C : Code n) (d : ℕ) where
  /-- The stimulus space. -/
  X : Set (E d)
  /-- The receptive fields. -/
  U : Fin n → Set (E d)
  subset : ∀ i, U i ⊆ X
  code : ∀ σ : Finset (Fin n), σ ∈ C ↔ ∃ x ∈ X, {i | x ∈ U i} = (σ : Set (Fin n))

namespace Realization

variable {n d : ℕ} {C : Code n} (R : Realization C d)

/-- `U_σ = ⋂_{i ∈ σ} U_i`, with `U_∅ = X`. -/
def inter (σ : Finset (Fin n)) : Set (E d) :=
  R.X ∩ ⋂ i ∈ σ, R.U i

open Classical in
/-- The codeword of a point: the neurons whose receptive field contains it. -/
noncomputable def codeAt (x : E d) : Finset (Fin n) :=
  Finset.univ.filter fun i => x ∈ R.U i

theorem mem_codeAt {x : E d} {i : Fin n} : i ∈ R.codeAt x ↔ x ∈ R.U i := by
  classical
  simp [codeAt]

theorem coe_codeAt (x : E d) : (R.codeAt x : Set (Fin n)) = {i | x ∈ R.U i} := by
  ext i
  simp [R.mem_codeAt]

theorem codeAt_mem {x : E d} (hx : x ∈ R.X) : R.codeAt x ∈ C :=
  (R.code _).mpr ⟨x, hx, (R.coe_codeAt x).symm⟩

theorem exists_codeAt_eq {c : Finset (Fin n)} (hc : c ∈ C) : ∃ x ∈ R.X, R.codeAt x = c := by
  obtain ⟨x, hx, hxc⟩ := (R.code c).mp hc
  exact ⟨x, hx, Finset.coe_injective (by rw [R.coe_codeAt, hxc])⟩

theorem mem_inter {σ : Finset (Fin n)} {x : E d} :
    x ∈ R.inter σ ↔ x ∈ R.X ∧ σ ⊆ R.codeAt x := by
  simp only [inter, mem_inter_iff, mem_iInter₂]
  exact and_congr_right fun _ => ⟨fun h i hi => R.mem_codeAt.mpr (h i hi),
    fun h i hi => R.mem_codeAt.mp (h hi)⟩

/-- For nonempty `σ`, `U_σ ≠ ∅` exactly when `σ` is a face of `Δ(C)`. -/
theorem inter_nonempty_iff {σ : Finset (Fin n)} (hσ : σ.Nonempty) :
    (R.inter σ).Nonempty ↔ σ ∈ C.complex := by
  rw [Code.mem_complex]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨hxX, hsub⟩ := R.mem_inter.mp hx
    exact ⟨hσ, R.codeAt x, R.codeAt_mem hxX, hsub⟩
  · rintro ⟨-, c, hc, hσc⟩
    obtain ⟨x, hxX, rfl⟩ := R.exists_codeAt_eq hc
    exact ⟨x, R.mem_inter.mpr ⟨hxX, hσc⟩⟩

/-- `U_σ ⊆ ⋃_{i ∈ τ} U_i` exactly when every codeword containing `σ` meets `τ`. -/
theorem inter_subset_iUnion_iff {σ τ : Finset (Fin n)} :
    R.inter σ ⊆ ⋃ i ∈ τ, R.U i ↔ ∀ c ∈ C, σ ⊆ c → ¬ Disjoint c τ := by
  constructor
  · intro h c hc hσc hdisj
    obtain ⟨x, hxX, rfl⟩ := R.exists_codeAt_eq hc
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (h (R.mem_inter.mpr ⟨hxX, hσc⟩))
    exact Finset.disjoint_left.mp hdisj (R.mem_codeAt.mpr hxi) hi
  · intro h x hx
    obtain ⟨hxX, hsub⟩ := R.mem_inter.mp hx
    obtain ⟨i, hi1, hi2⟩ := Finset.not_disjoint_iff.mp (h _ (R.codeAt_mem hxX) hsub)
    exact mem_iUnion₂.mpr ⟨i, hi2, R.mem_codeAt.mp hi1⟩

/-- **Definition 2.14.** A local obstruction of a realization: nonempty `σ` with `U_σ ≠ ∅`,
nonempty `τ` disjoint from `σ`, `U_σ ⊆ ⋃_{i ∈ τ} U_i`, and `Lk_σ(Δ(C)|_{σ ∪ τ})` not
contractible. -/
def LocalObstruction (σ τ : Finset (Fin n)) : Prop :=
  σ.Nonempty ∧ (R.inter σ).Nonempty ∧ τ.Nonempty ∧ Disjoint σ τ ∧
    R.inter σ ⊆ ⋃ i ∈ τ, R.U i ∧
      ¬ IsContractible (link (TopComb.Nerve.fullSub C.complex ↑(σ ∪ τ)) σ)

end Realization

/-- A local obstruction in terms of the code: `σ ∈ Δ(C)`, `τ` nonempty and disjoint from `σ`,
every codeword containing `σ` meets `τ`, and `Lk_σ(Δ(C)|_{σ ∪ τ})` is not contractible. -/
def Code.IsLocalObstruction {n : ℕ} (C : Code n) (σ τ : Finset (Fin n)) : Prop :=
  σ ∈ C.complex ∧ τ.Nonempty ∧ Disjoint σ τ ∧ (∀ c ∈ C, σ ⊆ c → ¬ Disjoint c τ) ∧
    ¬ IsContractible (link (TopComb.Nerve.fullSub C.complex ↑(σ ∪ τ)) σ)

/-- The local obstructions of any realization are those of the code. -/
theorem Realization.localObstruction_iff {n d : ℕ} {C : Code n} (R : Realization C d)
    {σ τ : Finset (Fin n)} : R.LocalObstruction σ τ ↔ C.IsLocalObstruction σ τ := by
  constructor
  · rintro ⟨hσ, hne, hτ, hdisj, hsub, hc⟩
    exact ⟨(R.inter_nonempty_iff hσ).mp hne, hτ, hdisj, R.inter_subset_iUnion_iff.mp hsub, hc⟩
  · rintro ⟨hσ, hτ, hdisj, hsub, hc⟩
    have hσne := (Code.mem_complex.mp hσ).1
    exact ⟨hσne, (R.inter_nonempty_iff hσne).mpr hσ, hτ, hdisj,
      R.inter_subset_iUnion_iff.mpr hsub, hc⟩

/-- **Definition 2.14.** A code is locally good if no realization by open sets has a local
obstruction. -/
def Code.LocallyGood {n : ℕ} (C : Code n) : Prop :=
  ∀ (d : ℕ) (R : Realization C d), (∀ i, IsOpen (R.U i)) → ∀ σ τ, ¬ R.LocalObstruction σ τ

/-- **Definition 2.3(1).** A code is convex if it has a realization by convex open sets. -/
def Code.IsConvex {n : ℕ} (C : Code n) : Prop :=
  ∃ (d : ℕ) (R : Realization C d), ∀ i, IsOpen (R.U i) ∧ Convex ℝ (R.U i)

/-- **Definition 2.3(2).** A code is a good-cover code if it has a realization by open sets whose
nonempty intersections are contractible. -/
def Code.IsGoodCover {n : ℕ} (C : Code n) : Prop :=
  ∃ (d : ℕ) (R : Realization C d), (∀ i, IsOpen (R.U i)) ∧
    ∀ σ : Finset (Fin n), σ.Nonempty → (⋂ i ∈ σ, R.U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ σ, R.U i)

/-- Convex codes are good-cover codes: nonempty intersections of convex sets are convex, hence
contractible. -/
theorem Code.IsConvex.isGoodCover {n : ℕ} {C : Code n} (h : C.IsConvex) : C.IsGoodCover := by
  obtain ⟨d, R, hR⟩ := h
  refine ⟨d, R, fun i => (hR i).1, fun σ _ hne => ?_⟩
  exact (convex_iInter₂ fun i _ => (hR i).2).contractibleSpace hne

/-! ### A realization by open sets in `ℝ` -/

section OpenRealization

variable {n : ℕ} (C : Code n)

/-- The index of a set of neurons, used to place it at an integer. -/
noncomputable def setIndex (c : Finset (Fin n)) : ℕ :=
  (Fintype.equivFin (Finset (Fin n)) c : ℕ)

/-- The open interval of radius `1/3` around the integer of `c`, in `ℝ = ℝ^1`. -/
noncomputable def interval (c : Finset (Fin n)) : Set (E 1) :=
  (fun x : E 1 => x 0) ⁻¹' Ioo ((setIndex c : ℝ) - 1 / 3) ((setIndex c : ℝ) + 1 / 3)

theorem isOpen_interval (c : Finset (Fin n)) : IsOpen (interval c) :=
  isOpen_Ioo.preimage (by fun_prop)

theorem eq_of_mem_interval {c c' : Finset (Fin n)} {x : E 1} (h : x ∈ interval c)
    (h' : x ∈ interval c') : c = c' := by
  simp only [interval, mem_preimage, mem_Ioo] at h h'
  have h1 : (setIndex c : ℝ) < (setIndex c' : ℝ) + 1 := by linarith
  have h2 : (setIndex c' : ℝ) < (setIndex c : ℝ) + 1 := by linarith
  have h1' : setIndex c < setIndex c' + 1 := by exact_mod_cast h1
  have h2' : setIndex c' < setIndex c + 1 := by exact_mod_cast h2
  have : setIndex c = setIndex c' := by omega
  exact (Fintype.equivFin _).injective (Fin.ext this)

theorem center_mem_interval (c : Finset (Fin n)) :
    EuclideanSpace.single (0 : Fin 1) (setIndex c : ℝ) ∈ interval c := by
  have h : (EuclideanSpace.single (0 : Fin 1) (setIndex c : ℝ)) 0 = setIndex c := by simp
  simp only [interval, mem_preimage, mem_Ioo, h]
  constructor <;> linarith

/-- A realization of `C` by open sets in `ℝ`: the codeword `c` is placed on an open interval
around an integer of its own, and `U_i` is the union of the intervals of the codewords containing
`i`. -/
noncomputable def openRealization : Realization C 1 where
  X := ⋃ c ∈ C, interval c
  U i := ⋃ c ∈ C, ⋃ (_ : i ∈ c), interval c
  subset i := iUnion₂_mono fun c _ => iUnion_subset fun _ => subset_rfl
  code σ := by
    have key : ∀ c ∈ C, ∀ x ∈ interval c, {i | x ∈ ⋃ c ∈ C, ⋃ (_ : i ∈ c), interval c} =
        (c : Set (Fin n)) := by
      intro c hc x hx
      ext i
      simp only [mem_ofPred_eq, mem_iUnion, exists_prop, Finset.mem_coe]
      constructor
      · rintro ⟨c', -, hic', hxc'⟩
        rwa [eq_of_mem_interval hx hxc']
      · exact fun hi => ⟨c, hc, hi, hx⟩
    constructor
    · intro hσ
      exact ⟨_, mem_iUnion₂.mpr ⟨σ, hσ, center_mem_interval σ⟩,
        key σ hσ _ (center_mem_interval σ)⟩
    · rintro ⟨x, hx, hxσ⟩
      obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp hx
      rw [key c hc x hxc] at hxσ
      rwa [← Finset.coe_injective hxσ]

theorem isOpen_openRealization (i : Fin n) : IsOpen ((openRealization C).U i) :=
  isOpen_biUnion fun c _ => isOpen_iUnion fun _ => isOpen_interval c

/-- Every code has a realization by open sets (in `ℝ`). -/
theorem exists_open_realization : ∃ R : Realization C 1, ∀ i, IsOpen (R.U i) :=
  ⟨openRealization C, isOpen_openRealization C⟩

end OpenRealization

/-- A code has a local obstruction exactly when some realization by open sets does, and then
every realization does. -/
theorem Code.locallyGood_iff {n : ℕ} (C : Code n) :
    C.LocallyGood ↔ ∀ σ τ, ¬ C.IsLocalObstruction σ τ := by
  constructor
  · intro h σ τ hob
    exact h 1 (openRealization C) (isOpen_openRealization C) σ τ
      ((openRealization C).localObstruction_iff.mpr hob)
  · intro h d R _ σ τ hob
    exact h σ τ (R.localObstruction_iff.mp hob)

end NeuralCodes
