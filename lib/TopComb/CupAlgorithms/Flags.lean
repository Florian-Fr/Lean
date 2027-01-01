module

public import TopComb.RelativePersistence.FirstStage
public import Mathlib.Algebra.Module.Submodule.Bilinear

/-!
# Filtered column spaces for cup products

The coordinate vector of a cochain is a column on the final simplex set. A flag
consists of an invertible matrix and one entry time per column. The restrictions
to a set of degrees and the spans of products are computed by ordered column
reduction. Keeping the entire flag, including classes that vanish modulo
coboundaries, permits its reuse in the computation of longer products.
-/

@[expose] public section

noncomputable section

open Set Finsupp Submodule
open scoped Classical
open TopComb.RelativePersistence

namespace TopComb.CupAlgorithms

variable {K ι κ τ : Type*} [Field K] [LinearOrder τ]

/-- A column basis with entry times. An entry at `⊤` is never used. -/
structure Flag (K ι τ : Type*) [Field K] [LinearOrder τ] where
  /-- Basis adapted to the filtration. -/
  basis : (ι →₀ K) ≃ₗ[K] (ι →₀ K)
  /-- Filtration parameter for each basis element. -/
  time : ι → WithTop τ

namespace Flag

variable (A B : Flag K ι τ)

/-- Column span up to the given time. -/
def space (t : τ) := columns A.basis {i | A.time i ≤ t}

theorem mono : Monotone A.space :=
  fun _ _ h => map_mono (supported_mono fun _ hi => le_trans hi (WithTop.coe_le_coe.mpr h))

/-- Representatives of columns. -/
def col (i : ι) := A.basis (single i 1)

theorem span_eq (t : τ) : A.space t = span K (A.col '' {i | A.time i ≤ t}) :=
  columns_eq_span _ _

/-- Two flags have a common basis when the first matrix, with the second
time stamps, also gives the second flag. -/
def Aligned : Prop := ∀ t : τ, columns A.basis {i | B.time i ≤ t} = B.space t

variable [Finite ι] [Finite κ]

/-- Ordered reduction of a matrix of cochains in the boundary coordinates. -/
def factor (v : κ → ι →₀ K) (b : κ → WithTop τ) :=
  (exists_umatch (B.basis.symm.toLinearMap ∘ₗ linearCombination K v)
    (enumerate B.time).inj (enumerate b).inj).choose

/-- The pivot in a row determines its time. Unmatched rows receive `⊤`. -/
def reduce (v : κ → ι →₀ K) (b : κ → WithTop τ) : Flag K ι τ :=
  let U := B.factor v b
  ⟨U.T.trans B.basis, fun i => if h : ∃ j, U.pivot i j then b h.choose else ⊤⟩

theorem reduce_space (v : κ → ι →₀ K) (b : κ → WithTop τ) (t : τ) :
    (B.reduce v b).space t = span K (v '' {j | b j ≤ t}) := by
  let U := B.factor v b
  have he : {i | (B.reduce v b).time i ≤ t} = {i | ∃ j ∈ {j | b j ≤ t}, U.pivot i j} := by
    ext i
    change (if h : ∃ j, U.pivot i j then b h.choose else ⊤) ≤ (t : WithTop τ) ↔ _
    split
    next h =>
      refine ⟨fun hl => ⟨h.choose, hl, h.choose_spec⟩, ?_⟩
      rintro ⟨j, hj, hp⟩
      rwa [U.matching.row h.choose_spec hp]
    next h =>
      exact iff_of_false (WithTop.coe_lt_top t).not_ge fun ⟨j, _, hp⟩ => h ⟨j, hp⟩
  have H := (UMatch.compatible B.basis (linearCombination K v) U
    ((enumerate B.time).initial t) ((enumerate b).initial t)).2
  rw [space, he, show (B.reduce v b).basis = U.T.trans B.basis from rfl, ← H,
    supported_eq_span_single, map_span, Set.image_image]
  simp only [linearCombination_single, one_smul]

theorem aligned_reduce (v : κ → ι →₀ K) (b : κ → WithTop τ) : (B.reduce v b).Aligned B :=
  fun t => columns_trans B.basis (B.factor v b).target ((enumerate B.time).initial t)

/-- Projection onto the coordinates excluded by a degree selection. -/
def outside (K : Type*) [Field K] (S : Set ι) : (ι →₀ K) →ₗ[K] (ι →₀ K) where
  toFun := Finsupp.filter (· ∉ S)
  map_add' := by intro x y; ext i; simp [filter_apply]
  map_smul' := by intro a x; ext i; simp [filter_apply]

omit [Finite ι] in
theorem ker_outside (S : Set ι) : LinearMap.ker (outside K S) = supported K K S := by
  ext x
  rw [LinearMap.mem_ker, mem_supported']
  constructor
  · intro h i hi
    have he := DFunLike.congr_fun h i
    simpa [outside, filter_apply, hi] using he
  · intro h
    ext i
    by_cases hi : i ∈ S
    · simp [outside, hi]
    · simp [outside, hi, h i hi]

/-- Reduce the projection of the columns onto the excluded coordinates. -/
def selection (S : Set ι) :=
  (exists_umatch (outside K S ∘ₗ A.basis.toLinearMap)
    (enumerate A.time).inj (enumerate A.time).inj).choose

/-- Keep just the source columns reducing to zero outside the selected degrees. -/
def cut (S : Set ι) : Flag K ι τ :=
  let U := A.selection S
  ⟨U.S.trans A.basis, fun i => if ∀ j, ¬U.pivot j i then A.time i else ⊤⟩

theorem cut_space (S : Set ι) (t : τ) : (A.cut S).space t = A.space t ⊓ supported K K S := by
  let U := A.selection S
  have he : {i | (A.cut S).time i ≤ t} =
      {i | A.time i ≤ t} ∩ {i | ∀ j, ¬U.pivot j i} := by
    ext i
    change (if ∀ j, ¬U.pivot j i then A.time i else ⊤) ≤ (t : WithTop τ) ↔
      A.time i ≤ t ∧ ∀ j, ¬U.pivot j i
    split <;> simp_all
  have hk : columns U.S {i | ∀ j, ¬U.pivot j i} =
      (supported K K S).comap A.basis.toLinearMap := by
    rw [← U.ker_eq, LinearMap.ker_comp, ker_outside]
  rw [space, he, columns, show (A.cut S).basis = U.S.trans A.basis from rfl,
    LinearEquiv.coe_trans, map_comp, supported_inter, map_inf _ U.S.injective,
    U.source.map_supported ((enumerate A.time).initial t), map_inf _ A.basis.injective]
  exact congrArg (A.space t ⊓ ·) (by
    change (columns U.S _).map A.basis.toLinearMap = _
    rw [hk, map_comap_eq_of_surjective A.basis.surjective])

variable (μ : (ι →₀ K) →ₗ[K] (ι →₀ K) →ₗ[K] (ι →₀ K))

/-- One column per pair. Both factors are present at the maximum of the two times. -/
def multiply (R : Flag K ι τ) : Flag K ι τ :=
  B.reduce (fun p : ι × ι => μ (A.col p.1) (R.col p.2))
    (fun p => max (A.time p.1) (R.time p.2))

theorem multiply_space (R : Flag K ι τ) (t : τ) :
    (A.multiply B μ R).space t = map₂ μ (A.space t) (R.space t) := by
  rw [multiply, reduce_space, A.span_eq, R.span_eq, map₂_span_span]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨i, j⟩, h, rfl⟩
    change max (A.time i) (R.time j) ≤ (t : WithTop τ) at h
    obtain ⟨hi, hj⟩ := max_le_iff.mp h
    exact ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨(i, j), (show max (A.time i) (R.time j) ≤ (t : WithTop τ) from max_le hi hj), rfl⟩

theorem aligned_multiply (R : Flag K ι τ) : (A.multiply B μ R).Aligned B :=
  B.aligned_reduce _ _

end Flag

end TopComb.CupAlgorithms
