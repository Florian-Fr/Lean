module

public import TopComb.CupAlgorithms.Flags
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Multiset.Sort

/-!
# Product cochains and their barcodes

The algorithms in §§3–6 of arXiv:2212.01633 take products of cocycles, restrict
their linear span and test independence modulo coboundaries. Here both restrictions
and inclusions are encoded by increasing flags in a fixed column space. Ordered
column reduction produces one simultaneous basis for the product and boundary
flags. The surviving columns are an interval decomposition, with representatives.
-/

@[expose] public section

noncomputable section

open Finsupp Set Submodule
open TopComb.RelativePersistence TopComb.PersistenceModules

namespace TopComb.CupAlgorithms

variable {K ι τ : Type*} [Field K] [LinearOrder τ]

/-- A filtered cochain calculation with simplices indexed by `ι`. For the
contravariant convention use the order dual of the filtration indices as `τ`. -/
structure Data (K ι τ : Type*) [Field K] [LinearOrder τ] where
  /-- Filtered cochain pair. -/
  complex : Pair K ι τ
  /-- Cohomological degree of each coordinate. -/
  degree : ι → ℕ
  /-- Bilinear product on the coordinate space. -/
  cup : (ι →₀ K) →ₗ[K] (ι →₀ K) →ₗ[K] (ι →₀ K)

/-- Partitions are read in nondecreasing order, with one slot per part. -/
def parts {q : ℕ} (P : Nat.Partition q) := P.parts.sort (· ≤ ·)

namespace Data

variable (X : Data K ι τ)

/-- Degree zero in the list of requests denotes an unrestricted positive degree.
A positive request selects exactly that degree. -/
def mask (p : ℕ) : Set ι := {i | 0 < X.degree i ∧ (p = 0 ∨ X.degree i = p)}

/-- Cocycle factors in the selected degrees. -/
def factors (p : ℕ) (t : τ) := X.complex.cycles t ⊓ supported K K (X.mask p)

/-- All products of the requested degrees before taking their linear span.
There are no products of length zero in the positive-degree calculation. -/
def pure : List ℕ → τ → Set (ι →₀ K)
  | [], _ => ∅
  | [p], t => ↑(X.factors p t)
  | p :: q :: L, t =>
      Set.image2 (fun a b => X.cup a b) (X.factors p t) (pure (q :: L) t)

/-- Span of product cochains. -/
def products (L : List ℕ) (t : τ) := span K (X.pure L t)

theorem products_singleton (p : ℕ) (t : τ) : X.products [p] t = X.factors p t := by
  rw [products, pure, span_eq]

theorem products_cons (p q : ℕ) (L : List ℕ) (t : τ) :
    X.products (p :: q :: L) t = map₂ X.cup (X.factors p t) (X.products (q :: L) t) := by
  unfold products
  rw [pure, ← map₂_span_span, span_eq]

theorem products_mono (L : List ℕ) : Monotone (X.products L) := by
  intro s t h
  have hs (p) : X.factors p s ≤ X.factors p t :=
    inf_le_inf (X.complex.cycles_mono (WithTop.coe_le_coe.mpr h)) le_rfl
  induction L with
  | nil => simp [products, pure]
  | cons p L ih =>
    cases L with
    | nil =>
      rw [products_singleton, products_singleton]
      exact hs p
    | cons q L =>
      rw [products_cons, products_cons]
      exact map₂_le_map₂ (hs p) ih

/-- The image of the span of products modulo coboundaries, as a filtered quotient. -/
def image (L : List ℕ) : FilteredQuotient K (ι →₀ K) τ where
  Z t := X.products L t ⊔ X.complex.boundaries t
  B t := X.complex.boundaries t
  monoZ := fun _ _ h => sup_le_sup (X.products_mono L h)
    (X.complex.boundaries_mono (WithTop.coe_le_coe.mpr h))
  monoB := fun _ _ h => X.complex.boundaries_mono (WithTop.coe_le_coe.mpr h)
  le _ := le_sup_right

variable [Finite ι]

/-- First reduction, on the coboundary matrix. -/
def first : FirstStage X.complex := (exists_firstStage X.complex).choose

/-- The two flags read from the first reduction. -/
def cocycles : Flag K ι τ := ⟨X.first.U.S, X.first.birth⟩

/-- The column basis of the coboundary flag. -/
def coboundaries : Flag K ι τ := ⟨X.first.U.T, X.first.death⟩

theorem factors_eq (p : ℕ) (t : τ) :
    (X.cocycles.cut (X.mask p)).space t = X.factors p t := by
  rw [Flag.cut_space, factors, X.first.cycles_eq]
  rfl

/-- The one-factor calculation in coboundary coordinates. -/
def start (p : ℕ) : Flag K ι τ :=
  let A := X.cocycles.cut (X.mask p)
  X.coboundaries.reduce A.col A.time

/-- Extend a table for a suffix by one more cup factor. -/
def extend (p : ℕ) (A : Flag K ι τ) : Flag K ι τ :=
  (X.cocycles.cut (X.mask p)).multiply X.coboundaries X.cup A

/-- Compute a table of at most one column per simplex for each suffix. -/
def compute : List ℕ → Flag K ι τ
  | [] => ⟨X.coboundaries.basis, fun _ => ⊤⟩
  | [p] => X.start p
  | p :: q :: L => X.extend p (compute (q :: L))

theorem compute_space (L : List ℕ) (t : τ) :
    (X.compute L).space t = X.products L t := by
  induction L with
  | nil => simp [compute, Flag.space, columns, products, pure]
  | cons p L ih =>
    cases L with
    | nil =>
      rw [compute, start, Flag.reduce_space, ← Flag.span_eq, factors_eq, products_singleton]
    | cons q L =>
      rw [compute, extend, Flag.multiply_space, ih, factors_eq, products_cons]

theorem aligned (L : List ℕ) : (X.compute L).Aligned X.coboundaries := by
  match L with
  | [] => exact fun _ => rfl
  | [p] => exact X.coboundaries.aligned_reduce _ _
  | p :: q :: L => exact Flag.aligned_multiply _ _ _ _

/-- Birth in the sum of the product span and the coboundaries. -/
def birth (L : List ℕ) (i : ι) := min ((X.compute L).time i) (X.coboundaries.time i)

/-- Endpoint in the coboundary flag. -/
def death (i : ι) := X.coboundaries.time i

/-- One copy of a bar for each row with strictly ordered endpoints. -/
abbrev Bars (L : List ℕ) := Bar (X.birth L) X.death

/-- Read off the barcode, with multiplicities. -/
def barcode (L : List ℕ) : X.Bars L → Set τ := interval

/-- The stored representative of a bar. -/
def representative (L : List ℕ) (a : X.Bars L) := (X.compute L).col a.val

theorem adapted (L : List ℕ) :
    (X.image L).Adapted (X.compute L).basis (X.birth L) X.death := by
  have hb (t : τ) : X.complex.boundaries t =
      columns (X.compute L).basis {i | X.death i ≤ t} :=
    (X.first.boundaries_eq t).trans (X.aligned L t).symm
  refine ⟨fun t => ?_, hb⟩
  change X.products L t ⊔ X.complex.boundaries t = _
  have he : {i | X.birth L i ≤ t} =
      {i | (X.compute L).time i ≤ t} ∪ {i | X.death i ≤ t} := by
    ext i
    simp [birth, death, min_le_iff]
  rw [he, ← X.compute_space L t, hb, Flag.space, columns, columns, columns, supported_union,
    Submodule.map_sup]

/-- Theorems 14 and 33 and §5.1 of arXiv:2212.01633. The computed intervals
decompose the entire persistence module, including its structure maps. -/
def decomposition (L : List ℕ) :
    IntervalDecomposition (X.image L).persistence (X.barcode L) :=
  (X.adapted L).decomposition

theorem representative_mem (L : List ℕ) (a : X.Bars L) (t : τ) (ht : t ∈ X.barcode L a) :
    X.representative L a ∈ X.products L t := by
  rw [← X.compute_space, Flag.space, representative, Flag.col, mem_columns]
  have h₁ : X.birth L a.val ≤ t := ht.1
  exact (min_le_iff.mp h₁).resolve_right ht.2.not_ge

/-- Each vector of the interval basis is the class of the recorded cochain. -/
theorem decomposition_basis (L : List ℕ) (a : X.Bars L) (t : τ) (ht : t ∈ X.barcode L a) :
    (X.decomposition L).basis t ⟨a, ht⟩ =
      (X.image L).classOf t (X.representative L a) (by
        have h : X.products L t ≤ (X.image L).Z t := le_sup_left
        exact h (X.representative_mem L a t ht)) :=
  (X.adapted L).basis_apply t a ht

/-- Theorem 14 of arXiv:2212.01633, the persistent cup module. -/
theorem cup_barcode : Nonempty
    (IntervalDecomposition (X.image [0, 0]).persistence (X.barcode [0, 0])) :=
  ⟨X.decomposition _⟩

/-- Theorem 33 of arXiv:2212.01633, all orders of the positive-degree cup product. -/
theorem order_barcode (k : ℕ) : Nonempty (IntervalDecomposition
    (X.image (List.replicate k 0)).persistence (X.barcode (List.replicate k 0))) :=
  ⟨X.decomposition _⟩

/-- Section 5.1 of arXiv:2212.01633, with one independent factor per part. -/
theorem partition_barcode {q : ℕ} (P : Nat.Partition q) : Nonempty (IntervalDecomposition
    (X.image (parts P)).persistence (X.barcode (parts P))) :=
  ⟨X.decomposition _⟩

end Data

end TopComb.CupAlgorithms
