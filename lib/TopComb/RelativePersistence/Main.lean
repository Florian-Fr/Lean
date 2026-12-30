module

public import TopComb.RelativePersistence.Matrix
public import TopComb.RelativePersistence.SecondStage
public import TopComb.PersistenceModules.Uniqueness

/-!
# Computing persistent relative homology by two U-match factorizations

For a nested pair of filtered chain spaces, the columns of the final product give cycle
representatives. Reading two times from the matchings gives the interval for each column.
The quotient bases realize a decomposition of the persistence module, including its maps.
-/

@[expose] public section

noncomputable section

open Finsupp Set CategoryTheory
open TopComb.PersistenceModules

namespace TopComb.RelativePersistence

variable {K ι τ : Type*} [Field K] [Finite ι] [LinearOrder τ]

namespace Reduction

variable {X : Pair K ι τ} (R : Reduction X)

/-- Algorithm 4 of arXiv:2602.03163. One index for each product column whose birth and
death differ. The time `⊤` as a right endpoint gives an essential bar. -/
def barcode : Bar R.birth R.death → Set τ := interval

/-- The column of `A T̃` that represents a bar. -/
def representative (a : Bar R.birth R.death) : ι →₀ K := R.joint (single a.val 1)

theorem mem_barcode (a : Bar R.birth R.death) (t : τ) :
    t ∈ R.barcode a ↔ R.birth a.val ≤ t ∧ (t : WithTop τ) < R.death a.val := Iff.rfl

theorem barcode_nonempty (a : Bar R.birth R.death) : (R.barcode a).Nonempty :=
  interval_nonempty a

theorem essential (a : Bar R.birth R.death) (h : R.death a.val = ⊤) :
    R.barcode a = {t : τ | R.birth a.val ≤ t} :=
  interval_essential a h

theorem representative_mem {t : τ} (a : Bar R.birth R.death) (ha : t ∈ R.barcode a) :
    R.representative a ∈ X.cycles t :=
  (R.adapted.mem_cycles _).mpr ha.1

/-- Theorem 14 of arXiv:2602.03163. The intervals output by Algorithm 4 decompose the
persistent relative homology module of the input pair. -/
def decomposition : IntervalDecomposition X.quotient.persistence R.barcode :=
  R.adapted.decomposition

/-- Theorem 14 of arXiv:2602.03163, with representatives. At every time in the interval,
the corresponding basis vector is the class of the same product column. -/
theorem decomposition_basis (t : τ) (a : Bar R.birth R.death) (ha : t ∈ R.barcode a) :
    R.decomposition.basis t ⟨a, ha⟩ =
      X.quotient.classOf t (R.representative a) (R.representative_mem a ha) :=
  R.adapted.basis_apply t a ha

/-- The rank of the inclusion-induced map counts the output intervals covering both times. -/
theorem rank {s t : τ} (h : s ≤ t) :
    Module.finrank K (LinearMap.range (structureMap X.quotient.persistence h)) =
      {a | s ∈ R.barcode a ∧ t ∈ R.barcode a}.ncard := by
  let : IsPointwiseFinite X.quotient.persistence :=
    R.decomposition.isPointwiseFinite fun _ ↦ toFinite _
  exact R.decomposition.finrank_range_structureMap h

/-- The output barcode is independent, with multiplicities, of the choices of enumerations
and U-match factors. -/
theorem barcode_equiv (R' : Reduction X) :
    ∃ e : Bar R.birth R.death ≃ Bar R'.birth R'.death,
      ∀ a, R'.barcode (e a) = R.barcode a := by
  obtain ⟨e, he⟩ := R.decomposition.exists_equiv R'.decomposition
  let f (S : Reduction X) :
      Bar S.birth S.death ≃ {a // (S.barcode a).Nonempty} :=
    ⟨fun a ↦ ⟨a, S.barcode_nonempty a⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact ⟨((f R).trans e).trans (f R').symm, fun a ↦ he (f R a)⟩

end Reduction

/-- Algorithm 1 and Theorem 14 of arXiv:2602.03163. Every finite input admits the two
U-matches and the prescribed order on cells outside the final subcomplex. The output
intervals and representatives give an interval decomposition of relative homology. -/
theorem exists_barcode (X : Pair K ι τ) :
    ∃ R : Reduction X,
      (∀ i j, X.G i = ⊤ → X.G j = ⊤ → R.first.rows.pos i ≤ R.first.rows.pos j →
        X.F i ≤ X.F j) ∧
      ∃ d : IntervalDecomposition X.quotient.persistence R.barcode,
        ∀ t a (ha : t ∈ R.barcode a), d.basis t ⟨a, ha⟩ =
          X.quotient.classOf t (R.representative a) (R.representative_mem a ha) := by
  obtain ⟨R, hR⟩ := exists_reduction X
  exact ⟨R, hR, R.decomposition, R.decomposition_basis⟩

end TopComb.RelativePersistence
