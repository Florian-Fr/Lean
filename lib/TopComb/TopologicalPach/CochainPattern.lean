module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic

/-! # Dense facet patterns in the support of a coboundary

Orient a colorful simplex by increasing part number. A cochain on its facets is a family
`β i`, where `i` is the omitted part. On a transversal, its coboundary is the alternating sum
of these facet values. If this coboundary has dense support, one fixed vector of facet values
occurs densely and has nonzero alternating sum. Every clique in the partite hypergraph of
facets with these prescribed values belongs to the support.

This is the cochain version of the pattern-selection argument of Bukh and Hubard,
*On a topological version of Pach's overlap theorem*, arXiv:1708.04350. Unlike a primitive defined
geometrically by intersection with a path in the target, an arbitrary cochain primitive works.
-/

@[expose] public section
noncomputable section
namespace TopComb.TopologicalPach

open Finset
open scoped Classical

variable {d n : ℕ} {F : Type*}

/-- The oriented coboundary of a facet cochain evaluated on a transversal. -/
def signedFacetCoboundary [Ring F] (β : Fin (d+1) → (Fin d → Fin n) → F)
    (a : Fin (d+1) → Fin n) : F :=
  ∑ i : Fin (d+1), (-1 : F) ^ (i : ℕ) * β i (Fin.removeNth i a)

/-- The vector of values of a facet cochain on the boundary of a transversal. -/
def facetPattern (β : Fin (d+1) → (Fin d → Fin n) → F)
    (a : Fin (d+1) → Fin n) : Fin (d+1) → F :=
  fun i => β i (Fin.removeNth i a)

/-- Transversals all of whose facets have the prescribed values. -/
def facetPatternFamily (β : Fin (d+1) → (Fin d → Fin n) → F)
    (v : Fin (d+1) → F) : Finset (Fin (d+1) → Fin n) :=
  univ.filter (fun a => facetPattern β a = v)

@[simp] theorem mem_facetPatternFamily
    (β : Fin (d+1) → (Fin d → Fin n) → F) (v : Fin (d+1) → F)
    (a : Fin (d+1) → Fin n) :
    a ∈ facetPatternFamily β v ↔ ∀ i, β i (Fin.removeNth i a) = v i := by
  simp [facetPatternFamily, facetPattern, funext_iff]

/-- The facet pattern relation is the clique relation of a partite hypergraph. -/
theorem facetPatternFamily_clique (β : Fin (d+1) → (Fin d → Fin n) → F)
    (v : Fin (d+1) → F) :
    ∃ E : Fin (d+1) → Finset (Fin d → Fin n),
      ∀ a, a ∈ facetPatternFamily β v ↔ ∀ i, Fin.removeNth i a ∈ E i := by
  refine ⟨fun i => univ.filter (fun b => β i b = v i), ?_⟩
  intro a
  simp

theorem signedFacetCoboundary_eq_of_mem [Ring F]
    {β : Fin (d+1) → (Fin d → Fin n) → F} {v : Fin (d+1) → F}
    {a : Fin (d+1) → Fin n} (ha : a ∈ facetPatternFamily β v) :
    signedFacetCoboundary β a = ∑ i : Fin (d+1), (-1 : F) ^ (i : ℕ) * v i := by
  unfold signedFacetCoboundary
  exact sum_congr rfl (fun i _ => by rw [(mem_facetPatternFamily β v a).1 ha i])

/-- The support of the alternating coboundary, indexed by transversals. -/
def facetSupport [Ring F] (β : Fin (d+1) → (Fin d → Fin n) → F) :
    Finset (Fin (d+1) → Fin n) :=
  univ.filter (fun a => signedFacetCoboundary β a ≠ 0)

@[simp] theorem mem_facetSupport [Ring F] (β : Fin (d+1) → (Fin d → Fin n) → F)
    (a : Fin (d+1) → Fin n) :
    a ∈ facetSupport β ↔ signedFacetCoboundary β a ≠ 0 := by
  simp [facetSupport]

/-- If the support of a coboundary is dense, it contains the clique family of a dense
facet hypergraph. The loss in the density is at most the number of possible facet patterns. -/
theorem exists_dense_facetPattern [Ring F] [Fintype F]
    (β : Fin (d+1) → (Fin d → Fin n) → F) (δ : ℝ)
    (hδ : 0 < δ) [NeZero n]
    (h : δ * (n:ℝ)^(d+1) ≤ #(facetSupport β)) :
    ∃ v : Fin (d+1) → F,
      δ / (Fintype.card F : ℝ)^(d+1) * (n:ℝ)^(d+1) ≤ #(facetPatternFamily β v) ∧
      ∑ i : Fin (d+1), (-1 : F) ^ (i : ℕ) * v i ≠ 0 := by
  classical
  let A : Finset (Fin (d+1) → Fin n) :=
    facetSupport β
  have hA : δ * (n:ℝ)^(d+1) ≤ #A := h
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hF : 0 < (Fintype.card F:ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have hb : 0 < δ / (Fintype.card F : ℝ)^(d+1) * (n:ℝ)^(d+1) := by positivity
  obtain ⟨v, -, hv⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := A) (t := (univ : Finset (Fin (d+1) → F))) (f := facetPattern β)
    (b := δ / (Fintype.card F : ℝ)^(d+1) * (n:ℝ)^(d+1))
    (fun _ _ => mem_univ _) univ_nonempty (by
      rw [nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      calc
        (Fintype.card F : ℝ) ^ (d+1) *
            (δ / (Fintype.card F : ℝ)^(d+1) * (n:ℝ)^(d+1)) =
            δ * (n:ℝ)^(d+1) := by
              rw [← mul_assoc, mul_div_cancel₀ _ (by positivity : (Fintype.card F : ℝ)^(d+1) ≠ 0)]
        _ ≤ #A := hA)
  have hpos : 0 < #(A.filter (fun a => facetPattern β a = v)) := by
    exact_mod_cast hb.trans_le hv
  obtain ⟨a, ha⟩ := card_pos.mp hpos
  have ha' : a ∈ facetPatternFamily β v := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩
  have hne : signedFacetCoboundary β a ≠ 0 := (mem_facetSupport β a).mp (mem_filter.mp ha).1
  refine ⟨v, hv.trans ?_, ?_⟩
  · exact_mod_cast card_le_card (show A.filter (fun a => facetPattern β a = v) ⊆
        facetPatternFamily β v from fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
  · exact (signedFacetCoboundary_eq_of_mem ha') ▸ hne

end TopComb.TopologicalPach
