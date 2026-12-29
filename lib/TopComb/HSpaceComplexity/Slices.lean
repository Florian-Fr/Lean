module

public import PaperLib.Topology.Homotopy.SectionalCategory

@[expose] public section

/-!
# Sectional category on a slice

A local homotopy section of a map out of a product can be deformed into
a section of its restriction to a slice wherever the other component
can be moved to the basepoint. Refining each open set in this fashion
gives the product bound.
-/

noncomputable section

universe u v

namespace TopComb.HSpaceComplexity

open Set Topology ContinuousMap TauCeti
open scoped unitInterval ENat

open TopologicalSpace

variable {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
  {p : C(X × A, B)} {q : C(X, B)} {a : A} {U : Set B} {k l : ℕ}

/-- Category measured using contractions to the given point. -/
def basedCategory (a : A) : ℕ∞ := sectionalCategory (const Unit a)

/-- For path-connected spaces, the choice of contraction point is immaterial. -/
theorem basedCategory_eq [PathConnectedSpace A] (a : A) :
    basedCategory a = normalizedLSCategory A :=
  sectionalCategory_eq_normalizedLSCategory (const Unit a)

/-- Refine one open set of a sectional cover. -/
lemma refine_slice (slice : (p.comp ((ContinuousMap.id X).prodMk (const X a))).Homotopic q)
    (d : SectionalCover (const Unit a) univ l) (op : IsOpen U)
    (localSec : p.HasHomotopySectionOn U) :
    Nonempty (SectionalCover q U l) := by
  obtain ⟨s, h⟩ := localSec
  let g := ContinuousMap.snd.comp s
  let W (j) := g ⁻¹' (d.opens j : Set A)
  let V (j) : Opens B := ⟨Subtype.val '' W j,
    op.isOpenMap_subtype_val _ ((d.opens j).isOpen.preimage g.continuous)⟩
  refine ⟨⟨V, ?_, ?_⟩⟩
  · intro b m
    let z : U := ⟨b, m⟩
    obtain ⟨j, u⟩ := mem_iUnion.mp (d.subset_iUnion (mem_univ (g z)))
    exact mem_iUnion.mpr ⟨j, z, u, rfl⟩
  intro j
  have vu : (V j : Set B) ⊆ U := by rintro _ ⟨z, _, rfl⟩; exact z.2
  let r := ContinuousMap.inclusion vu
  have mem (z : V j) : g (r z) ∈ d.opens j := by
    rcases z with ⟨_, ⟨x, m, rfl⟩⟩
    exact m
  let b : C(V j, d.opens j) := ⟨fun z => ⟨_, mem z⟩, by fun_prop⟩
  let f := ContinuousMap.fst.comp (s.comp r)
  obtain ⟨_, contr⟩ := d.hasHomotopySection j
  have c : (const (V j) a).Homotopic (g.comp r) := contr.comp (Homotopic.refl b)
  have mid : (p.comp (f.prodMk (const (V j) a))).Homotopic (p.comp (s.comp r)) :=
    (Homotopic.refl p).comp ((Homotopic.refl f).prodMk c)
  exact ⟨f, (slice.symm.comp (Homotopic.refl f)).trans
    (mid.trans (h.comp (Homotopic.refl r)))⟩

/-- Assemble the refinements of all sets in a sectional cover. -/
lemma refine_cover (slice : (p.comp ((ContinuousMap.id X).prodMk (const X a))).Homotopic q)
    (c : SectionalCover p univ k) (d : SectionalCover (const Unit a) univ l) :
    Nonempty (SectionalCover q univ (k * l)) := by
  let w (i : Fin k) := (refine_slice slice d (c.opens i).isOpen
    (c.hasHomotopySection i)).some
  let e : Fin k × Fin l ≃ Fin (k * l) := finProdFinEquiv
  refine ⟨⟨fun j => (w (e.symm j).1).opens (e.symm j).2, ?_,
    fun j => (w (e.symm j).1).hasHomotopySection (e.symm j).2⟩⟩
  intro b m
  obtain ⟨i, u⟩ := mem_iUnion.mp (c.subset_iUnion m)
  obtain ⟨j, v⟩ := mem_iUnion.mp ((w i).subset_iUnion u)
  exact mem_iUnion.mpr ⟨e (i, j), by rw [e.symm_apply_apply]; exact v⟩

/-- The sectional category bound for a slice, including infinite values. -/
theorem slice_bound (slice : (p.comp ((ContinuousMap.id X).prodMk (const X a))).Homotopic q) :
    sectionalCategory q ≤ (sectionalCategory p + 1) * (basedCategory a + 1) - 1 := by
  cases isEmpty_or_nonempty B with
  | inl => simp
  | inr =>
    have : Nonempty A := ⟨a⟩
    rw [basedCategory, sectionalCategory_def q]
    apply tsub_le_tsub_right
    cases hp : sectionalCategory p + 1 with
    | top => rw [ENat.top_mul (by simp)]; exact le_top
    | coe k =>
      cases ha : sectionalCategory (const Unit a) + 1 with
      | top => rw [ENat.mul_top (by rw [← hp]; simp)]; exact le_top
      | coe l =>
        rw [← sectionalCategoryCount_univ_eq_sectionalCategory_add_one] at hp ha
        obtain ⟨c⟩ := nonempty_sectionalCover_of_sectionalCategoryCount_eq hp
        obtain ⟨d⟩ := nonempty_sectionalCover_of_sectionalCategoryCount_eq ha
        rw [← Nat.cast_mul]
        exact nonempty_sectionalCover_iff.mp (refine_cover slice c d)

end TopComb.HSpaceComplexity
