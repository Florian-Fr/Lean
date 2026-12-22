module

public import NeuralCodes.ColumnBounds
public import NeuralCodes.SupportMap
public import NeuralCodes.UniformRoute
public import NeuralCodes.PadFormula
public import NeuralCodes.Completeness
public import NeuralCodes.Sound
public import NeuralCodes.Collapse

/-!
# A numbered complex on the positions of a binary input

Each gate has a uniform walk, so all its ring vertices fit in the same range
of column indices. The numbering is injective on the support of the complex.
Consequently its image is collapsible exactly for satisfiable padded formulas.
-/

@[expose] public section

namespace NeuralCodes.Cook

open SAT PreAbstractSimplicialComplex Finset

/-- The complex of the padded formula with a uniform boundary length at every gate. -/
def complexAt (w : List Bool) := Routed.network uniformRoute (padFormula w)

/-- Vertices of the complex are public or belong to the center and ring of some gate. -/
theorem bounded_of_mem {w : List Bool} {σ : Finset (Vertex (w.length + 1) (w.length + 1))}
    (hs : σ ∈ complexAt w) {v} (hv : v ∈ σ) : Bounded v := by
  rintro g k rfl
  rcases (Routed.mem_network uniformRoute (padFormula w)).mp hs with ⟨i, h⟩ | ⟨a, h⟩
  · exact (bBall_public hv h).elim
  exact (Routed.gate_index uniformRoute h hv).2

/-- Assign out-of-range labels to column zero. Such labels are absent from every face. -/
noncomputable def colFin (w : List Bool) (v : Vertex (w.length + 1) (w.length + 1)) :
    Fin (span width 2 w) :=
  if h : column v < span width 2 w then ⟨column v, h⟩ else
    ⟨0, Nat.mul_pos (Fintype.card_pos_iff.mpr ⟨Ink.last⟩) (Nat.pow_pos (Nat.succ_pos _))⟩

/-- The complex whose incidence table uses the fixed column layout. -/
noncomputable def tableComplex (w : List Bool) := (complexAt w).map (colFin w)

/-- Four columns, possibly repeated, occur together in some face. -/
def query (w : List Bool) (i j k l : ℕ) : Prop :=
  ∃ σ ∈ complexAt w, ({i, j, k, l} : Finset ℕ) ⊆ σ.image column

variable (w : List Bool)

theorem colFin_val {v : Vertex (w.length + 1) (w.length + 1)} (h : Bounded v) :
    (colFin w v).val = column v := by
  have hl : column v < span width 2 w := column_lt h
  simp only [colFin, dite_eq_left hl]

theorem tableComplex_ne_bot : tableComplex w ≠ ⊥ :=
  map_ne_bot_of_ne_bot (colFin w) (Routed.network_ne_bot uniformRoute (padFormula w))

theorem tableComplex_dim (σ) (hs : σ ∈ tableComplex w) : σ.card ≤ 4 :=
  map_dim_four (colFin w) (fun _ => Routed.network_dim uniformRoute (padFormula w)) σ hs

/-- Relabelling the vertices preserves the collapse criterion. -/
theorem tableComplex_iff :
    PaperCollapsible (tableComplex w) ↔ Satisfiable (padFormula w) := by
  have hinj : Set.InjOn (colFin w) {v | {v} ∈ complexAt w} := by
    intro u hu v hv he
    have h₁ := bounded_of_mem (w := w) hu (mem_singleton_self u)
    have h₂ := bounded_of_mem (w := w) hv (mem_singleton_self v)
    exact column_inj h₁ h₂ ((colFin_val w h₁).symm.trans
      ((congrArg Fin.val he).trans (colFin_val w h₂)))
  rw [proposition_B_2, tableComplex, collapsible_map_of_support _ _ hinj]
  exact ⟨Routed.network_sound uniformRoute, Routed.network_complete uniformRoute⟩

private theorem image_columns {σ : Finset (Vertex (w.length + 1) (w.length + 1))}
    (hs : σ ∈ complexAt w) :
    (σ.image (colFin w)).image Fin.val = σ.image column := by
  rw [image_image]
  exact image_congr fun _ hv => colFin_val w (bounded_of_mem hs hv)

/-- The column query tests membership in the numbered complex. -/
theorem query_iff (a b c d : Fin (span width 2 w)) :
    query w a.val b.val c.val d.val ↔ ({a, b, c, d} : Finset _) ∈ tableComplex w := by
  constructor
  · rintro ⟨σ, hs, hsub⟩
    have ht : σ.image (colFin w) ∈ tableComplex w := mem_map_iff.mpr ⟨σ, hs, rfl⟩
    refine ((tableComplex w).isRelLowerSet_faces ht).2 ?_ (insert_nonempty _ _)
    rw [← image_columns w hs] at hsub
    intro i hi
    have h : i.val ∈ ({a.val, b.val, c.val, d.val} : Finset ℕ) := by
      simpa only [image_insert, image_singleton] using mem_image_of_mem Fin.val hi
    obtain ⟨j, hj, he⟩ := mem_image.mp (hsub h)
    exact Fin.ext he ▸ hj
  intro h
  obtain ⟨σ, hs, he⟩ := mem_map_iff.mp h
  refine ⟨σ, hs, ?_⟩
  rw [← image_columns w hs, he]
  simp only [image_insert, image_singleton, Subset.refl]

end NeuralCodes.Cook
