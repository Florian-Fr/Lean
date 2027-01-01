module

public import TopComb.CupAlgorithms.Cochains

/-!
# Absolute and relative simplicial cup modules

For the absolute module at a level, a column is a cocycle if its coboundary
vanishes on that level. A boundary is a global coboundary up to a column vanishing
there. For the relative module, take the subcomplex of columns vanishing on the
level and use its cocycles and boundaries.
-/

@[expose] public section

noncomputable section

open Finsupp Submodule
open scoped Classical
open TopComb.RelativePersistence TopComb.PersistenceModules

namespace TopComb.CupAlgorithms.Filtration

variable {V τ : Type*} [LinearOrder V] [LinearOrder τ] [Finite τ] (F : Filtration V τ)

/-- In the absolute calculation use all columns, in the relative calculation
only those vanishing on the given level. -/
def ambient (rel : Bool) (t : τ) : Set F.cells := if rel then (F.level t)ᶜ else Set.univ

/-- In the absolute calculation divide out all columns vanishing on the level. -/
def ignored (rel : Bool) (t : τ) : Set F.cells := if rel then ∅ else (F.level t)ᶜ

/-- The two cochain models on a fixed simplex set. -/
def model (rel : Bool) : Data F₂ F.cells τ where
  degree i := i.val.length - 1
  cup := F.product
  complex := Pair.ofFiltrations F.coboundary F.square (F.ambient rel) (F.ignored rel)
    (by
      intro s t h
      cases rel
      · exact le_rfl
      · exact compl_le_compl (F.decreasing h))
    (by
      intro s t h
      cases rel
      · exact compl_le_compl (F.decreasing h)
      · exact le_rfl)
    (by intro t; cases rel <;> simp [ambient, ignored])
    (by
      intro t
      cases rel
      · simp [ambient]
      · rintro _ ⟨x, hx, rfl⟩
        exact F.coboundary_vanishes hx)
    (by
      intro t
      cases rel
      · rintro _ ⟨x, hx, rfl⟩
        exact F.coboundary_vanishes hx
      · simp [ignored])

theorem model_cycles (rel : Bool) (t : τ) :
    (F.model rel).complex.cycles t =
      supported F₂ F₂ (F.ambient rel t) ⊓
        (supported F₂ F₂ (F.ignored rel t)).comap F.coboundary := by
  unfold model Pair.ofFiltrations Pair.cycles
  dsimp only
  rw [chains_entry, chains_entry]
  · intro s u h
    cases rel
    · exact compl_le_compl (F.decreasing h)
    · exact le_rfl
  · intro s u h
    cases rel
    · exact le_rfl
    · exact compl_le_compl (F.decreasing h)

theorem model_boundaries (rel : Bool) (t : τ) :
    (F.model rel).complex.boundaries t =
      supported F₂ F₂ (F.ignored rel t) ⊔
        (supported F₂ F₂ (F.ambient rel t)).map F.coboundary := by
  unfold model Pair.ofFiltrations Pair.boundaries
  dsimp only
  rw [chains_entry, chains_entry]
  · intro s u h
    cases rel
    · exact le_rfl
    · exact compl_le_compl (F.decreasing h)
  · intro s u h
    cases rel
    · exact compl_le_compl (F.decreasing h)
    · exact le_rfl

theorem absolute_cycles (t : τ) :
    (F.model false).complex.cycles t = (F.vanishing t).comap F.coboundary := by
  simp [model_cycles, ambient, ignored, vanishing]

theorem absolute_boundaries (t : τ) :
    (F.model false).complex.boundaries t = F.vanishing t ⊔ LinearMap.range F.coboundary := by
  simp [model_boundaries, ambient, ignored, vanishing]

theorem relative_cycles (t : τ) :
    (F.model true).complex.cycles t = F.vanishing t ⊓ LinearMap.ker F.coboundary := by
  simp [model_cycles, ambient, ignored, vanishing]

theorem relative_boundaries (t : τ) :
    (F.model true).complex.boundaries t = (F.vanishing t).map F.coboundary := by
  simp [model_boundaries, ambient, ignored, vanishing]

/-- The Alexander–Whitney product preserves the sum of lower degree bounds. -/
theorem graded (rel : Bool) : (F.model rel).Graded := by
  intro p q x y hx hy
  apply (mem_supported' _ _).mpr
  intro i hi
  by_contra h
  obtain ⟨a, b, -, -, ha, hb, hl⟩ := F.split_product x y i h
  have hp : p ≤ a.val.length - 1 := (mem_supported _ _).mp hx (mem_support_iff.mpr ha)
  have hq : q ≤ b.val.length - 1 := (mem_supported _ _).mp hy (mem_support_iff.mpr hb)
  have h₁ : 0 < a.val.length := List.length_pos_iff.mpr (F.nonempty _ a.property)
  have h₂ : 0 < b.val.length := List.length_pos_iff.mpr (F.nonempty _ b.property)
  exact hi (show p + q ≤ i.val.length - 1 by omega)

theorem cup_cycles (rel : Bool) (t : τ) {x y : F.Cochain}
    (hx : x ∈ (F.model rel).complex.cycles t) (hy : y ∈ (F.model rel).complex.cycles t) :
    F.product x y ∈ (F.model rel).complex.cycles t := by
  cases rel
  · rw [absolute_cycles, mem_comap] at hx hy ⊢
    rw [leibniz]
    exact add_mem (F.product_vanishes (Or.inl hx)) (F.product_vanishes (Or.inr hy))
  · rw [relative_cycles, mem_inf, LinearMap.mem_ker] at hx hy ⊢
    exact ⟨F.product_vanishes (Or.inl hx.1), by simp [leibniz, hx.2, hy.2]⟩

theorem cup_boundaries (rel : Bool) (t : τ) {x y : F.Cochain}
    (h : x ∈ (F.model rel).complex.boundaries t ∧ y ∈ (F.model rel).complex.cycles t ∨
      x ∈ (F.model rel).complex.cycles t ∧ y ∈ (F.model rel).complex.boundaries t) :
    F.product x y ∈ (F.model rel).complex.boundaries t := by
  cases rel
  · simp only [absolute_boundaries, absolute_cycles, mem_sup, mem_comap, LinearMap.mem_range] at h
    rw [absolute_boundaries, mem_sup]
    rcases h with ⟨⟨a, ha, _, ⟨b, rfl⟩, rfl⟩, hy⟩ | ⟨hx, ⟨a, ha, _, ⟨b, rfl⟩, rfl⟩⟩
    · refine ⟨F.product a y - F.product b (F.coboundary y),
        sub_mem (F.product_vanishes (Or.inl ha)) (F.product_vanishes (Or.inr hy)),
        _, ⟨F.product b y, rfl⟩, ?_⟩
      rw [leibniz, map_add, LinearMap.add_apply]
      abel
    · refine ⟨F.product x a - F.product (F.coboundary x) b,
        sub_mem (F.product_vanishes (Or.inr ha)) (F.product_vanishes (Or.inl hx)),
        _, ⟨F.product x b, rfl⟩, ?_⟩
      rw [leibniz, map_add]
      abel
  · simp only [relative_cycles, relative_boundaries, mem_inf, LinearMap.mem_ker, mem_map] at h
    rw [relative_boundaries]
    rcases h with ⟨⟨a, ha, rfl⟩, hy, he⟩ | ⟨⟨hx, he⟩, a, ha, rfl⟩
    · exact ⟨_, F.product_vanishes (y := y) (Or.inl ha), by simp [leibniz, he]⟩
    · exact ⟨_, F.product_vanishes (x := x) (Or.inr ha), by simp [leibniz, he]⟩

/-- Classes in the computed image lie in the corresponding cohomology group. -/
theorem image_cycles (rel : Bool) (L : List ℕ) (t : τ) :
    ((F.model rel).image L).Z t ≤ (F.model rel).complex.cycles t := by
  refine sup_le ?_ ((F.model rel).complex.boundaries_le_cycles _)
  induction L with
  | nil => simp [Data.products, Data.pure]
  | cons p L ih =>
    cases L with
    | nil => rw [Data.products_singleton]; exact inf_le_left
    | cons q L =>
      rw [Data.products_cons]
      exact map₂_le.mpr (fun _ hx _ hy => F.cup_cycles _ _ hx.1 (ih hy))

/-- Sections 3, 4 and 6.2 of arXiv:2212.01633. Choosing `rel = false` computes the
absolute barcodes, and `rel = true` computes the relative ones. -/
theorem computes_barcodes (rel : Bool) (L : List ℕ) :
    Nonempty (IntervalDecomposition ((F.model rel).image L).persistence
      ((F.model rel).barcode L)) := ⟨(F.model rel).decomposition L⟩

/-- Appendix A of arXiv:2212.01633 applied to a simplicial filtration. -/
theorem computes_length {d : ℕ} (hd : ∀ i : F.cells, i.val.length ≤ d + 1)
    {s t : τ} (h : s ≤ t) :
    IsGreatest {k | k = 0 ∨ (F.model false).survives (List.replicate k 0) s t}
      ((F.model false).readLength d s t) :=
  (F.model false).readLength_spec (F.graded false)
    (fun i => Nat.sub_le_iff_le_add.mpr (hd i)) h

end TopComb.CupAlgorithms.Filtration
