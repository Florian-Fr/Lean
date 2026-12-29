module

public import TopComb.ColourfulDepth.Axes

/-!
# Full and partial colourful simplices

As in the passage to octahedral systems in §2 of arXiv:1402.3413, each point carries
a colour. A partial simplex uses at most one label of each colour. For regular
configurations a simplex containing zero must use all colours.
-/

@[expose] public section
noncomputable section
namespace TopComb.ColourfulDepth
open Finset Function Subdivisions
open scoped Classical

variable {d : ℕ} {F : Points d} {q : Data d}

/-- Evaluation of a label, with its colour as the first index. -/
def point (F : Points d) (z : Idx d × Idx d) := F z.1 z.2

/-- All colourful simplices containing zero, including those using fewer than `d+1` colours. -/
def simplices (F : Points d) : Finset (Finset (Idx d × Idx d)) :=
  univ.filter fun T => Set.InjOn Prod.fst (T : Set (Idx d × Idx d)) ∧
    0 ∈ convexHull ℝ (point F '' T)

/-- Number of colourful simplices containing zero. -/
def depth (F : Points d) : ℕ := (simplices F).card

/-- The set of labels of a full choice. -/
def graph (x : Tuple (d+1)) : Finset (Idx d × Idx d) :=
  univ.image (fun i => (i, x i))

@[simp] theorem mem_graph {i j : Idx d} {x : Tuple (d+1)} :
    (i, j) ∈ graph x ↔ x i = j := by simp [graph]

theorem graph_injective : Injective (graph (d := d)) := by
  intro x y h
  funext i
  exact mem_graph.mp (h.symm ▸ (show (i, y i) ∈ graph y from mem_graph.mpr rfl))

theorem graph_subset (F : Points d) :
    (edges (system F)).image graph ⊆ simplices F := by
  intro T hT
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hT
  refine mem_filter.mpr ⟨mem_univ _, ?_, convexHull_mono ?_ (mem_system.mp hx)⟩
  · rintro ⟨i,j⟩ hj ⟨k,l⟩ hl (h : i = k)
    subst k
    have he := (mem_graph.mp hj).symm.trans (mem_graph.mp hl)
    rw [he]
  rintro _ ⟨i, rfl⟩
  exact ⟨(i, x i), mem_graph.mpr rfl, rfl⟩

theorem fullDepth_le (F : Points d) : fullDepth F ≤ depth F := by
  have h := card_le_card (graph_subset F)
  rw [card_image_of_injective _ graph_injective] at h
  exact h

private theorem extend {T : Finset (Idx d × Idx d)}
    (ht : Set.InjOn Prod.fst (T : Set (Idx d × Idx d))) :
    ∃ x : Tuple (d+1), ∀ z ∈ T, x z.1 = z.2 := by
  let x := Function.extend (fun z : T => z.val.1) (fun z : T => z.val.2) 0
  have h : Injective (fun z : T => z.val.1) := fun a b he => Subtype.ext (ht a.2 b.2 he)
  exact ⟨x, fun z hz => h.extend_apply _ _ ⟨z,hz⟩⟩

theorem Regular.eq_full (h : Regular q) : depth (rows q) = fullDepth (rows q) := by
  refine le_antisymm ?_ (fullDepth_le _)
  suffices simplices (rows q) ⊆ (edges (system (rows q))).image graph from
    (card_le_card this).trans card_image_le
  intro T hT
  obtain ⟨ht, hh⟩ := (mem_filter.mp hT).2
  obtain ⟨x, hx⟩ := extend ht
  let C := T.image Prod.fst
  let p := ColourfulDepth.rainbow (rows q) x
  have hf : (0 : Point d) ∈ convexHull ℝ (p '' (C : Set (Idx d))) := by
    refine convexHull_mono ?_ hh
    rintro _ ⟨⟨i,j⟩, hij, rfl⟩
    refine ⟨i, mem_image_of_mem Prod.fst hij, ?_⟩
    exact congrArg (rows q i) (hx _ hij)
  obtain ⟨u, hu, hc⟩ := mem_convexHull_image_iff.mp hf
  have ha (i : Idx d) : i ∈ C := by
    apply hc
    intro he
    have e : u = 0 := (h.rainbow x).unique (i := i) he
      (by simpa only [Pi.zero_apply, zero_smul, sum_const_zero] using hu.sum_smul)
    obtain ⟨j,hj⟩ := hu.exists_ne_zero
    exact hj (congrFun e j)
  refine mem_image.mpr ⟨x, mem_system.mpr (mem_convexHull_range_iff.mpr ⟨u, hu⟩), ?_⟩
  ext ⟨i,j⟩
  refine ⟨fun he => ?_, fun he => mem_graph.mpr (hx _ he)⟩
  obtain ⟨⟨k,l⟩, hk, (hki : k = i)⟩ := mem_image.mp (ha i)
  subst k
  have he' := (mem_graph.mp he).symm.trans (hx (i,l) hk)
  exact he'.symm ▸ hk

/-- Theorem 1 of arXiv:1402.3413. Each class is indexed by `Fin (d+1)` and has that
many distinct points. The minimum is attained even with the origin in the interior of the
convex hull of each class. -/
theorem least_depth (hd : 1 ≤ d) :
    IsLeast {m : ℕ | ∃ F : Points d, (∀ i, Injective (F i)) ∧
      (∀ i, (0 : Point d) ∈ convexHull ℝ (Set.range (F i))) ∧ depth F = m} (d^2 + 1) ∧
    ∃ F : Points d, (∀ i, Injective (F i)) ∧
      (∀ i, (0 : Point d) ∈ interior (convexHull ℝ (Set.range (F i)))) ∧
      depth F = d^2 + 1 := by
  obtain ⟨q, hq, hb, he⟩ := regular_example hd
  have hi := fun i => ((hq.row i).affine (hb.hit i)).injective
  have hv := hq.eq_full.trans he
  refine ⟨⟨⟨rows q, hi, hb.hit, hv⟩, ?_⟩, rows q, hi, hq.interior hb, hv⟩
  rintro _ ⟨F, _, hf, rfl⟩
  exact (lower hd hf).trans (fullDepth_le F)

end TopComb.ColourfulDepth
