module

public import TopComb.DissectedWheel.Quadrilateral
public import TopComb.DissectedWheel.Diagonal

/-!
# Convex partition by two triangles and four exterior cells

In each half-plane the three regions intersect only along three lines.
Regions from opposite sides meet only on the diagonal line.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set TopComb.NestedPartitions

namespace TopComb.DissectedWheel

variable {t d w a h s : ℝ}

/-- The central triangle followed by the two exterior cells, right then left. -/
def fan (t d w a h : ℝ) : Fin 3 → Set Plane :=
  ![core t d w a h,outer t d w a h 1,outer t d w a h (-1)]

theorem fan_closed (i : Fin 3) : IsClosed (fan t d w a h i) := by
  fin_cases i
  · exact closed_core ..
  · exact closed_outer ..
  · exact closed_outer ..

theorem fan_convex (i : Fin 3) : Convex ℝ (fan t d w a h i) := by
  fin_cases i
  · exact convex_core ..
  · exact convex_outer ..
  · exact convex_outer ..

theorem fan_cover (hh : 0 < h) (p : Plane) :
    (∃ i, p ∈ fan t d w a h i) ↔ p ∈ half t d := by
  rw [← cover t d w a hh.le]
  simp [Fin.exists_fin_succ,fan]

theorem disjoint_of_null {S T : Set Plane} (h : volume (S ∩ T) = 0) :
    Disjoint (interior S) (interior T) := by
  apply disjoint_left.mpr
  intro p hp ht
  have hm : volume (interior S ∩ interior T) = 0 :=
    measure_mono_null (inter_subset_inter interior_subset interior_subset) h
  exact ((isOpen_interior.inter isOpen_interior).measure_pos volume ⟨p,hp,ht⟩).ne' hm

theorem fan_pairwise (hd : d ≠ 0) (hw : 0 < w) : Pairwise fun i j =>
    Disjoint (interior (fan t d w a h i)) (interior (fan t d w a h j)) := by
  have hu : volume (core t d w a h ∩ outer t d w a h 1) = 0 := by
    refine measure_mono_null ?_ (wall_null .rfl hd hw one_ne_zero t a h)
    exact fun _ hp => le_antisymm hp.1.2.1 hp.2.2.2
  have hv : volume (core t d w a h ∩ outer t d w a h (-1)) = 0 := by
    refine measure_mono_null ?_ (wall_null .rfl hd hw (neg_ne_zero.mpr one_ne_zero) t a h)
    exact fun _ hp => le_antisymm hp.1.2.2 hp.2.2.2
  have hx : volume (outer t d w a h 1 ∩ outer t d w a h (-1)) = 0 := by
    refine measure_mono_null ?_ (q_null .rfl t d a)
    rintro p ⟨⟨_,ho,_⟩,_,ho',_⟩
    exact show q t d a p = 0 by linarith
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | exact disjoint_of_null hu
    | exact disjoint_of_null hv
    | exact disjoint_of_null hx
    | exact (disjoint_of_null hu).symm
    | exact (disjoint_of_null hv).symm
    | exact (disjoint_of_null hx).symm

variable {b k : ℝ}

/-- Labels on the two sides of the diagonal. -/
abbrev Label := Fin 3 ⊕ Fin 3

/-- The six regions of the partition. -/
def cells (t w a h b k : ℝ) : Label → Set Plane :=
  Sum.elim (fan t 1 w a h) (fan t (-1) w b k)

theorem partition {μ : Measure Plane} (hμ : μ ≪ volume)
    (hw : 0 < w) (hh : 0 < h) (hk : 0 < k)
    (hp : ∀ i, 0 < μ.real (cells t w a h b k i)) :
    ManyMeasures.IsConvexPartition (cells t w a h b k) := by
  have hc : ∀ i, Convex ℝ (cells t w a h b k i) := by
    rintro (i|i) <;> exact fan_convex _
  have cross (i j : Fin 3) :
      Disjoint (interior (fan t 1 w a h i)) (interior (fan t (-1) w b k j)) := by
    apply disjoint_of_null
    refine measure_mono_null ?_ (y_null .rfl t 0 one_ne_zero)
    rintro p ⟨hp,hq⟩
    have hf : 0 ≤ y t 1 p := (fan_cover hh p).mp ⟨i,hp⟩
    have hg : 0 ≤ y t (-1) p := (fan_cover hk p).mp ⟨j,hq⟩
    change y t 1 p = 0
    unfold y at *
    linarith
  refine ⟨?_,hc,fun i => interior_of_mass hμ (hc i) (hp i),?_,?_⟩
  · rintro (i|i) <;> exact fan_closed _
  · apply eq_univ_of_forall
    intro p
    apply mem_iUnion.mpr
    rcases le_total t (p 1) with he | he
    · obtain ⟨i, hi⟩ := (fan_cover (t := t) (w := w) (d := 1) (a := a) hh p).mpr
        (by simpa [half,y] using he)
      exact ⟨.inl i,hi⟩
    · obtain ⟨i, hi⟩ := (fan_cover (t := t) (w := w) (d := -1) (a := b) hk p).mpr
        (by simpa [half,y] using he)
      exact ⟨.inr i,hi⟩
  · rintro (i|i) (j|j) hij
    · exact fan_pairwise one_ne_zero hw (fun e => hij (congrArg Sum.inl e))
    · exact cross i j
    · exact (cross j i).symm
    · exact fan_pairwise (neg_ne_zero.mpr one_ne_zero) hw (fun e => hij (congrArg Sum.inr e))

end TopComb.DissectedWheel
