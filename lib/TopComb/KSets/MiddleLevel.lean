module

public import TopComb.KSets.PlanarLines
import TopComb.KSets.Interleaving

/-!
# Halving facets and the vertices of the middle level

For `n = 2 k + d + 1` nonvertical hyperplanes of `ℝ^(d+1)` in general position the middle level is
the level `k`: a vertex of level `k` has `k` hyperplanes below it, `d + 1` hyperplanes through it
and `k` hyperplanes above it. By duality the vertices of the middle level are the halving facets of
the dual points. Any `d` of the hyperplanes have a line in common, and by the interleaving lemma
this line contains an odd number of vertices of the middle level. In the plane this means that for
an even number of lines in general position every line contains a vertex of the middle level.

## Main results

* `TopComb.KSets.bijOn_zeroIndices_halvingFacets`: **the vertices of the middle level and the
  halving facets of the dual points**.
* `TopComb.KSets.ncard_halvingFacets_eq_ncard_vertices`: the numbers.
* `TopComb.KSets.odd_ncard_vertices_subset`: the vertices of the middle level on the common line of
  `d` hyperplanes.
* `TopComb.KSets.exists_verticalForm_of_isNonvertical`: every nonvertical hyperplane is dual to a
  point.
* `TopComb.KSets.linesInGeneralPosition_iff_isGeneralPosition`: general position of lines given by
  slopes and intercepts, and of arrangements.
* `TopComb.KSets.odd_ncard_vertices_on_line`: **every line of an arrangement of an even number of
  lines in the plane contains an odd number of vertices of the middle level**.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 11.2.
-/

public section

open Module Finset EuclideanSpace TopComb.AffineArrangement TopComb.Vertical

namespace TopComb.KSets

variable {ι : Type*} [Fintype ι] {d k : ℕ}

/-! ### Hyperplanes in general position -/

section Dual

variable {p : ι → EuclideanSpace ℝ (Fin (d + 1))}

/-- **The vertices of the middle level and the halving facets**: for `n = 2 k + d + 1` points the
vertices of level `k` of the dual arrangement correspond to the halving facets; a vertex belongs to
the set of the hyperplanes through it. -/
theorem bijOn_zeroIndices_halvingFacets (hp : InGeneralPosition p)
    (hp' : InGeneralPosition fun i => (splitLast d (p i)).1)
    (hk : Fintype.card ι = 2 * k + (d + 1)) :
    Set.BijOn (zeroIndices (dualForms p))
      {v | (zeroIndices (dualForms p) v).card = d + 1 ∧ level (dualForms p) (up d) v = k}
      (halvingFacets p) := by
  have hk' : Nat.card ι = 2 * k + (d + 1) := by rw [Nat.card_eq_fintype_card, hk]
  refine ⟨fun v hv => ?_, fun v hv w hw h => ?_, fun T hT => ?_⟩
  · exact mem_halvingFacets_of_mem_kFacets hp hk'
      ((mem_kFacets_iff_vertex hp hp').2 ⟨v, hv.1, rfl, .inl ⟨rfl, hv.2⟩⟩)
  · exact (isGeneralPosition_verticalForm hp hp').eq_of_zeroIndices
      (by rw [finrank_euclideanSpace_fin]; exact hv.1) fun i hi => by
        rwa [← mem_zeroIndices, ← h, mem_zeroIndices]
  · obtain ⟨-, f, hf, h1, -⟩ := id hT
    have h2 := ((mem_halvingFacets_iff d.succ_pos hp hk').1 hT).2 {x | 0 < f x}
      ⟨f, hf, by rintro _ ⟨i, hi, rfl⟩; exact h1 i hi, rfl⟩
    obtain ⟨v, h3, h4, ⟨-, h5⟩ | ⟨-, h5⟩⟩ := (mem_kFacets_iff_vertex hp hp').1 h2
    · exact ⟨v, ⟨h3, h5⟩, h4⟩
    · rw [level_neg_eq_iff h3, hk] at h5
      exact ⟨v, ⟨h3, by omega⟩, h4⟩

/-- **The number of halving facets** is the number of the vertices of the middle level of the dual
arrangement. -/
theorem ncard_halvingFacets_eq_ncard_vertices (hp : InGeneralPosition p)
    (hp' : InGeneralPosition fun i => (splitLast d (p i)).1)
    (hk : Fintype.card ι = 2 * k + (d + 1)) : (halvingFacets p).ncard =
      {v | (zeroIndices (dualForms p) v).card = d + 1 ∧
        level (dualForms p) (up d) v = k}.ncard := by
  have h := bijOn_zeroIndices_halvingFacets hp hp' hk
  rw [← h.image_eq, h.injOn.ncard_image]

/-- **The common line of `d` hyperplanes** contains an odd number of vertices of the middle
level. -/
theorem odd_ncard_vertices_subset (hp : InGeneralPosition p)
    (hp' : InGeneralPosition fun i => (splitLast d (p i)).1)
    (hk : Fintype.card ι = 2 * k + (d + 1)) {S : Finset ι} (hS : #S = d) :
    Odd {v | (zeroIndices (dualForms p) v).card = d + 1 ∧ level (dualForms p) (up d) v = k ∧
      S ⊆ zeroIndices (dualForms p) v}.ncard := by
  classical
  have h := bijOn_zeroIndices_halvingFacets hp hp' hk
  have h1 := odd_ncard_insert_mem_halvingFacets hp (T := S) (by omega)
    (by rw [Nat.card_eq_fintype_card, hk]; exact ⟨k + (d + 1), by omega⟩)
  have hnot : ∀ {i}, insert i S ∈ halvingFacets p → i ∉ S := fun {i} hi his => by
    have h2 : #(insert i S) = d + 1 := hi.1.trans finrank_euclideanSpace_fin
    rw [insert_eq_of_mem his] at h2
    omega
  have h2 : Set.InjOn (fun i => insert i S) {i | insert i S ∈ halvingFacets p} :=
    fun i hi j hj hij => by
      have h3 : i ∈ insert j S := by
        rw [← show insert i S = insert j S from hij]
        exact mem_insert_self i S
      exact (mem_insert.1 h3).resolve_right (hnot hi)
  have h3 : zeroIndices (dualForms p) '' {v | (zeroIndices (dualForms p) v).card = d + 1 ∧
      level (dualForms p) (up d) v = k ∧ S ⊆ zeroIndices (dualForms p) v} =
        (fun i => insert i S) '' {i | insert i S ∈ halvingFacets p} := by
    ext T
    constructor
    · rintro ⟨v, ⟨h3, h4, h5⟩, rfl⟩
      obtain ⟨i, hi, h6⟩ := exists_eq_insert_iff.2 ⟨h5, by rw [hS, h3]⟩
      exact ⟨i, by simpa only [Set.mem_ofPred_eq, h6] using h.mapsTo ⟨h3, h4⟩, h6⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨v, ⟨h3, h4⟩, h5⟩ := h.surjOn hi
      exact ⟨v, ⟨h3, h4, h5 ▸ subset_insert i S⟩, h5⟩
  have h4 : Set.InjOn (zeroIndices (dualForms p)) {v | (zeroIndices (dualForms p) v).card = d + 1 ∧
      level (dualForms p) (up d) v = k ∧ S ⊆ zeroIndices (dualForms p) v} :=
    fun v hv w hw => h.injOn ⟨hv.1, hv.2.1⟩ ⟨hw.1, hw.2.1⟩
  rwa [← h2.ncard_image, ← h3, h4.ncard_image] at h1

end Dual

/-! ### Arbitrary nonvertical hyperplanes -/

/-- **Every arrangement of nonvertical hyperplanes is the arrangement of the dual hyperplanes** of
points `p i`: the forms agree up to factors, and the vertices, the levels and general position are
the same. -/
theorem exists_verticalForm_of_isNonvertical {f : ι → EuclideanSpace ℝ (Fin (d + 1)) →ᵃ[ℝ] ℝ}
    (hf : AffineArrangement.IsNonvertical f (up d)) : ∃ p : ι → EuclideanSpace ℝ (Fin (d + 1)),
      (∀ i x, f i x = 0 ↔ verticalForm (p i) x = 0) ∧
      (∀ x, zeroIndices f x = zeroIndices (dualForms p) x) ∧
      (∀ x, level f (up d) x = level (dualForms p) (up d) x) ∧
      (IsGeneralPosition f ↔ IsGeneralPosition (dualForms p)) := by
  choose p hp using fun i => exists_eq_mul_verticalForm (hf i)
  have h1 : ∀ i x, f i x = 0 ↔ verticalForm (p i) x = 0 := fun i x => by
    rw [hp, mul_eq_zero, or_iff_right (hf i)]
  refine ⟨p, h1, fun x => ?_, fun x => ?_, ?_⟩
  · ext i
    rw [mem_zeroIndices, mem_zeroIndices, h1]
  · rw [level, level]
    congr 1
    ext i
    rw [mem_below, mem_below, linear_verticalForm_up, mul_one, hp, mul_right_comm]
    exact mul_pos_iff_of_pos_left (mul_self_pos.2 (hf i))
  · have h2 : ∀ t : Finset ι, flat f ⊤ t = flat (dualForms p) ⊤ t := fun t => by
      ext x
      simp only [mem_flat, h1]
    exact forall_congr' fun t => by rw [h2]

/-! ### Lines in the plane -/

private theorem linear_verticalForm_plane (ℓ : ℝ × ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    (verticalForm (d := 1) (pointOfLine ℓ)).linear v = v 1 - ℓ.1 * v 0 := by
  have h := (verticalForm (d := 1) (pointOfLine ℓ)).linear_apply_vsub v 0
  rw [vsub_eq_sub, sub_zero] at h
  rw [h, vsub_eq_sub, verticalForm_apply_plane, verticalForm_apply_plane, lineHeight, lineHeight]
  simp
  ring

omit [Fintype ι] in
/-- For lines with different slopes the projections of the dual points to the first coordinate are
in general position. -/
theorem inGeneralPosition_projection {l : ι → ℝ × ℝ} (hl : Function.Injective fun i => (l i).1) :
    InGeneralPosition fun i => (splitLast 1 (pointOfLine (l i))).1 := by
  classical
  intro s hs
  rcases Nat.lt_or_ge (#s) 2 with h | h
  · have : Subsingleton s :=
      ⟨fun a b => Subtype.ext (card_le_one.1 (Nat.le_of_lt_succ h) a a.2 b b.2)⟩
    exact affineIndependent_of_subsingleton ℝ _
  · obtain ⟨i, j, hij, rfl⟩ := card_eq_two.1 (le_antisymm hs h)
    have h1 : (splitLast 1 (pointOfLine (l i))).1 ≠ (splitLast 1 (pointOfLine (l j))).1 := by
      intro h2
      refine hl.ne hij ?_
      simpa [splitLast_apply, pointOfLine] using congrArg (fun v => v 0) h2
    let e : ({i, j} : Finset ι) ↪ Fin 2 := ⟨fun a => if (a : ι) = i then 0 else 1, by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      rw [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all⟩
    convert (affineIndependent_of_ne ℝ h1).comp_embedding e using 1
    funext ⟨a, ha⟩
    rw [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl
    · change _ = ![_, _] (if a = a then 0 else 1)
      rw [ite_eq_left rfl]
      rfl
    · change _ = ![_, _] (if a = i then 0 else 1)
      rw [ite_eq_right hij.symm]
      rfl

omit [Fintype ι] in
/-- **General position of lines** given by slopes and intercepts is general position of the
arrangement of these lines. -/
theorem linesInGeneralPosition_iff_isGeneralPosition {l : ι → ℝ × ℝ} :
    LinesInGeneralPosition l ↔ IsGeneralPosition (dualForms fun i => pointOfLine (l i)) := by
  classical
  constructor
  · exact fun hl => isGeneralPosition_verticalForm hl.inGeneralPosition
      (inGeneralPosition_projection hl.1)
  · intro hf
    refine ⟨fun i j hij => ?_, fun i j k hij hik hjk x h1 h2 => ?_⟩
    · by_contra hne
      have h1 := hf.linearIndepOn (t := {i, j})
        (by rw [card_pair hne, finrank_euclideanSpace_fin])
      have h2 := congrArg Subtype.val (h1.injective (a₁ := ⟨i, by simp⟩) (a₂ := ⟨j, by simp⟩)
        (LinearMap.ext fun v => by
          change (verticalForm (d := 1) _).linear v = (verticalForm (d := 1) _).linear v
          rw [linear_verticalForm_plane, linear_verticalForm_plane,
            show (l i).1 = (l j).1 from hij]))
      exact hne h2
    · have h3 := hf.card_le (t := {i, j, k}) (x := !₂[x, lineHeight (l i) x])
        (mem_flat.2 ⟨AffineSubspace.mem_top ℝ _ _, fun a ha => by
          rw [verticalForm_apply_plane, sub_eq_zero]
          rcases mem_insert.1 ha with rfl | ha
          · rfl
          · rcases mem_insert.1 ha with rfl | ha
            · exact h1
            · rw [mem_singleton.1 ha]
              exact h2⟩)
      rw [card_eq_three.2 ⟨i, j, k, hij, hik, hjk, rfl⟩, finrank_euclideanSpace_fin] at h3
      omega

/-- **Every line contains a vertex of the middle level**: for `2 k + 2` nonvertical lines in general
position in the plane every line contains an odd number of vertices of level `k`. -/
theorem odd_ncard_vertices_on_line {f : ι → EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ}
    (hf : IsGeneralPosition f) (hf' : AffineArrangement.IsNonvertical f (up 1))
    (hk : Fintype.card ι = 2 * k + 2) (i : ι) :
    Odd {v | f i v = 0 ∧ (zeroIndices f v).card = 2 ∧ level f (up 1) v = k}.ncard := by
  obtain ⟨p, h1, h2, h3, h4⟩ := exists_verticalForm_of_isNonvertical hf'
  let l : ι → ℝ × ℝ := fun i => (p i 0, -p i 1)
  have hl : p = fun i => pointOfLine (l i) := by
    funext i
    ext a
    fin_cases a <;> simp [l, pointOfLine]
  have h5 : LinesInGeneralPosition l := by
    rw [linesInGeneralPosition_iff_isGeneralPosition, ← hl, ← h4]
    exact hf
  have h6 := odd_ncard_vertices_subset (S := {i}) h5.inGeneralPosition
    (inGeneralPosition_projection h5.1) hk (card_singleton i)
  rw [← hl] at h6
  convert h6 using 3
  ext v
  simp only [h1, h2, h3, singleton_subset_iff, mem_zeroIndices]
  tauto

/-- **The number of halving edges** of points in the plane is the number of the vertices of the
middle level of the dual lines, here with lines given by slopes and intercepts. -/
theorem LinesInGeneralPosition.ncard_halvingFacets {l : ι → ℝ × ℝ} (hl : LinesInGeneralPosition l)
    (hk : Fintype.card ι = 2 * k + 2) : (halvingFacets fun i => pointOfLine (l i)).ncard =
      {v | (zeroIndices (dualForms fun i => pointOfLine (l i)) v).card = 2 ∧
        level (dualForms fun i => pointOfLine (l i)) (up 1) v = k}.ncard :=
  ncard_halvingFacets_eq_ncard_vertices hl.inGeneralPosition (inGeneralPosition_projection hl.1) hk

end TopComb.KSets
