module

public import TopComb.Arrangement.Levels.VertexCounts
public import TopComb.Cuttings.BottomVertexScheme

@[expose] public section

/-!
# The bottom-vertex triangulation of one cell as a decomposition scheme

Let `h a`, `a ∈ α`, be affine forms on a space of dimension `d`, and let `Y = {x | ∀ b, 0 ≤ W b x}`
be a bounded polyhedron whose walls are in general position with the hyperplanes `h a = 0`. For a
set `S` of indices consider the cell of the points of `Y` with `0 ≤ h a x` for all `a ∈ S`. If the
forms are positive above the hyperplanes, this is the topmost cell of the arrangement of `S`, and
if they are positive below, it is the bottommost one. The simplices of the bottom-vertex
triangulation of this cell are a decomposition scheme in the sense of `TopComb.RegionScheme`, if the
conflict list of a simplex consists of all `a` such that `h a` has a negative value on the simplex.
Such a hyperplane either meets the interior or separates the simplex from the cell.

One cell has only `O(|S| ^ ⌊d/2⌋)` vertices, and so the number of the simplices has this order.

## Main definition

* `TopComb.KSets.lowestCellScheme`: the scheme.

## Main results

* `TopComb.KSets.definedByAtMost_lowestCellScheme`: (C0) with the constant `d (d + 3) / 2`.
* `TopComb.KSets.sizeAtMost_lowestCellScheme`: (C3), **the number of simplices is
  `O(|S| ^ ⌊d/2⌋ + 1)`**.
* `TopComb.KSets.exists_mem_lowestCellScheme`: the simplices cover the cell.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  p. 268.
* P. K. Agarwal, B. Aronov, T. M. Chan, M. Sharir, *On levels in arrangements of lines, segments,
  planes, and triangles*, Discrete Comput. Geom. 19 (1998).
-/

noncomputable section

open Module Filter Topology TopComb.AffineArrangement TopComb.Cuttings TopComb.Polytopes

namespace TopComb.KSets

variable {E α β : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype α] [Fintype β] {h : α → E →ᵃ[ℝ] ℝ} {W : β → E →ᵃ[ℝ] ℝ} {ℓ : E →ₗ[ℝ] ℝ}

variable (h W) in
open scoped Classical in
/-- **The bottom-vertex triangulation of one cell**, the cell of the points with `0 ≤ h a x`, `a ∈
S`, and `0 ≤ W b x`, as a decomposition scheme. The defining set of a simplex consists of the
hyperplanes `h a = 0` through its vertices, and the conflict list of the indices `a` such that
`h a` is negative at a vertex. -/
def lowestCellScheme (hf : IsGeneralPosition (Sum.elim h W))
    (hl : IsGenericHeight (Sum.elim h W) ℓ) :
    RegionScheme α (AffineBasis (Fin (finrank ℝ E + 1)) ℝ E) where
  regions S := {v ∈ (bottomVertexScheme h W hf hl).regions S | ∀ a ∈ S, ∀ i, 0 ≤ h a (v i)}
  defining v := {a | ∃ i, h a (v i) = 0}
  conflict v := {a | ∃ i, h a (v i) < 0}
  defining_subset {S v} hv a ha := by
    refine (bottomVertexScheme h W hf hl).defining_subset (Finset.mem_filter.1 hv).1 ?_
    exact mem_defining_bottomVertexScheme.2 (Finset.mem_filter_univ a |>.1 ha)
  disjoint_conflict {S v} hv := by
    refine Finset.disjoint_left.2 fun a ha haS => ?_
    obtain ⟨i, hi⟩ := Finset.mem_filter_univ a |>.1 ha
    exact absurd ((Finset.mem_filter.1 hv).2 a haS i) (not_le.2 hi)
  mem_regions {S S' v} hv h1 h2 := by
    have h3 : ∀ a ∈ S, ∀ i, 0 ≤ h a (v i) := fun a ha i => not_lt.1 fun h4 =>
      Finset.disjoint_left.1 h2 (Finset.mem_filter_univ a |>.2 ⟨i, h4⟩) ha
    refine Finset.mem_filter.2 ⟨(bottomVertexScheme h W hf hl).mem_regions
      (Finset.mem_filter.1 hv).1 (fun a ha => h1 ?_) (Finset.disjoint_left.2 fun a ha haS => ?_),
      h3⟩
    · exact Finset.mem_filter_univ a |>.2 (mem_defining_bottomVertexScheme.1 ha)
    · obtain ⟨i, -, hi, -⟩ := mem_conflict_bottomVertexScheme.1 ha
      exact absurd (h3 a haS i) (not_le.2 hi)

variable {hf : IsGeneralPosition (Sum.elim h W)} {hl : IsGenericHeight (Sum.elim h W) ℓ}
  {S : Finset α} {v : AffineBasis (Fin (finrank ℝ E + 1)) ℝ E} {a : α}

theorem mem_lowestCellScheme : v ∈ (lowestCellScheme h W hf hl).regions S ↔
    v ∈ (bottomVertexScheme h W hf hl).regions S ∧ ∀ a ∈ S, ∀ i, 0 ≤ h a (v i) := by
  classical
  exact Finset.mem_filter

theorem mem_defining_lowestCellScheme :
    a ∈ (lowestCellScheme h W hf hl).defining v ↔ ∃ i, h a (v i) = 0 := by
  classical
  exact Finset.mem_filter_univ a

theorem mem_conflict_lowestCellScheme :
    a ∈ (lowestCellScheme h W hf hl).conflict v ↔ ∃ i, h a (v i) < 0 := by
  classical
  exact Finset.mem_filter_univ a

variable (hf hl) in
/-- **(C0)**: at most `d (d + 3) / 2` hyperplanes contain a vertex of a simplex. -/
theorem definedByAtMost_lowestCellScheme : (lowestCellScheme h W hf hl).DefinedByAtMost
    (finrank ℝ E * (finrank ℝ E + 3) / 2) := by
  intro S v hv
  refine le_trans (Finset.card_le_card fun a ha => ?_)
    (definedByAtMost_bottomVertexScheme hf hl S v (mem_lowestCellScheme.1 hv).1)
  exact mem_defining_bottomVertexScheme.2 (mem_defining_lowestCellScheme.1 ha)

/-- At most `d ^ d` simplices of one cell have the same first vertex. -/
private theorem card_filter_zero_le (hf : IsGeneralPosition (Sum.elim h W))
    (hl : IsGenericHeight (Sum.elim h W) ℓ) (S : Finset α) [DecidableEq E] (x : E) :
    {v ∈ (lowestCellScheme h W hf hl).regions S | v 0 = x}.card ≤ finrank ℝ E ^ finrank ℝ E := by
  classical
  set F := Sum.elim h W
  let 𝒜 : Finset (AffineBasis (Fin (finrank ℝ E + 1)) ℝ E) :=
    {v ∈ (lowestCellScheme h W hf hl).regions S | v 0 = x}
  have hflag : ∀ v ∈ 𝒜, IsFlagSimplex F (S.disjSum Finset.univ) ℓ v ∧ v 0 = x ∧
      ∀ k ∈ S.disjSum Finset.univ, ∀ i, 0 ≤ F k (v i) := by
    intro v hv
    obtain ⟨hv, hx⟩ := Finset.mem_filter.1 hv
    obtain ⟨h1, h2⟩ := mem_lowestCellScheme.1 hv
    obtain ⟨h3, h4⟩ := mem_bottomVertexScheme.1 h1
    refine ⟨h3, hx, ?_⟩
    rintro (a | b) hk i
    · exact h2 a (by simpa using hk) i
    · exact h4 b i
  rcases 𝒜.eq_empty_or_nonempty with h0 | ⟨v₀, hv₀⟩
  · change 𝒜.card ≤ _
    rw [h0, Finset.card_empty]
    exact Nat.zero_le _
  have hcard : (zeroIndices F x).card = finrank ℝ E := by
    obtain ⟨h1, h2, -⟩ := hflag v₀ hv₀
    rw [← h2]
    exact h1.card_zeroIndices hf hl 0
  have h1 : ∀ v : 𝒜, ∃ K : Fin (finrank ℝ E) → zeroIndices F x,
      (∀ i, (K i).1 ∈ S.disjSum Finset.univ) ∧ (∀ i, ∀ j ≤ i.castSucc, F (K i).1 (v.1 j) = 0) ∧
        ∀ i, F (K i).1 (v.1 i.succ) ≠ 0 := by
    intro v
    obtain ⟨h2, h3, -⟩ := hflag v v.2
    choose K hK h4 h5 using h2.drop
    refine ⟨fun i => ⟨K i, mem_zeroIndices.2 ?_⟩, hK, h4, h5⟩
    rw [← h3]
    exact h4 i 0 (Fin.zero_le _)
  choose K hK h2 h3 using h1
  have hinj : Function.Injective K := by
    intro v w hvw
    obtain ⟨h4, -, h5⟩ := hflag v v.2
    obtain ⟨h6, -, h7⟩ := hflag w w.2
    refine Subtype.ext (DFunLike.coe_injective (h4.eq_of_forall hf hl rfl h6
      (K := fun i => (K v i).1) (h2 v) (by rw [hvw]; exact h2 w) fun i => ?_))
    refine mul_pos ((h5 _ (hK v i) _).lt_of_ne' (h3 v i)) ((h7 _ (hK v i) _).lt_of_ne' ?_)
    rw [hvw]
    exact h3 w i
  have h4 := Fintype.card_le_of_injective K hinj
  rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, hcard, Fintype.card_fin] at h4
  exact h4

/-- **The number of simplices** in the triangulation of one cell for `s` hyperplanes and `b` walls
is at most `2 d ^ d C(s + b, ⌊d/2⌋)`. -/
theorem card_lowestCellScheme_le (hf : IsGeneralPosition (Sum.elim h W))
    (hl : IsGenericHeight (Sum.elim h W) ℓ) (S : Finset α) :
    ((lowestCellScheme h W hf hl).regions S).card ≤ finrank ℝ E ^ finrank ℝ E *
      (2 * (S.card + Fintype.card β).choose (finrank ℝ E / 2)) := by
  classical
  let F : ↥(S.disjSum (Finset.univ : Finset β)) → E →ᵃ[ℝ] ℝ := fun k => Sum.elim h W k
  have hF : IsGeneralPosition F := hf.restrict_val _
  refine (Finset.card_le_mul_card_image (f := fun v => v 0) _ _ fun x _ =>
    card_filter_zero_le hf hl S x).trans (Nat.mul_le_mul_left _ ?_)
  have h1 := hF.ncard_vertices_closedFace_le (σ := fun _ => 1) fun _ => one_ne_zero
  rw [Fintype.card_coe, Finset.card_disjSum, Finset.card_univ] at h1
  refine le_trans ?_ h1
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ (hF.finite_vertices.subset fun v hv => hv.1)
  intro x hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
  obtain ⟨h2, h3⟩ := mem_lowestCellScheme.1 hv
  obtain ⟨h4, h5⟩ := mem_bottomVertexScheme.1 h2
  constructor
  · refine Eq.trans ?_ (h4.card_zeroIndices hf hl 0)
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    congr 1
    ext k
    simp only [Finset.mem_map, mem_zeroIndices, Function.Embedding.subtype_apply, Subtype.exists,
      exists_and_left, exists_prop, F]
    exact ⟨fun ⟨j, hj, _, hjk⟩ => hjk ▸ hj, fun hk => ⟨k, hk, h4.mem_of_eq_zero hf hl hk, rfl⟩⟩
  · refine mem_closedFace_iff.2 fun k hk => sign_eq_one_iff.2 (lt_of_le_of_ne ?_ (Ne.symm hk))
    obtain ⟨a | b, hk'⟩ := k
    · exact h3 a (by simpa using hk') 0
    · exact h5 b 0

variable (hf hl) in
/-- **(C3)**: the number of simplices for `S` is `O(|S| ^ ⌊d/2⌋ + 1)`. -/
theorem sizeAtMost_lowestCellScheme : (lowestCellScheme h W hf hl).SizeAtMost
    ((finrank ℝ E : ℝ) ^ finrank ℝ E * (2 * (Fintype.card β + 1 : ℝ) ^ (finrank ℝ E / 2)))
      (finrank ℝ E / 2) := by
  intro S
  set d := finrank ℝ E
  set κ := d / 2
  have h1 : (((lowestCellScheme h W hf hl).regions S).card : ℝ) ≤
      (d : ℝ) ^ d * (2 * ((S.card + Fintype.card β : ℕ) : ℝ) ^ κ) := by
    have h2 := (card_lowestCellScheme_le hf hl S).trans (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left 2 (Nat.choose_le_pow _ _)))
    exact_mod_cast h2
  refine h1.trans ?_
  have h3 : ((S.card + Fintype.card β : ℕ) : ℝ) ^ κ ≤
      (Fintype.card β + 1 : ℝ) ^ κ * ((S.card : ℝ) ^ κ + 1) := by
    rcases S.card.eq_zero_or_pos with h0 | h0
    · rw [h0, zero_add]
      have h4 : ((Fintype.card β : ℕ) : ℝ) ^ κ ≤ (Fintype.card β + 1 : ℝ) ^ κ :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _
      refine h4.trans (le_mul_of_one_le_right (by positivity) ?_)
      have : (0 : ℝ) ≤ ((0 : ℕ) : ℝ) ^ κ := by positivity
      linarith
    · have h4 : (1 : ℝ) ≤ S.card := by exact_mod_cast h0
      calc ((S.card + Fintype.card β : ℕ) : ℝ) ^ κ ≤ ((Fintype.card β + 1) * S.card : ℝ) ^ κ := by
            refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _
            push_cast
            nlinarith [(Nat.cast_nonneg (Fintype.card β) : (0 : ℝ) ≤ _)]
        _ = (Fintype.card β + 1 : ℝ) ^ κ * (S.card : ℝ) ^ κ := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc _ ≤ (d : ℝ) ^ d * (2 * ((Fintype.card β + 1 : ℝ) ^ κ * ((S.card : ℝ) ^ κ + 1))) := by
        gcongr
    _ = _ := by ring

/-- **The simplices cover the cell**: if the polyhedron `{x | ∀ b, 0 ≤ W b x}` is bounded, then
every point `x` of it with `0 ≤ h a x` for all `a ∈ S` lies in a simplex of the scheme for `S`. -/
theorem exists_mem_lowestCellScheme (hf : IsGeneralPosition (Sum.elim h W))
    (hl : IsGenericHeight (Sum.elim h W) ℓ) (hb : Bornology.IsBounded {x | ∀ b, 0 ≤ W b x})
    {x : E} (hxW : ∀ b, 0 ≤ W b x) (hxS : ∀ a ∈ S, 0 ≤ h a x) :
    ∃ v ∈ (lowestCellScheme h W hf hl).regions S, x ∈ convexHull ℝ (Set.range v) := by
  set F := Sum.elim h W with hF
  have hx : ∀ k ∈ S.disjSum Finset.univ, 0 ≤ F k x := by
    rintro (a | b) hk
    exacts [hxS a (by simpa using hk), hxW b]
  -- a point of the open cell
  obtain ⟨u, hu⟩ := exists_forall_linear_eq (hf.linearIndepOn (hf.card_le
    (mem_flat_zeroIndices (f := F) (x := x)))) fun _ => 1
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ k ∈ S.disjSum Finset.univ, 0 < F k (x + t • u) := by
    refine (eventually_all_finset _).2 fun k hk => ?_
    by_cases h0 : F k x = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [map_add_smul, h0, hu k (mem_zeroIndices.2 h0), zero_add, mul_one]
      exact ht
    · have h1 : Continuous fun t : ℝ => F k (x + t • u) :=
        (F k).continuous_of_finiteDimensional.comp (by fun_prop)
      refine nhdsWithin_le_nhds (h1.continuousAt.eventually (lt_mem_nhds ?_))
      simpa using (hx k hk).lt_of_ne' h0
  obtain ⟨t, ht⟩ := hev.exists
  set y := x + t • u
  have hy : ∀ k ∈ S.disjSum Finset.univ, F k y ≠ 0 := fun k hk => (ht k hk).ne'
  have hcell : ∀ z, z ∈ cell F (S.disjSum Finset.univ) y ↔
      ∀ k ∈ S.disjSum Finset.univ, 0 ≤ F k z := fun z =>
    forall₂_congr fun k hk => mul_nonneg_iff_of_pos_left (ht k hk)
  have hsub : cell F (S.disjSum Finset.univ) y ⊆ {x | ∀ b, 0 ≤ W b x} := fun z hz b =>
    (hcell z).1 hz (Sum.inr b) (by simp)
  have hb' := hb.subset hsub
  obtain ⟨v, hv, hxv⟩ := exists_isBottomVertexSimplex ℓ (isPolytope_cell hb') (affineDim_cell hy)
    ((hcell x).2 hx)
  obtain ⟨h1, h2⟩ := (isBottomVertexSimplex_cell_iff hf hl hy hb').1 hv
  refine ⟨basisOfIndependent hv.affineIndependent, mem_lowestCellScheme.2
    ⟨mem_bottomVertexScheme.2 ⟨h1, fun b i => hsub (h2 i) b⟩, fun a ha i => ?_⟩, hxv⟩
  exact (hcell _).1 (h2 i) (Sum.inl a) (by simpa using ha)

/-- A form that does not belong to the conflict list or the defining set of a simplex is positive on
the simplex. -/
theorem pos_of_notMem_conflict {x : E} (hx : x ∈ convexHull ℝ (Set.range v))
    (h1 : a ∉ (lowestCellScheme h W hf hl).conflict v)
    (h2 : a ∉ (lowestCellScheme h W hf hl).defining v) : 0 < h a x := by
  rw [mem_conflict_lowestCellScheme] at h1
  rw [mem_defining_lowestCellScheme] at h2
  push Not at h1 h2
  have h3 : Convex ℝ {z | 0 < h a z} := by
    intro y hy z hz s t hs ht hst
    change 0 < _
    rw [Convex.combo_affine_apply hst]
    exact (convex_Ioi (0 : ℝ)) hy hz hs ht hst
  refine convexHull_min ?_ h3 hx
  rintro _ ⟨i, rfl⟩
  exact (h1 i).lt_of_ne' (h2 i)

/-- A form that does not belong to the conflict list is nonnegative on the simplex. -/
theorem nonneg_of_notMem_conflict {x : E} (hx : x ∈ convexHull ℝ (Set.range v))
    (h1 : a ∉ (lowestCellScheme h W hf hl).conflict v) : 0 ≤ h a x := by
  rw [mem_conflict_lowestCellScheme] at h1
  push Not at h1
  have h3 : Convex ℝ {z | 0 ≤ h a z} := by
    intro y hy z hz s t hs ht hst
    change 0 ≤ _
    rw [Convex.combo_affine_apply hst]
    exact (convex_Ici (0 : ℝ)) hy hz hs ht hst
  refine convexHull_min ?_ h3 hx
  rintro _ ⟨i, rfl⟩
  exact h1 i

end TopComb.KSets
