module

public import PaperLib.AlgebraicTopology.Sphere.MooreBouquet
public import TauCeti.Topology.CWComplex.Classical.Subcomplex
import TauCeti.Topology.CWComplex.Classical.Quotient
import TauCeti.Topology.CWComplex.Classical.Sphere.Basic
import TauCeti.Topology.Homotopy.Extension.Collapse
import TauCeti.Topology.Homotopy.Extension.CWComplex

@[expose] public section

/-!
# Collapsing a contractible subcomplex to a wedge of spheres

Let `T` be a contractible subcomplex of a CW complex `X` that contains the boundary of every cell of
`X` outside `T`. Collapsing `T` to a point turns `X` into a wedge of spheres, one sphere of
dimension `n` for each `n`-cell outside `T`, and the collapse is a homotopy equivalence.

* `TopComb.exists_collapse_sphereWedge`: the quotient map from `X` to the wedge of spheres whose
  only nontrivial fibre is `T`, for an arbitrary subcomplex `T` with this boundary condition.
* `TopComb.nonempty_homotopyEquiv_sphereWedge_of_contractible`: the homotopy equivalence, for a
  contractible subcomplex `T`.
* `TopComb.nonempty_homotopyEquiv_sphereWedge_of_forall_dim`: the case where all cells outside `T`
  have the same dimension `d`; the wedge has one `d`-sphere for each of them.

Nothing is assumed on the number of cells or on the dimension of `X`. The wedge
`TopCat.sphereWedge dim` is the coproduct of pointed spheres `S^{dim j}`, `j ∈ J`; it is a point if
`J` is empty. The homotopy extension property of a subcomplex makes the collapse a homotopy
equivalence; see A. Hatcher, *Algebraic Topology*, Proposition 0.17.
-/

noncomputable section

open Set Metric Topology
open scoped ContinuousMap
open Topology.RelCWComplex Topology.RelCWComplex.Subcomplex

universe u

namespace TopComb

/-! ### The characteristic map of the top cell of a sphere -/

/-- The map from the closed unit ball to the sphere that collapses the boundary to the base point.
-/
private def ballToSphere (d : ℕ) (y : Fin d → ℝ) : TopCat.sphere.{u} d :=
  TopCat.spherePoleHomeomorph.{u} d
    (ULift.up ⟨TauCeti.sphereTopCellMap (Fintype.card_fin (d + 1)) y,
      TauCeti.sphereTopCellMap_mem_sphere (Fintype.card_fin (d + 1)) y⟩)

private theorem continuousOn_ballToSphere (d : ℕ) :
    ContinuousOn (ballToSphere.{u} d) (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (TopCat.spherePoleHomeomorph.{u} d).continuous.comp (continuous_uliftUp.comp
    ((TauCeti.continuousOn_sphereTopCellMap (Fintype.card_fin (d + 1))).domRestrict.subtype_mk
      fun y => TauCeti.sphereTopCellMap_mem_sphere (Fintype.card_fin (d + 1)) y.1))

private theorem ballToSphere_eq_iff {d : ℕ} {y : Fin d → ℝ} :
    ballToSphere.{u} d y = TopCat.sphereBasepoint.{u} d ↔
      TauCeti.sphereTopCellMap (Fintype.card_fin (d + 1)) y =
        TauCeti.spherePole (Fintype.card_fin (d + 1)) := by
  rw [ballToSphere, ← TopCat.spherePoleHomeomorph_pole]
  refine (TopCat.spherePoleHomeomorph.{u} d).injective.eq_iff.trans ⟨fun h => ?_, fun h => ?_⟩
  · exact Subtype.ext_iff.1 (ULift.ext_iff.1 h)
  · exact ULift.ext (Subtype.ext h)

private theorem ballToSphere_of_mem_sphere {d : ℕ} {y : Fin d → ℝ} (hy : y ∈ sphere 0 1) :
    ballToSphere.{u} d y = TopCat.sphereBasepoint.{u} d :=
  ballToSphere_eq_iff.2 (TauCeti.sphereTopCellMap_apply_of_norm_eq_one _
    (mem_sphere_zero_iff_norm.1 hy))

private theorem ballToSphere_ne {d : ℕ} {y : Fin d → ℝ} (hy : y ∈ ball 0 1) :
    ballToSphere.{u} d y ≠ TopCat.sphereBasepoint.{u} d := fun h => by
  have ht := (TauCeti.sphereTopCellMap (Fintype.card_fin (d + 1))).map_source
    (by rwa [TauCeti.sphereTopCellMap_source] : y ∈ _)
  rw [TauCeti.sphereTopCellMap_target] at ht
  exact ht.2 (ballToSphere_eq_iff.1 h)

private theorem injOn_ballToSphere (d : ℕ) : InjOn (ballToSphere.{u} d) (ball 0 1) :=
  fun y hy z hz h => (TauCeti.sphereTopCellMap (Fintype.card_fin (d + 1))).injOn
    (by rwa [TauCeti.sphereTopCellMap_source]) (by rwa [TauCeti.sphereTopCellMap_source])
    (Subtype.ext_iff.1 (ULift.ext_iff.1 ((TopCat.spherePoleHomeomorph.{u} d).injective h)))

private theorem exists_ballToSphere_eq {d : ℕ} {z : TopCat.sphere.{u} d}
    (hz : z ≠ TopCat.sphereBasepoint.{u} d) : ∃ y ∈ ball 0 1, ballToSphere.{u} d y = z := by
  obtain ⟨⟨s, hs⟩, hsz⟩ := (TopCat.spherePoleHomeomorph.{u} d).surjective z
  have ht : (s : EuclideanSpace ℝ (Fin (d + 1))) ∈
      (TauCeti.sphereTopCellMap (Fintype.card_fin (d + 1))).target := by
    rw [TauCeti.sphereTopCellMap_target]
    refine ⟨hs, fun h => hz ?_⟩
    rw [← hsz, ← TopCat.spherePoleHomeomorph_pole]
    exact congrArg _ (ULift.ext (Subtype.ext h))
  refine ⟨(TauCeti.sphereTopCellMap (Fintype.card_fin (d + 1))).symm s, ?_, ?_⟩
  · have := (TauCeti.sphereTopCellMap (Fintype.card_fin (d + 1))).map_target ht
    rwa [TauCeti.sphereTopCellMap_source] at this
  · rw [ballToSphere, ← hsz]
    exact congrArg _ (ULift.ext (Subtype.ext
      ((TauCeti.sphereTopCellMap (Fintype.card_fin (d + 1))).right_inv ht)))

private instance (d : ℕ) : T2Space (TopCat.sphere.{u} d) :=
  inferInstanceAs (T2Space (ULift.{u} (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)))

/-! ### The collapse -/

variable {X : Type u} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]

omit [T2Space X] in
private theorem map_mem_openCell {n : ℕ} (j : cell C n) {y : Fin n → ℝ} (hy : y ∈ ball 0 1) :
    map n j y ∈ openCell n j := ⟨y, hy, rfl⟩

omit [T2Space X] in
private theorem mem_or_exists_cell {J : Type*} (dim : J → ℕ) (κ : ∀ c, cell C (dim c))
    {T : Subcomplex C}
    (hκ : ∀ n (j : cell C n), j ∉ T.I n ↔ ∃ c, (⟨dim c, κ c⟩ : Σ n, cell C n) = ⟨n, j⟩)
    {x : X} (hx : x ∈ C) :
    x ∈ T ∨ ∃ c, ∃ y ∈ ball (0 : Fin (dim c) → ℝ) 1, map (dim c) (κ c) y = x := by
  rw [← union_iUnion_openCell_eq_complex (C := C) (D := D)] at hx
  rcases hx with hx | hx
  · exact Or.inl (T.base_subset hx)
  · obtain ⟨n, j, y, hy, rfl⟩ := mem_iUnion₂.1 hx
    by_cases hj : j ∈ T.I n
    · exact Or.inl ((mem_I_iff_of_mem_openCell T (map_mem_openCell j hy)).1 hj)
    · obtain ⟨c, hc⟩ := (hκ n j).1 hj
      obtain ⟨rfl, hc⟩ := Sigma.mk.inj_iff.1 hc
      obtain rfl := eq_of_heq hc
      exact Or.inr ⟨c, y, hy, rfl⟩

/-- **Collapsing a subcomplex.** Let `T` be a nonempty subcomplex of a (relative) CW complex `C`
containing the boundary of every cell outside `T`, and let `κ c`, `c ∈ J`, be the cells outside `T`,
without repetition, of dimension `dim c`. There is a quotient map from `C` to the wedge of the
spheres `S^{dim c}`, `c ∈ J`, whose only nontrivial fibre is `T`. -/
theorem exists_collapse_sphereWedge {J : Type u} (dim : J → ℕ) (κ : ∀ c, cell C (dim c))
    (T : Subcomplex C)
    (hinj : Function.Injective fun c => (⟨dim c, κ c⟩ : Σ n, cell C n))
    (hκ : ∀ n (j : cell C n), j ∉ T.I n ↔ ∃ c, (⟨dim c, κ c⟩ : Σ n, cell C n) = ⟨n, j⟩)
    (hne : (T : Set X).Nonempty) (hT : ∀ c, cellFrontier (dim c) (κ c) ⊆ T) :
    ∃ q : C(C, TopCat.sphereWedge.{u} dim), IsQuotientMap q ∧
      ∀ x y : C, q x = q y ↔ x = y ∨ (x : X) ∈ T ∧ (y : X) ∈ T := by
  classical
  let b := TauCeti.WedgeSum.base fun c => TopCat.sphereBasepoint.{u} (dim c)
  let i := TauCeti.WedgeSum.incl fun c => TopCat.sphereBasepoint.{u} (dim c)
  -- the map on points
  let q : X → TauCeti.WedgeSum fun c => TopCat.sphereBasepoint.{u} (dim c) := fun x =>
    if h : ∃ c, ∃ y ∈ ball (0 : Fin (dim c) → ℝ) 1, map (dim c) (κ c) y = x then
      i h.choose (ballToSphere (dim h.choose) h.choose_spec.choose) else b
  have hnot : ∀ c (y : Fin (dim c) → ℝ), y ∈ ball 0 1 → map (dim c) (κ c) y ∉ T :=
    fun c y hy h => (hκ _ _).2 ⟨c, rfl⟩ ((mem_I_iff_of_mem_openCell T
      (map_mem_openCell (κ c) hy)).2 h)
  have hqT : ∀ x ∈ T, q x = b := fun x hx =>
    dite_eq_right fun ⟨c, y, hy, h⟩ => hnot c y hy (h ▸ hx)
  have huniq : ∀ c (y : Fin (dim c) → ℝ) c' (y' : Fin (dim c') → ℝ), y ∈ ball 0 1 →
      y' ∈ ball 0 1 → map (dim c') (κ c') y' = map (dim c) (κ c) y →
        i c' (ballToSphere (dim c') y') = i c (ballToSphere (dim c) y) := by
    intro c y c' y' hy hy' he
    obtain rfl : c' = c := hinj (eq_of_not_disjoint_openCell (C := C) (D := D)
      (not_disjoint_iff.2 ⟨_, map_mem_openCell (κ c') hy', he ▸ map_mem_openCell (κ c) hy⟩))
    have : y' = y := (map (dim c') (κ c')).injOn (by rwa [source_eq]) (by rwa [source_eq]) he
    rw [this]
  have hqb : ∀ c (y : Fin (dim c) → ℝ), y ∈ ball 0 1 →
      q (map (dim c) (κ c) y) = i c (ballToSphere (dim c) y) := fun c y hy => by
    have h : ∃ c', ∃ y' ∈ ball (0 : Fin (dim c') → ℝ) 1,
      map (dim c') (κ c') y' = map (dim c) (κ c) y := ⟨c, y, hy, rfl⟩
    exact (dite_eq_left h).trans (huniq c y _ _ hy h.choose_spec.choose_spec.1
      h.choose_spec.choose_spec.2)
  have hqc : ∀ c (y : Fin (dim c) → ℝ), y ∈ closedBall 0 1 →
      q (map (dim c) (κ c) y) = i c (ballToSphere (dim c) y) := fun c y hy => by
    rcases (mem_closedBall.1 hy).lt_or_eq with h | h
    · exact hqb c y h
    · rw [hqT _ (hT c ⟨y, h, rfl⟩), ballToSphere_of_mem_sphere h]
      exact (TauCeti.WedgeSum.incl_apply_self c).symm
  have hne_b : ∀ c (y : Fin (dim c) → ℝ), y ∈ ball 0 1 → i c (ballToSphere (dim c) y) ≠ b :=
    fun c y hy h => ballToSphere_ne hy (TauCeti.WedgeSum.incl_eq_base_iff.1 h)
  have hcont : Continuous fun x : C => q x := by
    rw [TauCeti.continuous_complex_iff]
    refine ⟨fun n j => ?_, ?_⟩
    · by_cases hj : j ∈ T.I n
      · exact (continuous_const (y := b)).congr fun y =>
          (hqT _ (T.closedCell_subset_of_mem hj ⟨y, y.2, rfl⟩)).symm
      · obtain ⟨c, hc⟩ := (hκ n j).1 hj
        obtain ⟨rfl, hc⟩ := Sigma.mk.inj_iff.1 hc
        obtain rfl := eq_of_heq hc
        exact ((i c).continuous.comp (continuousOn_iff_continuous_domRestrict.1
          (continuousOn_ballToSphere (dim c)))).congr fun y => (hqc c y y.2).symm
    · exact (continuous_const (y := b)).congr fun d => (hqT _ (T.base_subset d.2)).symm
  have hsurj : Function.Surjective fun x : C => q x := fun w => by
    induction w using TauCeti.WedgeSum.ind with
    | base =>
      obtain ⟨t, ht⟩ := hne
      exact ⟨⟨t, T.subset_complex ht⟩, hqT t ht⟩
    | incl c z =>
      by_cases hz : z = TopCat.sphereBasepoint.{u} (dim c)
      · obtain ⟨t, ht⟩ := hne
        exact ⟨⟨t, T.subset_complex ht⟩,
          (hqT t ht).trans (TauCeti.WedgeSum.incl_eq_base_iff.2 hz).symm⟩
      · obtain ⟨y, hy, rfl⟩ := exists_ballToSphere_eq hz
        exact ⟨⟨map (dim c) (κ c) y, closedCell_subset_complex (dim c) (κ c)
          (openCell_subset_closedCell _ _ (map_mem_openCell (κ c) hy))⟩, hqb c y hy⟩
  refine ⟨⟨fun x : C => q x, hcont⟩, ?_, fun x y => ⟨fun h => ?_, ?_⟩⟩
  · refine isQuotientMap_iff_isClosed.2 ⟨hsurj, fun S => ⟨fun hS => hS.preimage hcont,
      fun hS => TauCeti.WedgeSum.isClosed_iff.2 fun c => ?_⟩⟩
    -- the preimage in a sphere is the image of a compact subset of the ball, and possibly a point
    let g : closedBall (0 : Fin (dim c) → ℝ) 1 → C := fun y =>
      ⟨map (dim c) (κ c) y, closedCell_subset_complex (dim c) (κ c) ⟨y, y.2, rfl⟩⟩
    have hg : Continuous g :=
      (continuousOn_iff_continuous_domRestrict.1 (continuousOn (dim c) (κ c))).subtype_mk _
    have hs : Continuous fun y : closedBall (0 : Fin (dim c) → ℝ) 1 => ballToSphere.{u} (dim c) y :=
      continuousOn_iff_continuous_domRestrict.1 (continuousOn_ballToSphere (dim c))
    have := isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : Fin (dim c) → ℝ) 1)
    have h₁ : IsClosed
        ((fun y : closedBall (0 : Fin (dim c) → ℝ) 1 => ballToSphere.{u} (dim c) y) ''
          (g ⁻¹' ((fun x : C => q x) ⁻¹' S))) :=
      ((hS.preimage hg).isCompact.image hs).isClosed
    have h₂ : IsClosed {z : TopCat.sphere.{u} (dim c) |
        z = TopCat.sphereBasepoint.{u} (dim c) ∧ b ∈ S} := by
      by_cases hb : b ∈ S
      · simp only [hb, and_true]
        exact isClosed_singleton
      · simp only [hb, and_false, ofPred_false]
        exact isClosed_empty
    convert h₁.union h₂ using 1
    ext z
    constructor
    · intro hz
      by_cases hz' : z = TopCat.sphereBasepoint.{u} (dim c)
      · refine Or.inr ⟨hz', ?_⟩
        have hzb : i c z = b := TauCeti.WedgeSum.incl_eq_base_iff.2 hz'
        exact Set.mem_of_eq_of_mem hzb.symm hz
      · obtain ⟨y, hy, rfl⟩ := exists_ballToSphere_eq hz'
        refine Or.inl ⟨⟨y, ball_subset_closedBall hy⟩, ?_, rfl⟩
        change q (map (dim c) (κ c) y) ∈ S
        rw [hqb c y hy]
        exact hz
    · rintro (⟨y, hy, rfl⟩ | ⟨rfl, hb⟩)
      · change q (map (dim c) (κ c) y) ∈ S at hy
        rw [hqc c y y.2] at hy
        exact hy
      · have hzb : i c (TopCat.sphereBasepoint.{u} (dim c)) = b :=
          TauCeti.WedgeSum.incl_apply_self c
        change i c (TopCat.sphereBasepoint.{u} (dim c)) ∈ S
        rw [hzb]
        exact hb
  · change q x = q y at h
    rcases mem_or_exists_cell dim κ hκ x.2 with hx | ⟨c, v, hv, hx⟩ <;>
      rcases mem_or_exists_cell dim κ hκ y.2 with hy | ⟨c', v', hv', hy⟩
    · exact Or.inr ⟨hx, hy⟩
    · rw [hqT _ hx, ← hy, hqb c' v' hv'] at h
      exact absurd h.symm (hne_b c' v' hv')
    · rw [hqT _ hy, ← hx, hqb c v hv] at h
      exact absurd h (hne_b c v hv)
    · rw [← hx, ← hy, hqb c v hv, hqb c' v' hv', TauCeti.WedgeSum.incl_eq_incl_iff] at h
      rcases h with ⟨h, -⟩ | h
      · exact absurd h (ballToSphere_ne hv)
      · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
        have := injOn_ballToSphere _ hv hv' (eq_of_heq h)
        exact Or.inl (Subtype.ext (by rw [← hx, ← hy, this]))
  · rintro (rfl | ⟨hx, hy⟩)
    · rfl
    · exact (hqT _ hx).trans (hqT _ hy).symm

/-- **Collapsing a contractible subcomplex.** Let `T` be a contractible subcomplex of a CW complex
`C` containing the boundary of every cell outside `T`, and let `κ c`, `c ∈ J`, be the cells outside
`T`, without repetition, of dimension `dim c`. Then `C` is homotopy equivalent to the wedge of the
spheres `S^{dim c}`, `c ∈ J`. -/
theorem nonempty_homotopyEquiv_sphereWedge_of_contractible {J : Type u} (dim : J → ℕ)
    (κ : ∀ c, cell C (dim c)) (T : Subcomplex C) [ContractibleSpace T]
    (hinj : Function.Injective fun c => (⟨dim c, κ c⟩ : Σ n, cell C n))
    (hκ : ∀ n (j : cell C n), j ∉ T.I n ↔ ∃ c, (⟨dim c, κ c⟩ : Σ n, cell C n) = ⟨n, j⟩)
    (hT : ∀ c, cellFrontier (dim c) (κ c) ⊆ T) :
    Nonempty (C ≃ₕ TopCat.sphereWedge.{u} dim) := by
  have hne : (T : Set X).Nonempty := nonempty_coe_sort.1 (inferInstanceAs (Nonempty T))
  obtain ⟨q, hq, hqT⟩ := exists_collapse_sphereWedge dim κ T hinj hκ hne hT
  have e : (Subtype.val ⁻¹' (T : Set X) : Set C) ≃ₜ T :=
    IsEmbedding.subtypeVal.homeomorphOfSubsetRange (T.subset_complex.trans Subtype.range_coe.ge)
  have : ContractibleSpace (Subtype.val ⁻¹' (T : Set X) : Set C) := e.contractibleSpace
  exact ⟨T.hasHomotopyExtensionProperty.collapseHomotopyEquiv hq hqT⟩

/-- **Collapsing a contractible subcomplex, one dimension.** If `T` is a contractible subcomplex of
a CW complex `C` that contains all cells of `C` except some cells of dimension `d`, then `C` is
homotopy equivalent to a wedge of `d`-spheres, one for each `d`-cell outside `T`. -/
theorem nonempty_homotopyEquiv_sphereWedge_of_forall_dim (T : Subcomplex C) [ContractibleSpace T]
    (d : ℕ) (hT : ∀ n (j : cell C n), n ≠ d → j ∈ T.I n) :
    Nonempty (C ≃ₕ TopCat.sphereWedge.{u} fun _ : {j : cell C d // j ∉ T.I d} => d) := by
  refine nonempty_homotopyEquiv_sphereWedge_of_contractible _ (fun c => c.1) T ?_ ?_ ?_
  · intro c c' h
    exact Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
  · refine fun n j => ⟨fun hj => ?_, ?_⟩
    · obtain rfl : n = d := by
        by_contra h
        exact hj (hT n j h)
      exact ⟨⟨j, hj⟩, rfl⟩
    · rintro ⟨c, hc⟩
      obtain ⟨rfl, hc⟩ := Sigma.mk.inj_iff.1 hc
      obtain rfl := eq_of_heq hc
      exact c.2
  · intro c
    obtain ⟨I, hI⟩ := cellFrontier_subset_base_union_finite_closedCell (C := C) (D := D) d c.1
    refine hI.trans (union_subset T.base_subset ?_)
    simp only [iUnion_subset_iff]
    exact fun m hm j' _ => T.closedCell_subset_of_mem (hT m j' hm.ne)

end TopComb
