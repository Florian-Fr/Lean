module

public import TopComb.Dimension.ManifoldDimension
public import TopComb.Morse.Main
public import TauCeti.Topology.CWComplex.Classical.Skeleton.CellMap

@[expose] public section

/-!
# Morse maps of CW complexes

Let `M` be an acyclic matching on the cells of a finite CW complex `C` whose matched pairs are
regular. The main theorem of discrete Morse theory gives a CW complex `W` with one cell for each
critical cell of `M` and a homotopy equivalence `h : C ≃ₕ W`. This module constructs `W` and `h`
such that `h` is cellular and determines the cells of `W`:

* `h` carries the characteristic map of a critical cell to that of the corresponding cell of `W`;
* `h` maps the closed upper cell of a matched pair to a skeleton of smaller dimension.

A map with these properties is a Morse map (`TopComb.IsMorseMap`). It is constructed one cell at a
time: a critical cell is attached along the composition of its attaching map with the map that is
already constructed, and a free pair is removed by a retraction that maps the closed upper cell into
its boundary. `TopComb.Morse.IncidenceChains` computes the incidence numbers of `W` from these
properties.

## Main results

* `TopComb.CellPoset.IsRegularPair.dim_eq`: if `(a, b)` is a regular pair and `b` covers `a`, then
  the dimensions differ by one.
* `TopComb.DeformsOnto.exists_retraction_union`: a strong deformation retraction of a closed subset
  extends to a union, with control of the closed subset.
* `TopComb.HasMorseModel.insert`, `TopComb.HasMorseModel.of_freePair`: the two steps.
* `TopComb.PosetMatching.IsAcyclic.hasMorseModel`: the existence of Morse maps.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Theorem 11.13.
* R. Forman, *Morse theory for cell complexes*, Adv. Math. 134 (1998), 90–145.
-/

open Set Metric Topology Topology.RelCWComplex Relation TauCeti CategoryTheory CategoryTheory.Limits
open scoped ContinuousMap unitInterval

namespace TopComb

universe u

variable {X : Type u} [TopologicalSpace X]

/-! ### Deformations of a union -/

/-- Let `Y` and `K` be closed subsets of a space, such that `Y ∩ K` is a strong deformation retract
of `K`. Then there is a homotopy equivalence from `Y ∪ K` to `Y` that is the identity on `Y` and
maps `K` into itself. -/
theorem DeformsOnto.exists_retraction_union {Y K E : Set X} (hY : IsClosed Y) (hK : IsClosed K)
    (hE : E = Y ∪ K) (h : DeformsOnto K (Y ∩ K)) :
    ∃ r : E ≃ₕ Y, (∀ z : E, (z : X) ∈ Y → (r z : X) = z) ∧
      ∀ z : E, (z : X) ∈ K → (r z : X) ∈ K := by
  classical
  subst hE
  obtain ⟨-, H, H0, H1, Hf⟩ := h
  let Z : Set X := Y ∪ K
  let F : I × Z → Z := fun p =>
    if hz : (p.2 : X) ∈ K then ⟨H (p.1, ⟨p.2, hz⟩), Or.inr (H (p.1, ⟨p.2, hz⟩)).2⟩ else p.2
  have hFK : ∀ t (z : Z) (hz : (z : X) ∈ K), (F (t, z) : X) = H (t, ⟨z, hz⟩) := fun t z hz => by
    simp [F, hz]
  have hFY : ∀ t (z : Z), (z : X) ∈ Y → F (t, z) = z := fun t z hz => by
    by_cases hzK : (z : X) ∈ K
    · exact Subtype.ext ((hFK t z hzK).trans (congrArg Subtype.val (Hf t ⟨z, hzK⟩ ⟨hz, hzK⟩)))
    · simp [F, hzK]
  have hF : Continuous F := by
    have hA : IsClosed {p : I × Z | (p.2 : X) ∈ Y} := hY.preimage (by fun_prop)
    have hB : IsClosed {p : I × Z | (p.2 : X) ∈ K} := hK.preimage (by fun_prop)
    have hc : {p : I × Z | (p.2 : X) ∈ Y} ∪ {p : I × Z | (p.2 : X) ∈ K} = univ :=
      eq_univ_of_forall fun p => p.2.2
    rw [← continuousOn_univ, ← hc]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hA hB
    · exact continuous_snd.continuousOn.congr fun p hp => hFY p.1 p.2 hp
    · rw [continuousOn_iff_continuous_domRestrict]
      refine continuous_induced_rng.mpr ?_
      have : Continuous fun p : {p : I × Z | (p.2 : X) ∈ K} =>
          ((H (p.1.1, ⟨p.1.2, p.2⟩) : K) : X) := by fun_prop
      exact this.congr fun p => (hFK p.1.1 p.1.2 p.2).symm
  have hF0 : ∀ z, F (0, z) = z := fun z => by
    by_cases hz : (z : X) ∈ K
    · exact Subtype.ext ((hFK 0 z hz).trans (congrArg Subtype.val (H0 _)))
    · simp [F, hz]
  have hF1 : ∀ z, (F (1, z) : X) ∈ Y := fun z => by
    rcases z.2 with hz | hz
    · rw [hFY 1 z hz]
      exact hz
    · rw [hFK 1 z hz]
      exact (H1 _).1
  let r : C(Z, Y) := ⟨fun z => ⟨F (1, z), hF1 z⟩, by fun_prop⟩
  let i : C(Y, Z) := ContinuousMap.inclusion subset_union_left
  have hri : r.comp i = ContinuousMap.id Y :=
    ContinuousMap.ext fun y => Subtype.ext (congrArg (fun z : Z => (z : X)) (hFY 1 (i y) y.2))
  have hir : (ContinuousMap.id Z).Homotopic (i.comp r) := ⟨⟨⟨F, hF⟩, hF0, fun _ => rfl⟩⟩
  refine ⟨⟨r, i, hir.symm, hri ▸ .refl _⟩, fun z hz => congrArg Subtype.val (hFY 1 z hz),
    fun z hz => ?_⟩
  exact (congrArg (· ∈ K) (hFK 1 z hz)).mpr (H (1, ⟨z, hz⟩)).2

variable [T2Space X]

namespace CellPoset

/-! ### The dimensions of a regular pair -/

/-- If the characteristic map of a cell is injective on the closed ball, then its attaching map is
injective. -/
theorem cellAttachingMap_injective_of_injOn {C D : Set X} [RelCWComplex C D] {n : ℕ}
    {j : RelCWComplex.cell C n}
    (h : InjOn (map n j) (closedBall 0 1)) : Function.Injective (cellAttachingMap j) :=
  fun x y hxy => (TopCat.isClosedEmbedding_diskBoundaryInclusion n).injective
    ((diskHomeomorphClosedBall n).injective (Subtype.ext (h (Subtype.prop _) (Subtype.prop _)
      ((coe_cellAttachingMap_apply j x).symm.trans ((congrArg Subtype.val hxy).trans
        (coe_cellAttachingMap_apply j y))))))

/-- **The dimensions of a matched pair.** If `(a, b)` is a regular pair and `b` covers `a` in the
poset of cells, then the dimension of `b` is one more than that of `a`: the open cell of `a` is an
open subset of the boundary sphere of `b`. -/
theorem IsRegularPair.dim_eq {C D : Set X} [RelCWComplex C D] {a b : CellPoset C}
    (h : IsRegularPair a b) (hab : a ⋖ b) : b.dim = a.dim + 1 := by
  let E : Subcomplex C := subcomplex {x | ¬ a ≤ x} fun y x hxy hy hx => hy (hx.trans hxy)
  have hE : cells E = {x | ¬ a ≤ x} := cells_subcomplex _ _
  have haE : Disjoint (E : Set X) a.openCell := disjoint_openCell_of_notMem fun h => by
    rw [hE] at h
    exact h le_rfl
  have hfr : b.frontier ⊆ E ∪ a.openCell := fun p hp => by
    have hpC : p ∈ C := closedCell_subset_complex _ _ (cellFrontier_subset_closedCell _ _ hp)
    rcases mem_iff.mp hpC with hpD | ⟨x, hx⟩
    · exact Or.inl (E.base_subset hpD)
    · by_cases hax : a ≤ x
      · have hxb := lt_of_frontier ⟨p, hx, hp⟩
        rcases hab.eq_or_eq hax hxb.le with rfl | rfl
        · exact Or.inr hx
        · exact (hxb.ne rfl).elim
      · exact Or.inl (mem_subcomplex_iff.mpr (Or.inr ⟨x, hE ▸ hax, hx⟩))
  obtain ⟨m, i⟩ := a
  obtain ⟨n, j⟩ := b
  have hmn : m < n := dim_strictMono hab.lt
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  -- The attaching map of `b` is an embedding of the sphere of dimension `k`.
  let f : TopCat.diskBoundary.{u} (k + 1) → X := fun z => (cellAttachingMap j z : X)
  have hfc : Continuous f := by fun_prop
  have hfi : Function.Injective f :=
    Subtype.val_injective.comp (cellAttachingMap_injective_of_injOn h.injOn_upper)
  have hfe : IsClosedEmbedding f := hfc.isClosedEmbedding hfi
  have hfr' : range f = cellFrontier (k + 1) j := range_cellAttachingMap j
  -- The open cell of `a` corresponds to an open subset of this sphere.
  have hopen : IsOpen (f ⁻¹' RelCWComplex.openCell m i) := by
    have : f ⁻¹' RelCWComplex.openCell m i = f ⁻¹' (E : Set X)ᶜ := by
      ext z
      have hz : f z ∈ cellFrontier (k + 1) j := hfr' ▸ mem_range_self z
      exact ⟨fun hz' hzE => haE.le_bot ⟨hzE, hz'⟩, fun hzE => (hfr hz).resolve_left hzE⟩
    rw [this]
    exact E.closed.isOpen_compl.preimage hfc
  let e₀ : EuclideanSpace ℝ (Fin m) ≃ₜ ball (0 : Fin m → ℝ) 1 :=
    (EuclideanSpace.equiv (Fin m) ℝ).toHomeomorph.trans Homeomorph.unitBall
  let g₀ : EuclideanSpace ℝ (Fin m) → X := fun v => map m i (e₀ v)
  have hg₀ : IsEmbedding g₀ := by
    let c : closedBall (0 : Fin m → ℝ) 1 → X := fun x => map m i x
    have hc : IsClosedEmbedding c := (continuousOn m i).domRestrict.isClosedEmbedding
      fun x y hxy => Subtype.ext (h.injOn_lower x.2 y.2 hxy)
    exact hc.isEmbedding.comp ((IsEmbedding.inclusion ball_subset_closedBall).comp
      e₀.isEmbedding)
  have hg₀r : range g₀ = RelCWComplex.openCell m i := by
    ext x
    constructor
    · rintro ⟨v, rfl⟩
      exact mem_image_of_mem _ (e₀ v).2
    · rintro ⟨y, hy, rfl⟩
      exact ⟨e₀.symm ⟨y, hy⟩, by simp [g₀]⟩
  have hsub : range g₀ ⊆ range f := hg₀r.subset.trans (h.openCell_subset.trans hfr'.superset)
  choose g hg using fun v => hsub (mem_range_self v)
  have hgr : range g = f ⁻¹' RelCWComplex.openCell m i := by
    ext z
    rw [mem_preimage, ← hg₀r]
    exact ⟨fun ⟨v, hv⟩ => ⟨v, by rw [← hg v, hv]⟩, fun ⟨v, hv⟩ => ⟨v, hfi (by rw [hg v, hv])⟩⟩
  have hge : IsOpenEmbedding g := ⟨hfe.isEmbedding.of_comp_iff.mp (by
    convert hg₀ using 1
    exact funext hg), hgr ▸ hopen⟩
  have h₁ : IsLocallyEuclideanAt (g 0) m := ⟨g, hge, mem_range_self 0⟩
  have h₂ : IsLocallyEuclideanAt (g 0) k := by
    let s : TopCat.diskBoundary.{u} (k + 1) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 :=
      Homeomorph.ulift
    refine IsLocallyEuclideanAt.of_map s.isOpenEmbedding ?_
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) := ⟨by simp⟩
    simpa using isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin k))
      (s (g 0))
  exact congrArg (· + 1) (h₂.eq h₁)

end CellPoset

open CellPoset

/-! ### Cellular maps that respect a matching -/

section MorseMap

variable {C : Set X} [CWComplex C]

/-- Let `M` be a matching on the cells of a CW complex `C`, let `Z` be a subset of `C` and `S` a set
of cells. A map `h` from `Z` to a CW complex `W` is a *Morse map*, for a family `j` that assigns to
each cell of `S` a cell of `W` of the same dimension, if

* `h` is cellular;
* `h` carries the characteristic map of each cell `c` of `S` to the characteristic map of `j c`;
* `h` maps the upper cell `M.up a` of each matched pair in `Z` to the skeleton of `W` of smaller
  dimension;
* the cells `j c` are pairwise different and are all cells of `W`. -/
structure IsMorseMap (M : PosetMatching (CellPoset C)) {Z : Set X} {S : Set (CellPoset C)}
    {W : Type u} [TopologicalSpace W] [T2Space W] [CWComplex (univ : Set W)] (h : Z → W)
    (j : ∀ c ∈ S, cell (univ : Set W) c.dim) : Prop where
  /-- The map is cellular. -/
  cellular : ∀ (n : ℕ) (p : Z), (p : X) ∈ skeletonLT C (n : ℕ∞) →
    h p ∈ skeletonLT (univ : Set W) (n : ℕ∞)
  /-- The characteristic maps of the cells of `S` are carried to those of the cells of `W`. -/
  map_eq : ∀ (c : CellPoset C) (hc : c ∈ S), ∀ x ∈ closedBall (0 : Fin c.dim → ℝ) 1,
    ∀ hx : map c.dim c.cell x ∈ Z, h ⟨map c.dim c.cell x, hx⟩ = map c.dim (j c hc) x
  /-- The upper cells of matched pairs are mapped to a skeleton of smaller dimension. -/
  up_mem : ∀ a ∈ M.lower, (M.up a).closedCell ⊆ Z → ∀ p : Z, (p : X) ∈ (M.up a).closedCell →
    h p ∈ skeletonLT (univ : Set W) ((M.up a).dim : ℕ∞)
  /-- The cells of `W` correspond to the elements of `S`. -/
  bijective : Function.Bijective
    fun c : S => (⟨c.1.dim, j c.1 c.2⟩ : CellPoset (univ : Set W))

/-- The subset `Z` of a CW complex has a Morse model with cells `S`: there is a homotopy equivalence
from `Z` to a CW complex that is a Morse map and gives a bijection of `S` with the cells. -/
def HasMorseModel (M : PosetMatching (CellPoset C)) (Z : Set X) (S : Set (CellPoset C)) : Prop :=
  ∃ (W : Type u) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CWComplex (univ : Set W))
    (h : Z ≃ₕ W) (j : ∀ c ∈ S, cell (univ : Set W) c.dim), IsMorseMap M h j

variable {M : PosetMatching (CellPoset C)}

/-- **Attaching a critical cell.** Let `E` be a subcomplex with exactly one cell `c` more than the
subcomplex `E'`, and let `c` be critical. A Morse model of `E'` extends to one of `E` with one more
cell, whose attaching map is the composition of that of `c` with the Morse map. -/
theorem HasMorseModel.insert {E E' : CWComplex.Subcomplex C} {S : Set (CellPoset C)}
    (h : HasMorseModel M (E' : Set X) S) {c : CellPoset C} (hcS : c ∉ S)
    (hSE : S ⊆ cells E') (hc : c ∉ cells E') (hcM : c ∈ M.critical)
    (hE : cells E = cells E' ∪ {c}) : HasMorseModel M (E : Set X) (insert c S) := by
  classical
  obtain ⟨W, _, _, _, e, j, he⟩ := h
  have hEE' : (E : Set X) = (E' : Set X) ∪ c.openCell := by
    rw [coe_eq_union hE, biUnion_singleton]
  have hsub : (E' : Set X) ⊆ E := hEE' ▸ subset_union_left
  have hcE : c ∈ cells E := hE ▸ Or.inr rfl
  have hfr : c.frontier ⊆ E' := fun p hp => by
    have hpE : p ∈ (E : Set X) := closedCell_subset hcE (cellFrontier_subset_closedCell _ _ hp)
    rw [hEE'] at hpE
    exact hpE.resolve_right fun h => c.disjoint_frontier_openCell.le_bot ⟨hp, h⟩
  have hdisj : Disjoint (E' : Set X) c.openCell := disjoint_openCell_of_notMem hc
  let d : PUnit.{u + 1} → ℕ := fun _ => c.dim
  let D : ℕ → Type u := fun n => TopCat.disk.{u} n
  let B : ℕ → Type u := fun n => TopCat.diskBoundary.{u} n
  let θ := diskHomeomorphClosedBall.{u} c.dim
  let a : ∀ i, C(TopCat.diskBoundary.{u} (d i), E') := fun _ =>
    ⟨fun x => ⟨(cellAttachingMap c.cell x : X), hfr ((range_cellAttachingMap c.cell).subset
      ⟨x, rfl⟩)⟩, by fun_prop⟩
  let b : ∀ i, C(TopCat.diskBoundary.{u} (d i), W) := fun i => e.toFun.comp (a i)
  have hb : ∀ i x, b i x ∈ (skeletonLT (univ : Set W) (d i) : Set W) := fun i x =>
    he.cellular c.dim (a i x) (cellAttachingMap c.cell x).2
  let _ := sigmaDiskRelCWComplex.{u} d
  let S₀ : Set (Σ i, TopCat.disk.{u} (d i)) := univ.sigma fun i => (univ : Set (TopCat.disk (d i)))
  let Φ : C(S₀, E) := ⟨fun x => ⟨map c.dim c.cell (θ x.1.2),
      closedCell_subset hcE (mem_image_of_mem _ (θ x.1.2).2)⟩, by
    have h : Continuous fun x : (Σ i, TopCat.disk.{u} (d i)) => map c.dim c.cell (θ x.2) :=
      continuous_sigma fun _ => (continuousOn _ c.cell).domRestrict.comp θ.continuous
    exact (h.comp continuous_subtype_val).subtype_mk _⟩
  have hcpt : ∀ i, CompactSpace (TopCat.disk.{u} (d i)) := fun i =>
    (diskHomeomorphClosedBall (d i)).symm.compactSpace
  have : CompactSpace S₀ := isCompact_iff_compactSpace.mp (by
    change IsCompact (univ.sigma fun i => (univ : Set (TopCat.disk (d i))))
    rw [sigma_univ, preimage_univ]
    exact isCompact_univ)
  have hrange : ∀ x : S₀, x ∈ range (relCWBaseInclusion S₀) ↔
      x.1.2 ∈ range (TopCat.diskBoundaryInclusion.{u} c.dim) := by
    intro x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.2.2
    · intro hx
      exact ⟨⟨x.1, trivial, hx⟩, rfl⟩
  have hball : ∀ x : TopCat.disk.{u} c.dim, x ∉ range (TopCat.diskBoundaryInclusion c.dim) →
      (θ x : Fin c.dim → ℝ) ∈ ball (0 : Fin c.dim → ℝ) 1 := fun x hx => by
    refine mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp (θ x).2) fun h => ?_)
    exact hx ((norm_diskHomeomorphClosedBall_eq_one_iff _).mp h)
  have hΦE' : ∀ x, (Φ x : X) ∈ (E' : Set X) → x ∈ range (relCWBaseInclusion S₀) := by
    intro x hx
    rw [hrange]
    by_contra h
    exact hdisj.le_bot ⟨hx, mem_image_of_mem _ (hball _ h)⟩
  have hball' : ∀ x : S₀, (Φ x : X) ∉ (E' : Set X) →
      (θ x.1.2 : Fin c.dim → ℝ) ∈ ball (0 : Fin c.dim → ℝ) 1 := fun x hx => by
    refine mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp (θ x.1.2).2)
      fun h => hx (hfr (mem_image_of_mem _ (mem_sphere_zero_iff_norm.mpr h))))
  let k : C(E', E) := ContinuousMap.inclusion hsub
  have hpo : IsPushout (relCWBaseInclusion S₀) (TopCat.ofHom (sigmaDiskAttachingMap a))
      (TopCat.ofHom Φ) (TopCat.ofHom k) := by
    refine isPushout_of_isClosedMap ?_ ?_ Φ.continuous.isClosedMap ?_ ?_ ?_
    · ext x
      obtain ⟨⟨i, s⟩, rfl⟩ := (sigmaDiskBoundaryHomeomorph d).symm.surjective x
      change map c.dim c.cell (θ ((sigmaDiskBoundaryHomeomorph d).symm ⟨i, s⟩ :
          Σ i, TopCat.disk.{u} (d i)).2) =
        (sigmaDiskAttachingMap a ((sigmaDiskBoundaryHomeomorph d).symm ⟨i, s⟩) : X)
      rw [sigmaDiskAttachingMap_apply, coe_sigmaDiskBoundaryHomeomorph_symm_apply]
      exact (coe_cellAttachingMap_apply c.cell s).symm
    · exact (IsClosedEmbedding.inclusion hsub (E'.closed.preimage continuous_subtype_val))
    · refine eq_univ_of_forall fun z => ?_
      obtain ⟨z, hz⟩ := z
      rcases (hEE' ▸ hz : z ∈ (E' : Set X) ∪ c.openCell) with hz' | ⟨x, hx, rfl⟩
      · exact Or.inl ⟨⟨z, hz'⟩, rfl⟩
      · refine Or.inr ⟨⟨⟨PUnit.unit, θ.symm ⟨x, ball_subset_closedBall hx⟩⟩, trivial, trivial⟩, ?_⟩
        refine Subtype.ext ?_
        change map c.dim c.cell (θ (θ.symm _)) = _
        rw [θ.apply_symm_apply]
    · intro x y hxy
      exact hΦE' x (by rw [show Φ x = k y from hxy]; exact y.2)
    · intro x y hxy
      have hxy' : Φ x = Φ y := hxy
      by_cases hx : (Φ x : X) ∈ (E' : Set X)
      · exact Or.inr ⟨hΦE' x hx, hΦE' y (hxy' ▸ hx)⟩
      · refine Or.inl (Subtype.ext (Sigma.ext rfl (heq_of_eq (θ.injective (Subtype.ext ?_)))))
        refine (map c.dim c.cell).injOn (by rw [source_eq]; exact hball' x hx) ?_
          (congrArg Subtype.val hxy')
        rw [source_eq]
        exact hball' y (hxy' ▸ hx)
  have hab : ∀ x, e (sigmaDiskAttachingMap a x) = sigmaDiskAttachingMap b x := fun x => by
    obtain ⟨⟨i, s⟩, rfl⟩ := (sigmaDiskBoundaryHomeomorph d).symm.surjective x
    rw [sigmaDiskAttachingMap_apply, sigmaDiskAttachingMap_apply]
    rfl
  obtain ⟨F, hFk, hFΦ⟩ := exists_homotopyEquiv_of_isPushout_of_eq hpo
    (IsPushout.of_hasPushout (relCWBaseInclusion S₀) (TopCat.ofHom (sigmaDiskAttachingMap b)))
    (isEmbedding_relCWBaseInclusion S₀) (hasHomotopyExtensionProperty_range_relCWBaseInclusion S₀)
    e hab
  let _ := sigmaDiskAdjunctionCWComplex d b hb
  let P := relCWAdjunctionSpace S₀ (sigmaDiskAttachingMap b)
  let q : W → P := pushout.inr (relCWBaseInclusion S₀) (TopCat.ofHom (sigmaDiskAttachingMap b))
  let ε := sigmaDiskAdjunctionCWComplexCellEquiv d b hb
  -- The cells of the new complex.
  let J : ∀ c' ∈ Insert.insert c S, cell (univ : Set P) c'.dim := fun c' hc' =>
    if h : c' ∈ S then (ε c'.dim).symm (.inl (j c' h))
    else (ε c'.dim).symm (.inr ⟨PUnit.unit, (congrArg dim (hc'.resolve_right h)).symm⟩)
  have hJS : ∀ (c' : CellPoset C) (h : c' ∈ S), J c' (Or.inr h) = (ε c'.dim).symm (.inl (j c' h)) :=
    fun c' h => dite_eq_left h
  have hJc : J c (Or.inl rfl) = (ε c.dim).symm (.inr ⟨PUnit.unit, rfl⟩) := dite_eq_right hcS
  have hqs : ∀ (n : ℕ) (w : W), w ∈ skeletonLT (univ : Set W) (n : ℕ∞) →
      q w ∈ skeletonLT (univ : Set P) (n : ℕ∞) := fun n w hw => by
    rcases RelCWComplex.mem_skeletonLT_iff.1 hw with hw | ⟨l, hl, k, x, hx, rfl⟩
    · exact hw.elim
    · refine RelCWComplex.mem_skeletonLT_iff.2 (.inr ⟨l, hl, (ε l).symm (.inl k), x, hx, ?_⟩)
      exact sigmaDiskAdjunctionCWComplex_map_inl d b hb l k x
  have hFE' : ∀ (p : X) (hp : p ∈ (E' : Set X)), F ⟨p, hsub hp⟩ = q (e ⟨p, hp⟩) := fun p hp =>
    hFk ⟨p, hp⟩
  have hFc : ∀ x ∈ closedBall (0 : Fin c.dim → ℝ) 1, ∀ hx : map c.dim c.cell x ∈ (E : Set X),
      F ⟨map c.dim c.cell x, hx⟩ = map c.dim (J c (Or.inl rfl)) x := fun x hx hx' => by
    rw [hJc]
    refine Eq.trans ?_ (sigmaDiskAdjunctionCWComplex_map_inr d b hb PUnit.unit ⟨x, hx⟩).symm
    refine Eq.trans (congrArg F (Subtype.ext ?_)) (hFΦ ⟨⟨PUnit.unit, θ.symm ⟨x, hx⟩⟩, trivial,
      trivial⟩)
    change _ = map c.dim c.cell (θ (θ.symm _))
    rw [θ.apply_symm_apply]
  refine
    ⟨P, inferInstance, inferInstance, sigmaDiskAdjunctionCWComplex d b hb, F, J, ?_, ?_, ?_, ?_⟩
  · rintro n ⟨p, hp⟩ hpn
    rcases (hEE' ▸ hp : p ∈ (E' : Set X) ∪ c.openCell) with hp' | ⟨x, hx, rfl⟩
    · exact (hFE' p hp').symm ▸ hqs n _ (he.cellular n ⟨p, hp'⟩ hpn)
    · have hcn : c.dim < n := by
        by_contra h
        exact notMem_skeletonLT_of_mem_openCell c.dim (mem_image_of_mem _ hx)
          (skeletonLT_mono (by exact_mod_cast not_lt.mp h) hpn)
      rw [hFc x (ball_subset_closedBall hx) hp]
      exact skeletonLT_mono (by exact_mod_cast hcn) (map_mem_skeletonLT_succ _
        (mem_closedBall_zero_iff.mp (ball_subset_closedBall hx)))
  · intro c' hc' x hx hxE
    by_cases h : c' ∈ S
    · have hx' : map c'.dim c'.cell x ∈ (E' : Set X) :=
        closedCell_subset (hSE h) (mem_image_of_mem _ hx)
      rw [hFE' _ hx', he.map_eq c' h x hx hx', hJS c' h]
      exact (sigmaDiskAdjunctionCWComplex_map_inl d b hb c'.dim (j c' h) x).symm
    · obtain rfl := hc'.resolve_right h
      exact hFc x hx hxE
  · rintro a₁ ha₁ hsubE ⟨p, hp⟩ hpa
    have hup : M.up a₁ ∈ cells E' := by
      have h1 : M.up a₁ ∈ cells E := by
        by_contra h
        obtain ⟨y, hy⟩ := (M.up a₁).openCell_nonempty
        exact (disjoint_openCell_of_notMem h).le_bot
          ⟨hsubE (openCell_subset_closedCell _ _ hy), hy⟩
      rw [hE] at h1
      exact h1.resolve_right fun h => hcM.2 (h ▸ PosetMatching.up_mem_upper ha₁)
    have hp' := closedCell_subset hup hpa
    exact (hFE' p hp').symm ▸ hqs _ _ (he.up_mem a₁ ha₁ (closedCell_subset hup) ⟨p, hp'⟩ hpa)
  · -- The old cells, and one new cell.
    let G : CellPoset (univ : Set W) → CellPoset (univ : Set P) := fun w =>
      ⟨w.dim, (ε w.dim).symm (.inl w.cell)⟩
    let H : CellPoset (univ : Set P) → Option (CellPoset (univ : Set W)) := fun w =>
      ((ε w.dim) w.cell).elim (fun k => some ⟨w.dim, k⟩) fun _ => none
    have hHG : ∀ w, H (G w) = some w := fun w => by simp [H, G]
    have hHc : H ⟨c.dim, J c (Or.inl rfl)⟩ = none := by simp [H, hJc]
    have hGj : ∀ (c' : CellPoset C) (h : c' ∈ S),
        (⟨c'.dim, J c' (Or.inr h)⟩ : CellPoset (univ : Set P)) =
          G ⟨c'.dim, j c' h⟩ := fun c' h => by
      rw [hJS c' h]
    constructor
    · rintro ⟨x, rfl | hx⟩ ⟨y, rfl | hy⟩ hxy
      · rfl
      · have := (congrArg H (hxy.trans (hGj y hy))).symm.trans hHc
        rw [hHG] at this
        cases this
      · have := (congrArg H ((hGj x hx).symm.trans hxy)).trans hHc
        rw [hHG] at this
        cases this
      · have := congrArg H ((hGj x hx).symm.trans (hxy.trans (hGj y hy)))
        rw [hHG, hHG] at this
        have h := he.bijective.1 (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) (Option.some.inj this)
        exact Subtype.ext (congrArg (fun z : S => (z : CellPoset C)) h)
    · rintro ⟨m, k⟩
      obtain ⟨k' | ⟨_, rfl⟩, rfl⟩ := (ε m).symm.surjective k
      · obtain ⟨⟨x, hx⟩, hxk⟩ := he.bijective.2 ⟨m, k'⟩
        exact ⟨⟨x, Or.inr hx⟩, (hGj x hx).trans (congrArg G hxk)⟩
      · exact ⟨⟨c, Or.inl rfl⟩, congrArg (CellPoset.mk c.dim) hJc⟩

/-- **Removing a free pair.** Let the subcomplex `E'` be obtained from `E` by the removal of a
matched pair of `M` that is a free pair. A Morse model of `E'` is one of `E`: the Morse map is
composed with a retraction of `E` onto `E'` that maps the closed upper cell into its boundary. -/
theorem HasMorseModel.of_freePair {E E' : CWComplex.Subcomplex C} {S : Set (CellPoset C)}
    (h : HasMorseModel M (E' : Set X) S) (hSE : S ⊆ cells E') {a : CellPoset C} (ha : a ∈ M.lower)
    (hab : IsFreePair E a (M.up a)) (hE : cells E' = cells E \ {a, M.up a}) :
    HasMorseModel M (E : Set X) S := by
  obtain ⟨W, _, _, _, e, j, he⟩ := h
  set b := M.up a with hb
  have ha' : a ∉ cells E' := fun h => (hE ▸ h).2 (Or.inl rfl)
  have hb' : b ∉ cells E' := fun h => (hE ▸ h).2 (Or.inr rfl)
  have hEE' : cells E = cells E' ∪ {a, b} := by
    rw [hE, sdiff_union_self, union_eq_self_of_subset_right]
    rintro x (rfl | rfl)
    exacts [hab.lower_mem, hab.upper_mem]
  have eE : (E : Set X) = (E' : Set X) ∪ (a.openCell ∪ b.openCell) := by
    rw [coe_eq_union hEE', biUnion_pair]
  have hdim : b.dim = a.dim + 1 := hab.toIsRegularPair.dim_eq (M.covBy_up ha)
  have hda : Disjoint (E' : Set X) a.openCell := disjoint_openCell_of_notMem ha'
  have hdb : Disjoint (E' : Set X) b.openCell := disjoint_openCell_of_notMem hb'
  let K : Set X := b.closedCell
  have hfK : b.frontier ⊆ K := cellFrontier_subset_closedCell _ _
  have hoK : b.openCell ⊆ K := openCell_subset_closedCell _ _
  have hKE : K ⊆ E := closedCell_subset hab.upper_mem
  have hfr : b.frontier ⊆ (E' : Set X) ∪ a.openCell := fun p hp => by
    rcases (eE ▸ hKE (hfK hp) : p ∈ (E' : Set X) ∪ (a.openCell ∪ b.openCell)) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (b.disjoint_frontier_openCell.le_bot ⟨hp, h⟩).elim
  have hK : K = ((E' : Set X) ∩ K) ∪ (a.openCell ∪ b.openCell) := by
    refine Subset.antisymm (fun p hp => ?_) (union_subset inter_subset_right
      (union_subset (hab.openCell_subset.trans hfK) hoK))
    rcases (eE ▸ hKE hp : p ∈ (E' : Set X) ∪ (a.openCell ∪ b.openCell)) with h | h
    exacts [Or.inl ⟨h, hp⟩, Or.inr h]
  have hdef : DeformsOnto K ((E' : Set X) ∩ K) := by
    have := deformsOnto_union_openCell a.cell b.cell hab.injOn_lower hab.injOn_upper
      hab.openCell_subset (E'.closed.inter (isClosed_closedCell (n := b.dim) (i := b.cell)))
      (hda.mono_left inter_subset_left) (hdb.mono_left inter_subset_left)
      fun p hp => (hfr hp).imp (fun h => ⟨h, hfK hp⟩) id
    exact (congrArg (fun Z => DeformsOnto Z ((E' : Set X) ∩ K)) hK).mpr this
  have hEK : (E : Set X) = (E' : Set X) ∪ K := by
    refine Subset.antisymm ?_ (union_subset (eE ▸ subset_union_left) hKE)
    rw [eE, hK]
    exact union_subset_union_right _ subset_union_right
  obtain ⟨r, hr, hrK⟩ := hdef.exists_retraction_union E'.closed isClosed_closedCell hEK
  -- The retraction maps the closed cell of `b` into its boundary.
  have hrb : ∀ z : (E : Set X), (z : X) ∈ K →
      e (r z) ∈ skeletonLT (univ : Set W) (b.dim : ℕ∞) := fun z hz => by
    refine he.cellular b.dim (r z) (cellFrontier_subset_skeletonLT _ b.cell ?_)
    have : (r z : X) ∈ b.closedCell := hrK z hz
    rw [← frontier_union_openCell] at this
    exact this.resolve_right fun h => hdb.le_bot ⟨(r z).2, h⟩
  have hre : ∀ (z : (E : Set X)) (hz : (z : X) ∈ (E' : Set X)), e (r z) = e ⟨z, hz⟩ :=
    fun z hz => congrArg e (Subtype.ext (hr z hz))
  refine ⟨W, inferInstance, inferInstance, inferInstance, r.trans e, j, ?_, ?_, ?_, he.bijective⟩
  · intro n p hpn
    change e (r p) ∈ _
    by_cases hp : (p : X) ∈ (E' : Set X)
    · rw [hre p hp]
      exact he.cellular n ⟨p, hp⟩ hpn
    · have hpE : (p : X) ∈ (E' : Set X) ∪ (a.openCell ∪ b.openCell) := eE.subset p.2
      have hpK : (p : X) ∈ K := by
        rw [hK]
        exact Or.inr (hpE.resolve_left hp)
      refine skeletonLT_mono ?_ (hrb p hpK)
      rcases hpE.resolve_left hp with h | h
      · have han : a.dim < n := by
          by_contra h'
          exact notMem_skeletonLT_of_mem_openCell a.dim h
            (skeletonLT_mono (by exact_mod_cast not_lt.mp h') hpn)
        exact_mod_cast (show b.dim ≤ n by omega)
      · have hbn : b.dim < n := by
          by_contra h'
          exact notMem_skeletonLT_of_mem_openCell b.dim h
            (skeletonLT_mono (by exact_mod_cast not_lt.mp h') hpn)
        exact_mod_cast hbn.le
  · intro c hc x hx hxE
    have hx' : map c.dim c.cell x ∈ (E' : Set X) :=
      closedCell_subset (hSE hc) (mem_image_of_mem _ hx)
    exact (hre _ hx').trans (he.map_eq c hc x hx hx')
  · intro a₁ ha₁ hsubE p hp
    change e (r p) ∈ _
    by_cases h : a₁ = a
    · subst h
      exact hrb p hp
    · have hup : M.up a₁ ∈ cells E' := by
        rw [hE]
        refine ⟨?_, ?_⟩
        · by_contra h
          obtain ⟨y, hy⟩ := (M.up a₁).openCell_nonempty
          exact (disjoint_openCell_of_notMem h).le_bot
            ⟨hsubE (openCell_subset_closedCell _ _ hy), hy⟩
        · rintro (h' | h')
          · exact M.up_notMem ha₁ (h' ▸ ha)
          · exact h (M.injOn_up ha₁ ha h')
      have hp' := closedCell_subset hup hp
      exact (hre p hp').symm ▸ he.up_mem a₁ ha₁ (closedCell_subset hup) ⟨p, hp'⟩ hp

/-- An empty subset has a Morse model without cells. -/
theorem HasMorseModel.of_isEmpty {Z : Set X} (hZ : Z = ∅) : HasMorseModel M Z ∅ := by
  subst hZ
  obtain ⟨W, _, _, _, ⟨e⟩, hJ⟩ := HasCWModel.of_isEmpty.{u, u} (Z := (∅ : Set X))
  refine ⟨W, inferInstance, inferInstance, inferInstance, e, fun _ h => h.elim, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ p => p.2.elim
  · exact fun _ h => h.elim
  · exact fun _ _ _ p => p.2.elim
  · exact fun x => x.2.elim
  · exact fun w => ((hJ w.dim).some w.cell).elim

/-- **Morse models of subcomplexes.** Let `M` be an acyclic matching with regular pairs, and let `E`
be a subcomplex with finitely many cells that contains, with one cell of a matched pair, also the
other one. Then `E` has a Morse model whose cells are the critical cells of `E`. -/
theorem PosetMatching.IsAcyclic.hasMorseModel (hM : M.IsAcyclic) {E : CWComplex.Subcomplex C}
    (hE : M.IsInvariant (cells E)) (hfin : (cells E).Finite)
    (hreg : ∀ a ∈ M.lower, IsRegularPair a (M.up a)) :
    HasMorseModel M (E : Set X) (cells E ∩ M.critical) := by
  induction hn : (cells E).ncard using Nat.strong_induction_on generalizing E with
  | _ n ih =>
    rcases (cells E).eq_empty_or_nonempty with he | hne
    · rw [he, empty_inter]
      refine .of_isEmpty (eq_empty_of_forall_notMem fun p hp => ?_)
      rcases mem_subcomplex_iff.mp hp with h | ⟨x, hx, -⟩
      · exact h
      · exact (he ▸ hx : x ∈ (∅ : Set (CellPoset C)))
    rcases hM.exists_critical_or_freePair hE hfin hne with
      ⟨c, hc, hcE, hmax⟩ | ⟨a, ha, haE, hbE, hfree⟩
    · have hlow : IsLowerSet (cells E \ {c}) := by
        rintro y x hxy ⟨hy, hyc⟩
        refine ⟨isLowerSet_cells E hxy hy, ?_⟩
        rintro rfl
        exact hyc (hmax y hy hxy)
      let E' : CWComplex.Subcomplex C := subcomplex _ hlow
      have hE' : cells E' = cells E \ {c} := cells_subcomplex _ _
      have hsub : cells E' ⊂ cells E := by
        rw [hE']
        exact ⟨sdiff_subset, fun h => (h hcE).2 rfl⟩
      have ih := ih _ (hn ▸ ncard_lt_ncard hsub hfin) (hE' ▸ hE.diff_critical hc)
        (hfin.subset hsub.subset) rfl
      have hset : cells E ∩ M.critical = insert c (cells E' ∩ M.critical) := by
        ext x
        rw [hE']
        constructor
        · rintro ⟨hx, hxc⟩
          by_cases h : x = c
          · exact Or.inl h
          · exact Or.inr ⟨⟨hx, h⟩, hxc⟩
        · rintro (rfl | ⟨hx, hxc⟩)
          · exact ⟨hcE, hc⟩
          · exact ⟨hx.1, hxc⟩
      have hcE' : c ∉ cells E' := fun h => (hE' ▸ h).2 rfl
      rw [hset]
      refine ih.insert (fun h => hcE' h.1) inter_subset_left hcE' hc ?_
      rw [hE', sdiff_union_self, union_eq_self_of_subset_right (singleton_subset_iff.mpr hcE)]
    · have hpair : IsFreePair E a (M.up a) := ⟨hreg a ha, hbE, hfree⟩
      obtain ⟨E', hstep, hE'⟩ := hpair.exists_elementaryCollapse
      have hsub : cells E' ⊂ cells E := by
        rw [hE']
        exact ⟨sdiff_subset, fun h => (h haE).2 (Or.inl rfl)⟩
      have ih := ih _ (hn ▸ ncard_lt_ncard hsub hfin) (hE' ▸ hE.diff_pair ha)
        (hfin.subset hsub.subset) rfl
      have hset : cells E ∩ M.critical = cells E' ∩ M.critical := by
        refine Subset.antisymm (fun x hx => ⟨hE' ▸ ⟨hx.1, ?_⟩, hx.2⟩)
          (inter_subset_inter_left _ hsub.subset)
        rintro (rfl | rfl)
        exacts [hx.2.1 ha, hx.2.2 (PosetMatching.up_mem_upper ha)]
      rw [hset]
      exact ih.of_freePair inter_subset_left ha hpair hE'

end MorseMap

end TopComb
