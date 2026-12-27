module

public import TopComb.ConfigurationCategory.MissingMaps
public import TopComb.GCW.ClassicalCW
public import TopComb.TransformationGroups.OrbitSpace
public import TauCeti.Topology.CWComplex.Classical.OpenCells
public import TauCeti.Topology.CWComplex.Classical.RadialNeighborhood
public import TauCeti.Topology.CWComplex.Classical.Normal

@[expose] public section

/-!
# The category of CW complexes and of orbit spaces of free `G`-CW complexes

* `lsCategoryCount_le_of_skeletonLT_eq_univ`: **the Lusternik–Schnirelmann category of a connected
  CW complex is at most its dimension**. For `k ≤ D` the `k`-skeleton is a deformation retract of an
  open neighbourhood; the points of this neighbourhood that are mapped to the open `k`-cells form
  the `k`-th open set, and each open cell contracts to its centre. The complex may have infinitely
  many cells.
* `pathConnectedSpace_of_cwComplex`: a connected CW complex is path connected.
* `normalizedLSCategory_orbitSpace_eq`: **the category of the orbit space**. Let `G` be a finite
  group, `X` a connected free `G`-CW complex of dimension at most `d` and `W` an orthogonal
  representation of `G` of the dimension `d`. If there is no `G`-map `X → S(W)`, then
  `cat(X/G) = d`.
* `finrank_le_normalizedLSCategory_of_gCWComplex`: if there is moreover a `G`-map from `X` to a free
  Hausdorff `G`-space `Y`, then `cat(Y/G) ≥ d`.

The last two statements are the theorem on the Lusternik–Schnirelmann category in Section 5 of
P. V. M. Blagojević, W. Lück and G. M. Ziegler, without the hypotheses on a `p`-Sylow subgroup of
`G` and on the torsion of the equivariant cohomology of `X`.

## References

* P. V. M. Blagojević, W. Lück, G. M. Ziegler, *Equivariant topology of configuration spaces*,
  J. Topology 8 (2015), 414–456, arXiv:1207.2852.
* O. Cornea, G. Lupton, J. Oprea, D. Tanré, *Lusternik–Schnirelmann category*, Math. Surveys and
  Monographs 103, American Mathematical Society (2003).
-/

noncomputable section

open Set Topology MulAction TauCeti ContinuousMap Module Metric
open scoped unitInterval

namespace TopComb.ConfigurationCategory

universe u

section CWComplex

open Topology.RelCWComplex

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]

omit [T2Space X] in
/-- A closed cell of a CW complex is path connected. -/
theorem isPathConnected_closedCell (n : ℕ) (j : cell (univ : Set X) n) :
    IsPathConnected (closedCell n j) :=
  ((convex_closedBall (0 : Fin n → ℝ) 1).isPathConnected
    (nonempty_closedBall.2 zero_le_one)).image' (continuousOn n j)

/-- In a CW complex a union of path components is closed. -/
theorem isClosed_of_joined_of_cwComplex {S : Set X} (hS : ∀ x ∈ S, ∀ y, Joined x y → y ∈ S) :
    IsClosed S := by
  refine (CWComplex.closed (univ : Set X) S (subset_univ S)).2 fun n j => ?_
  rcases (S ∩ closedCell n j).eq_empty_or_nonempty with h | ⟨x, hx, hxj⟩
  · rw [h]
    exact isClosed_empty
  · rw [inter_eq_right.2 fun y hy => hS x hx y
      ((isPathConnected_closedCell n j).joinedIn x hxj y hy).joined]
    exact isClosed_closedCell

/-- **A connected CW complex is path connected.** -/
theorem pathConnectedSpace_of_cwComplex [ConnectedSpace X] : PathConnectedSpace X := by
  obtain ⟨x⟩ := ConnectedSpace.toNonempty (α := X)
  have h : IsClopen {y | Joined x y} :=
    ⟨isClosed_of_joined_of_cwComplex fun y hy z hz => hy.trans hz, isClosed_compl_iff.1
      (isClosed_of_joined_of_cwComplex fun y hy z hz h => hy (h.trans hz.symm))⟩
  have h1 := h.eq_univ ⟨x, .refl x⟩
  exact pathConnectedSpace_iff_univ.2 ⟨x, mem_univ x, fun {y} _ =>
    joinedIn_univ.2 (h1.ge (mem_univ y))⟩

/-- **The Lusternik–Schnirelmann category of a CW complex is at most the dimension**: a path
connected CW complex with cells of dimension at most `D` is covered by `D + 1` open sets with
nullhomotopic inclusions. -/
theorem lsCategoryCount_le_of_skeletonLT_eq_univ [PathConnectedSpace X] {D : ℕ}
    (hD : (skeletonLT (univ : Set X) ((D + 1 : ℕ) : ℕ∞) : Set X) = univ) :
    lsCategoryCount X univ ≤ (D + 1 : ℕ) := by
  let A (k : ℕ) := skeletonLT (univ : Set X) ((k + 1 : ℕ) : ℕ∞)
  let r (k : ℕ) := (A k).radialNeighborhoodRetraction
  have hN (k : ℕ) : IsOpen (A k).radialNeighborhood :=
    Subcomplex.isOpen_radialNeighborhood _ isOpen_univ
  -- the points that are retracted to the open cell `j` of dimension `k`
  let U (k : ℕ) (j : cell (univ : Set X) k) : Set X :=
    Subtype.val '' {x : (A k).radialNeighborhood | (r k x : X) ∈ openCell k j}
  have hU (k j) : IsOpen (U k j) := by
    refine (hN k).isOpenMap_subtype_val _ ?_
    exact (isOpen_preimage_val_openCell k subset_rfl j).preimage (r k).continuous
  have hdisj (k) : Pairwise (Function.onFun Disjoint (U k)) := fun i j hij => by
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    obtain rfl : y = x := Subtype.ext hyx
    exact disjoint_left.1 (disjoint_openCell_of_ne (by simpa using hij)) hx hy
  refine LSCategoricalCover.lsCategoryCount_le
    ⟨fun k => ⟨⋃ j, U k j, isOpen_iUnion fun j => hU k j⟩, fun x _ => ?_, fun k =>
      nullhomotopic_subtypeVal_iUnion (hU k) (hdisj k) fun j => ?_⟩
  · obtain ⟨m, hm, j, hj⟩ := CWComplex.mem_skeletonLT_iff.1 (hD.ge (mem_univ x))
    have hxA : x ∈ A m := openCell_subset_skeletonLT m j hj
    refine mem_iUnion.2 ⟨⟨m, by exact_mod_cast hm⟩, mem_iUnion.2 ⟨j,
      ⟨⟨x, (A m).subset_radialNeighborhood hxA⟩, ?_, rfl⟩⟩⟩
    have h : (r m ⟨x, (A m).subset_radialNeighborhood hxA⟩ : X) = x :=
      congrArg Subtype.val ((A m).radialNeighborhoodRetraction_inclusion ⟨x, hxA⟩)
    exact (mem_of_eq_of_mem h hj : (r m _ : X) ∈ openCell m j)
  · let i : C(U k j, (A k).radialNeighborhood) := ⟨fun x => ⟨x.1, by
      obtain ⟨y, -, hy⟩ := x.2
      exact hy ▸ y.2⟩, by fun_prop⟩
    have hi (x : U k j) : (r k (i x) : X) ∈ openCell k j := by
      obtain ⟨_, y, hy, rfl⟩ := x
      exact hy
    let c : U k j → Fin k → ℝ := fun x => (map k j).symm (r k (i x))
    have htar : (map (C := (univ : Set X)) k j).target = openCell k j := by
      rw [openCell, ← source_eq k j, PartialEquiv.image_source_eq_target]
    have hc : Continuous c := (continuousOn_symm k j).comp_continuous
      (continuous_subtype_val.comp ((r k).continuous.comp i.continuous)) fun x => htar ▸ hi x
    have hcb (x) : c x ∈ ball (0 : Fin k → ℝ) 1 :=
      source_eq (C := (univ : Set X)) k j ▸ (map k j).map_target (htar ▸ hi x)
    have hcr (x) : map k j (c x) = r k (i x) := (map k j).right_inv (htar ▸ hi x)
    -- the cell contracts to its centre
    let F : C(I × U k j, X) := ⟨fun z => map k j ((1 - (z.1 : ℝ)) • c z.2),
      (continuousOn k j).comp_continuous (by fun_prop) fun z => by
        have h1 := mem_ball_zero_iff.1 (hcb z.2)
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 z.1.2.2)]
        nlinarith [z.1.2.1, z.1.2.2, norm_nonneg (c z.2)]⟩
    let ι : C((A k).radialNeighborhood, X) := ⟨Subtype.val, continuous_subtype_val⟩
    have h1 : (subtypeVal (U k j)).Homotopic
        ⟨fun x => (r k (i x) : X), by fun_prop⟩ :=
      ⟨⟨⟨fun z => ((A k).radialNeighborhoodDeformation (z.1, i z.2) : X), by fun_prop⟩,
        fun x => congrArg Subtype.val ((A k).radialNeighborhoodDeformation.apply_zero (i x)),
        fun x => congrArg Subtype.val ((A k).radialNeighborhoodDeformation.apply_one (i x))⟩⟩
    refine ⟨map k j 0, h1.trans ⟨⟨F, fun x => ?_, fun x => ?_⟩⟩⟩
    · simp [F, hcr]
    · simp [F]

end CWComplex

/-! ### Free `G`-CW complexes -/

section GCW

variable {G X : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X]

/-- A `G`-CW complex of a discrete group is a Hausdorff space. -/
theorem t2Space_of_gCWComplex (K : GCWComplex G (univ : Set X)) : T2Space X :=
  have : IsTopologicalGroup G := ⟨⟩
  have := K.t2Space
  (Homeomorph.Set.univ X).symm.isEmbedding.t2Space

/-- A `G`-CW complex of a discrete group is a normal space. -/
theorem normalSpace_of_gCWComplex (K : GCWComplex G (univ : Set X)) : NormalSpace X :=
  have := t2Space_of_gCWComplex K
  let := K.toRelCWComplex
  let := Topology.RelCWComplex.toCWComplex (univ : Set X)
  inferInstance

variable [Finite G]

/-- **The category of the orbit space of a `G`-CW complex is at most the dimension**: if `X` is a
connected `G`-CW complex of dimension at most `D`, then `X/G` is covered by `D + 1` open sets with
nullhomotopic inclusions. -/
theorem lsCategoryCount_orbitSpace_le_of_gCWComplex [ConnectedSpace X]
    (K : GCWComplex G (univ : Set X)) {D : ℕ} (hD : K.skeleton D = univ) :
    lsCategoryCount (orbitRel.Quotient G X) univ ≤ (D + 1 : ℕ) := by
  have := t2Space_of_gCWComplex K
  have : T2Space (orbitRel.Quotient G X) := t2Space_orbitRel_quotient
  obtain ⟨L, hL⟩ := K.exists_orbitRelCW
  have h1 : toOrbit G '' (univ : Set X) = univ := image_univ_of_surjective Quotient.mk_surjective
  have h2 : toOrbit G '' (∅ : Set X) = ∅ := image_empty _
  have h3 := hL (D + 1)
  rw [show K.skeletonLT (D + 1) = univ from hD] at h3
  clear hL
  revert L
  rw [h1, h2]
  intro L h3
  let := Topology.RelCWComplex.toCWComplex (univ : Set (orbitRel.Quotient G X))
  have : ConnectedSpace (orbitRel.Quotient G X) := Quotient.instConnectedSpace
  have : PathConnectedSpace (orbitRel.Quotient G X) := pathConnectedSpace_of_cwComplex
  exact lsCategoryCount_le_of_skeletonLT_eq_univ h3

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- **The category of the orbit space of a free `G`-space** (part (2) of the theorem on the
Lusternik–Schnirelmann category in Section 5 of P. V. M. Blagojević, W. Lück, G. M. Ziegler,
*Equivariant topology of configuration spaces*, J. Topology 8 (2015), arXiv:1207.2852). Let `G` be a
finite group, `X` a `G`-CW complex, `W` an orthogonal representation of `G` and `Y` a free Hausdorff
`G`-space. If there is a `G`-map `X → Y`, but no `G`-map `X → S(W)`, then `cat(Y/G) ≥ dim W`. The
source assumes in addition that `X` is free, connected and of the dimension `dim W`, that a
`p`-Sylow subgroup of `G` preserves the orientation of `S(W)`, and that the torsion of the group
that contains the primary obstruction has `p`-power order. -/
theorem finrank_le_normalizedLSCategory_of_gCWComplex (K : GCWComplex G (univ : Set X))
    (ρ : G →* (W ≃ₗᵢ[ℝ] W))
    (h : ¬∃ f : C(X, sphere (0 : W) 1), ∀ (g : G) x, (f (g • x) : W) = ρ g (f x))
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousConstSMul G Y]
    (hfree : IsFreeAction G Y) (e : EquivariantMap G X Y) :
    (finrank ℝ W : ℕ∞) ≤ normalizedLSCategory (orbitRel.Quotient G Y) :=
  have := normalSpace_of_gCWComplex K
  finrank_le_normalizedLSCategory_of_sphere hfree e ρ h

/-- **The category of the orbit space of a free `G`-CW complex** (part (1) of the theorem on the
Lusternik–Schnirelmann category in Section 5 of P. V. M. Blagojević, W. Lück, G. M. Ziegler,
*Equivariant topology of configuration spaces*, J. Topology 8 (2015), arXiv:1207.2852). Let `G` be a
finite group, `W` an orthogonal representation of `G` of the dimension `d` and `X` a connected free
`G`-CW complex of dimension at most `d`. If there is no `G`-map `X → S(W)`, then `cat(X/G) = d`. The
source assumes in addition that a `p`-Sylow subgroup of `G` preserves the orientation of `S(W)`, and
that the torsion of the group that contains the primary obstruction has `p`-power order. -/
theorem normalizedLSCategory_orbitSpace_eq [ConnectedSpace X] (K : GCWComplex G (univ : Set X))
    (hfree : IsFreeAction G X) (ρ : G →* (W ≃ₗᵢ[ℝ] W)) (hd : K.skeleton (finrank ℝ W) = univ)
    (h : ¬∃ f : C(X, sphere (0 : W) 1), ∀ (g : G) x, (f (g • x) : W) = ρ g (f x)) :
    normalizedLSCategory (orbitRel.Quotient G X) = finrank ℝ W := by
  have := t2Space_of_gCWComplex K
  refine le_antisymm (normalizedLSCategory_le_iff.2 ?_)
    (finrank_le_normalizedLSCategory_of_gCWComplex K ρ h hfree (EquivariantMap.id G X))
  exact_mod_cast lsCategoryCount_orbitSpace_le_of_gCWComplex K hd

end GCW

end TopComb.ConfigurationCategory
