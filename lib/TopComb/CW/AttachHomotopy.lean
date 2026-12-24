module

public import TauCeti.Topology.CWComplex.Classical.RelativeCWComplex
public import TauCeti.Topology.Homotopy.Extension.Basic
public import Mathlib.Topology.Homotopy.Equiv
import TauCeti.Topology.CWComplex.Classical.Skeleton.Colimit
import TauCeti.Topology.Homotopy.Extension.Ball
import TauCeti.Topology.Homotopy.Extension.CWComplex
import TauCeti.Topology.Homotopy.Extension.Tower
import TauCeti.AlgebraicTopology.Disk
import TopComb.Homotopy.AttachEquiv

@[expose] public section

/-!
# CW complexes with homotopic attaching maps

The homotopy type of a CW complex does not change if its attaching maps are replaced by homotopic
maps. Let `X` and `Y` be CW complexes with a bijection `e` between their cells, and let `φ : X ⟶ Y`
be a map such that for every `n`-cell `j` of `X` the map `φ ∘ χ_j` is homotopic to `χ_{e j}`,
through maps of the ball into the `n`-skeleton of `Y` that carry the boundary sphere into the `(n -
1)`-skeleton. Then `φ` is a homotopy equivalence. The restriction of the homotopy to the boundary
sphere is a homotopy between the attaching map of `e j` and the image under `φ` of the attaching map
of `j`.

* `TopComb.exists_homotopyEquiv_attachDisks`: the statement for one stage, where a family of
  `n`-cells is attached to an arbitrary space.
* `TopComb.exists_homotopyEquiv_of_cell_homotopy`: the statement for relative CW complexes `X` and
  `Y`, where `φ` restricts to a homotopy equivalence of the bases.
* `TopComb.exists_homotopyEquiv_of_cell_homotopy_absolute`: the statement for CW complexes.
* `TopComb.exists_homotopyEquiv_of_attachingMap_homotopy`: the same conclusion if on every cell `φ`
  is given by a homotopy of the attaching maps: `φ ∘ χ_j` runs through `χ_{e j}` on the ball of
  radius `1/2` and through the homotopy on the outer shell.

The complexes may have infinitely many cells and infinite dimension: the proof goes through the
skeleta, with `TopComb.exists_homotopyEquiv_attach` for the step and a colimit at the end. See
A. Hatcher, *Algebraic Topology*, Proposition 0.18.
-/

noncomputable section

open Set Topology unitInterval Metric TauCeti CategoryTheory CategoryTheory.Limits
open Topology.RelCWComplex
open scoped ContinuousMap

universe u

namespace TopComb

section Sphere

variable (ι : Type u) (n : ℕ)

private theorem continuous_prod_sigma {ι : Type*} {α : ι → Type*} [∀ i, TopologicalSpace (α i)]
    {W S : Type*} [TopologicalSpace W] [TopologicalSpace S] {f : S × (Σ i, α i) → W}
    (h : ∀ i, Continuous fun p : S × α i => f (p.1, ⟨i, p.2⟩)) : Continuous f := by
  have : Continuous fun q : (Σ i, α i) × S => f (q.2, q.1) := by
    rw [← Homeomorph.comp_continuous_iff' Homeomorph.sigmaProdDistrib.symm]
    exact continuous_sigma fun i => (h i).comp continuous_swap
  exact this.comp continuous_swap

/-- The inclusion of the boundary spheres of a family of `n`-disks, indexed by `ι`. -/
def sumBoundaryInclusion : TopCat.of (Σ _ : ι, TopCat.diskBoundary.{u} n) ⟶
    TopCat.of (Σ _ : ι, TopCat.disk.{u} n) :=
  TopCat.ofHom ⟨Sigma.map id fun _ => TopCat.diskBoundaryInclusion n,
    Continuous.sigma_map fun _ => (TopCat.diskBoundaryInclusion n).hom.continuous⟩

/-- The inclusion of the boundary spheres of a family of disks is an embedding. -/
theorem isEmbedding_sumBoundaryInclusion : IsEmbedding (sumBoundaryInclusion ι n) := by
  have h : IsEmbedding (Sigma.map (β₁ := fun _ : ι => TopCat.diskBoundary.{u} n)
      (β₂ := fun _ : ι => TopCat.disk.{u} n) id fun _ =>
      ⇑(ConcreteCategory.hom (TopCat.diskBoundaryInclusion.{u} n))) := by
    rw [isEmbedding_sigmaMap Function.injective_id]
    exact fun _ => (TopCat.isClosedEmbedding_diskBoundaryInclusion n).isEmbedding
  exact h

private theorem mem_range_sumBoundaryInclusion {p : Σ _ : ι, TopCat.disk.{u} n} :
    p ∈ range (sumBoundaryInclusion ι n) ↔ ‖(diskHomeomorphClosedBall n p.2 : Fin n → ℝ)‖ = 1 := by
  rw [norm_diskHomeomorphClosedBall_eq_one_iff]
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q.2, rfl⟩
  · rintro ⟨z, hz⟩
    exact ⟨⟨p.1, z⟩, Sigma.ext rfl (heq_of_eq hz)⟩

/-- The boundary spheres have the homotopy extension property in a family of disks. -/
theorem hasHomotopyExtensionProperty_range_sumBoundaryInclusion :
    HasHomotopyExtensionProperty (range (sumBoundaryInclusion ι n)) := by
  obtain ⟨r, hr, hr'⟩ := (hasHomotopyExtensionProperty_sphere_closedBall
    (E := Fin n → ℝ)).exists_retraction
  let R : C(I × (Σ _ : ι, TopCat.disk.{u} n), I × (Σ _ : ι, TopCat.disk.{u} n)) :=
    ⟨fun p => ((r (p.1, diskHomeomorphClosedBall n p.2.2)).1,
      ⟨p.2.1, (diskHomeomorphClosedBall n).symm (r (p.1, diskHomeomorphClosedBall n p.2.2)).2⟩),
      continuous_prod_sigma fun i => by
        have h : Continuous fun p : I × TopCat.disk.{u} n =>
          r (p.1, diskHomeomorphClosedBall n p.2) := by fun_prop
        exact h.fst.prodMk (continuous_sigmaMk.comp
          ((diskHomeomorphClosedBall n).symm.continuous.comp h.snd))⟩
  have hcl : IsClosed (range (sumBoundaryInclusion ι n)) := by
    have : range (sumBoundaryInclusion ι n) = (fun p : Σ _ : ι, TopCat.disk.{u} n =>
        ‖(diskHomeomorphClosedBall n p.2 : Fin n → ℝ)‖) ⁻¹' {1} := by
      ext p
      exact mem_range_sumBoundaryInclusion ι n
    rw [this]
    refine isClosed_singleton.preimage (continuous_sigma fun i => ?_)
    exact (continuous_subtype_val.comp (diskHomeomorphClosedBall n).continuous).norm
  refine hasHomotopyExtensionProperty_of_retraction hcl (r := R) (fun p => ?_) fun p hp => ?_
  · refine mem_cylinderExtensionDomain_iff.2
      ((mem_cylinderExtensionDomain_iff.1 (hr (p.1, diskHomeomorphClosedBall n p.2.2))).imp id
        fun h => (mem_range_sumBoundaryInclusion ι n).2 ?_)
    simpa [R] using h
  · have := hr' (p.1, diskHomeomorphClosedBall n p.2.2) (mem_cylinderExtensionDomain_iff.2
      ((mem_cylinderExtensionDomain_iff.1 hp).imp id fun h => by
        simpa using (mem_range_sumBoundaryInclusion ι n).1 h))
    simp [R, this]

variable {ι n}

/-- **Attaching cells along homotopic maps.** Let `P` be obtained from a space `Z` by attaching a
family of `n`-cells along `a`, and `P'` from `Z'` by attaching a family of `n`-cells with the same
index set along `a'`. If `f : Z ⟶ Z'` is a homotopy equivalence and `a'` is homotopic to `f ∘ a`,
then there is a homotopy equivalence `P ⟶ P'` that extends `f`. -/
theorem exists_homotopyEquiv_attachDisks {Z Z' P P' : TopCat.{u}}
    {a : TopCat.of (Σ _ : ι, TopCat.diskBoundary.{u} n) ⟶ Z}
    {j : TopCat.of (Σ _ : ι, TopCat.disk.{u} n) ⟶ P} {k : Z ⟶ P}
    {a' : TopCat.of (Σ _ : ι, TopCat.diskBoundary.{u} n) ⟶ Z'}
    {j' : TopCat.of (Σ _ : ι, TopCat.disk.{u} n) ⟶ P'} {k' : Z' ⟶ P'}
    (h : IsPushout (sumBoundaryInclusion ι n) a j k)
    (h' : IsPushout (sumBoundaryInclusion ι n) a' j' k') (f : Z ≃ₕ Z')
    (ha : (f.toFun.comp a.hom).Homotopic a'.hom) :
    ∃ E : P ≃ₕ P', ∀ z, E (k z) = k' (f z) :=
  exists_homotopyEquiv_attach_of_homotopic h h' (isEmbedding_sumBoundaryInclusion ι n)
    (hasHomotopyExtensionProperty_range_sumBoundaryInclusion ι n) f ha

end Sphere

section Skeleton

variable {X : Type u} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]
  {ι : Type u} {n : ℕ}

private def attachMap (e : ι → cell C n) :
    TopCat.of (Σ _ : ι, TopCat.diskBoundary.{u} n) ⟶ skeletonObj C n :=
  TopCat.ofHom ⟨fun p => cellAttachingMap (e p.1) p.2,
    continuous_sigma fun i => (cellAttachingMap (e i)).hom.continuous⟩

private def charMap (e : ι → cell C n) :
    TopCat.of (Σ _ : ι, TopCat.disk.{u} n) ⟶ skeletonObj C (n + 1) :=
  TopCat.ofHom ⟨fun p => cellDiskHom (e p.1) p.2,
    continuous_sigma fun i => (cellDiskHom (e i)).hom.continuous⟩

/-- The inclusion of a summand. -/
private def sumIncl {ι : Type u} (S : TopCat.{u}) (i : ι) : S ⟶ TopCat.of (Σ _ : ι, S) :=
  TopCat.ofHom ⟨Sigma.mk (β := fun _ : ι => S) i, continuous_sigmaMk⟩

/-- The isomorphism from a categorical coproduct of copies of `S` over `κ` to the sum over `ι`. -/
private def sumIso {ι κ : Type u} (e : ι ≃ κ) (S : TopCat.{u}) :
    (∐ fun _ : κ => S) ≅ TopCat.of (Σ _ : ι, S) where
  hom := Sigma.desc fun k => sumIncl S (e.symm k)
  inv := TopCat.ofHom ⟨fun p => Sigma.ι (fun _ : κ => S) (e p.1) p.2,
    continuous_sigma fun i => (Sigma.ι (fun _ : κ => S) (e i)).hom.continuous⟩
  hom_inv_id := by
    refine Sigma.hom_ext _ _ fun k => ?_
    rw [Sigma.ι_comp_desc_assoc, Category.comp_id]
    ext s
    change Sigma.ι (fun _ : κ => S) (e (e.symm k)) s = _
    rw [e.apply_symm_apply]
  inv_hom_id := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    refine (ConcreteCategory.congr_hom (Sigma.ι_comp_desc (f := fun _ : κ => S)
      (fun k => sumIncl S (e.symm k)) (e p.1)) p.2).trans ?_
    exact Sigma.ext (e.symm_apply_apply p.1) (heq_of_eq rfl)

private theorem ι_sumIso {ι κ : Type u} (e : ι ≃ κ) (S : TopCat.{u}) (k : κ) (s : S) :
    (sumIso e S).hom (Sigma.ι (fun _ : κ => S) k s) = ⟨e.symm k, s⟩ :=
  ConcreteCategory.congr_hom (Sigma.ι_comp_desc (f := fun _ : κ => S)
    (fun k => sumIncl S (e.symm k)) k) s

/-- The `n`-skeleton is obtained by attaching a sum of `n`-disks, for any parametrization of the
`n`-cells. -/
private theorem isPushout_skeleton (e : ι ≃ cell C n) :
    IsPushout (sumBoundaryInclusion ι n) (attachMap e) (charMap e)
      ((skeletonFunctor C).map (homOfLE n.le_succ)) := by
  refine (isPushout_skeletonObj C n).flip.of_iso (sumIso e _) (sumIso e _) (Iso.refl _)
    (Iso.refl _) ?_ ?_ ?_ ?_
  · refine Sigma.hom_ext _ _ fun k => ?_
    rw [Sigma.ι_map_assoc]
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    refine (ι_sumIso e _ k _).trans ?_
    exact (congrArg (sumBoundaryInclusion ι n) (ι_sumIso e _ k s)).symm
  · refine Sigma.hom_ext _ _ fun k => ?_
    rw [Sigma.ι_comp_desc_assoc, Iso.refl_hom, Category.comp_id]
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    refine Eq.trans ?_ (congrArg (attachMap e) (ι_sumIso e _ k s)).symm
    exact (congrArg (fun j => cellAttachingMap j s) (e.apply_symm_apply k)).symm
  · refine Sigma.hom_ext _ _ fun k => ?_
    rw [Sigma.ι_comp_desc_assoc, Iso.refl_hom, Category.comp_id]
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    refine Eq.trans ?_ (congrArg (charMap e) (ι_sumIso e _ k s)).symm
    exact (congrArg (fun j => cellDiskHom j s) (e.apply_symm_apply k)).symm
  · simp

end Skeleton

section Main

variable {X Y : Type u} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
  {D : Set X} {D' : Set Y} [RelCWComplex (univ : Set X) D] [RelCWComplex (univ : Set Y) D']

/-- The base is the skeleton `skeletonLT C 0`. -/
private theorem skeletonLT_natZero (C : Set X) {D : Set X} [RelCWComplex C D] :
    (skeletonLT C ((0 : ℕ) : ℕ∞) : Set X) = D := by
  rw [Nat.cast_zero, skeletonLT_zero_eq_base]

private theorem mapsTo_skeletonLT {φ : X → Y} (hD : MapsTo φ D D')
    (h : ∀ n (j : cell (univ : Set X) n) (x : closedBall (0 : Fin n → ℝ) 1),
      φ (map n j x) ∈ (skeletonLT (univ : Set Y) ((n + 1 : ℕ) : ℕ∞) : Set Y)) (n : ℕ) :
    MapsTo φ (skeletonLT (univ : Set X) (n : ℕ∞) : Set X)
      (skeletonLT (univ : Set Y) (n : ℕ∞) : Set Y) := by
  induction n with
  | zero => rwa [skeletonLT_natZero, skeletonLT_natZero]
  | succ n ih =>
    intro x hx
    obtain hx | ⟨j, y, hy, rfl⟩ := mem_skeletonLT_or_exists_map hx
    · exact skeletonLT_mono (by exact_mod_cast n.le_succ) (ih hx)
    · exact h n j ⟨y, mem_closedBall_zero_iff.2 hy.le⟩

/-- The skeleta of a relative CW complex on the whole space determine its topology. -/
private theorem isCoherentWith_range_skeletonLT :
    IsCoherentWith (range fun n : ℕ => (skeletonLT (univ : Set Y) (n : ℕ∞) : Set Y)) := by
  refine .of_isClosed fun t ht => ?_
  have ht' : ∀ n : ℕ, IsClosed (t ∩ (skeletonLT (univ : Set Y) (n : ℕ∞) : Set Y)) := fun n => by
    have := (skeletonLT (univ : Set Y) (n : ℕ∞)).closed.isClosedEmbedding_subtypeVal.isClosedMap _
      (ht _ ⟨n, rfl⟩)
    rwa [Subtype.image_preimage_coe, inter_comm] at this
  refine (RelCWComplex.closed univ t (subset_univ t)).2 ⟨fun n j => ?_, ?_⟩
  · have h : closedCell n j ⊆ (skeletonLT (univ : Set Y) ((n + 1 : ℕ) : ℕ∞) : Set Y) := by
      rw [Nat.cast_succ, ← skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ]
      exact subset_union_of_subset_right (subset_iUnion _ j) _
    rw [← inter_eq_right.2 h, ← inter_assoc]
    exact (ht' (n + 1)).inter isClosed_closedCell
  · have := ht' 0
    rwa [skeletonLT_natZero] at this

/-- **CW complexes with homotopic attaching maps.** Let `X` and `Y` be Hausdorff spaces with CW
structures relative to closed subspaces `D` and `D'`, let `e` be a bijection between their cells,
and let `φ : X ⟶ Y` be a continuous map that restricts to a homotopy equivalence `D ⟶ D'`. Suppose
that for every `n`-cell `j` of `X` there is a homotopy `G j` from the characteristic map of `e j` to
the composite of `φ` with the characteristic map of `j`, which runs in `skeletonLT Y (n + 1)`, the
`n`-skeleton of `Y`, and on the boundary sphere in `skeletonLT Y n`. Then `φ` is a homotopy
equivalence. -/
theorem exists_homotopyEquiv_of_cell_homotopy
    (e : ∀ n, cell (univ : Set X) n ≃ cell (univ : Set Y) n) (φ : C(X, Y))
    (hD : ∃ e₀ : D ≃ₕ D', ∀ x, (e₀ x : Y) = φ x)
    (G : ∀ n, cell (univ : Set X) n → C(I × closedBall (0 : Fin n → ℝ) 1, Y))
    (h₀ : ∀ n j x, G n j (0, x) = map n (e n j) x)
    (h₁ : ∀ n j x, G n j (1, x) = φ (map n j x))
    (hG : ∀ n j p, G n j p ∈ (skeletonLT (univ : Set Y) ((n + 1 : ℕ) : ℕ∞) : Set Y))
    (hG' : ∀ n j t (x : closedBall (0 : Fin n → ℝ) 1), ‖(x : Fin n → ℝ)‖ = 1 →
      G n j (t, x) ∈ (skeletonLT (univ : Set Y) (n : ℕ∞) : Set Y)) :
    ∃ E : X ≃ₕ Y, E.toFun = φ := by
  have hφ : ∀ n : ℕ, MapsTo φ (skeletonLT (univ : Set X) (n : ℕ∞) : Set X)
      (skeletonLT (univ : Set Y) (n : ℕ∞) : Set Y) := by
    refine mapsTo_skeletonLT (fun x hx => ?_) fun n j x => ?_
    · obtain ⟨e₀, he₀⟩ := hD
      rw [← he₀ ⟨x, hx⟩]
      exact (e₀ _).2
    · rw [← h₁]
      exact hG _ _ _
  let φn (n : ℕ) : skeletonObj (univ : Set X) n ⟶ skeletonObj (univ : Set Y) n :=
    TopCat.ofHom ⟨(hφ n).restrict, φ.continuous.restrict (hφ n)⟩
  -- The restriction of `φ` to every skeleton is a homotopy equivalence.
  have key : ∀ n, ∃ E : skeletonObj (univ : Set X) n ≃ₕ skeletonObj (univ : Set Y) n,
      E.toFun = (φn n).hom := by
    intro n
    induction n with
    | zero =>
      obtain ⟨e₀, he₀⟩ := hD
      refine ⟨((Homeomorph.setCongr (skeletonLT_natZero _)).toHomotopyEquiv.trans e₀).trans
        (Homeomorph.setCongr (skeletonLT_natZero _)).symm.toHomotopyEquiv, ?_⟩
      ext x
      exact he₀ _
    | succ n ih =>
      obtain ⟨E, hE⟩ := ih
      have hE' : TopCat.ofHom E.toFun = φn n := by rw [hE]
      let b := diskHomeomorphClosedBall.{u} n
      let L : C(I × (Σ _ : cell (univ : Set X) n, TopCat.disk.{u} n),
          skeletonObj (univ : Set Y) (n + 1)) :=
        ⟨fun p => ⟨G n p.2.1 (p.1, b p.2.2), hG _ _ _⟩, continuous_prod_sigma fun j =>
          ((G n j).continuous.comp (by fun_prop)).subtype_mk _⟩
      have hs : ∀ z : TopCat.diskBoundary.{u} n,
          ‖(b (TopCat.diskBoundaryInclusion n z) : Fin n → ℝ)‖ = 1 := fun z =>
        (norm_diskHomeomorphClosedBall_eq_one_iff _).2 (mem_range_self z)
      let K : C(I × (Σ _ : cell (univ : Set X) n, TopCat.diskBoundary.{u} n),
          skeletonObj (univ : Set Y) n) :=
        ⟨fun p => ⟨G n p.2.1 (p.1, b (TopCat.diskBoundaryInclusion n p.2.2)),
          hG' _ _ _ _ (hs _)⟩, continuous_prod_sigma fun j =>
            ((G n j).continuous.comp (continuous_fst.prodMk (b.continuous.comp
              ((TopCat.diskBoundaryInclusion n).hom.continuous.comp
                continuous_snd)))).subtype_mk _⟩
      refine exists_homotopyEquiv_attach (isPushout_skeleton (Equiv.refl _))
        (isPushout_skeleton (e n)) (isEmbedding_sumBoundaryInclusion _ n)
        (hasHomotopyExtensionProperty_range_sumBoundaryInclusion _ n) E (φ := φn (n + 1)) ?_
        ⟨L, fun p => ?_, fun p => ?_⟩ ⟨K, fun p => ?_, fun p => ?_⟩ fun t p => ?_
      · rw [hE']
        rfl
      · exact Subtype.ext ((h₀ n p.1 _).trans (coe_cellDiskHom_apply _ _).symm)
      · exact Subtype.ext ((h₁ n p.1 _).trans
          (congrArg φ (coe_cellDiskHom_apply (C := (univ : Set X)) _ _)).symm)
      · exact Subtype.ext ((h₀ n p.1 _).trans (coe_cellAttachingMap_apply _ _).symm)
      · rw [hE']
        exact Subtype.ext ((h₁ n p.1 _).trans
          (congrArg φ (coe_cellAttachingMap_apply (C := (univ : Set X)) _ _)).symm)
      · rfl
  choose E hE using key
  have hE' : ∀ n x, (E n x : Y) = φ x := fun n x =>
    congrArg Subtype.val (DFunLike.congr_fun (hE n) x)
  -- Pass to the colimit of the skeleta.
  obtain ⟨H, hH⟩ := exists_homotopyEquiv_of_isColimit (isColimitSkeletonCocone (univ : Set X))
    (fun n => IsEmbedding.inclusion (skeletonLT_mono (by exact_mod_cast n.le_succ)))
    (fun n => by
      have h := hasHomotopyExtensionProperty_skeletonLT_succ (C := (univ : Set X)) n
      convert h using 1
      ext x
      exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x.1, hx⟩, rfl⟩⟩)
    (A := fun n : ℕ => (skeletonLT (univ : Set Y) (n : ℕ∞) : Set Y))
    (fun m n h => skeletonLT_mono (by exact_mod_cast h)) iUnion_skeletonLT_eq_complex
    isCoherentWith_range_skeletonLT
    (fun n => hasHomotopyExtensionProperty_skeletonLT_succ (C := (univ : Set Y)) n) E
    (fun n x => (hE' (n + 1) _).trans (hE' n x).symm)
  refine ⟨(Homeomorph.Set.univ X).symm.toHomotopyEquiv.trans H, ?_⟩
  ext x
  obtain ⟨n, hn⟩ := mem_iUnion.1
    ((iUnion_skeletonLT_eq_complex (C := (univ : Set X))).symm.subset (mem_univ x))
  exact (hH n ⟨x, hn⟩).trans (hE' _ _)

/-- **CW complexes with homotopic attaching maps**, absolute case. Let `X` and `Y` be CW complexes,
let `e` be a bijection between their cells, and let `φ : X ⟶ Y` be a continuous map. Suppose that
for every `n`-cell `j` of `X` there is a homotopy `G j` from the characteristic map of `e j` to the
composite of `φ` with the characteristic map of `j`, which runs in the `n`-skeleton of `Y`, and on
the boundary sphere in the `(n - 1)`-skeleton. Then `φ` is a homotopy equivalence. -/
theorem exists_homotopyEquiv_of_cell_homotopy_absolute {X Y : Type u} [TopologicalSpace X]
    [T2Space X] [TopologicalSpace Y] [T2Space Y] [CWComplex (univ : Set X)]
    [CWComplex (univ : Set Y)] (e : ∀ n, cell (univ : Set X) n ≃ cell (univ : Set Y) n)
    (φ : C(X, Y)) (G : ∀ n, cell (univ : Set X) n → C(I × closedBall (0 : Fin n → ℝ) 1, Y))
    (h₀ : ∀ n j x, G n j (0, x) = map n (e n j) x)
    (h₁ : ∀ n j x, G n j (1, x) = φ (map n j x))
    (hG : ∀ n j p, G n j p ∈ (skeletonLT (univ : Set Y) ((n + 1 : ℕ) : ℕ∞) : Set Y))
    (hG' : ∀ n j t (x : closedBall (0 : Fin n → ℝ) 1), ‖(x : Fin n → ℝ)‖ = 1 →
      G n j (t, x) ∈ (skeletonLT (univ : Set Y) (n : ℕ∞) : Set Y)) :
    ∃ E : X ≃ₕ Y, E.toFun = φ :=
  exists_homotopyEquiv_of_cell_homotopy e φ
    ⟨(Homeomorph.empty (X := (∅ : Set X)) (Y := (∅ : Set Y))).toHomotopyEquiv,
      fun x => x.2.elim⟩ G h₀ h₁ hG hG'

/-- The homotopy of characteristic maps that a homotopy `H` of attaching maps gives: at time `t` it
runs through the characteristic map `χ` on the ball of radius `1 / (1 + t)`, and through `H` on the
outer shell. -/
private theorem exists_stretch {W : Type*} [TopologicalSpace W] {n : ℕ} {χ : (Fin n → ℝ) → W}
    (hχ : ContinuousOn χ (closedBall 0 1)) (H : C(I × sphere (0 : Fin n → ℝ) 1, W))
    (hH : ∀ v, H (0, v) = χ v) :
    ∃ G : C(I × closedBall (0 : Fin n → ℝ) 1, W),
      (∀ (t : I) (x : closedBall (0 : Fin n → ℝ) 1), (1 + (t : ℝ)) * ‖(x : Fin n → ℝ)‖ ≤ 1 →
        G (t, x) = χ ((1 + (t : ℝ)) • (x : Fin n → ℝ))) ∧
      ∀ (t : I) (x : closedBall (0 : Fin n → ℝ) 1) (s : I) (v : sphere (0 : Fin n → ℝ) 1),
        (1 + (t : ℝ)) * ‖(x : Fin n → ℝ)‖ = 1 + s → (x : Fin n → ℝ) = ‖(x : Fin n → ℝ)‖ • v →
          G (t, x) = H (s, v) := by
  classical
  let ρ : I × closedBall (0 : Fin n → ℝ) 1 → ℝ := fun p => (1 + (p.1 : ℝ)) * ‖(p.2 : Fin n → ℝ)‖
  have hρ : Continuous ρ := by fun_prop
  have hx0 : ∀ p : I × closedBall (0 : Fin n → ℝ) 1, 1 ≤ ρ p → ‖(p.2 : Fin n → ℝ)‖ ≠ 0 := by
    intro p hp h0
    simp only [ρ, h0, mul_zero] at hp
    linarith
  have hρ2 : ∀ p : I × closedBall (0 : Fin n → ℝ) 1, ρ p ≤ 2 := fun p => by
    have h₁ := p.1.2.2
    have h₂ := mem_closedBall_zero_iff.1 p.2.2
    have h₃ := norm_nonneg (p.2 : Fin n → ℝ)
    have h₄ := p.1.2.1
    change (1 + (p.1 : ℝ)) * ‖(p.2 : Fin n → ℝ)‖ ≤ 2
    nlinarith
  let q : {p : I × closedBall (0 : Fin n → ℝ) 1 | 1 ≤ ρ p} →
      I × sphere (0 : Fin n → ℝ) 1 := fun p =>
    (⟨ρ p - 1, by linarith [show 1 ≤ ρ p from p.2], by linarith [hρ2 p]⟩,
      ⟨‖(p.1.2 : Fin n → ℝ)‖⁻¹ • (p.1.2 : Fin n → ℝ), by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (hx0 _ p.2)]⟩)
  have hq : Continuous q := by
    refine .prodMk (.subtype_mk (by fun_prop) _) (.subtype_mk ?_ _)
    have hc : Continuous fun p : {p : I × closedBall (0 : Fin n → ℝ) 1 | 1 ≤ ρ p} =>
        (p.1.2 : Fin n → ℝ) := by fun_prop
    exact (hc.norm.inv₀ fun p => hx0 _ p.2).smul hc
  let g : I × closedBall (0 : Fin n → ℝ) 1 → W := fun p => if h : 1 ≤ ρ p then H (q ⟨p, h⟩) else χ 0
  have hg : ∀ p (h : 1 ≤ ρ p), g p = H (q ⟨p, h⟩) := fun p h => dite_eq_left h
  have hcont : Continuous fun p : I × closedBall (0 : Fin n → ℝ) 1 =>
      if ρ p ≤ 1 then χ ((1 + (p.1 : ℝ)) • (p.2 : Fin n → ℝ)) else g p := by
    refine continuous_if_le hρ continuous_const ?_ ?_ fun p hp => ?_
    · refine hχ.comp (Continuous.continuousOn (by fun_prop)) fun p hp => ?_
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [p.1.2.1])]
      exact hp
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (H.continuous.comp hq).congr fun p => (hg _ p.2).symm
    · rw [hg p hp.ge]
      have hq0 : q ⟨p, hp.ge⟩ = (0, ⟨(1 + (p.1 : ℝ)) • (p.2 : Fin n → ℝ), by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by linarith [p.1.2.1])]
          exact hp⟩) := by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change ρ p - 1 = 0
          rw [hp, sub_self]
        · change ‖(p.2 : Fin n → ℝ)‖⁻¹ • (p.2 : Fin n → ℝ) = (1 + (p.1 : ℝ)) • (p.2 : Fin n → ℝ)
          rw [← eq_inv_of_mul_eq_one_left hp]
      rw [hq0, hH]
  refine ⟨⟨_, hcont⟩, fun t x h => ite_eq_left h, fun t x s v h hv => ?_⟩
  have h1 : 1 ≤ ρ (t, x) := by
    change 1 ≤ (1 + (t : ℝ)) * ‖(x : Fin n → ℝ)‖
    linarith [s.2.1]
  have hqs : q ⟨(t, x), h1⟩ = (s, v) := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change (1 + (t : ℝ)) * ‖(x : Fin n → ℝ)‖ - 1 = s
      linarith
    · change ‖(x : Fin n → ℝ)‖⁻¹ • (x : Fin n → ℝ) = v
      have h0 : ‖(x : Fin n → ℝ)‖ ≠ 0 := hx0 (t, x) h1
      calc ‖(x : Fin n → ℝ)‖⁻¹ • (x : Fin n → ℝ)
          = ‖(x : Fin n → ℝ)‖⁻¹ • (‖(x : Fin n → ℝ)‖ • (v : Fin n → ℝ)) :=
            congrArg (‖(x : Fin n → ℝ)‖⁻¹ • ·) hv
        _ = v := inv_smul_smul₀ h0 _
  have hge : (if ρ (t, x) ≤ 1 then χ ((1 + (t : ℝ)) • (x : Fin n → ℝ)) else g (t, x)) =
      H (s, v) := by
    split_ifs with hle
    · have h2 : (1 + (t : ℝ)) * ‖(x : Fin n → ℝ)‖ = 1 := le_antisymm hle h1
      have hs : s = 0 := Subtype.ext (by change (s : ℝ) = 0; linarith)
      have hv' : (1 + (t : ℝ)) • (x : Fin n → ℝ) = v := by
        rw [hv, smul_smul, h2, one_smul]
      rw [hs, hH, hv']
    · rw [hg _ h1, hqs]
  exact hge

/-- **CW complexes with homotopic attaching maps**, with the map on the cells given by the
homotopies. Let `X` and `Y` be Hausdorff spaces with CW structures relative to `D` and `D'`, let `e`
be a bijection between their cells, and let `φ : X ⟶ Y` be a continuous map that restricts to a
homotopy equivalence `D ⟶ D'`. For every `n`-cell `j` of `X` with characteristic map `χ_j` let `H j`
be a homotopy from the attaching map of `e j` to the image under `φ` of the attaching map of `j`,
inside `skeletonLT Y n`. Suppose that `φ (χ_j x) = χ_{e j} (2 x)` for `‖x‖ ≤ 1/2`, and `φ (χ_j ((1 +
s) / 2 • v)) = H j (s, v)` for a unit vector `v` and `0 ≤ s ≤ 1`. Then `φ` is a homotopy
equivalence. -/
theorem exists_homotopyEquiv_of_attachingMap_homotopy
    (e : ∀ n, cell (univ : Set X) n ≃ cell (univ : Set Y) n) (φ : C(X, Y))
    (hD : ∃ e₀ : D ≃ₕ D', ∀ x, (e₀ x : Y) = φ x)
    (H : ∀ n, cell (univ : Set X) n → C(I × sphere (0 : Fin n → ℝ) 1, Y))
    (h₀ : ∀ (n : ℕ) j v, H n j (0, v) = map n (e n j) v)
    (hH : ∀ (n : ℕ) j p, H n j p ∈ (skeletonLT (univ : Set Y) (n : ℕ∞) : Set Y))
    (hφ : ∀ (n : ℕ) j (x : Fin n → ℝ), ‖x‖ ≤ 1 / 2 → φ (map n j x) = map n (e n j) ((2 : ℝ) • x))
    (hφ' : ∀ (n : ℕ) j (s : I) (v : sphere (0 : Fin n → ℝ) 1),
      φ (map n j (((1 + (s : ℝ)) / 2) • (v : Fin n → ℝ))) = H n j (s, v)) :
    ∃ E : X ≃ₕ Y, E.toFun = φ := by
  choose G hG₁ hG₂ using fun n (j : cell (univ : Set X) n) =>
    exists_stretch (continuousOn n (e n j)) (H n j) (h₀ n j)
  -- Every point is in the inner ball or on the outer shell.
  have hcase : ∀ {n : ℕ} (t : I) (x : closedBall (0 : Fin n → ℝ) 1),
      (1 + (t : ℝ)) * ‖(x : Fin n → ℝ)‖ ≤ 1 ∨ ∃ (s : I) (v : sphere (0 : Fin n → ℝ) 1),
        (1 + (t : ℝ)) * ‖(x : Fin n → ℝ)‖ = 1 + s ∧ (x : Fin n → ℝ) = ‖(x : Fin n → ℝ)‖ • v := by
    intro n t x
    by_cases h : (1 + (t : ℝ)) * ‖(x : Fin n → ℝ)‖ ≤ 1
    · exact Or.inl h
    have hx1 := mem_closedBall_zero_iff.1 x.2
    have h0 : ‖(x : Fin n → ℝ)‖ ≠ 0 := fun h0 => h (by rw [h0, mul_zero]; exact zero_le_one)
    refine Or.inr ⟨⟨(1 + (t : ℝ)) * ‖(x : Fin n → ℝ)‖ - 1, by linarith, ?_⟩,
      ⟨‖(x : Fin n → ℝ)‖⁻¹ • (x : Fin n → ℝ), ?_⟩, by simp, (smul_inv_smul₀ h0 _).symm⟩
    · nlinarith [t.2.1, t.2.2, norm_nonneg (x : Fin n → ℝ)]
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]
  refine exists_homotopyEquiv_of_cell_homotopy e φ hD G (fun n j x => ?_) (fun n j x => ?_)
    (fun n j p => ?_) fun n j t x hx => ?_
  · rw [hG₁ n j 0 x (by simpa using mem_closedBall_zero_iff.1 x.2)]
    simp
  · obtain h | ⟨s, v, h, hv⟩ := hcase 1 x
    · rw [hG₁ n j 1 x h, hφ n j x (by
        rw [Set.Icc.coe_one] at h
        linarith)]
      congr 1
      norm_num
    · rw [hG₂ n j 1 x s v h hv, ← hφ']
      congr 2
      rw [← h, hv, norm_smul, mem_sphere_zero_iff_norm.1 v.2]
      congr 1
      rw [Set.Icc.coe_one]
      norm_num
  · obtain ⟨t, x⟩ := p
    obtain h | ⟨s, v, h, hv⟩ := hcase t x
    · rw [hG₁ n j t x h]
      refine map_mem_skeletonLT_succ _ ?_
      rwa [norm_smul, Real.norm_of_nonneg (by linarith [t.2.1])]
    · rw [hG₂ n j t x s v h hv]
      exact skeletonLT_mono (m := (n : ℕ∞)) (n := ((n + 1 : ℕ) : ℕ∞)) (by exact_mod_cast n.le_succ)
        (hH _ _ _)
  · obtain h | ⟨s, v, h, hv⟩ := hcase t x
    · have ht : (t : ℝ) = 0 := le_antisymm (by rw [hx] at h; linarith) t.2.1
      have hmem := hH n j (0, ⟨x, mem_sphere_zero_iff_norm.2 hx⟩)
      rw [h₀] at hmem
      rw [hG₁ n j t x h, ht, add_zero, one_smul]
      exact hmem
    · rw [hG₂ n j t x s v h hv]
      exact hH _ _ _

end Main

end TopComb
