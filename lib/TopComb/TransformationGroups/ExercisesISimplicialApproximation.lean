module

public import TopComb.Smith.GComplex
public import PaperLib.AlgebraicTopology.SimplicialComplex.FreeQuotientCovering
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Compact
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Homotopy
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Restriction

/-!
# Equivariant simplicial approximation: the star condition

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Exercise I.6
(p. 68). Let a discrete group `G` act simplicially on simplicial complexes `K` and `L`. The
condition `(*)` on `K` is: if `g(σ) = σ` for a simplex `σ`, then `g` leaves `σ` pointwise fixed
(`TopComb.FixesInvariantFaces`).

* `fixesInvariantFaces_barycentricSubdivision`: the first barycentric subdivision of `K` satisfies
  `(*)`;
* `exists_homotopy_of_support_subset`: two maps `f₀, f₁ : X → |L|` of a polyhedron `X` such that
  the carrier of `f₀(x)` is a face of the carrier of `f₁(x)` for every `x` are homotopic by the
  homotopy `(1 - t) f₀(x) + t f₁(x)`;
* `exists_equivariant_simplicial_approximation`: if `L` satisfies `(*)`, and `F : |K| → |L|` is an
  equivariant map that sends the open star of every vertex of `K` into the open star of a vertex of
  `L`, then there is an equivariant simplicial map `φ : K → L` with `|φ|(x)` in the carrier of
  `F(x)` for all `x`, and `|φ|` is equivariantly homotopic to `F`. The vertex `φ(v)` is chosen for
  one vertex `v` of each orbit: an element of the isotropy group of `v` fixes `F(v)`, hence leaves
  the carrier of `F(v)` invariant, and so fixes its vertices by `(*)`; and `φ(v)` is one of them.

The polyhedra have the weak topology, and the complexes may be infinite.
-/

@[expose] public section

noncomputable section

open Set Topology AbstractSimplicialComplex TauCeti.SetLike

namespace TopComb

attribute [local instance] faceMulAction realizationMulAction
  IsSimplicialAction.barycentricSubdivision Classical.decEq

/-! ### The condition `(*)` -/

section Condition

variable {V : Type*} (K : AbstractSimplicialComplex V) (G : Type*) [Group G] [MulAction G V]

/-- **The condition `(*)`** (Bredon, *Introduction to Compact Transformation Groups*, Exercise I.6,
p. 68) for an action of `G` on the vertices of a simplicial complex `K`: if `g(σ) = σ` for a simplex
`σ` of `K`, then `g` leaves `σ` pointwise fixed. -/
def FixesInvariantFaces : Prop :=
  ∀ (g : G) (σ : Finset V), σ ∈ K → σ.map ⟨(g • ·), MulAction.injective g⟩ = σ →
    ∀ v ∈ σ, g • v = v

variable {G} [K.IsSimplicialAction G]

/-- **The first barycentric subdivision satisfies `(*)`** (Bredon, *Introduction to Compact
Transformation Groups*, Exercise I.6, p. 68). -/
theorem fixesInvariantFaces_barycentricSubdivision :
    FixesInvariantFaces K.barycentricSubdivision G := by
  intro g σ hσ hg v hv
  have hv' := hv
  rw [← hg] at hv'
  obtain ⟨w, hw, hwv⟩ := Finset.mem_map.1 hv'
  exact Smith.conditionA_barycentricSubdivision g hσ v hv ⟨w, hw, hwv⟩

end Condition

/-! ### Coordinates of translates -/

section Translates

variable {V : Type*} {K : AbstractSimplicialComplex V} {G : Type*} [Group G] [MulAction G V]
  [K.IsSimplicialAction G]

theorem realization_smul_coe_apply (g : G) (x : K.Realization) (v : V) :
    (g • x : K.Realization).1 (g • v) = x.1 v := by
  rw [realizationMulAction_smul_val]
  exact Finsupp.mapDomain_apply_of_injective (MulAction.injective g) _ _

theorem support_realization_smul (g : G) (x : K.Realization) :
    (g • x : K.Realization).1.support = x.1.support.map ⟨(g • ·), MulAction.injective g⟩ := by
  ext v
  obtain ⟨u, rfl⟩ : ∃ u, g • u = v := ⟨g⁻¹ • v, smul_inv_smul g v⟩
  rw [Finsupp.mem_support_iff, realization_smul_coe_apply, ← Finsupp.mem_support_iff]
  exact (Finset.mem_map' ⟨(g • ·), MulAction.injective g⟩).symm

theorem smul_mem_openStarRealization_iff (g : G) (x : K.Realization) (v : V) :
    g • x ∈ K.openStarRealization (g • v) ↔ x ∈ K.openStarRealization v := by
  rw [mem_openStarRealization, mem_openStarRealization, realization_smul_coe_apply]

theorem realization_smul_vertex (g : G) (v : V) : g • K.vertex v = K.vertex (g • v) := by
  apply Subtype.ext
  rw [realizationMulAction_smul_val, vertex_val, vertex_val, Finsupp.mapDomain_single]

end Translates

/-! ### The homotopy along segments -/

section Homotopy

variable {V W : Type*} {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}

theorem mem_convexHull_of_support_subset {z : L.Realization} {A : Finset W}
    (h : z.1.support ⊆ A) :
    z.1 ∈ convexHull ℝ (A.image (fun v => Finsupp.single v (1 : ℝ)) : Set (W →₀ ℝ)) := by
  refine convexHull_mono ?_ (mem_convexHull_carrier L z)
  rw [carrier_val]
  exact_mod_cast Finset.image_subset_image h

/-- The point `(1 - t) a + t b` of `|L|`, when the carrier of `a` is a face of the carrier of
`b`. -/
def segmentPoint (a b : L.Realization) (h : a.1.support ⊆ b.1.support) (t : unitInterval) :
    L.Realization :=
  faceInclusion L ⟨b.1.support, support_mem L b⟩ (StandardSimplex.lineMap
    ⟨a.1, mem_convexHull_of_support_subset h⟩ ⟨b.1, mem_convexHull_of_support_subset subset_rfl⟩ t)

@[simp] theorem segmentPoint_val (a b : L.Realization) (h : a.1.support ⊆ b.1.support)
    (t : unitInterval) :
    (segmentPoint a b h t).1 = AffineMap.lineMap a.1 b.1 (t : ℝ) := by
  rw [segmentPoint, faceInclusion_val, StandardSimplex.coe_lineMap]

theorem support_segmentPoint_subset (a b : L.Realization) (h : a.1.support ⊆ b.1.support)
    (t : unitInterval) : (segmentPoint a b h t).1.support ⊆ b.1.support := by
  rw [segmentPoint, faceInclusion_val]
  exact StandardSimplex.support_subset _

/-- **Homotopies along segments.** If `f₀, f₁ : |K| → |L|` are maps such that the carrier of `f₀(x)`
is a face of the carrier of `f₁(x)` for every `x`, then `(1 - t) f₀(x) + t f₁(x)` is a homotopy
from `f₀` to `f₁`. -/
theorem exists_homotopy_of_support_subset (f₀ f₁ : C(K.Realization, L.Realization))
    (h : ∀ x, (f₀ x).1.support ⊆ (f₁ x).1.support) :
    ∃ H : f₀.Homotopy f₁, ∀ t x, H (t, x) = segmentPoint (f₀ x) (f₁ x) (h x) t := by
  have hc : Continuous fun p : unitInterval × K.Realization =>
      segmentPoint (f₀ p.2) (f₁ p.2) (h p.2) p.1 := by
    refine continuous_prod_iff_faceInclusion.2 fun σ => ?_
    have hcj : ∀ f : C(K.Realization, L.Realization), Continuous fun
        p : unitInterval × StandardSimplex σ.1 => f (faceInclusion K σ p.2) := fun f =>
      f.continuous.comp ((continuous_faceInclusion K σ).comp continuous_snd)
    -- the values lie in a finite subcomplex
    obtain ⟨A, hA⟩ := exists_finset_support_subset_of_isCompact (isCompact_range (hcj f₁))
    let s : Set L.Realization := {z | (z.1.support : Set W) ⊆ A}
    have hs : IsCompact s := L.isCompact_setOf_support_subset (A : Set W) A.finite_toSet
    have hmem : ∀ p : unitInterval × StandardSimplex σ.1,
        segmentPoint (f₀ (faceInclusion K σ p.2)) (f₁ (faceInclusion K σ p.2)) (h _) p.1 ∈ s :=
      fun p => (Finset.coe_subset.2 (support_segmentPoint_subset _ _ _ _)).trans
        (Finset.coe_subset.2 (hA _ ⟨p, rfl⟩))
    refine continuous_subtype_val.comp (f := fun p => (⟨_, hmem p⟩ : s)) ?_
    refine (isClosedEmbedding_realization_coe_restrict L hs).isInducing.continuous_iff.2
      (continuous_pi fun w => ?_)
    have h0 := (continuous_apply w).comp ((continuous_realization_coe L).comp (hcj f₀))
    have h1 := (continuous_apply w).comp ((continuous_realization_coe L).comp (hcj f₁))
    have ht : Continuous fun p : unitInterval × StandardSimplex σ.1 => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    refine ((ht.mul (h1.sub h0)).add h0).congr fun p => ?_
    simp [AffineMap.lineMap_apply]
  refine ⟨{ toFun := fun p => segmentPoint (f₀ p.2) (f₁ p.2) (h p.2) p.1
            continuous_toFun := hc
            map_zero_left := fun x => Subtype.ext (by simp)
            map_one_left := fun x => Subtype.ext (by simp) }, fun _ _ => rfl⟩

end Homotopy

/-! ### The approximation -/

section Approximation

variable {V W : Type*} [DecidableEq W] {K : AbstractSimplicialComplex V}
  {L : AbstractSimplicialComplex W} {G : Type*} [Group G] [MulAction G V] [MulAction G W]
  [K.IsSimplicialAction G] [L.IsSimplicialAction G]

/-- **Equivariant simplicial approximation under the star condition** (Bredon, *Introduction to
Compact Transformation Groups*, Exercise I.6, p. 68). Let `L` satisfy `(*)`, and let `F : |K| → |L|`
be an equivariant map such that the open star of every vertex of `K` is sent into the open star of
some vertex of `L`. Then there is an equivariant simplicial map `φ : K → L` such that, for every
`x`, the point `|φ|(x)` lies in the carrier of `F(x)`, and such that `|φ|` is equivariantly
homotopic to `F`. -/
theorem exists_equivariant_simplicial_approximation (hL : FixesInvariantFaces L G)
    (F : C(K.Realization, L.Realization)) (hF : ∀ (g : G) x, F (g • x) = g • F x)
    (hstar : ∀ v, ∃ w, K.openStarRealization v ⊆ F ⁻¹' L.openStarRealization w) :
    ∃ φ : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
        L.toPreAbstractSimplicialComplex,
      (∀ (g : G) v, φ (g • v) = g • φ v) ∧
      (∀ x, (φ.realizationMap x).1.support ⊆ (F x).1.support) ∧
      ∃ H : φ.realizationMap.Homotopy F, ∀ (g : G) t x, H (t, g • x) = g • H (t, x) := by
  choose u hu using hstar
  -- an element of the isotropy group of `v` fixes `u v`
  have hstab : ∀ (g : G) v, g • v = v → g • u v = u v := by
    intro g v hg
    have h1 : g • F (K.vertex v) = F (K.vertex v) := by rw [← hF, realization_smul_vertex, hg]
    refine hL g _ (support_mem L (F (K.vertex v))) ?_ (u v) ?_
    · rw [← support_realization_smul, h1]
    · refine (mem_openStarRealization_iff_mem_support _).1 (hu v ?_)
      rw [mem_openStarRealization, vertex_val, Finsupp.single_eq_same]
      exact one_pos
  -- the choice on one vertex of each orbit
  let r : V → V := fun v => (Quotient.mk (MulAction.orbitRel G V) v).out
  have hr : ∀ v, ∃ g : G, g • r v = v := fun v => by
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1
      (MulAction.orbitRel_apply.1 (Quotient.mk_out (s := MulAction.orbitRel G V) v))
    exact ⟨g⁻¹, by rw [show r v = g • v from hg.symm, inv_smul_smul]⟩
  choose c hc using hr
  let φ : V → W := fun v => c v • u (r v)
  have hφe : ∀ (g : G) v, φ (g • v) = g • φ v := fun g v => by
    have hrg : r (g • v) = r v := congrArg Quotient.out
      (Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit v g)))
    have h1 : ((g * c v)⁻¹ * c (g • v)) • r v = r v := by
      rw [mul_smul, inv_smul_eq_iff, mul_smul, hc, ← hrg, hc]
    have h2 := hstab _ _ h1
    rw [mul_smul, inv_smul_eq_iff, mul_smul] at h2
    change c (g • v) • u (r (g • v)) = g • c v • u (r v)
    rw [hrg, h2]
  have hφs : ∀ v x, x ∈ K.openStarRealization v → F x ∈ L.openStarRealization (φ v) := by
    intro v x hx
    have h1 : (c v)⁻¹ • x ∈ K.openStarRealization (r v) := by
      rwa [← smul_mem_openStarRealization_iff (c v), smul_inv_smul, hc]
    have h2 := hu _ h1
    rwa [mem_preimage, ← smul_mem_openStarRealization_iff (c v), ← hF, smul_inv_smul] at h2
  -- `φ` is simplicial: use a point in the open simplex
  have hφf : ∀ σ ∈ K, σ.image φ ∈ L := by
    intro σ hσ
    let b : K.Realization := ⟨K.faceBarycenter ⟨σ, hσ⟩, K.faceBarycenter_mem_realization hσ⟩
    have hne := K.isRelLowerSet_faces.prop_of_mem hσ
    refine L.isRelLowerSet_faces.mem_of_le (support_mem L (F b)) (fun w hw => ?_)
      (hne.image φ)
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    refine (mem_openStarRealization_iff_mem_support _).1 (hφs v b ?_)
    rw [mem_openStarRealization]
    change 0 < K.faceBarycenter ⟨σ, hσ⟩ v
    rw [faceBarycenter_apply]
    simp only [hv, ↓reduceIte]
    exact inv_pos.2 (Nat.cast_pos.2 (Finset.card_pos.2 hne))
  let Φ : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      L.toPreAbstractSimplicialComplex := ⟨φ, fun {σ} hσ => hφf σ hσ⟩
  have hsupp : ∀ x, (Φ.realizationMap x).1.support ⊆ (F x).1.support := by
    intro x w hw
    rw [TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap] at hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    exact (mem_openStarRealization_iff_mem_support _).1
      (hφs v x ((mem_openStarRealization_iff_mem_support _).2 hv))
  have hΦe : ∀ (g : G) x, Φ.realizationMap (g • x) = g • Φ.realizationMap x := by
    intro g x
    apply Subtype.ext
    rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
      realizationMulAction_smul_val, realizationMulAction_smul_val,
      PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, ← Finsupp.mapDomain_comp,
      ← Finsupp.mapDomain_comp]
    exact congrArg (fun f : V → W => Finsupp.mapDomain f x.1) (funext fun v => hφe g v)
  obtain ⟨H, hH⟩ := exists_homotopy_of_support_subset Φ.realizationMap F hsupp
  refine ⟨Φ, hφe, hsupp, H, fun g t x => ?_⟩
  apply Subtype.ext
  rw [hH, hH, realizationMulAction_smul_val, segmentPoint_val, segmentPoint_val, hΦe, hF,
    realizationMulAction_smul_val, realizationMulAction_smul_val]
  exact ((Finsupp.lmapDomain ℝ ℝ (g • ·)).toAffineMap.apply_lineMap _ _ _).symm

end Approximation

end TopComb
