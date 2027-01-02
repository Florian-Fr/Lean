import HananiTutteGenusThree.RibbonRealization
import TopComb.FiberPolytopes.MonotonePathPolytopes
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite

namespace HananiTutteGenusThree.Ribbon

open AbstractSimplicialComplex PreAbstractSimplicialComplex TopComb.Nerve TopComb.FiberPolytopes
open Set

set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false

section PLArc

variable {W : Type} [DecidableEq W] [Fintype W]
variable {n : Nat} (p : Fin (n+1) → W)

def vertexAt (k : Nat) : W := p ⟨k%(n+1),Nat.mod_lt _ (by omega)⟩

theorem vertexAt_fin (i : Fin (n+1)) : vertexAt p i.val = p i := by
  apply congrArg p
  exact Fin.ext (Nat.mod_eq_of_lt i.isLt)

noncomputable def basisAt (k : Nat) : W → ℝ := fun x =>
  if x=vertexAt p k then 1 else 0

/-- A linear functional increasing by one at each successive vertex of the arc. -/
noncomputable def pathHeight : (W → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i : Fin (n+1), (i.val : ℝ)*x (p i)
  map_add' x y := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply,smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [RingHom.id_apply]
    ring

theorem height_basis (hp : Function.Injective p) {k : Nat} (hk : k≤n) :
    pathHeight p (basisAt p k) = (k:ℝ) := by
  let i : Fin (n+1) := ⟨k,by omega⟩
  have hi : vertexAt p k = p i := by exact vertexAt_fin p i
  change (∑ j : Fin (n+1), (j.val:ℝ)*basisAt p k (p j))=_
  simp only [basisAt,hi,hp.eq_iff,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ i]
  simp [i]

theorem height_strict (hp : Function.Injective p) :
    ∀ k < n, pathHeight p (basisAt p k) < pathHeight p (basisAt p (k+1)) := by
  intro k hk
  rw [height_basis p hp (by omega),height_basis p hp (by omega)]
  exact_mod_cast (show k<k+1 by omega)

/-- The coordinate-space realization of a PL path, parametrized by its linear height. -/
noncomputable def arcCoord (t : ℝ) : W → ℝ :=
  polygonalPath (pathHeight p) (basisAt p) n t

theorem arcCoord_continuous : Continuous (arcCoord p) :=
  continuous_polygonalPath (pathHeight p) (basisAt p) n

theorem arcCoord_integer (hp : Function.Injective p) (k : Nat) (hk : k≤n) :
    arcCoord p k = basisAt p k := by
  rw [← height_basis p hp hk]
  exact polygonalPath_apply (height_strict p hp) hk

theorem arcCoord_affine (hp : Function.Injective p) {k : Nat} (hk : k<n)
    {t : ℝ} (ht : t∈ Icc (k:ℝ) (k+1:ℕ)) :
    arcCoord p t = basisAt p k+(t-k) • (basisAt p (k+1)-basisAt p k) := by
  have ht' : t∈ Icc (pathHeight p (basisAt p k)) (pathHeight p (basisAt p (k+1))) := by
    rw [height_basis p hp (by omega),height_basis p hp (by omega)]
    exact ht
  unfold arcCoord
  rw [polygonalPath_eq (height_strict p hp) hk ht',
    height_basis p hp (by omega),height_basis p hp (by omega)]
  push_cast
  ring_nf

theorem exists_segment (hn : 0<n) (hp : Function.Injective p) (t : Icc (0:ℝ) (n:ℝ)) :
    ∃ k < n, t.val ∈ Icc (k:ℝ) (k+1:ℕ) := by
  have h : t.val ∈ Icc (pathHeight p (basisAt p 0)) (pathHeight p (basisAt p n)) := by
    rw [height_basis p hp (by omega),height_basis p hp (le_rfl)]
    exact t.prop
  obtain ⟨k,hk,ht⟩ := exists_mem_Icc hn h
  rw [height_basis p hp (by omega),height_basis p hp (by omega)] at ht
  exact ⟨k,hk,ht⟩

theorem arcCoord_height (hn : 0<n) (hp : Function.Injective p) (t : Icc (0:ℝ) (n:ℝ)) :
    pathHeight p (arcCoord p t.val) = t.val := by
  obtain ⟨k,hk,ht⟩ := exists_segment p hn hp t
  have ht' : t.val∈ Icc (pathHeight p (basisAt p k)) (pathHeight p (basisAt p (k+1))) := by
    rw [height_basis p hp (by omega),height_basis p hp (by omega)]
    exact ht
  exact (apply_polygonalPath_mem (height_strict p hp) hk ht').1

/-- The standard coordinate map on the polyhedron of a finite complex. -/
def coord (K : PreAbstractSimplicialComplex W) (x : Poly K) : W → ℝ := x.val.val

theorem coord_closedEmbedding (K : PreAbstractSimplicialComplex W) :
    Topology.IsClosedEmbedding (coord K) := by
  letI : CompactSpace (Poly K) := TopComb.TriangulatedSurfaces.compactSpace_poly (Set.toFinite K.faces)
  exact ((continuous_realization_coe (⊤ : AbstractSimplicialComplex W)).comp continuous_subtype_val).isClosedEmbedding
    ((injective_realization_coe (⊤ : AbstractSimplicialComplex W)).comp Subtype.val_injective)

/-- At a parameter between adjacent vertices, the coordinate point belongs to the simplex on
those two vertices, hence to the actual polyhedron of the given complex. -/
theorem arcCoord_mem_poly (K : PreAbstractSimplicialComplex W) (hn : 0<n)
    (hp : Function.Injective p) (hedge : ∀ k<n, ({vertexAt p k,vertexAt p (k+1)} : Finset W)∈K)
    (t : Icc (0:ℝ) (n:ℝ)) : ∃ x : Poly K, coord K x = arcCoord p t.val := by
  classical
  obtain ⟨k,hk,ht⟩ := exists_segment p hn hp t
  let a := vertexAt p k
  let b := vertexAt p (k+1)
  let theta : ℝ := t.val-k
  let z : W →₀ ℝ := Finsupp.single a 1+theta • (Finsupp.single b 1-Finsupp.single a 1)
  have htheta : theta ∈ Icc (0:ℝ) 1 := by
    dsimp [theta]
    have h1 := ht.1
    have h2 := ht.2
    push_cast at h2
    exact ⟨by linarith,by linarith⟩
  have hseg : z ∈ segment ℝ (Finsupp.single a 1) (Finsupp.single b 1) := by
    rw [segment_eq_image']
    exact ⟨theta,htheta,rfl⟩
  have hConv : z ∈ convexHull ℝ (({a,b} : Finset W).image (fun v => Finsupp.single v (1:ℝ)) : Set (W→₀ℝ)) := by
    apply (convex_convexHull _ _).segment_subset ?_ ?_ hseg
    · apply subset_convexHull _
      simp
    · apply subset_convexHull _
      simp
  have hz : z ∈ (standardGeometricComplex (⊤ : AbstractSimplicialComplex W)).space := by
    apply mem_realization_iff.2
    refine ⟨{a,b},?_,?_⟩
    · change ({a,b} : Finset W).Nonempty
      simp
    · convert hConv using 1
      ext w
      simp [Finset.mem_image]
  let y : Realization (⊤ : AbstractSimplicialComplex W) := ⟨z,hz⟩
  have hzsub : z.support ⊆ {a,b} := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hh
    have hxa : x≠a := fun h => hh (.inl h)
    have hxb : x≠b := fun h => hh (.inr h)
    exact (Finsupp.mem_support_iff.1 hx) (by simp [z,Finsupp.single_apply,hxa.symm,hxb.symm])
  have hzne : z.support.Nonempty := by
    by_contra h
    have he : z=0 := Finsupp.support_eq_empty.1 (Finset.not_nonempty_iff_eq_empty.1 h)
    have hs := Realization.sum_eq_one (⊤ : AbstractSimplicialComplex W) y
    change z.sum (fun _ r => r)=1 at hs
    simp [he] at hs
  let x : Poly K := ⟨y,(K.isRelLowerSet_faces (hedge k hk)).2 hzsub hzne⟩
  refine ⟨x,?_⟩
  rw [arcCoord_affine p hp hk ht]
  ext w
  change z w=_
  simp [z,basisAt,a,b,theta,Finsupp.single_apply,eq_comm]

/-- A simple finite edge path gives a genuine embedded PL arc in the weak realization.
The map has explicit affine coordinates between consecutive integer parameters. -/
theorem exists_embedded_PL_arc (K : PreAbstractSimplicialComplex W) (hn : 0<n)
    (hp : Function.Injective p) (hedge : ∀ k<n, ({vertexAt p k,vertexAt p (k+1)} : Finset W)∈K) :
    ∃ g : C(Icc (0:ℝ) (n:ℝ),Poly K),
      Topology.IsClosedEmbedding g ∧
      (∀ t : Icc (0:ℝ) (n:ℝ), coord K (g t)=arcCoord p t.val) ∧
      (∀ i : Fin (n+1), ∀ t : Icc (0:ℝ) (n:ℝ), t.val=i.val →
        (g t).val.val = Finsupp.single (p i) 1) ∧
      (∀ t : Icc (0:ℝ) (n:ℝ), ∃ k<n, t.val∈Icc (k:ℝ) (k+1:ℕ) ∧
        (g t).val.val.support ⊆ {vertexAt p k,vertexAt p (k+1)}) := by
  classical
  let q := fun t => Classical.choose (arcCoord_mem_poly p K hn hp hedge t)
  have hq : ∀ t, coord K (q t)=arcCoord p t.val := fun t =>
    Classical.choose_spec (arcCoord_mem_poly p K hn hp hedge t)
  have hc : Continuous q := by
    apply (coord_closedEmbedding K).isEmbedding.continuous_iff.2
    change Continuous (fun t => coord K (q t))
    simp only [hq]
    exact (arcCoord_continuous p).comp continuous_subtype_val
  have hi : Function.Injective q := by
    intro t u h
    apply Subtype.ext
    rw [← arcCoord_height p hn hp t,← arcCoord_height p hn hp u,←hq t,←hq u,h]
  refine ⟨⟨q,hc⟩,hc.isClosedEmbedding hi,hq,?_,?_⟩
  · intro i t ht
    apply Finsupp.ext
    intro w
    change (coord K (q t)) w = _
    rw [hq,ht,arcCoord_integer p hp i.val (by have := i.isLt; omega)]
    simp [basisAt,vertexAt_fin p i,Finsupp.single_apply,eq_comm]
  · intro t
    obtain ⟨k,hk,ht⟩ := exists_segment p hn hp t
    refine ⟨k,hk,ht,?_⟩
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton]
    by_contra hh
    have hxa : x≠vertexAt p k := fun h => hh (.inl h)
    have hxb : x≠vertexAt p (k+1) := fun h => hh (.inr h)
    apply (Finsupp.mem_support_iff.1 hx)
    change (coord K (q t)) x=0
    rw [hq,arcCoord_affine p hp hk ht]
    simp [basisAt,hxa,hxb]

#print axioms exists_embedded_PL_arc

end PLArc
end HananiTutteGenusThree.Ribbon
