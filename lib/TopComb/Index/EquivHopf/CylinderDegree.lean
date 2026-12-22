module

public import TopComb.Index.EquivHopf.ManifoldOrientation
import TopComb.Index.DegreeExcision
import TopComb.Index.EquivHopf.OrbitIndex

/-!
# Degree of a self-map on an open cylinder

To compute the degree of a join in Kushkuley and Balanov, Remark 1.2, excise
the two ends. The open part is a cylinder. The degree of the product with its
interval coordinate is calculated by embedding the interval as an arc of the
circle and using the product formula for closed manifolds.
-/

@[expose] public section

noncomputable section

open Set Topology Module TauCeti Metric

namespace TopComb.EquivHopf

variable {M N E V : Type} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
  [TopologicalSpace N] [T2Space N] [ConnectedSpace N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
  (o : HomologicalOrientation M E n) (hE : finrank ℝ E = n)

/-- Simultaneously changing the orientation and the chart model of source and
target leaves the degree of a proper self-map unchanged. -/
theorem degree_self_eq [ChartedSpace V M] (p : HomologicalOrientation M V n)
    (hV : finrank ℝ V = n) {f : C(M, M)} (hf : IsProperMap f) :
    o.degree o hE f = p.degree p hV f := by
  let i := (Homeomorph.refl M : C(M, M))
  have hi : IsProperMap i := isProperMap_id
  have hn : o.degree p hE i ≠ 0 := by
    exact (Int.isUnit_iff.mpr (degree_homeomorph o p hE hV (Homeomorph.refl M))).ne_zero
  have h := o.degree_comp o p hE hE hV hi hf
  rw [show i.comp f = f.comp i from rfl, o.degree_comp p p hE hV hV hf hi, mul_comm] at h
  exact mul_left_cancel₀ hn h.symm

/-- The degree of a self-map can be computed on any connected invariant open
part containing an entire fibre, provided the restriction is proper. -/
theorem degree_self_of_openEmbedding [ChartedSpace V N] [CompactSpace N]
    (p : HomologicalOrientation N V n) (hV : finrank ℝ V = n)
    {j : C(M, N)} (hj : IsOpenEmbedding j)
    {f : C(M, M)} (hf : IsProperMap f) (g : C(N, N)) (hc : g.comp j = j.comp f)
    (x : M) (hx : g ⁻¹' {j x} ⊆ range j) :
    p.degree p hV g = o.degree o hE f := by
  let e := ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := V) (F := E) (hV.trans hE.symm)
  let : ChartedSpace V E := e.toHomeomorph.chartedSpace
  let : ChartedSpace V M := ChartedSpace.comp V E M
  rw [SphereDegree.degree_via_openEmbeddings p p hV hV hj hj g f x hx hc,
    (p.comap hj).localDegree_eq_degree _ _ hV hf x]
  exact degree_self_eq _ hV o hE hf

variable [CompactSpace M]

/-- Taking the product with the identity of the open unit interval preserves
the degree of any self-map of a closed connected oriented manifold. -/
theorem degree_prodMap_id_ioo
    (p : HomologicalOrientation (M × ioo) (E × ℝ) (n + 1))
    (hP : finrank ℝ (E × ℝ) = n + 1) (f : C(M, M)) :
    p.degree p hP (f.prodMap (ContinuousMap.id ioo)) = o.degree o hE f := by
  let W := EuclideanSpace ℝ (Fin 2)
  let S := sphere (0 : W) 1
  have hv : finrank ℝ W = 0 + 1 + 1 := by simp [W]
  let : Fact (finrank ℝ W = 0 + 1 + 1) := ⟨hv⟩
  have : ConnectedSpace S := BoundaryDegree.connectedSpace_sphere (V := W) (m := 0)
  obtain ⟨oW⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := W) hv
  let L := EuclideanSpace ℝ (Fin 1)
  have hl : finrank ℝ L = 1 := by simp [L]
  let oS : HomologicalOrientation S L 1 :=
    orientationOfFundamentalClass L (isFundamentalClass_sphereClass oW)
  let q : S := Classical.arbitrary S
  let e := ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := ℝ) (F := L) (by rw [hl, finrank_self])
  have he := (stereographic' 1 q).symm.isOpenEmbedding (stereographic'_target q)
  have hi := he.comp (e.toHomeomorph.isOpenEmbedding.comp ioo.isOpen.isOpenEmbedding_subtypeVal)
  let i : C(ioo, S) := ⟨_, hi.continuous⟩
  let j := (ContinuousMap.id M).prodMap i
  have hj : IsOpenEmbedding j := IsOpenEmbedding.id.prodMap hi
  let g := f.prodMap (ContinuousMap.id S)
  let t := f.prodMap (ContinuousMap.id ioo)
  have ht : IsProperMap t := f.continuous.isProperMap.prodMap isProperMap_id
  have : ContractibleSpace ioo :=
    (convex_Ioo (0 : ℝ) 1).contractibleSpace (nonempty_Ioo.2 one_pos)
  let x : M × ioo := Classical.arbitrary _
  have hx : g ⁻¹' {j x} ⊆ range j := by
    intro z hz
    exact ⟨(z.1, x.2), Prod.ext rfl (congrArg Prod.snd (show g z = j x from hz)).symm⟩
  let : ChartedSpace (E × L) (M × S) := prodChartedSpace E M L S
  rw [← degree_self_of_openEmbedding p hP (prodOrientation hE hl o oS)
    (by rw [finrank_prod, hE, hl]) hj ht g rfl x hx]
  unfold g
  rw [degree_prodMap, oS.degree_id, mul_one]

end TopComb.EquivHopf
