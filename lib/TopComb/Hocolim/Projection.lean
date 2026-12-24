module

public import TopComb.Hocolim.NerveDiagram
public import Mathlib.Topology.PartitionOfUnity

/-!
# The projection lemma for open coverings

Let `U` be an open covering of a space `X` that has a subordinate partition of unity, for example
any open covering of a paracompact Hausdorff space. Then the projection of the homotopy colimit of
the nerve diagram of `U` to `X` is a homotopy equivalence
(`TopComb.exists_homotopyEquiv_nerveProj_of_isOpen`).

The homotopy inverse is the *Segal map* `TopComb.segalMap`: a partition of unity `φ` that is
subordinate to `U` gives the map `x ↦ (∑ i, φ i x • i, x)`. The straight lines in the simplices of
the nerve form a homotopy between the identity and the composition of the projection and the Segal
map. The homotopy colimit has the topology of a quotient of the disjoint union of the products
`σ × D(v₀)`; the product of a quotient map with the unit interval is a quotient map, so the
continuity of the homotopy can be checked on the products `[0, 1] × σ × D(v₀)`.

The argument is carried out for a more general situation, in which the sets `U i` need not be open:
there are open sets `V i` with a subordinate partition of unity, and a homotopy `h` from the
identity of `X` to a map `r` such that `h` preserves every `U i` and `r` maps `V i` into `U i`
(`TopComb.exists_homotopyEquiv_nerveProj_of_homotopy`).

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Theorem 15.19.
* G. Segal, *Classifying spaces and spectral sequences*, Publ. Math. IHÉS 34 (1968), 105–112.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Convexity Topology Filter TauCeti TauCeti.SetLike Set unitInterval
open TauCeti.AbstractSimplicialComplex AbstractSimplicialComplex TopComb.Simplicial TopComb.Nerve

open scoped ContinuousMap

namespace TopComb

open GluingData ArrowPicture TrispDiagram

/-! ### Homotopies of maps out of a homotopy colimit -/

/-- A map out of the product of the unit interval with a homotopy colimit is continuous if it is
continuous on the products `[0, 1] × (σ × D(v₀))`. -/
theorem continuous_prod_hocolim {S : GluingData.{u}} {D : TrispDiagram S TopCat.{u}} {Z : Type*}
    [TopologicalSpace Z] {G : I × hocolim D → Z}
    (h : ∀ (n : ℕ) (s : S.Simplex n), Continuous fun p : I × (StdSimplex ℝ (Fin (n + 1)) ×
      D.obj (vertex s 0)) => G (p.1, hocolimPoint D s p.2.1 p.2.2)) : Continuous G := by
  refine (isQuotientMap_hocolimPoint D).continuous_lift_prod_right ?_
  rw [← (Homeomorph.prodComm I (HocolimPrePoint D)).symm.comp_continuous_iff',
    ← Homeomorph.sigmaProdDistrib.symm.comp_continuous_iff', continuous_sigma_iff]
  exact fun p => (h p.1 p.2).comp continuous_swap

/-! ### The Segal map -/

variable {ι X : Type u} [TopologicalSpace X] {K : AbstractSimplicialComplex ι} {U V : ι → Set X}

/-- The point `∑ i, φ i x • i` of a complex given by a partition of unity `φ` and a point `x`, if
the indices `i` with `φ i x ≠ 0` form a face. -/
def partitionPoint (φ : PartitionOfUnity ι X) (hφ : ∀ x, φ.finsupport x ∈ K) (x : X) :
    K.Realization :=
  realizationMk (Finsupp.onFinset (φ.finsupport x) (fun i => φ i x) fun i hi => by simpa using hi)
    (φ.finsupport x) (hφ x) (fun i => φ.nonneg i x)
    (by
      rw [Finsupp.onFinset_sum _ fun _ => rfl]
      exact φ.sum_finsupport (mem_univ x))
    Finsupp.support_onFinset_subset

omit [TopologicalSpace X] in
@[simp]
theorem partitionPoint_apply [TopologicalSpace X] (φ : PartitionOfUnity ι X)
    (hφ : ∀ x, φ.finsupport x ∈ K) (x : X) (i : ι) : (partitionPoint φ hφ x).1 i = φ i x := rfl

theorem ne_zero_of_mem_support_partitionPoint {φ : PartitionOfUnity ι X}
    {hφ : ∀ x, φ.finsupport x ∈ K} {x : X} {i : ι}
    (hi : i ∈ (partitionPoint φ hφ x).1.support) : φ i x ≠ 0 := Finsupp.mem_support_iff.mp hi

/-- If the partition of unity `φ` is subordinate to `V` and `r` maps `V i` into `U i`, then the
indices `i` with `φ i x ≠ 0` form a face of every complex that contains the nerve of `U`. -/
theorem finsupport_mem {φ : PartitionOfUnity ι X} (hφ : φ.IsSubordinate V) {r : C(X, X)}
    (hr : ∀ i, MapsTo r (V i) (U i))
    (hK : ∀ S : Finset ι, S.Nonempty → (⋂ i ∈ S, U i).Nonempty → S ∈ K) (x : X) :
    φ.finsupport x ∈ K := by
  refine hK _ ?_ ⟨r x, mem_iInter₂.mpr fun i hi => hr i (hφ i (subset_tsupport _ ?_))⟩
  · obtain ⟨i, hi⟩ := φ.exists_pos (mem_univ x)
    exact ⟨i, by simpa using hi.ne'⟩
  · simpa using hi

theorem mem_of_mem_support_partitionPoint {φ : PartitionOfUnity ι X} (hφ : φ.IsSubordinate V)
    {r : C(X, X)} (hr : ∀ i, MapsTo r (V i) (U i)) {hK : ∀ x, φ.finsupport x ∈ K} (x : X) :
    ∀ i ∈ (partitionPoint φ hK x).1.support, r x ∈ U i := fun i hi =>
  hr i (hφ i (subset_tsupport _ (ne_zero_of_mem_support_partitionPoint hi)))

/-- **The Segal map** `x ↦ (∑ i, φ i x • i, r x)` for a partition of unity `φ` that is subordinate
to the open sets `V i` and a map `r` that maps `V i` into `U i`. For an open covering `U = V` and
the identity `r` this is the map `x ↦ (∑ i, φ i x • i, x)`. -/
def segalMap (φ : PartitionOfUnity ι X) (hV : ∀ i, IsOpen (V i)) (hφ : φ.IsSubordinate V)
    (r : C(X, X)) (hr : ∀ i, MapsTo r (V i) (U i))
    (hK : ∀ S : Finset ι, S.Nonempty → (⋂ i ∈ S, U i).Nonempty → S ∈ K) :
    C(X, hocolim (nerveDiagram K U)) where
  toFun x := nerveMk (partitionPoint φ (finsupport_mem hφ hr hK) x) (r x)
    (mem_of_mem_support_partitionPoint hφ hr x)
  continuous_toFun := by
    refine continuous_nerveHocolim ?_ (fun i => ?_) fun x => ?_
    · simpa only [nerveProj_nerveMk] using r.continuous
    · simpa only [nerveBase_nerveMk, partitionPoint_apply] using (φ i).continuous
    · obtain ⟨T, n, hn, hT, hs⟩ := φ.exists_finset_nhds_support_subset hφ hV x
      refine ⟨T, mem_of_superset hn fun y hy => ⟨fun i hi => ?_, fun i hi => ?_⟩⟩
      · rw [nerveBase_nerveMk] at hi
        exact hs y hy (ne_zero_of_mem_support_partitionPoint hi)
      · rw [nerveProj_nerveMk]
        exact hr i (mem_iInter₂.mp (hT hy) i hi)

section Segal

variable (φ : PartitionOfUnity ι X) (hV : ∀ i, IsOpen (V i)) (hφ : φ.IsSubordinate V)
  (r : C(X, X)) (hr : ∀ i, MapsTo r (V i) (U i))
  (hK : ∀ S : Finset ι, S.Nonempty → (⋂ i ∈ S, U i).Nonempty → S ∈ K)

@[simp]
theorem nerveProj_segalMap (x : X) : nerveProj K U (segalMap φ hV hφ r hr hK x) = r x :=
  nerveProj_nerveMk _ _ (mem_of_mem_support_partitionPoint hφ hr x)

theorem nerveBase_segalMap (x : X) : nerveBase K U (segalMap φ hV hφ r hr hK x) =
    partitionPoint φ (finsupport_mem hφ hr hK) x :=
  nerveBase_nerveMk _ _ (mem_of_mem_support_partitionPoint hφ hr x)

/-- The barycentric coordinates of the Segal map are the functions of the partition of unity. -/
@[simp]
theorem nerveBase_segalMap_apply (x : X) (i : ι) :
    (nerveBase K U (segalMap φ hV hφ r hr hK x)).1 i = φ i x := by
  rw [nerveBase_segalMap, partitionPoint_apply]

end Segal

/-! ### The projection lemma -/

theorem nerveBase_hocolimPoint {n : ℕ} (s : (ofPoset (Face K)).nerve.Simplex n)
    (t : StdSimplex ℝ (Fin (n + 1))) (x : (nerveDiagram K U).obj (vertex s 0)) :
    nerveBase K U (hocolimPoint (nerveDiagram K U) s t x) = faceSubdivision K (chainPoint s t) :=
  congrArg (faceSubdivision K) (subspaceBase_hocolimPoint (antitone_faceInter K U) s t x)

/-- The projections of the points over a simplex of the subdivision: the carrier of the projection
to the complex is contained in the first vertex of the simplex. -/
theorem support_nerveBase_hocolimPoint {n : ℕ} (s : (ofPoset (Face K)).nerve.Simplex n)
    (t : StdSimplex ℝ (Fin (n + 1))) (x : (nerveDiagram K U).obj (vertex s 0)) :
    (nerveBase K U (hocolimPoint (nerveDiagram K U) s t x)).1.support ⊆ (chainObj s 0).1 := by
  classical
  intro i hi
  rw [nerveBase_hocolimPoint] at hi
  obtain ⟨S, hS, hi⟩ := mem_support_faceSubdivision.mp hi
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hS)
  obtain rfl | hj := (Fin.zero_le j).eq_or_lt
  · exact hi
  · exact (Chain.hom s 0 j hj).down.down.le hi

theorem nerveProj_hocolimPoint_mem {n : ℕ} (s : (ofPoset (Face K)).nerve.Simplex n)
    (t : StdSimplex ℝ (Fin (n + 1))) (x : (nerveDiagram K U).obj (vertex s 0)) {i : ι}
    (hi : i ∈ (chainObj s 0).1) : nerveProj K U (hocolimPoint (nerveDiagram K U) s t x) ∈ U i := by
  have hx : subspaceDiagramVal (hA := antitone_faceInter K U) x ∈ faceInter K U (chainObj s 0) := by
    rw [chainObj, ← nerve_vertex_obj (A := ofPoset (Face K)) s 0 0]
    exact subspaceDiagramVal_mem x
  exact (subspaceProj_hocolimPoint (antitone_faceInter K U) s t x).symm ▸ mem_faceInter.mp hx i hi

/-- A map `[0, 1] × hocolim → hocolim` with given projections. Its continuity is checked on the
products `[0, 1] × (σ × D(v₀))`, with the criterion `TopComb.continuous_nerveHocolim`. -/
def nerveHomotopy (b : I × hocolim (nerveDiagram K U) → K.Realization)
    (x : C(I × hocolim (nerveDiagram K U), X)) (h : ∀ q, ∀ i ∈ (b q).1.support, x q ∈ U i)
    (hb : ∀ i, Continuous fun q => (b q).1 i)
    (hloc : ∀ (n : ℕ) (s : (ofPoset (Face K)).nerve.Simplex n)
      (p : I × (StdSimplex ℝ (Fin (n + 1)) × (nerveDiagram K U).obj (vertex s 0))),
      ∃ T : Finset ι, ∀ᶠ q in 𝓝 p,
        (b (q.1, hocolimPoint _ s q.2.1 q.2.2)).1.support ⊆ T ∧
          ∀ i ∈ T, x (q.1, hocolimPoint _ s q.2.1 q.2.2) ∈ U i) :
    C(I × hocolim (nerveDiagram K U), hocolim (nerveDiagram K U)) where
  toFun q := nerveMk (b q) (x q) (h q)
  continuous_toFun := by
    refine continuous_prod_hocolim fun n s => ?_
    have hc : Continuous fun p : I × (StdSimplex ℝ (Fin (n + 1)) ×
        (nerveDiagram K U).obj (vertex s 0)) =>
          ((p.1, hocolimPoint _ s p.2.1 p.2.2) : I × hocolim (nerveDiagram K U)) :=
      continuous_fst.prodMk ((continuous_hocolimPoint _ s).comp continuous_snd)
    refine continuous_nerveHocolim ?_ (fun i => ?_) fun p => ?_
    · simp only [nerveProj_nerveMk]
      exact x.continuous.comp hc
    · simp only [nerveBase_nerveMk]
      exact (hb i).comp hc
    · simpa only [nerveProj_nerveMk, nerveBase_nerveMk] using hloc n s p

section NerveHomotopy

variable (b : I × hocolim (nerveDiagram K U) → K.Realization)
  (x : C(I × hocolim (nerveDiagram K U), X)) (h : ∀ q, ∀ i ∈ (b q).1.support, x q ∈ U i)
  (hb : ∀ i, Continuous fun q => (b q).1 i)
  (hloc : ∀ (n : ℕ) (s : (ofPoset (Face K)).nerve.Simplex n)
    (p : I × (StdSimplex ℝ (Fin (n + 1)) × (nerveDiagram K U).obj (vertex s 0))),
    ∃ T : Finset ι, ∀ᶠ q in 𝓝 p,
      (b (q.1, hocolimPoint _ s q.2.1 q.2.2)).1.support ⊆ T ∧
        ∀ i ∈ T, x (q.1, hocolimPoint _ s q.2.1 q.2.2) ∈ U i)

theorem nerveBase_nerveHomotopy (q : I × hocolim (nerveDiagram K U)) :
    nerveBase K U (nerveHomotopy b x h hb hloc q) = b q := nerveBase_nerveMk _ _ (h q)

theorem nerveProj_nerveHomotopy (q : I × hocolim (nerveDiagram K U)) :
    nerveProj K U (nerveHomotopy b x h hb hloc q) = x q := nerveProj_nerveMk _ _ (h q)

end NerveHomotopy

theorem continuous_nerveBase_apply (i : ι) :
    Continuous fun z : hocolim (nerveDiagram K U) => (nerveBase K U z).1 i :=
  (continuous_apply i).comp ((continuous_realization_coe K).comp (nerveBase K U).continuous)

/-- A homotopy that begins with the identity of `X` and preserves the sets `U i` gives a homotopy of
the homotopy colimit that is constant in the coordinate in the complex. -/
theorem exists_homotopic_nerveShift {r : C(X, X)} (h : (ContinuousMap.id X).Homotopy r)
    (hU : ∀ t i, ∀ x ∈ U i, h (t, x) ∈ U i) :
    ∃ m : C(hocolim (nerveDiagram K U), hocolim (nerveDiagram K U)),
      (∀ z, nerveBase K U (m z) = nerveBase K U z) ∧
        (∀ z, nerveProj K U (m z) = r (nerveProj K U z)) ∧
          (ContinuousMap.id (hocolim (nerveDiagram K U))).Homotopic m := by
  let H := hocolim (nerveDiagram K U)
  let G₁ : C(I × H, H) := nerveHomotopy (fun q => nerveBase K U q.2)
    ⟨fun q => h (q.1, nerveProj K U q.2), h.continuous.comp
      (continuous_fst.prodMk ((nerveProj K U).continuous.comp continuous_snd))⟩
    (fun q i hi => hU q.1 i _ (nerveProj_mem q.2 hi))
    (fun i => (continuous_nerveBase_apply i).comp continuous_snd)
    fun n a p => ⟨(chainObj a 0).1, .of_forall fun q =>
      ⟨support_nerveBase_hocolimPoint a q.2.1 q.2.2, fun i hi =>
        hU q.1 i _ (nerveProj_hocolimPoint_mem a q.2.1 q.2.2 hi)⟩⟩
  have hG₁ : ∀ q, nerveBase K U (G₁ q) = nerveBase K U q.2 := nerveBase_nerveHomotopy _ _ _ _ _
  have hG₂ : ∀ q, nerveProj K U (G₁ q) = h (q.1, nerveProj K U q.2) :=
    nerveProj_nerveHomotopy _ _ _ _ _
  refine ⟨⟨fun z => G₁ (1, z), G₁.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    fun z => hG₁ (1, z), fun z => (hG₂ (1, z)).trans (h.apply_one _), ⟨{
      toContinuousMap := G₁
      map_zero_left := fun z => nerveHocolim_ext (hG₁ (0, z)) ((hG₂ (0, z)).trans (h.apply_zero _))
      map_one_left := fun z => rfl }⟩⟩

/-- The straight lines in the simplices of the complex form a homotopy between the map
`(b, x) ↦ (b, r x)` of the homotopy colimit and the composition of the projection with the Segal
map. -/
theorem homotopic_segalMap_comp (φ : PartitionOfUnity ι X) (hV : ∀ i, IsOpen (V i))
    (hφ : φ.IsSubordinate V) (r : C(X, X)) (hr : ∀ i, MapsTo r (V i) (U i))
    (hK : ∀ S : Finset ι, S.Nonempty → (⋂ i ∈ S, U i).Nonempty → S ∈ K)
    (hrU : ∀ i, ∀ x ∈ U i, r x ∈ U i)
    (m : C(hocolim (nerveDiagram K U), hocolim (nerveDiagram K U)))
    (hm₁ : ∀ z, nerveBase K U (m z) = nerveBase K U z)
    (hm₂ : ∀ z, nerveProj K U (m z) = r (nerveProj K U z)) :
    m.Homotopic ((segalMap φ hV hφ r hr hK).comp (nerveProj K U)) := by
  classical
  let H := hocolim (nerveDiagram K U)
  let c : X → K.Realization := partitionPoint φ (finsupport_mem hφ hr hK)
  have hc : ∀ x, ∀ i ∈ (c x).1.support, r x ∈ U i := mem_of_mem_support_partitionPoint hφ hr
  have hseg : ∀ z : H, ∃ S ∈ K, (nerveBase K U z).1.support ⊆ S ∧
      (c (nerveProj K U z)).1.support ⊆ S := fun z => by
    have hm : ∀ i ∈ (nerveBase K U z).1.support ∪ (c (nerveProj K U z)).1.support,
        r (nerveProj K U z) ∈ U i := fun i hi => (Finset.mem_union.mp hi).elim
      (fun hi => hrU i _ (nerveProj_mem z hi)) (hc _ i)
    exact ⟨_, hK _ ((K.isRelLowerSet_faces (K.support_mem _)).1.mono Finset.subset_union_left)
      ⟨_, mem_iInter₂.mpr hm⟩, Finset.subset_union_left, Finset.subset_union_right⟩
  let G₂ : C(I × H, H) := nerveHomotopy
    (fun q => realizationSegment q.1 (nerveBase K U q.2) (c (nerveProj K U q.2)) (hseg q.2))
    ⟨fun q => r (nerveProj K U q.2),
      r.continuous.comp ((nerveProj K U).continuous.comp continuous_snd)⟩
    (fun q i hi => by
      have hi := support_realizationSegment_subset q.1 _ _ (hseg q.2) Finset.subset_union_left
        Finset.subset_union_right hi
      exact (Finset.mem_union.mp hi).elim (fun hi => hrU i _ (nerveProj_mem q.2 hi)) (hc _ i))
    (fun i => by
      simp only [realizationSegment_apply]
      have h1 : Continuous fun q : I × H => (q.1 : ℝ) := continuous_subtype_val.comp continuous_fst
      exact ((continuous_const.sub h1).mul ((continuous_nerveBase_apply i).comp continuous_snd)).add
        (h1.mul ((φ i).continuous.comp ((nerveProj K U).continuous.comp continuous_snd))))
    fun n a p => by
      obtain ⟨T, N, hN, hT, hs⟩ := φ.exists_finset_nhds_support_subset hφ hV
        (nerveProj K U (hocolimPoint (nerveDiagram K U) a p.2.1 p.2.2))
      have hcont : Continuous fun q : I × (StdSimplex ℝ (Fin (n + 1)) ×
          (nerveDiagram K U).obj (vertex a 0)) =>
            nerveProj K U (hocolimPoint (nerveDiagram K U) a q.2.1 q.2.2) :=
        (nerveProj K U).continuous.comp ((continuous_hocolimPoint _ a).comp continuous_snd)
      refine ⟨(chainObj a 0).1 ∪ T, mem_of_superset (hcont.continuousAt.preimage_mem_nhds hN)
        fun q hq => ⟨?_, fun i hi => ?_⟩⟩
      · refine support_realizationSegment_subset q.1 _ _ _
          ((support_nerveBase_hocolimPoint a q.2.1 q.2.2).trans Finset.subset_union_left) ?_
        exact fun i hi => Finset.mem_union_right _
          (hs _ hq (ne_zero_of_mem_support_partitionPoint hi))
      · exact (Finset.mem_union.mp hi).elim
          (fun hi => hrU i _ (nerveProj_hocolimPoint_mem a q.2.1 q.2.2 hi))
          fun hi => hr i (mem_iInter₂.mp (hT hq) i hi)
  have hG₁ : ∀ q, nerveBase K U (G₂ q) =
      realizationSegment q.1 (nerveBase K U q.2) (c (nerveProj K U q.2)) (hseg q.2) :=
    nerveBase_nerveHomotopy _ _ _ _ _
  have hG₂ : ∀ q, nerveProj K U (G₂ q) = r (nerveProj K U q.2) := nerveProj_nerveHomotopy _ _ _ _ _
  exact ⟨{
    toContinuousMap := G₂
    map_zero_left := fun z => nerveHocolim_ext ((hG₁ (0, z)).trans
      ((realizationSegment_zero _ _ _).trans (hm₁ z).symm)) ((hG₂ (0, z)).trans (hm₂ z).symm)
    map_one_left := fun z => nerveHocolim_ext ((hG₁ (1, z)).trans
      ((realizationSegment_one _ _ _).trans (nerveBase_segalMap φ hV hφ r hr hK _).symm))
      ((hG₂ (1, z)).trans (nerveProj_segalMap φ hV hφ r hr hK _).symm) }⟩

/-- **The projection lemma in a general form.** Let `K` be a complex that contains the nerve of the
family `U` of subsets of `X`. Let `V` be a family of open sets with a subordinate partition of unity
`φ`, and let `h` be a homotopy that begins with the identity of `X`, preserves every `U i`, and
whose last map sends `V i` into `U i`. Then the projection of the homotopy colimit of the nerve
diagram of `U` to `X` is a homotopy equivalence, and the Segal map is a homotopy inverse. -/
theorem exists_homotopyEquiv_nerveProj_of_homotopy (φ : PartitionOfUnity ι X)
    (hV : ∀ i, IsOpen (V i)) (hφ : φ.IsSubordinate V) (r : C(X, X))
    (hr : ∀ i, MapsTo r (V i) (U i))
    (hK : ∀ S : Finset ι, S.Nonempty → (⋂ i ∈ S, U i).Nonempty → S ∈ K)
    (h : (ContinuousMap.id X).Homotopy r) (hU : ∀ t i, ∀ x ∈ U i, h (t, x) ∈ U i) :
    ∃ e : hocolim (nerveDiagram K U) ≃ₕ X,
      e.toFun = nerveProj K U ∧ e.invFun = segalMap φ hV hφ r hr hK := by
  have hrU : ∀ i, ∀ x ∈ U i, r x ∈ U i := fun i x hx => by
    have := hU 1 i x hx
    rwa [h.apply_one] at this
  obtain ⟨m, hm₁, hm₂, hm⟩ := exists_homotopic_nerveShift (K := K) h hU
  have h₃ : (nerveProj K U).comp (segalMap φ hV hφ r hr hK) = r :=
    ContinuousMap.ext fun x => nerveProj_segalMap φ hV hφ r hr hK x
  exact ⟨⟨nerveProj K U, segalMap φ hV hφ r hr hK,
    (hm.trans (homotopic_segalMap_comp φ hV hφ r hr hK hrU m hm₁ hm₂)).symm, by
      rw [h₃]
      exact ⟨h.symm⟩⟩, rfl, rfl⟩

/-- **The projection lemma for open coverings.** Let `U` be an open covering of `X` with a
subordinate partition of unity `φ`, and let `K` be the nerve of `U` or a larger complex. Then the
projection of the homotopy colimit of the nerve diagram to `X` is a homotopy equivalence, and the
Segal map `x ↦ (∑ i, φ i x • i, x)` is a homotopy inverse. -/
theorem exists_homotopyEquiv_nerveProj_of_partitionOfUnity (φ : PartitionOfUnity ι X)
    (hU : ∀ i, IsOpen (U i)) (hφ : φ.IsSubordinate U)
    (hK : ∀ S : Finset ι, S.Nonempty → (⋂ i ∈ S, U i).Nonempty → S ∈ K) :
    ∃ e : hocolim (nerveDiagram K U) ≃ₕ X, e.toFun = nerveProj K U ∧
      e.invFun = segalMap φ hU hφ (.id X) (fun i => mapsTo_id (U i)) hK :=
  exists_homotopyEquiv_nerveProj_of_homotopy φ hU hφ (.id X) (fun i => mapsTo_id (U i)) hK
    (.refl _) fun _ _ _ hx => hx

/-- **The projection lemma** for open coverings of paracompact Hausdorff spaces. -/
theorem exists_homotopyEquiv_nerveProj_of_isOpen [ParacompactSpace X] [T2Space X]
    (hU : ∀ i, IsOpen (U i)) (hc : ⋃ i, U i = univ)
    (hK : ∀ S : Finset ι, S.Nonempty → (⋂ i ∈ S, U i).Nonempty → S ∈ K) :
    ∃ e : hocolim (nerveDiagram K U) ≃ₕ X, e.toFun = nerveProj K U := by
  obtain ⟨φ, hφ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U hU hc.symm.subset
  obtain ⟨e, he, -⟩ := exists_homotopyEquiv_nerveProj_of_partitionOfUnity φ hU hφ hK
  exact ⟨e, he⟩

/-- **The projection lemma** for locally finite open coverings of normal spaces. -/
theorem exists_homotopyEquiv_nerveProj_of_locallyFinite [NormalSpace X] (hf : LocallyFinite U)
    (hU : ∀ i, IsOpen (U i)) (hc : ⋃ i, U i = univ)
    (hK : ∀ S : Finset ι, S.Nonempty → (⋂ i ∈ S, U i).Nonempty → S ∈ K) :
    ∃ e : hocolim (nerveDiagram K U) ≃ₕ X, e.toFun = nerveProj K U := by
  obtain ⟨φ, hφ⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite isClosed_univ U hU hf
    hc.symm.subset
  obtain ⟨e, he, -⟩ := exists_homotopyEquiv_nerveProj_of_partitionOfUnity φ hU hφ hK
  exact ⟨e, he⟩

end TopComb
