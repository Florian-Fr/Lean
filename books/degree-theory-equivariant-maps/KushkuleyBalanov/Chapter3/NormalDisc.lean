module

public import KushkuleyBalanov.Chapter3.LinearThom
public import KushkuleyBalanov.Chapter3.NormalSlice

/-!
# Chapter 3, §3.2. A normal-disc test in a trivial tube

A product-tube case of Lemma 3.5(b) (pp. 56–57), and a separate
normal-rank vanishing lemma in the same setting. In a linear splitting the
target subspace is `D × {0}`. The source tube uses `B × E`. It suffices that
the tube contains the whole zero fibre and that within it the preimage of the
subspace lies in the zero section.

If the source normal rank is larger than the target normal rank, the
degree vanishes. Then the zero section has smaller dimension than
`D × {0}`, the opposite inequality to the printed Lemma 3.5(a), so this is
not a case of Lemma 3.5(a). For equal positive normal ranks over a
path-connected base, nonzero local degree forces nonzero degree on every
normal slice. This is Lemma 3.5(b) in part, without the further strata of the
printed hypotheses.
The argument uses excision, the triple of supports and product Thom pairs.
It does not address general nested submanifolds or nontrivial normal bundles.
-/

@[expose] public section

noncomputable section

open Set Module TauCeti Topology

namespace KushkuleyBalanov

variable {M H E B D F V : Type}
  [TopologicalSpace M] [T2Space M] [TopologicalSpace B] [T2Space B]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H] [ChartedSpace H M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace H (B × E)]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (o : HomologicalOrientation M H (finrank ℝ V))
  (o' : HomologicalOrientation V V (finrank ℝ V))
  (hh : finrank ℝ H = finrank ℝ V) (hp : 0 < finrank ℝ D)
  (hq : 0 < finrank ℝ F) (e : V ≃L[ℝ] D × F) (f : C(M, V)) (j : C(B × E, M))
  (hj : IsOpenEmbedding j) (hz : f ⁻¹' {0} ⊆ range j)
  (hs : ∀ b x, x ≠ 0 → (e (f (j (b, x)))).2 ≠ 0)

/-- The normal component of the map, in the chosen tube coordinates. -/
def tubeNormalMap (e : V ≃L[ℝ] D × F) (f : C(M, V)) (j : C(B × E, M)) : C(B × E, F) :=
  ContinuousMap.snd.comp ((⟨e, e.continuous⟩ : C(V, D × F)).comp (f.comp j))

include hp hq hj hz hs

/-- **Normal-rank vanishing in a trivial tube**, separate from Lemma 3.5(a).
If the source normal rank exceeds the target normal rank, the local degree
vanishes. Here the zero section has smaller dimension than `D × {0}`, the
opposite inequality to the printed Lemma 3.5(a), which is not formalized.
The preimage within the tube may be any closed subset of the zero section. -/
theorem lemma_3_5_a_tube (hr : finrank ℝ F < finrank ℝ E) :
    o.localDegree o' hh f 0 = 0 := by
  rw [← o.localDegree_comap_comp o' hh rfl hj f hz]
  exact lemma_3_4_linear _ _ hh hp hq e _
    (subsingleton_singularCohomology_normalSlice (tubeNormalMap e f j) hs hq hr)

variable [PathConnectedSpace B]
  (s : HomologicalOrientation E E (finrank ℝ F))
  (t : HomologicalOrientation F F (finrank ℝ F))
  (hr : finrank ℝ E = finrank ℝ F) (hd : o.localDegree o' hh f 0 ≠ 0)

include hd

/-- **Normal-slice detection.** In equal codimension, local degree of the
normal coordinate on each slice is nonzero for any choices of orientations. -/
theorem localDegree_normalSlice_ne_zero (b : B) :
    s.localDegree t hr (normalSlice (tubeNormalMap e f j) b) 0 ≠ 0 := by
  intro h
  apply hd
  rw [← o.localDegree_comap_comp o' hh rfl hj f hz]
  exact lemma_3_3_linear _ _ hh hp hq e (t 0) _
    (singularCohomologyMap_eq_zero_of_localDegree_normalSlice_eq_zero
      s t hr hq (tubeNormalMap e f j) hs b h _)

/-- **Lemma 3.5(b) in part**, equal normal ranks in a trivial tube without
the further strata of the printed hypotheses. There is a zero on
the zero section at which the normal map has nonzero local degree. On every
punctured closed normal disc the image avoids the target subspace. -/
theorem lemma_3_5_b_tube :
    ∃ b : B, f (j (b, 0)) = 0 ∧
      s.localDegree t hr (normalSlice (tubeNormalMap e f j) b) 0 ≠ 0 ∧
      ∀ r : ℝ, 0 < r → MapsTo (fun x => f (j (b, x)))
        (Metric.closedBall 0 r \ {0}) {p | (e p).2 ≠ 0} := by
  have h : (0 : V) ∈ range f := by
    by_contra h
    exact hd (o.localDegree_eq_zero_of_notMem_range o' hh rfl f h)
  obtain ⟨m, hm⟩ := h
  obtain ⟨⟨b, x⟩, rfl⟩ := hz (show m ∈ f ⁻¹' {0} from hm)
  have hx : x = 0 := by
    by_contra h
    exact hs b x h (by rw [hm, map_zero]; rfl)
  subst x
  exact ⟨b, hm, localDegree_normalSlice_ne_zero o o' hh hp hq e f j hj hz hs s t hr hd b,
    fun _ _ x hx => hs b x hx.2⟩

include hr in
/-- In equal codimension, if the ambient degree is nonzero then the target
subspace pulls back to exactly the zero section within the tube. Thus if even
one centre misses the subspace the ambient degree must vanish. -/
theorem tubeNormalMap_eq_zero_iff (b : B) (x : E) :
    (e (f (j (b, x)))).2 = 0 ↔ x = 0 := by
  refine ⟨fun h => Classical.byContradiction fun h' => hs b x h' h, ?_⟩
  rintro rfl
  obtain ⟨u⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace
    (M := E) (E := E) (d := finrank ℝ F) hr
  obtain ⟨v⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace
    (M := F) (E := F) (d := finrank ℝ F) rfl
  have h := localDegree_normalSlice_ne_zero o o' hh hp hq e f j hj hz hs u v hr hd b
  have hhit : (0 : F) ∈ range (normalSlice (tubeNormalMap e f j) b) := by
    by_contra hmiss
    exact h (u.localDegree_eq_zero_of_notMem_range v hr rfl _ hmiss)
  obtain ⟨y, hy⟩ := hhit
  have hy' : y = 0 := by
    by_contra h'
    exact hs b y h' hy
  subst y
  exact hy

end KushkuleyBalanov
