import TopComb.Rips.Hausmann
import TopComb.Simplicial.StraightLine
import TopComb.Nerve.LevelN
import TauCeti.AlgebraicTopology.Homotopy.Whitehead

/-!
# The Vietoris–Rips complex of a dense subset (first step of the proof of Theorem `thm:join`)

Let `D` be a dense subset of a pseudometric space `G` and `r > 0`. The inclusion of weak
realizations `|VR(D; r)| → |VR(G; r)|` is a homotopy equivalence (`vrDenseEquiv`). As in the
manuscript: a compact family in `|VR(G; r)|` uses finitely many vertices `W`; moving the vertices
of `W` outside `D` to close enough points of `D` (fixing those in `D`) gives a simplicial map whose
composite with the inclusion is contiguous to the identity on `W`, because the strict inequalities
have a uniform slack on the finitely many pairs of `W` (`exists_approx`). Straight lines then
show that the inclusion is a weak homotopy equivalence, and Whitehead's theorem (TauCeti) applies
since weak realizations have CW type (`TopComb.cwType_realization`).
-/

noncomputable section

open Set Topology Filter AbstractSimplicialComplex TopComb TopComb.Nerve TopComb.Simplicial
open PreAbstractSimplicialComplex
open scoped unitInterval ContinuousMap Topology.Homotopy

namespace SphericalRips.JoinDec

universe u

variable {G : Type u} [PseudoMetricSpace G] {D : Set G} {r : ℝ} (hr : 0 < r)

attribute [local instance] Classical.decEq

/-- The Rips complex of `D` and of `G` at the strict scale `r`. -/
abbrev vrD (D : Set G) (r : ℝ) (hr : 0 < r) : AbstractSimplicialComplex D :=
  vietorisRipsComplex D r hr

/-- The inclusion `|VR(D; r)| → |VR(G; r)|`. -/
def vrIncl (D : Set G) (r : ℝ) (hr : 0 < r) :
    C(Realization (vrD D r hr), Realization (vietorisRipsComplex G r hr)) :=
  (vietorisRipsSubtypeInclusion D r hr).realizationMap

theorem vrIncl_val (x : Realization (vrD D r hr)) :
    (vrIncl D r hr x).1 = Finsupp.mapDomain Subtype.val x.1 :=
  SimplicialMap.realizationMap_val _ x

/-- **Uniform slack.** For a finite set `W` of points, there is `δ > 0` such that every pair of
`W` at distance less than `r` has distance less than `r - δ`. -/
theorem exists_slack (W : Finset G) : ∃ δ > 0, ∀ x ∈ W, ∀ y ∈ W, dist x y < r →
    dist x y + δ < r := by
  classical
  set T := (W ×ˢ W).filter (fun p => dist p.1 p.2 < r)
  by_cases hT : T.Nonempty
  · have hpos : 0 < T.inf' hT (fun p => r - dist p.1 p.2) := by
      rw [Finset.lt_inf'_iff]
      intro p hp
      have := (Finset.mem_filter.1 hp).2
      linarith
    refine ⟨T.inf' hT (fun p => r - dist p.1 p.2) / 2, half_pos hpos, fun x hx y hy hxy => ?_⟩
    have hle := Finset.inf'_le (fun p : G × G => r - dist p.1 p.2)
      (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hx, hy⟩, hxy⟩ : (x, y) ∈ T)
    simp only at hle
    linarith
  · refine ⟨1, one_pos, fun x hx y hy hxy => absurd ⟨(x, y), Finset.mem_filter.2
      ⟨Finset.mem_product.2 ⟨hx, hy⟩, hxy⟩⟩ hT⟩

/-- **Approximation by points of `D`.** For a finite set `W`, there is a retraction `a : G → D`
(fixing the points of `D`) such that every face `τ ⊆ W` of `VR(G; r)` together with its image is
still a face. -/
theorem exists_approx (hD : Dense D) (W : Finset G) :
    ∃ a : G → D, (∀ w (hw : w ∈ D), a w = ⟨w, hw⟩) ∧
      ∀ τ : Finset G, τ ⊆ W → τ ∈ vietorisRipsComplex G r hr →
        τ ∪ τ.image (fun w => (a w : G)) ∈ vietorisRipsComplex G r hr := by
  obtain ⟨δ, hδ, hslack⟩ := exists_slack (r := r) W
  have hex : ∀ w : G, ∃ d : D, (w ∈ D → (d : G) = w) ∧ dist (d : G) w < δ / 2 := fun w => by
    by_cases hw : w ∈ D
    · exact ⟨⟨w, hw⟩, fun _ => rfl, by simpa using half_pos hδ⟩
    · obtain ⟨d, hd, hdD⟩ := Metric.dense_iff.1 hD w (δ / 2) (half_pos hδ)
      exact ⟨⟨d, hdD⟩, fun h => absurd h hw, Metric.mem_ball.1 hd⟩
  choose a ha1 ha2 using hex
  refine ⟨a, fun w hw => Subtype.ext (ha1 w hw), fun τ hτW hτ => ?_⟩
  obtain ⟨hne, hdist⟩ := hτ
  refine ⟨hne.mono Finset.subset_union_left, fun x hx y hy => ?_⟩
  have key : ∀ x ∈ τ, ∀ y ∈ τ, dist x y + δ < r := fun x hx y hy =>
    hslack x (hτW hx) y (hτW hy) (hdist x hx y hy)
  have hd1 : ∀ w, dist (a w : G) w < δ / 2 := ha2
  rcases Finset.mem_union.1 hx with hx | hx <;> rcases Finset.mem_union.1 hy with hy | hy
  · exact hdist x hx y hy
  · obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hy
    have := key x hx y' hy'
    have := dist_triangle x y' (a y' : G)
    have := hd1 y'
    rw [dist_comm] at this
    linarith
  · obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
    have := key x' hx' y hy
    have := dist_triangle (a x' : G) x' y
    have := hd1 x'
    linarith
  · obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hy
    have := key x' hx' y' hy'
    have := dist_triangle4 (a x' : G) x' y' (a y' : G)
    have := hd1 x'
    have h3 := hd1 y'
    rw [dist_comm] at h3
    linarith

variable {hr}

/-! ## The approximating map -/

section Approx

variable {a : G → D} {W : Finset G}

theorem mapDomain_nonneg {α β : Type*} (f : α → β) (v : α →₀ ℝ) (hv : ∀ i, 0 ≤ v i) (b : β) :
    0 ≤ Finsupp.mapDomain f v b := by
  rw [Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply]
  exact Finset.sum_nonneg fun i _ => by
    rw [Finsupp.single_apply]; split_ifs
    · exact hv i
    · exact le_rfl

theorem mapDomain_apply_eq_sum' {α β : Type*} (f : α → β) (v : α →₀ ℝ) {W : Finset α}
    (hW : v.support ⊆ W) (b : β) :
    Finsupp.mapDomain f v b = ∑ i ∈ W, if f i = b then v i else 0 := by
  rw [Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply]
  rw [Finset.sum_subset hW fun i _ hi => by simp [Finsupp.notMem_support_iff.1 hi]]
  exact Finset.sum_congr rfl fun i _ => by rw [Finsupp.single_apply]

/-- The image face of a point supported in `W`. -/
theorem image_mem_vrD (ha : ∀ τ : Finset G, τ ⊆ W → τ ∈ vietorisRipsComplex G r hr →
      τ ∪ τ.image (fun w => (a w : G)) ∈ vietorisRipsComplex G r hr)
    (μ : Realization (vietorisRipsComplex G r hr)) (hμ : μ.1.support ⊆ W) :
    μ.1.support.image a ∈ vrD D r hr := by
  have h := ha _ hμ (support_mem _ μ)
  obtain ⟨hne, hd⟩ := h
  refine ⟨((vietorisRipsComplex G r hr).isRelLowerSet_faces (support_mem _ μ)).1.image a,
    fun x hx y hy => ?_⟩
  obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hy
  exact hd _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx'))
    _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy'))

/-- The approximating point `∑ μ(w) a(w)` of `|VR(D; r)|`. -/
def approxPt (ha : ∀ τ : Finset G, τ ⊆ W → τ ∈ vietorisRipsComplex G r hr →
      τ ∪ τ.image (fun w => (a w : G)) ∈ vietorisRipsComplex G r hr)
    (μ : Realization (vietorisRipsComplex G r hr)) (hμ : μ.1.support ⊆ W) :
    Realization (vrD D r hr) :=
  realizationMk (Finsupp.mapDomain a μ.1) (μ.1.support.image a) (image_mem_vrD ha μ hμ)
    (mapDomain_nonneg a μ.1 (Realization.nonneg _ μ))
    (by
      rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
      exact Realization.sum_eq_one _ μ)
    Finsupp.mapDomain_support

theorem approxPt_val (ha : ∀ τ : Finset G, τ ⊆ W → τ ∈ vietorisRipsComplex G r hr →
      τ ∪ τ.image (fun w => (a w : G)) ∈ vietorisRipsComplex G r hr)
    (μ : Realization (vietorisRipsComplex G r hr)) (hμ : μ.1.support ⊆ W) :
    (approxPt ha μ hμ).1 = Finsupp.mapDomain a μ.1 := rfl

variable (ha : ∀ τ : Finset G, τ ⊆ W → τ ∈ vietorisRipsComplex G r hr →
      τ ∪ τ.image (fun w => (a w : G)) ∈ vietorisRipsComplex G r hr)

theorem support_vrIncl_approxPt (μ : Realization (vietorisRipsComplex G r hr))
    (hμ : μ.1.support ⊆ W) :
    (vrIncl D r hr (approxPt ha μ hμ)).1.support ⊆ μ.1.support.image (fun w => (a w : G)) := by
  rw [vrIncl_val, approxPt_val, ← Finsupp.mapDomain_comp]
  exact Finsupp.mapDomain_support

/-- The approximation and the original point lie in a common face. -/
theorem common_face (μ : Realization (vietorisRipsComplex G r hr)) (hμ : μ.1.support ⊆ W) :
    ∃ s ∈ vietorisRipsComplex G r hr, (vrIncl D r hr (approxPt ha μ hμ)).1.support ⊆ s ∧
      μ.1.support ⊆ s :=
  ⟨_, ha _ hμ (support_mem _ μ),
    (support_vrIncl_approxPt ha μ hμ).trans Finset.subset_union_right, Finset.subset_union_left⟩

theorem approxPt_vrIncl (hfix : ∀ w (hw : w ∈ D), a w = ⟨w, hw⟩) (ν : Realization (vrD D r hr))
    (hν : (vrIncl D r hr ν).1.support ⊆ W) : approxPt ha (vrIncl D r hr ν) hν = ν := by
  apply Subtype.ext
  rw [approxPt_val, vrIncl_val, ← Finsupp.mapDomain_comp]
  have : a ∘ Subtype.val = id := funext fun d => hfix d.1 d.2
  rw [this, Finsupp.mapDomain_id]

theorem continuous_approxPt {Z : Type*} [TopologicalSpace Z]
    {f : Z → Realization (vietorisRipsComplex G r hr)} (hf : Continuous f)
    (hW : ∀ z, (f z).1.support ⊆ W) : Continuous fun z => approxPt ha (f z) (hW z) := by
  refine continuous_realization_of_support_subset (W.image a) (fun z => ?_) fun d => ?_
  · exact (Finsupp.mapDomain_support).trans (Finset.image_subset_image (hW z))
  · have : (fun z => (approxPt ha (f z) (hW z)).1 d) =
        fun z => ∑ i ∈ W, if a i = d then (f z).1 i else 0 := funext fun z => by
      rw [approxPt_val]
      convert mapDomain_apply_eq_sum' a _ (hW z) d
    rw [this]
    refine continuous_finsetSum _ fun i _ => ?_
    split_ifs
    · exact (continuous_apply i).comp ((continuous_realization_coe _).comp hf)
    · exact continuous_const

end Approx

/-! ## The weak homotopy equivalence -/

theorem exists_finset_support_of_compact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f : X → Realization (vietorisRipsComplex G r hr)} (hf : Continuous f) :
    ∃ W : Finset G, ∀ z, (f z).1.support ⊆ W := by
  obtain ⟨W, hW⟩ := exists_finset_support_subset_of_isCompact (isCompact_range hf)
  exact ⟨W, fun z => hW _ (mem_range_self z)⟩

/-- **The inclusion of the Rips complex of a dense subset is a weak homotopy equivalence.** -/
theorem isWeakHomotopyEquivalence_vrIncl (hD : Dense D) :
    (vrIncl D r hr).IsWeakHomotopyEquivalence where
  exists_joined y := by
    obtain ⟨a, hfix, ha⟩ := exists_approx hr hD y.1.support
    refine ⟨approxPt ha y subset_rfl, ⟨{
      toFun := fun t => realizationSegment t _ y (common_face ha y subset_rfl)
      continuous_toFun := ?_
      source' := realizationSegment_zero _ _ _
      target' := realizationSegment_one _ _ _ }⟩⟩
    refine continuous_realization_of_support_subset
      ((vrIncl D r hr (approxPt ha y subset_rfl)).1.support ∪ y.1.support)
      (fun t => support_realizationSegment_subset _ _ _ _ Finset.subset_union_left
        Finset.subset_union_right) fun i => ?_
    simp only [realizationSegment_apply]
    fun_prop
  bijective n x := by
    constructor
    · -- injectivity
      intro c d hcd
      induction c using Quotient.inductionOn with | h γ₀ => ?_
      induction d using Quotient.inductionOn with | h γ₁ => ?_
      obtain ⟨H⟩ : GenLoop.Homotopic (GenLoop.map (vrIncl D r hr) rfl γ₀)
          (GenLoop.map (vrIncl D r hr) rfl γ₁) := Quotient.exact hcd
      obtain ⟨W, hW⟩ := exists_finset_support_of_compact H.continuous
      obtain ⟨a, hfix, ha⟩ := exists_approx hr hD W
      have h0 : ∀ z, (vrIncl D r hr (γ₀ z)).1.support ⊆ W := fun z => by
        have := hW (0, z); rwa [H.apply_zero] at this
      have h1 : ∀ z, (vrIncl D r hr (γ₁ z)).1.support ⊆ W := fun z => by
        have := hW (1, z); rwa [H.apply_one] at this
      refine Quotient.sound ⟨{
        toFun := fun q => approxPt ha (H q) (hW q)
        continuous_toFun := continuous_approxPt ha H.continuous hW
        map_zero_left := fun z => ?_
        map_one_left := fun z => ?_
        prop' := fun t z hz => ?_ }⟩
      · change approxPt ha (H (0, z)) (hW (0, z)) = γ₀ z
        have he : H (0, z) = vrIncl D r hr (γ₀ z) := H.apply_zero z
        simp only [he]
        exact approxPt_vrIncl ha hfix _ (h0 z)
      · change approxPt ha (H (1, z)) (hW (1, z)) = γ₁ z
        have he : H (1, z) = vrIncl D r hr (γ₁ z) := H.apply_one z
        simp only [he]
        exact approxPt_vrIncl ha hfix _ (h1 z)
      · change approxPt ha (H (t, z)) (hW (t, z)) = γ₀ z
        have he : H (t, z) = vrIncl D r hr (γ₀ z) := H.prop t z hz
        simp only [he]
        exact approxPt_vrIncl ha hfix _ (h0 z)
    · -- surjectivity
      intro c
      induction c using Quotient.inductionOn with | h γ => ?_
      obtain ⟨W₀, hW₀⟩ := exists_finset_support_of_compact γ.1.continuous
      set W := W₀ ∪ (vrIncl D r hr x).1.support
      have hW : ∀ z, (γ z).1.support ⊆ W := fun z => (hW₀ z).trans Finset.subset_union_left
      have hx : (vrIncl D r hr x).1.support ⊆ W := Finset.subset_union_right
      obtain ⟨a, hfix, ha⟩ := exists_approx hr hD W
      have hbd : ∀ z ∈ Cube.boundary (Fin n), approxPt ha (γ z) (hW z) = x := fun z hz => by
        have he : γ z = vrIncl D r hr x := γ.2 z hz
        simp only [he]
        exact approxPt_vrIncl ha hfix x hx
      let γ' : Ω^ (Fin n) (Realization (vrD D r hr)) x :=
        ⟨⟨fun z => approxPt ha (γ z) (hW z), continuous_approxPt ha γ.1.continuous hW⟩, hbd⟩
      refine ⟨⟦γ'⟧, Quotient.sound ⟨straightLineHomotopy _ _ (fun z => ?_) (fun z => ?_)
        (Cube.boundary (Fin n)) fun z hz => ?_⟩⟩
      · exact common_face ha (γ z) (hW z)
      · refine ⟨W ∪ W.image (fun w => (a w : G)), Eventually.of_forall fun y => ⟨?_, ?_⟩⟩
        · exact (support_vrIncl_approxPt ha _ (hW y)).trans
            ((Finset.image_subset_image (hW y)).trans Finset.subset_union_right)
        · exact (hW y).trans Finset.subset_union_left
      · change vrIncl D r hr (approxPt ha (γ z) (hW z)) = γ z
        rw [hbd z hz]
        exact (γ.2 z hz).symm

/-- **`VR(D; r) ↪ VR(G; r)` is a homotopy equivalence** for a dense subset `D` (Whitehead). -/
theorem exists_vrDenseEquiv (hD : Dense D) :
    ∃ e : Realization (vrD D r hr) ≃ₕ Realization (vietorisRipsComplex G r hr),
      e.toFun = vrIncl D r hr := by
  have := cwType_realization (vrD D r hr)
  have := cwType_realization (vietorisRipsComplex G r hr)
  exact ⟨(isWeakHomotopyEquivalence_vrIncl hD).homotopyEquiv, rfl⟩

end SphericalRips.JoinDec
