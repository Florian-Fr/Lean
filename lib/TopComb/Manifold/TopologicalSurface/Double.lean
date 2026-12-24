module

public import TopComb.Manifold.TopologicalSurface.Plane
public import TauCeti.Topology.Constructions.DoubleAlong.Separation

/-!
# The double of a surface

Let `M` be a surface with boundary. The double `M ∪_{∂M} M` is a surface without boundary
(`TopComb.Surface.isManifoldWithBoundaryOfDim_double`), and it has only trivial double covers if `M`
has and `∂M` is connected (`TopComb.Surface.Double.trivialDoubleCoversOn`).

* `TopComb.Surface.exists_boundaryChart`: a point of `∂M` has a neighbourhood homeomorphic to the
  half-plane `{z | im z ≤ 0}`, in which `∂M` is the real axis.
* `TopComb.Surface.Double.exists_doubleChart`: two copies of this half-plane form a plane chart
  of the double.
-/

@[expose] public section

open Set Topology Function Filter TauCeti

noncomputable section

universe u

namespace TopComb.Surface

/-- The half-plane `{z | im z ≤ 0}`. -/
abbrev LowerHalf : Type := {z : ℂ | z.im ≤ 0}

/-- The origin of the half-plane. -/
def LowerHalf.zero : LowerHalf := ⟨0, by simp⟩

/-- A space covered by open sets homeomorphic to the plane is a surface without boundary. -/
theorem isManifoldWithBoundaryOfDim_of_planeCharts {X : Type*} [TopologicalSpace X]
    (h : ∀ x : X, ∃ ψ : ℂ → X, IsOpenEmbedding ψ ∧ x ∈ range ψ) :
    IsManifoldWithBoundaryOfDim X 1 ∧ manifoldBoundary X 1 = ∅ := by
  choose ψ h1 h2 using h
  exact ⟨isManifoldWithBoundaryOfDim_of_forall_isOpenEmbedding
    (fun _ => isManifoldWithBoundaryOfDim_complex) ψ h1 fun x => ⟨x, h2 x⟩,
    eq_empty_of_forall_notMem fun x hx =>
      disjoint_left.1 (disjoint_manifoldBoundary_range (h1 x)) hx (h2 x)⟩

variable {M : Type u} [TopologicalSpace M]

/-- **Charts at the boundary.** A boundary point of a surface has an open neighbourhood homeomorphic
to the half-plane `{z | im z ≤ 0}`, in which the boundary corresponds to the real axis. -/
theorem exists_boundaryChart (h : IsManifoldWithBoundaryOfDim M 1) {x : M}
    (hx : x ∈ manifoldBoundary M 1) : ∃ k : LowerHalf → M, IsOpenEmbedding k ∧
      k LowerHalf.zero = x ∧ ∀ z, k z ∈ manifoldBoundary M 1 ↔ (z : ℂ).im = 0 := by
  obtain ⟨c, hc⟩ := isManifoldWithBoundaryOfDim_iff_forall_exists_chart.1 h x
  have hc0 := (mem_manifoldBoundary_iff_of_chart h c hc).1 hx
  let e := lowerHalfPlane
  have he : ∀ z : LowerHalf, (e z).1 0 = -(z : ℂ).im := fun z => rfl
  let v : LowerHalf := e.symm (c x)
  have hv0 : (v : ℂ).im = 0 := by
    have := he v
    rw [e.apply_symm_apply, hc0] at this
    linarith
  have hT : e ⁻¹' c.target ∈ 𝓝 v := by
    refine (c.open_target.preimage e.continuous).mem_nhds ?_
    rw [mem_preimage, e.apply_symm_apply]
    exact c.map_source hc
  rw [nhds_subtype_eq_comap, mem_comap] at hT
  obtain ⟨O, hO, hOT⟩ := hT
  obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.1 hO
  obtain ⟨κ, k1, k2, k3, k4⟩ := exists_shrink (v : ℂ).re (show (0 : ℝ) < r / 3 by linarith)
  have hκ : ∀ z : LowerHalf, (κ z).im ≤ 0 := fun z => by
    obtain ⟨t, ht, htz⟩ := k4 z
    rw [htz]; exact mul_nonpos_of_nonneg_of_nonpos ht.le z.2
  have hκpre : κ ⁻¹' {z | z.im ≤ 0} = {z | z.im ≤ 0} := by
    ext z
    obtain ⟨t, ht, htz⟩ := k4 z
    change (κ z).im ≤ 0 ↔ z.im ≤ 0
    rw [htz]
    exact ⟨fun h' => nonpos_of_mul_nonpos_right h' ht,
      fun h' => mul_nonpos_of_nonneg_of_nonpos ht.le h'⟩
  let j : LowerHalf → LowerHalf := fun z => ⟨κ z, hκ z⟩
  have hj : IsOpenEmbedding j := (k1.restrictPreimage {z : ℂ | z.im ≤ 0}).comp
    (Homeomorph.setCongr hκpre.symm).isOpenEmbedding
  have hjT : ∀ z, e (j z) ∈ c.target := fun z => hOT (hrO (by
    have h1 := (Complex.norm_le_abs_re_add_abs_im (κ z - v)).trans (add_le_add
      (by simpa using (k3 z).1) (by simpa [hv0] using (k3 z).2))
    rw [Metric.mem_ball, dist_eq_norm]
    change ‖κ z - v‖ < r
    linarith))
  have hsymm : IsOpenEmbedding (c.target.domRestrict c.symm) := c.symm.isOpenEmbedding_restrict
  refine ⟨fun z => c.symm (e (j z)), hsymm.comp ((IsOpenEmbedding.of_comp _
    c.open_target.isOpenEmbedding_subtypeVal (e.isOpenEmbedding.comp hj)) :
      IsOpenEmbedding fun z => (⟨e (j z), hjT z⟩ : c.target)), ?_, fun z => ?_⟩
  · have h1 : j LowerHalf.zero = v := Subtype.ext (by
      change κ 0 = v
      rw [k2]; exact Complex.ext rfl hv0.symm)
    change c.symm (e (j LowerHalf.zero)) = x
    rw [h1, e.apply_symm_apply, c.left_inv hc]
  · rw [mem_manifoldBoundary_iff_of_chart h c (c.map_target (hjT z)), c.right_inv (hjT z), he]
    obtain ⟨t, ht, htz⟩ := k4 z
    change -(κ z).im = 0 ↔ _
    rw [htz, neg_eq_zero, mul_eq_zero, or_iff_right ht.ne']

namespace Double

open DoubleAlong

variable {B : Set M}

/-- A set in a double is open if its traces on the two copies are open. -/
theorem isOpen_of_preimage {S : Set (DoubleAlong B)} (h1 : IsOpen (inl B ⁻¹' S))
    (h2 : IsOpen (inr B ⁻¹' S)) : IsOpen S := by
  rw [← isClosed_compl_iff, isClosed_iff, preimage_compl, preimage_compl]
  exact ⟨h1.isClosed_compl, h2.isClosed_compl⟩

/-- **Charts of the double at the seam.** Two copies of the half-plane form a plane chart. -/
theorem exists_doubleChart {k : LowerHalf → M} (hk : IsOpenEmbedding k)
    (hB : ∀ z, k z ∈ B ↔ (z : ℂ).im = 0) : ∃ ψ : ℂ → DoubleAlong B, IsOpenEmbedding ψ ∧
      ψ 0 = inl B (k LowerHalf.zero) := by
  classical
  let r : ℂ → LowerHalf := fun z => ⟨⟨z.re, min z.im 0⟩, by
    change min z.im 0 ≤ 0; exact min_le_right _ _⟩
  have hr : Continuous r := Continuous.subtype_mk (continuous_mkPair.comp
    (Complex.continuous_re.prodMk (Complex.continuous_im.min continuous_const))) _
  have hr1 : ∀ z : ℂ, z.im ≤ 0 → (r z : ℂ) = z := fun z hz => Complex.ext rfl (min_eq_left hz)
  have hr2 : ∀ w : LowerHalf, r w = w := fun w => Subtype.ext (hr1 w w.2)
  let ψ : ℂ → DoubleAlong B := fun z =>
    if z.im ≤ 0 then inl B (k (r z)) else inr B (k (r (starRingEnd ℂ z)))
  have hψ1 : ∀ z : ℂ, z.im ≤ 0 → ψ z = inl B (k (r z)) := fun z hz => ite_eq_left hz
  have hψ2 : ∀ z : ℂ, ¬ z.im ≤ 0 → ψ z = inr B (k (r (starRingEnd ℂ z))) := fun z hz =>
    ite_eq_right hz
  have hcim : ∀ {z : ℂ}, ¬ z.im ≤ 0 → (starRingEnd ℂ z).im < 0 := fun {z} hz => by
    rw [Complex.conj_im]; linarith [not_le.1 hz]
  have hself : ∀ {z : ℂ}, z.im = 0 → starRingEnd ℂ z = z := fun hz => Complex.conj_eq_iff_im.2 hz
  have hψ3 : ∀ z : ℂ, 0 ≤ z.im → ψ z = inr B (k (r (starRingEnd ℂ z))) := fun z hz => by
    rcases hz.eq_or_lt with h0 | h0
    · rw [hψ1 z h0.symm.le, hself h0.symm]
      exact inl_coe_eq_inr B ⟨k (r z), (hB _).2 (by rw [hr1 z h0.symm.le]; exact h0.symm)⟩
    · exact hψ2 z (not_le.2 h0)
  have hcont : Continuous ψ := by
    refine Continuous.if_le ((inl B).continuous.comp (hk.continuous.comp hr))
      ((inr B).continuous.comp (hk.continuous.comp (hr.comp Complex.continuous_conj)))
      Complex.continuous_im continuous_const fun z hz => ?_
    have h1 := hψ1 z hz.le
    rw [hψ3 z hz.ge] at h1
    exact h1.symm
  have hinj : Injective ψ := by
    have hmix : ∀ z w : ℂ, z.im ≤ 0 → ¬ w.im ≤ 0 → ψ z ≠ ψ w := fun z w hz hw h => by
      rw [hψ1 z hz, hψ2 w hw, inl_eq_inr_iff] at h
      have h1 : r z = r (starRingEnd ℂ w) := hk.injective h.1
      have h2 := (hB _).1 h.2
      rw [h1, hr1 _ (hcim hw).le] at h2
      exact (hcim hw).ne h2
    intro z w h
    by_cases hz : z.im ≤ 0 <;> by_cases hw : w.im ≤ 0
    · rw [hψ1 z hz, hψ1 w hw, inl_eq_inl_iff] at h
      rw [← hr1 z hz, ← hr1 w hw, hk.injective h]
    · exact absurd h (hmix z w hz hw)
    · exact absurd h.symm (hmix w z hw hz)
    · rw [hψ2 z hz, hψ2 w hw, inr_eq_inr_iff] at h
      have h1 := congrArg Subtype.val (hk.injective h)
      rw [hr1 _ (hcim hz).le, hr1 _ (hcim hw).le] at h1
      exact (starRingEnd ℂ).injective h1
  refine ⟨ψ, .of_continuous_injective_isOpenMap hcont hinj fun S hS => ?_, ?_⟩
  · have e1 : inl B ⁻¹' (ψ '' S) = k '' (Subtype.val ⁻¹' S) := by
      ext y
      constructor
      · rintro ⟨z, hz, hzy⟩
        by_cases hz0 : z.im ≤ 0
        · rw [hψ1 z hz0, inl_eq_inl_iff] at hzy
          exact ⟨r z, by rw [mem_preimage, hr1 z hz0]; exact hz, hzy⟩
        · rw [hψ2 z hz0, inr_eq_inl_iff] at hzy
          have h2 := (hB _).1 hzy.2
          rw [hr1 _ (hcim hz0).le] at h2
          exact absurd h2 (hcim hz0).ne
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w, hw, by rw [hψ1 _ w.2, hr2]⟩
    have e2 : inr B ⁻¹' (ψ '' S) = k '' (Subtype.val ⁻¹' (starRingEnd ℂ ⁻¹' S)) := by
      ext y
      constructor
      · rintro ⟨z, hz, hzy⟩
        by_cases hz0 : z.im ≤ 0
        · rw [hψ1 z hz0, inl_eq_inr_iff] at hzy
          have h2 := (hB _).1 hzy.2
          rw [hr1 z hz0] at h2
          refine ⟨r z, ?_, hzy.1⟩
          rw [mem_preimage, hr1 z hz0, mem_preimage, hself h2]
          exact hz
        · rw [hψ2 z hz0, inr_eq_inr_iff] at hzy
          refine ⟨_, ?_, hzy⟩
          rw [mem_preimage, hr1 _ (hcim hz0).le, mem_preimage, Complex.conj_conj]
          exact hz
      · rintro ⟨w, hw, rfl⟩
        refine ⟨starRingEnd ℂ w, hw, ?_⟩
        rw [hψ3 _ (by rw [Complex.conj_im]; linarith [show (w : ℂ).im ≤ 0 from w.2]),
          Complex.conj_conj, hr2]
    refine isOpen_of_preimage ?_ ?_
    · rw [e1]; exact hk.isOpenMap _ (hS.preimage continuous_subtype_val)
    · rw [e2]
      exact hk.isOpenMap _ ((hS.preimage Complex.continuous_conj).preimage continuous_subtype_val)
  · rw [hψ1 0 le_rfl]
    exact congrArg (fun w => inl B (k w)) (hr2 LowerHalf.zero)

/-- **Double covers of a double.** If `M` has only trivial double covers and the closed set `B` is
preconnected, then the double of `M` along `B` has only trivial double covers. -/
theorem trivialDoubleCoversOn (hBc : IsClosed B) (hB : IsPreconnected B)
    (hM : Cech.TrivialDoubleCoversOn (univ : Set M)) :
    Cech.TrivialDoubleCoversOn (univ : Set (DoubleAlong B)) := by
  classical
  intro t ht
  have hsheet : ∀ i : C(M, DoubleAlong B),
      Cech.IsSheetData (univ : Set M) fun x y => t (i x) (i y) := fun i x _ => by
    filter_upwards [i.continuous.continuousAt.eventually (ht (i x) (mem_univ _))] with y hy
    exact i.continuous.continuousAt.eventually hy
  obtain ⟨m₁, hm₁⟩ := hM _ (hsheet (inl B))
  obtain ⟨m₂, hm₂⟩ := hM _ (hsheet (inr B))
  -- the two sections differ by a constant over `B`
  obtain ⟨c, hc⟩ : ∃ c, ∀ x ∈ B, m₁ x = m₂ x + c := by
    rcases B.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · exact ⟨0, by simp⟩
    refine ⟨m₁ b - m₂ b, fun x hx => ?_⟩
    have h := Cech.eq_of_eventually_eq hB (f := fun x => m₁ x - m₂ x) (fun x hx => ?_) hb hx
    · linear_combination h
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (hm₁ x (mem_univ x)),
        mem_nhdsWithin_of_mem_nhds (hm₂ x (mem_univ x)), self_mem_nhdsWithin] with y h1 h2 hy
      have e1 := inl_coe_eq_inr B ⟨x, hx⟩
      have e2 := inl_coe_eq_inr B ⟨y, hy⟩
      simp only at h1 h2 e1 e2
      rw [e1, e2] at h1
      linear_combination h1 - h2
  let m : DoubleAlong B → ZMod 2 := fun z =>
    if z ∈ range (inl B) then m₁ (fold B z) else m₂ (fold B z) + c
  have hml : ∀ x, m (inl B x) = m₁ x := fun x => by
    simp only [m, mem_range_self, ite_true, fold_inl]
  have hmr : ∀ x, m (inr B x) = m₂ x + c := fun x => by
    by_cases hx : x ∈ B
    · rw [← inl_coe_eq_inr B ⟨x, hx⟩, hml, hc x hx]
    · have : inr B x ∉ range (inl B) := by
        rintro ⟨y, hy⟩
        obtain ⟨rfl, h'⟩ := (inl_eq_inr_iff B).1 hy
        exact hx h'
      simp only [m, ite_eq_right this, fold_inr]
  refine ⟨m, fun z _ => ?_⟩
  have hu : range (inl B) ∪ range (inr B) = univ := eq_univ_of_forall fun z => by
    obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := exists_inl_or_inr B z
    · exact .inl ⟨x, rfl⟩
    · exact .inr ⟨x, rfl⟩
  rw [← nhdsWithin_univ, ← hu, nhdsWithin_union, eventually_sup]
  constructor
  · by_cases hz : z ∈ range (inl B)
    · obtain ⟨x, rfl⟩ := hz
      rw [← (isEmbedding_inl B).map_nhds_eq, eventually_map]
      filter_upwards [hm₁ x (mem_univ x)] with y hy
      rw [hml, hml]; exact hy
    · rw [notMem_closure_iff_nhdsWithin_eq_bot.1 (by
        rwa [(isClosedEmbedding_inl B hBc).isClosed_range.closure_eq])]
      exact eventually_bot
  · by_cases hz : z ∈ range (inr B)
    · obtain ⟨x, rfl⟩ := hz
      rw [← (isEmbedding_inr B).map_nhds_eq, eventually_map]
      filter_upwards [hm₂ x (mem_univ x)] with y hy
      rw [hmr, hmr]; linear_combination hy
    · rw [notMem_closure_iff_nhdsWithin_eq_bot.1 (by
        rwa [(isClosedEmbedding_inr B hBc).isClosed_range.closure_eq])]
      exact eventually_bot

end Double

/-- **The double of a surface** is a surface without boundary. -/
theorem isManifoldWithBoundaryOfDim_double (h : IsManifoldWithBoundaryOfDim M 1) :
    IsManifoldWithBoundaryOfDim (DoubleAlong (manifoldBoundary M 1)) 1 ∧
      manifoldBoundary (DoubleAlong (manifoldBoundary M 1)) 1 = ∅ := by
  have hB := isClosed_manifoldBoundary h
  refine isManifoldWithBoundaryOfDim_of_planeCharts fun z => ?_
  have hint : ∀ x ∉ manifoldBoundary M 1, ∃ φ : ℂ → ((manifoldBoundary M 1)ᶜ : Set M),
      IsOpenEmbedding φ ∧ ((φ 0 : ((manifoldBoundary M 1)ᶜ : Set M)) : M) = x := fun x hx => by
    obtain ⟨φ, h1, h2, h3, -⟩ := exists_planeChart h hx hB.isOpen_compl hx
    exact ⟨fun z => ⟨φ z, h3 ⟨z, rfl⟩⟩,
      .of_comp _ hB.isOpen_compl.isOpenEmbedding_subtypeVal h1, h2⟩
  have hbd : ∀ x ∈ manifoldBoundary M 1, ∃ ψ : ℂ → DoubleAlong (manifoldBoundary M 1),
      IsOpenEmbedding ψ ∧ DoubleAlong.inl _ x ∈ range ψ := fun x hx => by
    obtain ⟨k, k1, k2, k3⟩ := exists_boundaryChart h hx
    obtain ⟨ψ, h1, h2⟩ := Double.exists_doubleChart k1 k3
    exact ⟨ψ, h1, 0, by rw [h2, k2]⟩
  obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := DoubleAlong.exists_inl_or_inr _ z <;>
    by_cases hx : x ∈ manifoldBoundary M 1
  · exact hbd x hx
  · obtain ⟨φ, h1, h2⟩ := hint x hx
    exact ⟨_, (DoubleAlong.isOpenEmbedding_inl_compl _ hB).comp h1, 0,
      congrArg (DoubleAlong.inl _) h2⟩
  · rw [← DoubleAlong.inl_coe_eq_inr _ ⟨x, hx⟩]
    exact hbd x hx
  · obtain ⟨φ, h1, h2⟩ := hint x hx
    exact ⟨_, (DoubleAlong.isOpenEmbedding_inr_compl _ hB).comp h1, 0,
      congrArg (DoubleAlong.inr _) h2⟩

end TopComb.Surface
