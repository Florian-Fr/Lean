module

public import TopComb.Manifold.OneManifold
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.Geometry.Manifold.ChartedSpace
public import TauCeti.Geometry.Manifold.ChartedSpace

@[expose] public section

/-!
# Continuous injections: connected components and closed curves

* `exists_continuous_injective_of_components`: a compact, locally connected space has a
  continuous injection into `ℝ^d` (`d ≥ 1`) as soon as each of its connected components has one:
  there are finitely many components, all open, and their images are shrunk into disjoint unit
  balls along a line.
* `exists_continuous_injective_two_of_one`: a compact Hausdorff manifold modelled on `ℝ¹` has a
  continuous injection into `ℝ²`: every component is a compact connected one-manifold without
  boundary, hence a circle (lib's `OneManifold.nonempty_homeomorph_real_or_circle`), and the
  circles go to concentric copies in disjoint balls.

These are the cases `p = 1` and the reduction to connected manifolds of the strong Whitney
embedding theorem, in the form Theorem 1.7(b) of arXiv:2107.09816 needs (continuous injections).
-/

noncomputable section

open Set Function Topology Metric

namespace TopComb.StrongWhitney

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

/-- The radial shrinking `v ↦ (1 + ‖v‖)⁻¹ v` into the open unit ball. -/
def shrink {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (v : V) : V := (1 + ‖v‖)⁻¹ • v

theorem continuous_shrink {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    Continuous (shrink (V := V)) :=
  ((continuous_const.add continuous_norm).inv₀ fun v =>
    (by positivity : (0 : ℝ) < 1 + ‖v‖).ne').smul continuous_id

theorem norm_shrink_lt_one {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (v : V) :
    ‖shrink v‖ < 1 := by
  rw [shrink, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_lt_one₀ (by positivity)]
  linarith

theorem shrink_injective {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    Injective (shrink (V := V)) := by
  intro v w h
  have hn : ‖v‖ / (1 + ‖v‖) = ‖w‖ / (1 + ‖w‖) := by
    have := congrArg norm h
    simp only [shrink, norm_smul, Real.norm_of_nonneg (show (0 : ℝ) ≤ (1 + ‖v‖)⁻¹ by positivity),
      Real.norm_of_nonneg (show (0 : ℝ) ≤ (1 + ‖w‖)⁻¹ by positivity)] at this
    rw [div_eq_inv_mul, div_eq_inv_mul]
    exact this
  have hvw : ‖v‖ = ‖w‖ := by
    field_simp at hn
    linarith
  have := congrArg (fun x => (1 + ‖v‖) • x) h
  simp only [shrink, smul_smul, hvw] at this
  rwa [mul_inv_cancel₀ (by positivity), one_smul, one_smul] at this

/-- **Components.** A compact, locally connected space each of whose connected components admits
a continuous injection into `ℝ^d`, `d ≥ 1`, admits one itself. -/
theorem exists_continuous_injective_of_components {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [LocallyConnectedSpace X] {d : ℕ} (hd : 1 ≤ d)
    (h : ∀ x : X, ∃ g : connectedComponent x → E d, Continuous g ∧ Injective g) :
    ∃ g : X → E d, Continuous g ∧ Injective g := by
  classical
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : X => connectedComponent x)
    (fun _ => isOpen_connectedComponent) (fun x _ => mem_iUnion.2 ⟨x, mem_connectedComponent⟩)
  have hrep : ∀ y : X, ∃ k ∈ t, connectedComponent y = connectedComponent k := fun y => by
    obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.1 (ht (mem_univ y))
    exact ⟨k, hk, (connectedComponent_eq hyk).symm⟩
  -- the representative of a component, a function of the component only
  let rep : ∀ C : Set X, (∃ k ∈ t, C = connectedComponent k) → X := fun _ hC => hC.choose
  have hrep_congr : ∀ (C C' : Set X) (e : C = C') hC hC', rep C hC = rep C' hC' := by
    intro C C' e hC hC'; subst e; rfl
  let kOf : X → X := fun y => rep (connectedComponent y) (hrep y)
  have hkt : ∀ y, kOf y ∈ t := fun y => (hrep y).choose_spec.1
  have hkc : ∀ y, connectedComponent y = connectedComponent (kOf y) :=
    fun y => (hrep y).choose_spec.2
  have hmem : ∀ y, y ∈ connectedComponent (kOf y) := fun y => hkc y ▸ mem_connectedComponent
  have hk_eq : ∀ y y', y' ∈ connectedComponent y → kOf y' = kOf y := fun y y' hy' =>
    hrep_congr _ _ (connectedComponent_eq hy').symm _ _
  choose g hgc hgi using h
  let e₀ : E d := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let n : X → ℕ := fun k => if hk : k ∈ t then (t.equivFin ⟨k, hk⟩ : ℕ) else 0
  have hn : ∀ k ∈ t, ∀ k' ∈ t, n k = n k' → k = k' := by
    intro k hk k' hk' h
    simp only [n, hk, hk', dite_true] at h
    have := t.equivFin.injective (Fin.ext h)
    simpa using this
  let F : ∀ k z : X, z ∈ connectedComponent k → E d :=
    fun k z hz => ((3 : ℝ) * n k) • e₀ + shrink (g k ⟨z, hz⟩)
  have hF_congr : ∀ (k k' z : X) (e : k = k') hz hz', F k z hz = F k' z hz' := by
    intro k k' z e hz hz'; subst e; rfl
  have hF_near : ∀ k z hz, ‖F k z hz - ((3 : ℝ) * n k) • e₀‖ < 1 := fun k z hz => by
    simp only [F, add_sub_cancel_left]; exact norm_shrink_lt_one _
  refine ⟨fun y => F (kOf y) y (hmem y), ?_, ?_⟩
  · refine continuous_iff_continuousAt.2 fun y => ?_
    have hopen : IsOpen (connectedComponent y) := isOpen_connectedComponent
    refine (ContinuousOn.continuousAt ?_ (hopen.mem_nhds mem_connectedComponent))
    rw [continuousOn_iff_continuous_domRestrict]
    have hsub : connectedComponent y ⊆ connectedComponent (kOf y) := (hkc y).le
    have : (connectedComponent y).domRestrict (fun y' => F (kOf y') y' (hmem y')) =
        fun z => ((3 : ℝ) * n (kOf y)) • e₀ + shrink (g (kOf y) (Set.inclusion hsub z)) := by
      funext z
      simp only [domRestrict_apply]
      rw [hF_congr (kOf z) (kOf y) z (hk_eq y z z.2) (hmem z) (hsub z.2)]
    rw [this]
    exact continuous_const.add (continuous_shrink.comp
      ((hgc _).comp (continuous_inclusion hsub)))
  · intro y y' hyy
    simp only at hyy
    have hk : kOf y = kOf y' := by
      by_contra hne
      have hnn : n (kOf y) ≠ n (kOf y') := fun h => hne (hn _ (hkt y) _ (hkt y') h)
      have h1 := hF_near (kOf y) y (hmem y)
      have h2 := hF_near (kOf y') y' (hmem y')
      rw [hyy] at h1
      have h3 : ‖((3 : ℝ) * n (kOf y)) • e₀ - ((3 : ℝ) * n (kOf y')) • e₀‖ < 2 := by
        calc _ = ‖(F (kOf y') y' (hmem y') - ((3 : ℝ) * n (kOf y')) • e₀) -
              (F (kOf y') y' (hmem y') - ((3 : ℝ) * n (kOf y)) • e₀)‖ := by congr 1; abel
          _ ≤ _ := norm_sub_le _ _
          _ < 1 + 1 := add_lt_add h2 h1
          _ = 2 := by norm_num
      rw [← sub_smul, norm_smul, he₀, mul_one, Real.norm_eq_abs, ← mul_sub, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h3
      have : (1 : ℝ) ≤ |(n (kOf y) : ℝ) - n (kOf y')| := by
        rcases lt_or_gt_of_ne hnn with h | h
        · rw [abs_sub_comm, abs_of_pos (sub_pos.2 (by exact_mod_cast h))]
          have : (n (kOf y) : ℝ) + 1 ≤ n (kOf y') := by exact_mod_cast h
          linarith
        · rw [abs_of_pos (sub_pos.2 (by exact_mod_cast h))]
          have : (n (kOf y') : ℝ) + 1 ≤ n (kOf y) := by exact_mod_cast h
          linarith
      linarith
    have hyy' : F (kOf y) y' (hk ▸ hmem y') = F (kOf y) y (hmem y) := by
      rw [hyy]; exact hF_congr _ _ _ hk _ _
    simp only [F, add_right_inj] at hyy'
    have := hgi _ (shrink_injective hyy')
    exact (congrArg Subtype.val this).symm

/-- **Arcs from charts.** In a manifold modelled on `ℝ¹`, every point of a connected component
lies in the target of an arc of that component: an open partial homeomorphism from an open
interval, read off a chart. -/
theorem exists_arc_connectedComponent {M : Type*} [TopologicalSpace M] [ChartedSpace (E 1) M]
    (x : M) (y : connectedComponent x) :
    ∃ (ψ : OpenPartialHomeomorph ℝ (connectedComponent x)) (k₁ k₂ : ℝ),
      ψ.source = Ioo k₁ k₂ ∧ y ∈ ψ.target := by
  classical
  set c := chartAt (E 1) (y : M)
  let L : ℝ ≃L[ℝ] E 1 := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
    (EuclideanSpace.equiv (Fin 1) ℝ).symm
  have hy : (y : M) ∈ c.source := mem_chart_source _ _
  set a := L.symm (c y)
  have hO : IsOpen (L ⁻¹' c.target) := c.open_target.preimage L.continuous
  have ha : a ∈ L ⁻¹' c.target := by simp [a, c.map_source hy]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO a ha
  set s := Ioo (a - ε) (a + ε)
  have has : a ∈ s := ⟨by linarith, by linarith⟩
  have hs : s ⊆ L ⁻¹' c.target := by
    show Ioo (a - ε) (a + ε) ⊆ _
    rw [← Real.ball_eq_Ioo]; exact hball
  set f0 : ℝ → M := fun t => c.symm (L t)
  have hf0c : ContinuousOn f0 s := c.continuousOn_symm.comp L.continuous.continuousOn hs
  have hf0a : f0 a = y := by simp [f0, a, c.left_inv hy]
  have himg : f0 '' s ⊆ connectedComponent x := by
    have := (isPreconnected_Ioo.image f0 hf0c).subset_connectedComponent
      (x := (y : M)) ⟨a, has, hf0a⟩
    rwa [← connectedComponent_eq y.2] at this
  let f : ℝ → connectedComponent x :=
    fun t => if ht : f0 t ∈ connectedComponent x then ⟨f0 t, ht⟩ else y
  have hf : ∀ t ∈ s, (f t : M) = f0 t := fun t ht => by simp [f, himg ⟨t, ht, rfl⟩]
  have hinj : InjOn f s := fun t ht t' ht' h => by
    have h' : f0 t = f0 t' := by rw [← hf t ht, ← hf t' ht', h]
    exact L.injective (c.symm.injOn (by simpa using hs ht) (by simpa using hs ht') h')
  have hcont : ContinuousOn f s := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact hf0c.congr fun t ht => hf t ht
  have hopen : ∀ O, IsOpen O → O ⊆ s → IsOpen (f '' O) := by
    intro O hO hOs
    have h1 : IsOpen (f0 '' O) := by
      have : f0 '' O = c.symm '' (L '' O) := by rw [image_image]
      rw [this]
      refine c.symm.isOpen_image_of_subset_source (L.toHomeomorph.isOpenMap O hO) ?_
      rintro _ ⟨t, ht, rfl⟩
      simpa using hs (hOs ht)
    have h2 : f '' O = Subtype.val ⁻¹' (f0 '' O) := by
      ext z
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨t, ht, (hf t (hOs ht)).symm⟩
      · rintro ⟨t, ht, hz⟩
        exact ⟨t, ht, Subtype.ext ((hf t (hOs ht)).trans hz)⟩
    rw [h2]
    exact h1.preimage continuous_subtype_val
  refine ⟨OneManifold.mkArc f isOpen_Ioo hinj hcont hopen, a - ε, a + ε, rfl, ?_⟩
  rw [OneManifold.mkArc_target]
  exact ⟨a, has, Subtype.ext ((hf a has).trans hf0a)⟩

/-- **Closed curves (`p = 1`).** A compact Hausdorff manifold modelled on `ℝ¹` has a continuous
injection into `ℝ²`. -/
theorem exists_continuous_injective_two_of_one {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (E 1) M] : ∃ g : M → E 2, Continuous g ∧ Injective g := by
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (E 1) M
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_lindelof (E 1) M
  refine exists_continuous_injective_of_components (by norm_num) fun x => ?_
  have : ConnectedSpace (connectedComponent x) :=
    isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have : CompactSpace (connectedComponent x) :=
    isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  rcases OneManifold.nonempty_homeomorph_real_or_circle (exists_arc_connectedComponent x) with
    he | he
  · obtain ⟨e⟩ := he
    have : CompactSpace ℝ := e.compactSpace
    exact absurd (isCompact_univ (X := ℝ)).bddAbove not_bddAbove_univ
  · obtain ⟨e⟩ := he
    refine ⟨fun y => Complex.orthonormalBasisOneI.repr (e y : ℂ),
      Complex.orthonormalBasisOneI.repr.continuous.comp
        (continuous_subtype_val.comp e.continuous), fun y y' h => ?_⟩
    exact e.injective (Circle.coe_injective (Complex.orthonormalBasisOneI.repr.injective h))

end TopComb.StrongWhitney
