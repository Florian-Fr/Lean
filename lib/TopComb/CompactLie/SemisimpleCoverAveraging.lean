module

public import TopComb.CompactLie.SemisimpleCoverKernel
public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Extending additive maps of the kernel by Haar averaging

Let `p : E → G` be a homomorphism of topological groups that is a covering map, with `E`
connected and `G` compact, connected, Hausdorff and first countable, and let `ψ : ker p → ℝ` be
additive. Then `ψ` extends to a continuous additive map `h : E → ℝ`
(`TopComb.SemisimpleCover.exists_continuous_additive_extension`). This is the step of the proof of
Weyl's theorem (Bredon, *Introduction to Compact Transformation Groups*, Theorem 0.6.10, p. 30)
that replaces the book's appeal to de Rham's theorem.

* `TopComb.SemisimpleCover.exists_equivariant`: a partition of unity on `G`, subordinate to
  open sets carrying local sections of `p`, gives a continuous `f : E → ℝ` with
  `f (x d) = f x + ψ d` for `d ∈ ker p`.
* `TopComb.SemisimpleCover.exists_continuous_additive_extension`: the Haar average
  `h x = ∫_G (f (x ỹ) − f ỹ) dy`, for any lift `ỹ` of `y`, is the required extension.
-/

@[expose] public section

open Set Topology Function Filter MeasureTheory

namespace TopComb.SemisimpleCover

variable {E G : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {p : E →* G}

/-- **An equivariant function.** For a covering homomorphism `p` onto a compact connected
Hausdorff group and an additive `ψ : ker p → ℝ`, there is a continuous `f : E → ℝ` with
`f (x d) = f x + ψ d` for `d ∈ ker p`: with local sections `sᵢ` of `p` over the open sets of a
finite cover of `G` and a subordinate partition of unity `ρᵢ`,
`f x = ∑ᵢ ρᵢ (p x) ψ (sᵢ (p x)⁻¹ x)`. -/
theorem exists_equivariant [T2Space G] [CompactSpace G] [ConnectedSpace G]
    (hp : IsCoveringMap p) (ψ : p.ker → ℝ) (hψ : ∀ a b, ψ (a * b) = ψ a + ψ b) :
    ∃ f : E → ℝ, Continuous f ∧ ∀ (x : E) (d : p.ker), f (x * d) = f x + ψ d := by
  classical
  have hdisc : DiscreteTopology p.ker := (hp 1).discreteTopology_fiber
  have hψc : Continuous ψ := continuous_of_discreteTopology
  -- local inverses of `p` around chosen points of each fibre
  choose x₀ hx₀ using surjective hp
  choose e he using fun g ↦ hp.isLocalHomeomorph (x₀ g)
  have hpe : ∀ g, ∀ y, p y = e g y := fun g y ↦ congrFun (he g).2 y
  have hmem : ∀ g, g ∈ (e g).target := fun g ↦ by
    have := (e g).map_source (he g).1
    rwa [← hpe, hx₀] at this
  have hsec : ∀ g, ∀ y ∈ (e g).target, p ((e g).symm y) = y := fun g y hy ↦ by
    rw [hpe g, (e g).right_inv hy]
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun g ↦ (e g).target)
    (fun g ↦ (e g).open_target) fun g _ ↦ mem_iUnion.2 ⟨g, hmem g⟩
  let U : t → Set G := fun i ↦ (e i).target
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U
    (fun i ↦ (e i).open_target) fun g _ ↦ by
      obtain ⟨i, hi, hgi⟩ := mem_iUnion₂.1 (ht (mem_univ g))
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hgi⟩
  -- the kernel element `sᵢ (p x)⁻¹ x`
  have hker : ∀ (i : t) (x : E), p x ∈ U i → ((e i).symm (p x))⁻¹ * x ∈ p.ker :=
    fun i x hx ↦ by rw [MonoidHom.mem_ker, map_mul, map_inv, hsec i _ hx, inv_mul_cancel]
  let T : t → E → ℝ := fun i x ↦ if hx : p x ∈ U i then ψ ⟨_, hker i x hx⟩ else 0
  have hTc : ∀ i, ∀ x, p x ∈ U i → ContinuousAt (T i) x := by
    intro i x hx
    have hU : IsOpen (p ⁻¹' U i) := (e i).open_target.preimage hp.continuous
    have hcont : ContinuousOn (fun y : E ↦ ((e i).symm (p y))⁻¹ * y) (p ⁻¹' U i) :=
      (((e i).continuousOn_symm.comp hp.continuous.continuousOn fun _ hy ↦ hy).inv).mul
        continuousOn_id
    let k : p ⁻¹' U i → p.ker := fun y ↦ ⟨_, hker i y y.2⟩
    have hk : Continuous k := (hcont.domRestrict).subtype_mk _
    have hon : ContinuousOn (T i) (p ⁻¹' U i) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine (hψc.comp hk).congr fun y ↦ ?_
      have hy : p y ∈ U i := y.2
      simp only [comp_apply, domRestrict_apply, T, k, hy, ↓reduceDIte]
    exact hon.continuousAt (hU.mem_nhds hx)
  have hρU : ∀ i x, p x ∉ U i → ρ i (p x) = 0 := fun i x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hρ i h)
  refine ⟨fun x ↦ ∑ i : t, ρ i (p x) * T i x, continuous_finsetSum _ fun i _ ↦ ?_,
    fun x d ↦ ?_⟩
  · refine continuous_of_tsupport fun x hx ↦ ?_
    have hx' : p x ∈ U i := hρ i (tsupport_comp_subset_preimage (ρ i) hp.continuous
      (tsupport_mul_subset_left hx))
    exact ((ρ i).continuous.comp hp.continuous).continuousAt.mul (hTc i x hx')
  · have hpd : p (x * d) = p x := by rw [map_mul, MonoidHom.mem_ker.1 d.2, mul_one]
    have hterm : ∀ i, ρ i (p (x * d)) * T i (x * d) =
        ρ i (p x) * T i x + ρ i (p x) * ψ d := fun i ↦ by
      rw [hpd]
      by_cases hx : p x ∈ U i
      · have hxd : p (x * d) ∈ U i := hpd ▸ hx
        have : (⟨_, hker i (x * d) hxd⟩ : p.ker) = ⟨_, hker i x hx⟩ * d :=
          Subtype.ext (by simp only [Subgroup.coe_mul, hpd, mul_assoc])
        simp only [T, hx, hxd, ↓reduceDIte, this, hψ]
        ring
      · simp [hρU i x hx]
    simp only [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
    have h1 := ρ.sum_eq_one (mem_univ (p x))
    rw [finsum_eq_sum_of_fintype] at h1
    rw [h1, one_mul]


/-- **Extension by Haar averaging.** Let `p : E → G` be a homomorphism of topological groups that
is a covering map, with `E` connected and `G` compact, connected, Hausdorff and first countable.
Every additive `ψ : ker p → ℝ` is the restriction of a continuous additive `h : E → ℝ`: with `f`
as in `exists_equivariant`, `h x = ∫_G (f (x ỹ) − f ỹ) dy` for the normalized Haar measure and any
lift `ỹ` of `y`; the integrand does not depend on the lift, left invariance of the Haar measure
gives additivity, and `h d = ψ d` because `d` is central. -/
theorem exists_continuous_additive_extension [T2Space G] [CompactSpace G] [ConnectedSpace G]
    [FirstCountableTopology G] [ConnectedSpace E] (hp : IsCoveringMap p) (ψ : p.ker → ℝ)
    (hψ : ∀ a b, ψ (a * b) = ψ a + ψ b) :
    ∃ h : E → ℝ, Continuous h ∧ (∀ x y, h (x * y) = h x + h y) ∧ ∀ d : p.ker, h d = ψ d := by
  have := locallyCompactSpace hp
  have := firstCountableTopology hp
  obtain ⟨f, hfc, hf⟩ := exists_equivariant hp ψ hψ
  have hsurj := surjective hp
  let σ : G → E := surjInv hsurj
  let Φ : E → G → ℝ := fun x y ↦ f (x * σ y) - f (σ y)
  -- the integrand does not depend on the lift
  have hΦ : ∀ x z, Φ x (p z) = f (x * z) - f z := by
    intro x z
    have hk : (σ (p z))⁻¹ * z ∈ p.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, surjInv_eq hsurj, inv_mul_cancel]
    have hz : z = σ (p z) * (⟨_, hk⟩ : p.ker) := by simp
    simp only [Φ]
    conv_rhs => rw [hz, ← mul_assoc, hf, hf]
    ring
  have hq : IsOpenQuotientMap (Prod.map (id : E → E) p) :=
    IsOpenQuotientMap.id.prodMap ⟨hsurj, hp.continuous, hp.isOpenMap⟩
  have hΦc : Continuous (uncurry Φ) := by
    refine hq.isQuotientMap.continuous_iff.2 ?_
    have : uncurry Φ ∘ Prod.map id p = fun q : E × E ↦ f (q.1 * q.2) - f q.2 :=
      funext fun q ↦ hΦ q.1 q.2
    rw [this]
    fun_prop
  -- the normalized Haar measure on `G`
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  have : Nonempty G := ⟨1⟩
  let μ : Measure G := Measure.haarMeasure ⊤
  have hμ : μ univ = 1 := by
    simpa [μ, TopologicalSpace.PositiveCompacts.coe_top] using
      Measure.haarMeasure_self (G := G) (K₀ := ⊤)
  have : IsProbabilityMeasure μ := ⟨hμ⟩
  have hint : ∀ x, Integrable (Φ x) μ := fun x ↦
    (hΦc.comp (Continuous.prodMk_right x)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hcen := ker_le_center hp
  refine ⟨fun x ↦ ∫ y, Φ x y ∂μ, ?_, fun x z ↦ ?_, fun d ↦ ?_⟩
  · have := continuous_parametric_integral_of_continuous (μ := μ) hΦc isCompact_univ
    simpa only [Measure.restrict_univ] using this
  · have hsplit : ∀ y, Φ (x * z) y = Φ x (p z * y) + Φ z y := fun y ↦ by
      obtain ⟨w, rfl⟩ := hsurj y
      rw [← map_mul, hΦ, hΦ, hΦ, mul_assoc]
      ring
    simp only [hsplit]
    rw [integral_add ((hint x).comp_mul_left (p z)) (hint z),
      integral_mul_left_eq_self (fun y ↦ Φ x y) (p z)]
  · have hd : ∀ y, Φ d y = ψ d := fun y ↦ by
      obtain ⟨w, rfl⟩ := hsurj y
      rw [hΦ, ← (Subgroup.mem_center_iff.1 (hcen d.2) w), hf]
      ring
    simp only [hd, integral_const, probReal_univ, one_smul]

end TopComb.SemisimpleCover
