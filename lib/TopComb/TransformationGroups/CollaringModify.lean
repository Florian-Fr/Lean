module

public import TopComb.TransformationGroups.CollaringCollar

/-!
# Making two collars agree near a set

The construction in the proof of Lemma V.1.2 of G. E. Bredon, *Introduction to Compact
Transformation Groups* (Academic Press, 1972), p. 226. Let `H_A` and `H_C` be collars of open
subsets `A` and `C` of `B`, and let `M = {ρ > 0}` be a cozero set with `M ⊆ A ∩ C` whose closure
meets `A` and `C` in the same points. On a spindle neighbourhood `O = S_α` of `M × {0}` the
transition map `F = H_A⁻¹ H_C` is defined, and Lemma V.1.1 straightens it to a homeomorphism `f'`
which is the identity on a smaller spindle `S_{μ/2}`, `U_μ = M`. The modified collar
`H_C' = H_A f'` on `O` and `H_C` off `O` is again a collar of `C` with the same image, and it
agrees with `H_A` on `S_{μ/2}` (`TopComb.Collaring.exists_modify`). It preserves a structure
preserved by `H_A` and `H_C`, and it is tame at the points of `B - C` at which `H_A` and `H_C` are
tame.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Function

namespace TopComb

namespace Collaring

variable {X : Type*} [TopologicalSpace X] {B : Set X}

/-! ### The transition map `H_A⁻¹ H_C` -/

/-- The **transition map** `F = H_A⁻¹ ∘ H_C` from the collar `H_C` of `C` to the collar `H_A`
of `A`. -/
def transition (A : Set B) (HA HC : B × Ico (0 : ℝ) 1 → X) (p : B × Ico (0 : ℝ) 1) :
    B × Ico (0 : ℝ) 1 :=
  invOn (A ×ˢ univ) HA p (HC p)

/-- The domain `{p ∈ C × J | H_C(p) ∈ H_A(A × J)}` of the transition map. -/
def transitionDom (A C : Set B) (HA HC : B × Ico (0 : ℝ) 1 → X) : Set (B × Ico (0 : ℝ) 1) :=
  (C ×ˢ univ) ∩ HC ⁻¹' (HA '' (A ×ˢ univ))

section Transition

variable {A C : Set B} {HA HC : B × Ico (0 : ℝ) 1 → X}

omit [TopologicalSpace X] in
theorem transition_spec {p : B × Ico (0 : ℝ) 1} (hp : p ∈ transitionDom A C HA HC) :
    transition A HA HC p ∈ A ×ˢ univ ∧ HA (transition A HA HC p) = HC p :=
  invOn_spec p hp.2

variable (hA : IsCollarOn A HA) (hC : IsCollarOn C HC)
include hA

theorem transition_eq {p q : B × Ico (0 : ℝ) 1} (hp : p ∈ transitionDom A C HA HC)
    (hq : q ∈ A ×ˢ univ) (h : HA q = HC p) : transition A HA HC p = q :=
  hA.injOn (transition_spec hp).1 hq ((transition_spec hp).2.trans h.symm)

theorem transition_zero {a : B} (ha : a ∈ A) (hc : a ∈ C) (hC0 : HC (a, zeroJ) = a) :
    (a, zeroJ) ∈ transitionDom A C HA HC ∧ transition A HA HC (a, zeroJ) = (a, zeroJ) := by
  have hdom : (a, zeroJ) ∈ transitionDom A C HA HC :=
    ⟨⟨hc, trivial⟩, ⟨(a, zeroJ), ⟨ha, trivial⟩, (hA.apply_zero a ha).trans hC0.symm⟩⟩
  exact ⟨hdom, transition_eq hA hdom ⟨ha, trivial⟩ ((hA.apply_zero a ha).trans hC0.symm)⟩

include hC

theorem isOpen_transitionDom : IsOpen (transitionDom A C HA HC) :=
  hC.continuousOn.isOpen_inter_preimage hC.isOpen_prod hA.isOpen_range

theorem continuousOn_transition : ContinuousOn (transition A HA HC) (transitionDom A C HA HC) := by
  intro p hp
  have heq : EqOn (transition A HA HC) (invOn (A ×ˢ univ) HA p ∘ HC) (transitionDom A C HA HC) :=
    fun q hq => hA.invOn_eq q p hq.2
  refine (ContinuousOn.congr ?_ heq) p hp
  exact (hA.continuousOn_invOn p).comp (hC.continuousOn.mono inter_subset_left) fun q hq => hq.2

omit hA in
theorem injOn_transition : InjOn (transition A HA HC) (transitionDom A C HA HC) :=
  fun p hp q hq h => hC.injOn hp.1 hq.1 <| by
    rw [← (transition_spec hp).2, ← (transition_spec hq).2, h]

omit [TopologicalSpace X] hA hC in
theorem transition_mem_dom {p : B × Ico (0 : ℝ) 1} (hp : p ∈ transitionDom A C HA HC) :
    transition A HA HC p ∈ transitionDom C A HC HA :=
  ⟨(transition_spec hp).1, by
    show HA _ ∈ HC '' _
    rw [(transition_spec hp).2]
    exact mem_image_of_mem HC hp.1⟩

omit hA in
theorem transition_transition {p : B × Ico (0 : ℝ) 1} (hp : p ∈ transitionDom A C HA HC) :
    transition C HC HA (transition A HA HC p) = p :=
  transition_eq hC (transition_mem_dom hp) hp.1 (transition_spec hp).2.symm

end Transition

/-! ### The modification `θ` -/

section Modify

variable (A C : Set B) (HA HC : B × Ico (0 : ℝ) 1 → X) (μ α : B → ℝ)

open scoped Classical in
/-- The modification `θ` of `C × J`: on the spindle `S_α` it is `F⁻¹ f'` with `f'` the
straightened transition map, and it is the identity elsewhere. -/
def modTheta : B × Ico (0 : ℝ) 1 → B × Ico (0 : ℝ) 1 :=
  (spindle α).piecewise (transition C HC HA ∘ straighten μ (transition A HA HC)) id

open scoped Classical in
/-- The inverse of `θ`. -/
def modThetaInv : B × Ico (0 : ℝ) 1 → B × Ico (0 : ℝ) 1 :=
  (spindle α).piecewise (straighten μ (transition C HC HA) ∘ transition A HA HC) id

/-- The **modified collar** `H_C θ`. -/
def modCollar : B × Ico (0 : ℝ) 1 → X := HC ∘ modTheta A C HA HC μ α

variable {A C HA HC μ α}

omit [TopologicalSpace X] in
theorem modTheta_of_mem {p : B × Ico (0 : ℝ) 1} (hp : p ∈ spindle α) :
    modTheta A C HA HC μ α p = transition C HC HA (straighten μ (transition A HA HC) p) := by
  classical
  exact (spindle α).piecewise_eq_of_mem _ _ hp

omit [TopologicalSpace X] in
theorem modTheta_of_notMem {p : B × Ico (0 : ℝ) 1} (hp : p ∉ spindle α) :
    modTheta A C HA HC μ α p = p := by
  classical
  exact (spindle α).piecewise_eq_of_notMem _ _ hp

omit [TopologicalSpace X] in
theorem modThetaInv_of_mem {p : B × Ico (0 : ℝ) 1} (hp : p ∈ spindle α) :
    modThetaInv A C HA HC μ α p = straighten μ (transition C HC HA) (transition A HA HC p) := by
  classical
  exact (spindle α).piecewise_eq_of_mem _ _ hp

omit [TopologicalSpace X] in
theorem modThetaInv_of_notMem {p : B × Ico (0 : ℝ) 1} (hp : p ∉ spindle α) :
    modThetaInv A C HA HC μ α p = p := by
  classical
  exact (spindle α).piecewise_eq_of_notMem _ _ hp

/-- The hypotheses on the spindles: `S_{2α}` lies in the domain of the transition map, the
closure of `S_α` meets `C × J` inside it, and `S_μ ⊆ S_α ∩ F(S_α)`. -/
structure ModData (A C : Set B) (HA HC : B × Ico (0 : ℝ) 1 → X) (μ α : B → ℝ) : Prop where
  hA : IsCollarOn A HA
  hC : IsCollarOn C HC
  μ_cont : Continuous μ
  μ_nonneg : ∀ y, 0 ≤ μ y
  μ_le_one : ∀ y, μ y ≤ 1
  α_cont : Continuous α
  spindle_α_subset : spindle α ⊆ transitionDom A C HA HC
  closure_subset : closure (spindle α) ∩ (C ×ˢ univ) ⊆ transitionDom A C HA HC
  spindle_μ_subset : spindle μ ⊆ spindle α ∩ transition A HA HC '' spindle α
  α_pos : ∀ y, 0 < α y → y ∈ A ∩ C
  closure_A : ∀ y ∈ closure {y | 0 < μ y}, y ∈ A → y ∈ C
  closure_C : ∀ y ∈ closure {y | 0 < μ y}, y ∈ C → y ∈ A

namespace ModData

variable (d : ModData A C HA HC μ α)
include d

theorem image_subset_dom : transition A HA HC '' spindle α ⊆ transitionDom C A HC HA := by
  rintro _ ⟨p, hp, rfl⟩
  exact transition_mem_dom (d.spindle_α_subset hp)

theorem transition_inv_image {q : B × Ico (0 : ℝ) 1} (hq : q ∈ transition A HA HC '' spindle α) :
    transition A HA HC (transition C HC HA q) = q := by
  obtain ⟨p, hp, rfl⟩ := hq
  rw [transition_transition d.hC (d.spindle_α_subset hp)]

theorem inv_mem_spindle {q : B × Ico (0 : ℝ) 1} (hq : q ∈ transition A HA HC '' spindle α) :
    transition C HC HA q ∈ spindle α := by
  obtain ⟨p, hp, rfl⟩ := hq
  rwa [transition_transition d.hC (d.spindle_α_subset hp)]

theorem straighten_mapsTo :
    MapsTo (straighten μ (transition A HA HC)) (spindle α) (transition A HA HC '' spindle α) :=
  mapsTo_straighten d.μ_nonneg d.μ_le_one (fun _ h => (d.spindle_μ_subset h).1)
    (fun _ h => (d.spindle_μ_subset h).2) fun _ hp => mem_image_of_mem _ hp

theorem straighten_inv_mapsTo :
    MapsTo (straighten μ (transition C HC HA)) (transition A HA HC '' spindle α) (spindle α) :=
  mapsTo_straighten d.μ_nonneg d.μ_le_one (fun _ h => (d.spindle_μ_subset h).2)
    (fun _ h => (d.spindle_μ_subset h).1) fun _ hq => d.inv_mem_spindle hq

theorem straighten_inv_straighten {p : B × Ico (0 : ℝ) 1} (hp : p ∈ spindle α) :
    straighten μ (transition C HC HA) (straighten μ (transition A HA HC) p) = p :=
  straighten_straighten d.μ_le_one (fun _ h => (d.spindle_μ_subset h).1)
    (fun _ hq => transition_transition d.hC (d.spindle_α_subset hq)) hp

theorem straighten_straighten_inv {q : B × Ico (0 : ℝ) 1}
    (hq : q ∈ transition A HA HC '' spindle α) :
    straighten μ (transition A HA HC) (straighten μ (transition C HC HA) q) = q :=
  straighten_straighten d.μ_le_one (fun _ h => (d.spindle_μ_subset h).2)
    (fun _ hq => d.transition_inv_image hq) hq

theorem spindle_subset_C : spindle α ⊆ C ×ˢ univ := fun _ hp => (d.spindle_α_subset hp).1

theorem modTheta_mem_spindle {p : B × Ico (0 : ℝ) 1} (hp : p ∈ spindle α) :
    modTheta A C HA HC μ α p ∈ spindle α := by
  rw [modTheta_of_mem hp]
  exact d.inv_mem_spindle (d.straighten_mapsTo hp)

theorem modThetaInv_mem_spindle {p : B × Ico (0 : ℝ) 1} (hp : p ∈ spindle α) :
    modThetaInv A C HA HC μ α p ∈ spindle α := by
  rw [modThetaInv_of_mem hp]
  exact d.straighten_inv_mapsTo (mem_image_of_mem _ hp)

theorem modTheta_mapsTo : MapsTo (modTheta A C HA HC μ α) (C ×ˢ univ) (C ×ˢ univ) := by
  intro p hp
  by_cases h : p ∈ spindle α
  · exact d.spindle_subset_C (d.modTheta_mem_spindle h)
  · rwa [modTheta_of_notMem h]

theorem modThetaInv_modTheta {p : B × Ico (0 : ℝ) 1} :
    modThetaInv A C HA HC μ α (modTheta A C HA HC μ α p) = p := by
  by_cases h : p ∈ spindle α
  · rw [modThetaInv_of_mem (d.modTheta_mem_spindle h), modTheta_of_mem h,
      d.transition_inv_image (d.straighten_mapsTo h), d.straighten_inv_straighten h]
  · rw [modTheta_of_notMem h, modThetaInv_of_notMem h]

theorem modTheta_modThetaInv {p : B × Ico (0 : ℝ) 1} :
    modTheta A C HA HC μ α (modThetaInv A C HA HC μ α p) = p := by
  by_cases h : p ∈ spindle α
  · rw [modTheta_of_mem (d.modThetaInv_mem_spindle h), modThetaInv_of_mem h,
      d.straighten_straighten_inv (mem_image_of_mem _ h),
      transition_transition d.hC (d.spindle_α_subset h)]
  · rw [modThetaInv_of_notMem h, modTheta_of_notMem h]

/-- On the frontier of `S_α` the transition map avoids `S_μ`. -/
theorem transition_notMem_spindle {p : B × Ico (0 : ℝ) 1}
    (hp : p ∈ closure (spindle α) ∩ (C ×ˢ univ)) (hpα : p ∉ spindle α) :
    transition A HA HC p ∉ spindle μ := by
  intro h
  obtain ⟨o, ho, hoeq⟩ := (d.spindle_μ_subset h).2
  exact hpα (injOn_transition d.hC (d.spindle_α_subset ho) (d.closure_subset hp) hoeq ▸ ho)

/-- `θ` is continuous on `C × J`. -/
theorem continuousOn_modTheta : ContinuousOn (modTheta A C HA HC μ α) (C ×ˢ univ) := by
  classical
  have hO : IsOpen (spindle α) := isOpen_spindle d.α_cont
  have hA1 : closure (spindle α) ∩ (C ×ˢ univ) ⊆ transitionDom A C HA HC := d.closure_subset
  have hF : ContinuousOn (transition A HA HC) (closure (spindle α) ∩ (C ×ˢ univ)) :=
    (continuousOn_transition d.hA d.hC).mono hA1
  have hS : spindle μ ⊆ closure (spindle α) ∩ (C ×ˢ univ) := fun p hp =>
    ⟨subset_closure (d.spindle_μ_subset hp).1, d.spindle_subset_C (d.spindle_μ_subset hp).1⟩
  have hstr := straighten_continuousOn d.μ_nonneg d.μ_le_one d.μ_cont hS hF fun y hy hcl => by
    have hyC : y ∈ C := hy.2.1
    have hyA := d.closure_C y (fst_mem_closure_of_mem_closure_halfSpindle hcl) hyC
    exact (transition_zero d.hA hyA hyC (d.hC.apply_zero y hyC)).2
  have hOA1 : spindle α ⊆ closure (spindle α) ∩ (C ×ˢ univ) := fun p hp =>
    ⟨subset_closure hp, d.spindle_subset_C hp⟩
  have hS' : spindle μ ⊆ transition A HA HC '' (closure (spindle α) ∩ (C ×ˢ univ)) :=
    fun p hp => image_mono hOA1 (d.spindle_μ_subset hp).2
  have hmaps := mapsTo_straighten d.μ_nonneg d.μ_le_one hS hS'
    (mapsTo_image (transition A HA HC) (closure (spindle α) ∩ (C ×ˢ univ)))
  refine ContinuousOn.piecewise (fun p hp => ?_) ?_ continuousOn_id
  · obtain ⟨hpC, hpfr⟩ := hp
    rw [hO.frontier_eq] at hpfr
    have hpA1 : p ∈ closure (spindle α) ∩ (C ×ˢ univ) := ⟨hpfr.1, hpC⟩
    simp only [comp_apply, id]
    rw [straighten_eq_self d.μ_nonneg d.μ_le_one (fun h => hpfr.2 (d.spindle_μ_subset h).1)
      (d.transition_notMem_spindle hpA1 hpfr.2),
      transition_transition d.hC (hA1 hpA1)]
  · refine ContinuousOn.comp ?_ (hstr.mono fun p hp => ⟨hp.2, hp.1⟩)
      fun p hp => hmaps ⟨hp.2, hp.1⟩
    exact (continuousOn_transition d.hC d.hA).mono (image_subset_iff.2 fun p hp =>
      transition_mem_dom (hA1 hp))

theorem modThetaInv_mapsTo : MapsTo (modThetaInv A C HA HC μ α) (C ×ˢ univ) (C ×ˢ univ) := by
  intro p hp
  by_cases h : p ∈ spindle α
  · exact d.spindle_subset_C (d.modThetaInv_mem_spindle h)
  · rwa [modThetaInv_of_notMem h]

theorem image_modTheta : modTheta A C HA HC μ α '' (C ×ˢ univ) = C ×ˢ univ :=
  Subset.antisymm (d.modTheta_mapsTo.image_subset) fun _ hq =>
    ⟨_, d.modThetaInv_mapsTo hq, d.modTheta_modThetaInv⟩

/-- `θ⁻¹` is continuous on `C × J`. -/
theorem continuousOn_modThetaInv : ContinuousOn (modThetaInv A C HA HC μ α) (C ×ˢ univ) := by
  classical
  have hO : IsOpen (spindle α) := isOpen_spindle d.α_cont
  have hA1 : closure (spindle α) ∩ (C ×ˢ univ) ⊆ transitionDom A C HA HC := d.closure_subset
  have hF : ContinuousOn (transition A HA HC) (closure (spindle α) ∩ (C ×ˢ univ)) :=
    (continuousOn_transition d.hA d.hC).mono hA1
  have hOA1 : spindle α ⊆ closure (spindle α) ∩ (C ×ˢ univ) := fun p hp =>
    ⟨subset_closure hp, d.spindle_subset_C hp⟩
  have hS' : spindle μ ⊆ transition A HA HC '' (closure (spindle α) ∩ (C ×ˢ univ)) :=
    fun p hp => image_mono hOA1 (d.spindle_μ_subset hp).2
  have hA2 : transition A HA HC '' (closure (spindle α) ∩ (C ×ˢ univ)) ⊆
      transitionDom C A HC HA :=
    image_subset_iff.2 fun p hp => transition_mem_dom (hA1 hp)
  have hstr := straighten_continuousOn d.μ_nonneg d.μ_le_one d.μ_cont hS'
    ((continuousOn_transition d.hC d.hA).mono hA2) fun y hy hcl => by
      have hyA : y ∈ A := (hA2 hy).1.1
      have hyC := d.closure_A y (fst_mem_closure_of_mem_closure_halfSpindle hcl) hyA
      exact (transition_zero d.hC hyC hyA (d.hA.apply_zero y hyA)).2
  refine ContinuousOn.piecewise (fun p hp => ?_) ?_ continuousOn_id
  · obtain ⟨hpC, hpfr⟩ := hp
    rw [hO.frontier_eq] at hpfr
    have hpA1 : p ∈ closure (spindle α) ∩ (C ×ˢ univ) := ⟨hpfr.1, hpC⟩
    simp only [comp_apply, id]
    rw [straighten_eq_self d.μ_nonneg d.μ_le_one (d.transition_notMem_spindle hpA1 hpfr.2)
      (by rw [transition_transition d.hC (hA1 hpA1)]
          exact fun h => hpfr.2 (d.spindle_μ_subset h).1),
      transition_transition d.hC (hA1 hpA1)]
  · exact hstr.comp (hF.mono fun p hp => ⟨hp.2, hp.1⟩)
      fun p hp => mem_image_of_mem _ ⟨hp.2, hp.1⟩

/-- `θ` is an open embedding of `C × J` onto itself. -/
theorem isOpenEmbOn_modTheta : IsOpenEmbOn (C ×ˢ univ) (modTheta A C HA HC μ α) :=
  .of_leftInvOn d.hC.isOpen_prod d.continuousOn_modTheta
    (d.image_modTheta.symm ▸ d.hC.isOpen_prod)
    (d.image_modTheta.symm ▸ d.continuousOn_modThetaInv) fun _ _ => d.modThetaInv_modTheta

theorem spindle_subset_A : spindle α ⊆ A ×ˢ univ := fun p hp =>
  ⟨(d.α_pos p.1 (lt_of_le_of_lt p.2.2.1 hp)).1, trivial⟩

theorem modTheta_zero {a : B} (ha : a ∈ C) :
    modTheta A C HA HC μ α (a, zeroJ) = (a, zeroJ) := by
  by_cases h : (a, zeroJ) ∈ spindle α
  · have haA := (d.α_pos a h).1
    rw [modTheta_of_mem h, straighten_zero d.μ_nonneg d.μ_le_one
      (transition_zero d.hA haA ha (d.hC.apply_zero a ha)).2]
    exact (transition_zero d.hC ha haA (d.hA.apply_zero a haA)).2
  · exact modTheta_of_notMem h

/-- **The modified collar is a collar of `C`.** -/
theorem isCollarOn_modCollar : IsCollarOn C (modCollar A C HA HC μ α) :=
  d.hC.comp d.hC.isOpen d.isOpenEmbOn_modTheta d.modTheta_mapsTo fun _ ha => d.modTheta_zero ha

theorem modCollar_of_mem {p : B × Ico (0 : ℝ) 1} (hp : p ∈ spindle α) :
    modCollar A C HA HC μ α p = HA (straighten μ (transition A HA HC) p) := by
  rw [modCollar, comp_apply, modTheta_of_mem hp]
  exact (transition_spec (d.image_subset_dom (d.straighten_mapsTo hp))).2

omit d [TopologicalSpace X] in
theorem modCollar_of_notMem {p : B × Ico (0 : ℝ) 1} (hp : p ∉ spindle α) :
    modCollar A C HA HC μ α p = HC p := by
  rw [modCollar, comp_apply, modTheta_of_notMem hp]

theorem halfSpindle_subset : halfSpindle μ ⊆ spindle α :=
  fun _ hp => (d.spindle_μ_subset (halfSpindle_subset_spindle d.μ_nonneg hp)).1

/-- **The modified collar agrees with `H_A` on `S_{μ/2}`.** -/
theorem modCollar_eq {p : B × Ico (0 : ℝ) 1} (hp : p ∈ halfSpindle μ) :
    modCollar A C HA HC μ α p = HA p := by
  rw [d.modCollar_of_mem (d.halfSpindle_subset hp), straighten_of_mem hp]

theorem image_modCollar :
    modCollar A C HA HC μ α '' (C ×ˢ univ) = HC '' (C ×ˢ univ) := by
  rw [modCollar, image_comp, d.image_modTheta]

/-- **The modified collar preserves structure.** -/
theorem preservesStructureOn_modCollar {S : Type*} {s : X → S}
    (hsA : PreservesStructureOn s A HA) (hsC : PreservesStructureOn s C HC) :
    PreservesStructureOn s C (modCollar A C HA HC μ α) := by
  intro p hp
  by_cases hO : p ∈ spindle α
  · rw [d.modCollar_of_mem hO, hsA _ ⟨(d.image_subset_dom (d.straighten_mapsTo hO)).1.1,
      trivial⟩]
    rcases straighten_fst (μ := μ) (f := transition A HA HC) p with h | h
    · rw [h]
    · have hc : collapse μ p ∈ spindle α := mem_spindle_of_le hO (collapse_snd_le p)
      have hdom := d.spindle_α_subset hc
      rw [h, ← hsA _ (transition_spec hdom).1, (transition_spec hdom).2, hsC _ hdom.1]
      rfl
  · rw [modCollar_of_notMem hO, hsC p hp]

/-- **The modified collar is tame** at the points of `B - C` at which `H_A` and `H_C` are
tame. -/
theorem isTameAt_modCollar {b : B} (hb : b ∉ C) (tA : IsTameAt A HA b) (tC : IsTameAt C HC b) :
    IsTameAt C (modCollar A C HA HC μ α) b := by
  have hμb : μ b = 0 := by
    refine le_antisymm (not_lt.1 fun h => hb ?_) (d.μ_nonneg b)
    exact (d.spindle_subset_C (d.spindle_μ_subset (show (b, zeroJ) ∈ spindle μ from h)).1).1
  -- the common estimates for a neighbourhood `Q` of `b`
  have setup : ∀ Q ∈ 𝓝 (b : X), ∃ Q₁ ∈ 𝓝 (b : X), ∃ N₁ ∈ 𝓝 b,
      (∀ c ∈ spindle α, HC c ∈ Q₁ → HA (expand μ (transition A HA HC c)) ∈ Q) ∧
      (∀ y ∈ N₁, ∀ t : Ico (0 : ℝ) 1, (t : ℝ) ≤ μ y → y ∈ A → HA (y, t) ∈ Q) := by
    intro Q hQ
    have hE : ∀ᶠ p in 𝓝 (b, zeroJ), p ∈ A ×ˢ (univ : Set (Ico (0 : ℝ) 1)) → HA p ∈ Q :=
      eventually_nhdsWithin_iff.1 (tA.2 hQ)
    set N₁ := {y : B | ∀ t : Ico (0 : ℝ) 1, (t : ℝ) ≤ μ y →
      (y, t) ∈ A ×ˢ (univ : Set (Ico (0 : ℝ) 1)) → HA (y, t) ∈ Q}
    have hN₁ : N₁ ∈ 𝓝 b := eventually_le_of_continuous d.μ_cont hμb hE
    set Q₁ := {x : X | ∀ q ∈ A ×ˢ (univ : Set (Ico (0 : ℝ) 1)), HA q = x →
      (∀ s ≤ q.2, HA (q.1, s) ∈ Q) ∧ q.1 ∈ N₁}
    have hQ₁ : Q₁ ∈ 𝓝 (b : X) := ((tA.1 Q hQ).and (d.hA.eventually_fst tA hN₁)).mono
      fun x hx q hq hqx => ⟨hx.1 q hq hqx, hx.2 q hq hqx⟩
    refine ⟨Q₁, hQ₁, N₁, hN₁, fun c hc hcQ => ?_, fun y hy t ht hyA => hy t ht ⟨hyA, trivial⟩⟩
    have hdom := d.spindle_α_subset hc
    set q := transition A HA HC c
    obtain ⟨hseg, hqN⟩ := hcQ q (transition_spec hdom).1 (transition_spec hdom).2
    by_cases h : (expand μ q).2 ≤ q.2
    · exact hseg _ h
    · have hle := expand_snd_le d.μ_le_one q
      have hlt : (q.2 : ℝ) < (expand μ q).2 := not_le.1 h
      exact hqN _ (by rw [le_max_iff] at hle; rcases hle with h' | h'
                      · exact absurd h' (not_le.2 hlt)
                      · exact h') ⟨(transition_spec hdom).1.1, trivial⟩
  refine ⟨fun Q hQ => ?_, fun Q hQ => ?_⟩
  · obtain ⟨Q₁, hQ₁, N₁, hN₁, hmid, hN₁p⟩ := setup Q hQ
    set Q₂ := {x : X | ∀ p ∈ C ×ˢ (univ : Set (Ico (0 : ℝ) 1)), HC p = x →
      (∀ s ≤ p.2, HC (p.1, s) ∈ Q ∩ Q₁) ∧ p.1 ∈ N₁}
    have hQ₂ : Q₂ ∈ 𝓝 (b : X) := ((tC.1 (Q ∩ Q₁) (inter_mem hQ hQ₁)).and
      (d.hC.eventually_fst tC hN₁)).mono fun x hx p hp hpx => ⟨hx.1 p hp hpx, hx.2 p hp hpx⟩
    have key : ∀ y ∈ N₁, ∀ e : Ico (0 : ℝ) 1, (∀ s ≤ e, HC (y, s) ∈ Q ∩ Q₁) →
        ∀ s : Ico (0 : ℝ) 1, ((y, s) ∉ spindle α → s ≤ e) →
          ((y, s) ∈ spindle α → (collapse μ (y, s)).2 ≤ e) →
          modCollar A C HA HC μ α (y, s) ∈ Q := by
      intro y hy e hseg s h1 h2
      by_cases hO : (y, s) ∈ spindle α
      · rw [d.modCollar_of_mem hO]
        by_cases hh : (y, s) ∈ halfSpindle μ
        · rw [straighten_of_mem hh]
          exact hN₁p y hy s (by have := mem_halfSpindle.1 hh; linarith [d.μ_nonneg y])
            (d.spindle_subset_A hO).1
        · rw [straighten_of_notMem hh]
          exact hmid _ (mem_spindle_of_le hO (collapse_snd_le _)) (hseg _ (h2 hO)).2
      · rw [modCollar_of_notMem hO]
        exact (hseg s (h1 hO)).1
    filter_upwards [tA.1 (Q₂ ∩ Q) (inter_mem hQ₂ hQ), hQ₂, tA.1 Q hQ]
      with x hx4 hx2 hxQ p hpZ hpx s hs
    by_cases hO : p ∈ spindle α
    · by_cases hh : p ∈ halfSpindle μ
      · have hps : (p.1, s) ∈ halfSpindle μ := mem_spindle_of_le hh hs
        have hpx' : HA p = x := by rw [← hpx, d.modCollar_eq hh]
        rw [d.modCollar_eq hps]
        exact hxQ p (d.spindle_subset_A hO) hpx' s hs
      · have hc : collapse μ p ∈ spindle α := mem_spindle_of_le hO (collapse_snd_le p)
        have hdom := d.spindle_α_subset hc
        have hq : expand μ (transition A HA HC (collapse μ p)) ∈ A ×ˢ univ :=
          ⟨(transition_spec hdom).1.1, trivial⟩
        have hpx' : HA (expand μ (transition A HA HC (collapse μ p))) = x := by
          rw [← hpx, d.modCollar_of_mem hO, straighten_of_notMem hh]
        have hFc := (hx4 _ hq hpx' _ (le_expand_snd (transition A HA HC (collapse μ p)))).1
        have hFc' : HC (collapse μ p) ∈ Q₂ := by
          rw [← (transition_spec hdom).2]
          exact hFc
        obtain ⟨hseg, hN⟩ := hFc' _ hdom.1 rfl
        exact key p.1 hN _ hseg s (fun h => absurd (mem_spindle_of_le hO hs) h)
          fun _ => collapse_snd_mono hs
    · have hpx' : HC p = x := by rw [← hpx, modCollar_of_notMem hO]
      obtain ⟨hseg, hN⟩ := hx2 p hpZ hpx'
      exact key p.1 hN p.2 hseg s (fun _ => hs) fun _ => (collapse_snd_le _).trans hs
  · obtain ⟨Q₁, hQ₁, N₁, hN₁, hmid, hN₁p⟩ := setup Q hQ
    have e1 : ∀ᶠ p in 𝓝[C ×ˢ univ] (b, zeroJ), HC p ∈ Q ∩ Q₁ := tC.2 (inter_mem hQ hQ₁)
    have e2 : ∀ᶠ p in 𝓝[C ×ˢ univ] (b, zeroJ), HC (collapse μ p) ∈ Q ∩ Q₁ :=
      (tendsto_of_snd_le (f := collapse μ) (S := C ×ˢ univ) (T := C ×ˢ univ)
        (fun p hp => ⟨hp.1, trivial⟩) (fun _ _ => rfl) (fun p _ => collapse_snd_le p) b).eventually
        e1
    have e3 : ∀ᶠ p in 𝓝 (b, zeroJ), p.1 ∈ N₁ :=
      (continuous_fst.tendsto (b, zeroJ)).eventually hN₁
    show modCollar A C HA HC μ α ⁻¹' Q ∈ 𝓝[C ×ˢ univ] (b, zeroJ)
    filter_upwards [e1, e2, nhdsWithin_le_nhds e3] with p h1 h2 h3
    rw [mem_preimage]
    by_cases hO : p ∈ spindle α
    · rw [d.modCollar_of_mem hO]
      by_cases hh : p ∈ halfSpindle μ
      · rw [straighten_of_mem hh]
        exact hN₁p p.1 h3 p.2 (by have := mem_halfSpindle.1 hh; linarith [d.μ_nonneg p.1])
          (d.spindle_subset_A hO).1
      · rw [straighten_of_notMem hh]
        exact hmid _ (mem_spindle_of_le hO (collapse_snd_le p)) h2.2
    · rw [modCollar_of_notMem hO]
      exact h1.1

end ModData

/-- **Existence of the spindles** for the modification, for a cozero set `M = {ρ > 0}` with
`M ⊆ A ∩ C` whose closure meets `A` and `C` in the same points. -/
theorem exists_modData [NormalSpace B] [ParacompactSpace B] (hA : IsCollarOn A HA)
    (hC : IsCollarOn C HC) {ρ : B → ℝ} (hρ : Continuous ρ) (hρAC : ∀ y, 0 < ρ y → y ∈ A ∩ C)
    (hcl : ∀ y ∈ closure {y | 0 < ρ y}, (y ∈ A ↔ y ∈ C)) :
    ∃ μ α : B → ℝ, ModData A C HA HC μ α ∧ ∀ y, 0 < μ y ↔ 0 < ρ y := by
  have hzero : ∀ y, 0 < ρ y → (y, zeroJ) ∈ transitionDom A C HA HC ∧
      transition A HA HC (y, zeroJ) = (y, zeroJ) := fun y hy =>
    transition_zero hA (hρAC y hy).1 (hρAC y hy).2 (hC.apply_zero y (hρAC y hy).2)
  obtain ⟨α₀, hα₀c, hα₀0, -, hα₀ρ, hα₀sub⟩ :=
    exists_spindle_subset hρ (isOpen_transitionDom hA hC) fun y hy => (hzero y hy).1
  set α : B → ℝ := fun y => α₀ y / 2
  have hαρ : ∀ y, 0 < α y ↔ 0 < ρ y := fun y => by
    rw [← hα₀ρ y]; constructor <;> intro h <;> simp only [α] at * <;> linarith
  have hαset : {y | 0 < α y} = {y | 0 < ρ y} := by ext y; exact hαρ y
  have hαsub : spindle α ⊆ transitionDom A C HA HC :=
    (spindle_mono fun y => by simp only [α]; linarith [hα₀0 y]).trans hα₀sub
  have hαc : Continuous α := hα₀c.div_const 2
  have hO : IsOpen (spindle α) := isOpen_spindle hαc
  -- the image `F(S_α)` is open
  have hFO : transition A HA HC '' spindle α =
      (A ×ˢ univ) ∩ HA ⁻¹' (HC '' spindle α) := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨(transition_spec (hαsub hp)).1, ?_⟩
      rw [mem_preimage, (transition_spec (hαsub hp)).2]
      exact mem_image_of_mem HC hp
    · rintro ⟨hq, p, hp, hpq⟩
      exact ⟨p, hp, transition_eq hA (hαsub hp) hq hpq.symm⟩
  have hFOo : IsOpen (transition A HA HC '' spindle α) := by
    rw [hFO]
    exact hA.continuousOn.isOpen_inter_preimage hA.isOpen_prod
      (hC.isOpen_image _ (fun p hp => (hαsub hp).1) hO)
  obtain ⟨μ, hμc, hμ0, hμ1, hμρ, hμsub⟩ := exists_spindle_subset hρ (hO.inter hFOo)
    fun y hy => ⟨show 0 < α y from (hαρ y).2 hy, (hzero y hy).2 ▸
      mem_image_of_mem _ (show (y, zeroJ) ∈ spindle α from (hαρ y).2 hy)⟩
  have hμset : {y | 0 < μ y} = {y | 0 < ρ y} := by ext y; exact hμρ y
  refine ⟨μ, α, ⟨hA, hC, hμc, hμ0, hμ1, hαc, hαsub, fun p hp => ?_, hμsub,
    fun y hy => hρAC y ((hαρ y).1 hy), fun y hy hyA => ?_, fun y hy hyC => ?_⟩, hμρ⟩
  · obtain ⟨hpcl, hpC⟩ := hp
    have hle : (p.2 : ℝ) ≤ α p.1 := closure_spindle_subset hαc hpcl
    rcases (show 0 ≤ α p.1 by simp only [α]; linarith [hα₀0 p.1]).lt_or_eq with h | h
    · refine hα₀sub (show (p.2 : ℝ) < α₀ p.1 from ?_)
      simp only [α] at h hle
      linarith
    · have hp2 : p = (p.1, zeroJ) := Prod.ext rfl (Subtype.ext (le_antisymm
        (by rw [← h] at hle; exact hle) p.2.2.1))
      have hp1 : p.1 ∈ closure {y | 0 < ρ y} := by
        rw [← hαset]; exact fst_mem_closure_of_mem_closure_spindle hpcl
      have hpA := (hcl _ hp1).2 hpC.1
      rw [hp2]
      exact (transition_zero hA hpA hpC.1 (hC.apply_zero _ hpC.1)).1
  · rw [hμset] at hy; exact (hcl y hy).1 hyA
  · rw [hμset] at hy; exact (hcl y hy).2 hyC

end Modify

end Collaring

end TopComb
