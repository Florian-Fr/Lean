module

public import TopComb.MW.LML.FixedSplitModel

@[expose] public section

/-! # Gluing two parametrized meridians across one dividing face -/

noncomputable section
open Set Metric TauCeti

namespace TopComb.MW.LinearFrame.LML

variable {q n : ℕ} {r : ℝ}
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : Set E} {B' : Set F}
  {f : (Fin 1 → ℝ) × (Fin q → ℝ) → E} {f' : (Fin 1 → ℝ) × (Fin q → ℝ) → F}

namespace DividedRibbon

omit [FiniteDimensional ℝ E] in
theorem half_sub (L : DividedRibbon n q r B f) (b : Bool) : L.half b ⊆ B := by
  apply Subset.trans _ L.cover.le
  cases b
  · exact subset_union_left
  · exact subset_union_right

/-- Compatible half-ball equivalences give one equivalence prescribing both full meridians. -/
theorem exists_ribbonEquiv (L : DividedRibbon n q r B f) (R : DividedRibbon n q r B' f')
    (ρ : PLEquiv (L.half false ∩ L.half true) (R.half false ∩ R.half true))
    (h : ∀ b, ∃ G : PLEquiv (L.half b) (R.half b),
      (∀ x (h₀ : x ∈ L.half false ∩ L.half true) (hx : x ∈ L.half b),
        (G.toHomeomorph ⟨x,hx⟩ : F) = ρ.toHomeomorph ⟨x,h₀⟩) ∧
      ∀ y : Cube q, (G.toHomeomorph ⟨(L.param b).toHomeomorph y,
        (L.proper b).1.2.2 ((L.param b).toHomeomorph y).2⟩ : F) = (R.param b).toHomeomorph y) :
    ∃ G : PLEquiv B B', ∀ b (y : Cube q),
      (G.toHomeomorph ⟨(L.param b).toHomeomorph y,
        L.half_sub b ((L.proper b).1.2.2 ((L.param b).toHomeomorph y).2)⟩ : F) =
          (R.param b).toHomeomorph y := by
  choose H hf hd using h
  obtain ⟨G,h₀,h₁⟩ := PLEquiv.exists_union (L.proper false).1.1.isCompactPolyhedron'
    (L.proper true).1.1.isCompactPolyhedron' (H false) (H true)
    (fun x hx hy => (hf false x ⟨hx,hy⟩ hx).trans (hf true x ⟨hx,hy⟩ hy).symm) (by
      intro y hy
      let x := ρ.toHomeomorph.symm ⟨y,hy⟩
      have e : (ρ.toHomeomorph x : F) = y := congrArg Subtype.val (ρ.toHomeomorph.apply_symm_apply _)
      exact ⟨x,x.2.1,x.2.2,(hf false x x.2 x.2.1).trans e |>.symm⟩)
  refine ⟨G.cast L.cover R.cover,fun b y => ?_⟩
  rw [PLEquiv.cast_apply]
  cases b
  · exact (h₀ _ ((L.proper false).1.2.2 ((L.param false).toHomeomorph y).2)).trans (hd false y)
  · exact (h₁ _ ((L.proper true).1.2.2 ((L.param true).toHomeomorph y).2)).trans (hd true y)

end DividedRibbon

variable {d ni nr : ℕ} {D : SurgeryData d ni nr 0}
  {A : (Fin 1 → ℝ) × ℝ → Fin nr → ℝ} {T : ParametrizedTube D A}

/-- Restrict a glued half-ball chart through the common collar. The resulting
fixed chart takes its original values on every point of both prescribed disks. -/
theorem CollaredTube.fixedChart_of_division (C : CollaredTube T)
    (L : DividedRibbon nr D.q' C.radius (ribbonBox 0 D.q' D.β C.radius) (ribbonInclusion 0 D.q' D.β))
    (R : DividedRibbon nr D.q' C.radius C.ballSet C.wide)
    (ρ : PLEquiv (L.half false ∩ L.half true) (R.half false ∩ R.half true))
    (h : ∀ b, ∃ G : PLEquiv (L.half b) (R.half b),
      (∀ x (h₀ : x ∈ L.half false ∩ L.half true) (hx : x ∈ L.half b),
        (G.toHomeomorph ⟨x,hx⟩ : Fin nr → ℝ) = ρ.toHomeomorph ⟨x,h₀⟩) ∧
      ∀ y : Cube D.q', (G.toHomeomorph ⟨(L.param b).toHomeomorph y,
        (L.proper b).1.2.2 ((L.param b).toHomeomorph y).2⟩ : Fin nr → ℝ) = (R.param b).toHomeomorph y) :
    Nonempty (FixedChart T) := by
  obtain ⟨G,hm⟩ := L.exists_ribbonEquiv R ρ h
  obtain ⟨g,j,hg,_,hmap,hback,hleft,hright,he,_⟩ := UKCollar.exists_maps' G
  have hr : 0 < C.radius := by linarith [C.two_lt]
  have hi : InjOn g (ribbonBox 0 D.q' D.β C.radius) :=
    (show LeftInvOn j g _ from fun x hx => hleft x hx).injOn
  have him : g '' ribbonBox 0 D.q' D.β C.radius = C.ballSet :=
    Subset.antisymm hmap.image_subset fun z hz => ⟨j z,hback hz,hright z hz⟩
  apply C.exists_fixedChart_of_box g (hg.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional
    (isCell_ribbonBox _ _ _ _).2) hi him
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  let b := ZeroSphere.side x
  have hp : ZeroSphere.pole b = x := ZeroSphere.pole_side hx
  let v := C.radius⁻¹ • y
  have hv : v ∈ Cube D.q' := by
    apply mem_closedBall_zero_iff.2
    change ‖C.radius⁻¹ • y‖ ≤ 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 hr),inv_mul_le_iff₀ hr]
    simpa using mem_closedBall_zero_iff.1 hy
  have hsc : C.radius • v = y := smul_inv_smul₀ hr.ne' _
  let u := (L.param b).toHomeomorph ⟨v,hv⟩
  have hu : u.val = (x,y,0) := by
    rw [show u.val = _ from L.param_eq b ⟨v,hv⟩]
    change (ZeroSphere.pole b,C.radius • v,(0 : Fin D.β → ℝ)) = (x,y,0)
    rw [hp,hsc]
  rw [← hu,he _ (L.half_sub b ((L.proper b).1.2.2 u.2)),hm b ⟨v,hv⟩,R.param_eq,hp]
  change C.wide (x,C.radius • v) = C.wide (x,y)
  rw [hsc]

end TopComb.MW.LinearFrame.LML
