module

public import TopComb.MW.LinearFrame.Bridge.Swap
public import TopComb.PLMfd.PLEquiv
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
public import TauCeti.Topology.PL.Compact
public import TopComb.PLMfd.RelApprox

@[expose] public section

/-!
# The new sheet after the swap (the surgery-step bridge)

The push lemma: `σᵢ* = (σᵢ − Θ(P₀′)) ∪ Θ(P*)`. As a map on the cube,

`fᵢ* x = Θ (φ (Θ⁻¹ (fᵢ x)))` if `fᵢ x ∈ Θ(int V₀′)`, and `fᵢ x` otherwise,

where `φ : P₀′ ≅ P*` is the model swap (`SwapStmt`), the identity off `cup × E`. Since
`cup × E ⊆ int V₀′` and `Θ(int V₀′)` is open (invariance of domain, TauCeti), both formulas agree
on the open set where `fᵢ` misses `Θ(cup × E)`, so `fᵢ*` is PL by locality.

This file: the model box is a compact polyhedron with `cup × E` in its interior; `Θ(int V₀′)` is
open.
-/

noncomputable section

open Set Metric Module TauCeti Topology

namespace TopComb.MW.LinearFrame

open Model

variable {k q ca β : ℕ}

/-- The finrank of the model space. -/
theorem finrank_pt : finrank ℝ (Pt k q ca β) = 1 + (k + 1) + q + ca + β := by
  simp [Pt, add_assoc]

/-- `cup × E` lies in the interior of the truncated model box. -/
theorem cupE_subset_interior_modelBox :
    cupE k q ca β (-1 / 4) ⊆ interior (modelBox k q ca β) := by
  intro z hz
  obtain ⟨hb, hw, hcup⟩ := hz
  have hx : ‖z.x‖ ≤ 1 := by rcases hcup with h | h <;> [exact h.1.le; exact h.1]
  have hs : -1 / 4 ≤ z.s ∧ z.s ≤ 2 := by
    rcases hcup with h | h
    · exact ⟨h.2.1, h.2.2⟩
    · exact ⟨by rw [h.2]; norm_num, h.2.le⟩
  have hy : ‖z.y‖ ≤ 1 := (le_max_left _ _).trans hw
  have ha : ‖z.a‖ ≤ 1 := (le_max_right _ _).trans hw
  -- an open neighbourhood inside the box
  set O : Set (Pt k q ca β) := {p | -1 / 2 < p.s ∧ p.s < 4 ∧ ‖p.x‖ < 2 ∧ ‖p.y‖ < 2 ∧ ‖p.a‖ < 2 ∧
    ‖p.b‖ < 1}
  have hO : IsOpen O := by
    have c1 : Continuous fun p : Pt k q ca β => p.s := by unfold Pt.s; fun_prop
    have c2 : Continuous fun p : Pt k q ca β => ‖p.x‖ := by unfold Pt.x; fun_prop
    have c3 : Continuous fun p : Pt k q ca β => ‖p.y‖ := by unfold Pt.y; fun_prop
    have c4 : Continuous fun p : Pt k q ca β => ‖p.a‖ := by unfold Pt.a; fun_prop
    have c5 : Continuous fun p : Pt k q ca β => ‖p.b‖ := by unfold Pt.b; fun_prop
    exact (isOpen_lt continuous_const c1).inter ((isOpen_lt c1 continuous_const).inter
      ((isOpen_lt c2 continuous_const).inter ((isOpen_lt c3 continuous_const).inter
      ((isOpen_lt c4 continuous_const).inter (isOpen_lt c5 continuous_const)))))
  have hOV : O ⊆ modelBox k q ca β := fun p hp =>
    ⟨hp.1.le, hp.2.1.le, hp.2.2.1.le, hp.2.2.2.1.le, hp.2.2.2.2.1.le, hp.2.2.2.2.2.le⟩
  refine interior_maximal hOV hO ⟨by linarith [hs.1], by linarith [hs.2], by linarith, by linarith,
    by linarith, by rw [hb, norm_zero]; norm_num⟩

theorem isConvexPolyhedron_closedBall_zero {n : ℕ} (r : ℝ) :
    IsConvexPolyhedron (closedBall (0 : Fin n → ℝ) r) := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [closedBall_eq_empty.2 hr]
    have := isConvexPolyhedron_setOf_le (E := Fin n → ℝ) (ContinuousAffineMap.const ℝ _ 1)
    convert this using 1
    ext x; simp
  · have : closedBall (0 : Fin n → ℝ) r = coordBox (fun _ => -r) (fun _ => r) := by
      ext x
      simp [coordBox, pi_norm_le_iff_of_nonneg hr, abs_le]
    rw [this]
    exact isConvexPolyhedron_coordBox _ _

/-- The model box is a product of boxes. -/
theorem modelBox_eq :
    modelBox k q ca β = Icc (-1 / 2 : ℝ) 4 ×ˢ (closedBall (0 : Fin (k + 1) → ℝ) 2 ×ˢ
      (closedBall (0 : Fin q → ℝ) 2 ×ˢ (closedBall (0 : Fin ca → ℝ) 2 ×ˢ
        closedBall (0 : Fin β → ℝ) 1))) := by
  ext z
  simp only [modelBox, mem_ofPred_eq, mem_prod, mem_Icc, mem_closedBall_zero_iff, Pt.s, Pt.x, Pt.y,
    Pt.a, Pt.b]
  tauto

/-- **The model box is a cell.** -/
theorem isCell_modelBox : IsConvexCell (modelBox k q ca β) := by
  refine ⟨?_, ?_⟩
  · rw [modelBox_eq]
    have h1 : IsConvexPolyhedron (Icc (-1 / 2 : ℝ) 4) := by
      have := (isConvexPolyhedron_setOf_le (E := ℝ)
        (ContinuousAffineMap.const ℝ ℝ (-1 / 2) - (ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap)).inter
        (isConvexPolyhedron_setOf_le (E := ℝ)
        ((ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap - ContinuousAffineMap.const ℝ ℝ 4))
      convert this using 1
      ext t; simp
    have hprod : ∀ {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
        [NormedSpace ℝ B] {S : Set A} {T : Set B}, IsConvexPolyhedron S → IsConvexPolyhedron T →
        IsConvexPolyhedron (S ×ˢ T) := by
      intro A B _ _ _ _ S T hS hT
      have h1 := hS.preimage (ContinuousLinearMap.fst ℝ A B).toContinuousAffineMap
      have h2 := hT.preimage (ContinuousLinearMap.snd ℝ A B).toContinuousAffineMap
      convert h1.inter h2 using 1
      ext p; simp [mem_prod]
    exact hprod h1 (hprod (isConvexPolyhedron_closedBall_zero 2) (hprod
      (isConvexPolyhedron_closedBall_zero 2) (hprod (isConvexPolyhedron_closedBall_zero 2)
      (isConvexPolyhedron_closedBall_zero 1))))
  · rw [modelBox_eq]
    exact isCompact_Icc.prod ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))))

/-! ### The chart: inverse and open image -/

section Chart

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {Θ : Pt k q ca β → G}

/-- **The PL inverse of the chart** on its image. -/
theorem exists_plInverse (hΘ : TauCeti.IsPiecewiseAffineOn Θ (modelBox k q ca β))
    (hΘi : InjOn Θ (modelBox k q ca β)) :
    ∃ g : G → Pt k q ca β, TauCeti.IsPLOn g (Θ '' modelBox k q ca β) ∧
      ∀ z ∈ modelBox k q ca β, g (Θ z) = z := by
  set e := PLEquiv.ofInjOn' isCell_modelBox.isCompactPolyhedron hΘ.isPLOn hΘi rfl
  obtain ⟨g, hg, hge⟩ := e.exists_isPLOn_invFun
  refine ⟨g, hg, fun z hz => ?_⟩
  have h1 : (e.toHomeomorph ⟨z, hz⟩ : G) = Θ z := PLEquiv.ofInjOn'_apply _ _ _ _ _
  have h2 := hge ⟨Θ z, mem_image_of_mem _ hz⟩
  have h3 : (⟨Θ z, mem_image_of_mem _ hz⟩ : Θ '' modelBox k q ca β) = e.toHomeomorph ⟨z, hz⟩ :=
    Subtype.ext h1.symm
  rw [h2, h3]
  exact congrArg Subtype.val (e.left_inv ⟨z, hz⟩)

/-- **`Θ(int V₀′)` is open** (invariance of domain). -/
theorem isOpen_image_interior (hΘ : TauCeti.IsPiecewiseAffineOn Θ (modelBox k q ca β))
    (hΘi : InjOn Θ (modelBox k q ca β))
    (hdim : finrank ℝ (Pt k q ca β) = finrank ℝ G) :
    IsOpen (Θ '' interior (modelBox k q ca β)) :=
  IsOpen.image_of_continuousOn_of_injOn (E := Pt k q ca β) (F := G) isOpen_interior
    (hΘ.continuousOn.mono interior_subset) (hΘi.mono interior_subset) hdim

end Chart

/-- **PL by locality**: if around every point of `s` there is an open set on which `F` agrees with
a map PL on `s ∩ U`, then `F` is PL on `s`. -/
theorem isPLOn_of_local {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E} {F₀ : E → F}
    (h : ∀ x ∈ s, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ∃ h : E → F, TauCeti.IsPLOn h (s ∩ U) ∧
      EqOn F₀ h (s ∩ U)) : TauCeti.IsPLOn F₀ s := by
  refine TauCeti.isPLOn_iff.2 fun x hx => ?_
  obtain ⟨U, hU, hxU, h, hh, hEq⟩ := h x hx
  obtain ⟨W, hW, hWpa⟩ := TauCeti.isPLOn_iff.1 hh x ⟨hx, hxU⟩
  have hsU : 𝓝[s ∩ U] x = 𝓝[s] x := nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds
    (hU.mem_nhds hxU))
  refine ⟨W ∩ (s ∩ U), Filter.inter_mem (hsU ▸ hW) (hsU ▸ self_mem_nhdsWithin), ?_⟩
  exact (hWpa.mono inter_subset_left).congr fun y hy => hEq hy.2

theorem isClosed_cupE : IsClosed (cupE k q ca β (-1 / 4)) := by
  have c1 : Continuous fun p : Pt k q ca β => p.s := by unfold Pt.s; fun_prop
  have c2 : Continuous fun p : Pt k q ca β => ‖p.x‖ := by unfold Pt.x; fun_prop
  have cb : Continuous fun p : Pt k q ca β => p.b := by unfold Pt.b; fun_prop
  have cw : Continuous fun p : Pt k q ca β => p.w := by
    unfold Pt.w Pt.y Pt.a; fun_prop
  exact (isClosed_eq cb continuous_const).inter ((isClosed_le cw continuous_const).inter
    (((isClosed_eq c2 continuous_const).inter ((isClosed_le continuous_const c1).inter
      (isClosed_le c1 continuous_const))).union
      ((isClosed_le c2 continuous_const).inter (isClosed_eq c1 continuous_const))))

theorem isCompact_cupE : IsCompact (cupE k q ca β (-1 / 4)) :=
  isCell_modelBox.2.of_isClosed_subset isClosed_cupE
    (cupE_subset_interior_modelBox.trans interior_subset)

/-! ### The new sheet -/

section NewSheet

variable {n : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

open Classical in
/-- **The new sheet** `fᵢ* = Θ ∘ φ ∘ Θ⁻¹ ∘ fᵢ` over `Θ(int V₀′)`, `fᵢ` elsewhere. -/
def newSheet (f : (Fin n → ℝ) → G) (Θ : Pt k q ca β → G) (g : G → Pt k q ca β)
    (φ : Pt k q ca β → Pt k q ca β) (x : Fin n → ℝ) : G :=
  if f x ∈ Θ '' interior (modelBox k q ca β) then Θ (φ (g (f x))) else f x

variable {f : (Fin n → ℝ) → G} {Θ : Pt k q ca β → G} {g : G → Pt k q ca β}
  {φ : Pt k q ca β → Pt k q ca β}

omit [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] in
/-- On the chart, the sheet point is `Θ` of a point of `P₀ ∩ V₀′`. -/
theorem chart_point (hgΘ : ∀ z ∈ modelBox k q ca β, g (Θ z) = z)
    (hP : ∀ z ∈ modelBox k q ca β, Θ z ∈ f '' Cube n ↔ z ∈ P0 k q ca β)
    {x : Fin n → ℝ} (hx : x ∈ Cube n) (hfx : f x ∈ Θ '' interior (modelBox k q ca β)) :
    g (f x) ∈ P0 k q ca β ∩ interior (modelBox k q ca β) ∧ Θ (g (f x)) = f x := by
  obtain ⟨z, hz, hzx⟩ := hfx
  have hzV := interior_subset hz
  rw [← hzx, hgΘ z hzV]
  exact ⟨⟨(hP z hzV).1 ⟨x, hx, hzx.symm⟩, hz⟩, rfl⟩

omit [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] in
/-- Off `Θ(cup × E)`, the sheet is unchanged. -/
theorem newSheet_eq (hgΘ : ∀ z ∈ modelBox k q ca β, g (Θ z) = z)
    (hP : ∀ z ∈ modelBox k q ca β, Θ z ∈ f '' Cube n ↔ z ∈ P0 k q ca β)
    (hφid : ∀ z ∈ P0 k q ca β ∩ modelBox k q ca β, z ∉ cupE k q ca β (-1 / 4) → φ z = z)
    {x : Fin n → ℝ} (hx : x ∈ Cube n) (hfx : f x ∉ Θ '' cupE k q ca β (-1 / 4)) :
    newSheet f Θ g φ x = f x := by
  unfold newSheet
  split_ifs with h
  · obtain ⟨⟨hP0, hint⟩, hΘg⟩ := chart_point hgΘ hP hx h
    have hnot : g (f x) ∉ cupE k q ca β (-1 / 4) := fun hc => hfx ⟨_, hc, hΘg⟩
    rw [hφid _ ⟨hP0, interior_subset hint⟩ hnot, hΘg]
  · rfl

omit [FiniteDimensional ℝ G] in
/-- **The new sheet is PL** on the cube. -/
theorem isPiecewiseAffineOn_newSheet (hf : TauCeti.IsPiecewiseAffineOn f (Cube n))
    (hΘ : TauCeti.IsPiecewiseAffineOn Θ (modelBox k q ca β))
    (hg : TauCeti.IsPLOn g (Θ '' modelBox k q ca β)) (hgΘ : ∀ z ∈ modelBox k q ca β, g (Θ z) = z)
    (hP : ∀ z ∈ modelBox k q ca β, Θ z ∈ f '' Cube n ↔ z ∈ P0 k q ca β)
    (hφ : TauCeti.IsPiecewiseAffineOn φ (P0 k q ca β ∩ modelBox k q ca β))
    (hφim : φ '' (P0 k q ca β ∩ modelBox k q ca β) ⊆ modelBox k q ca β)
    (hφid : ∀ z ∈ P0 k q ca β ∩ modelBox k q ca β, z ∉ cupE k q ca β (-1 / 4) → φ z = z)
    (hopen : IsOpen (Θ '' interior (modelBox k q ca β)))
    (hcpt : IsCompact (Θ '' cupE k q ca β (-1 / 4))) :
    TauCeti.IsPiecewiseAffineOn (newSheet f Θ g φ) (Cube n) := by
  refine TauCeti.IsPLOn.isPiecewiseAffineOn_of_isCompact ?_ (isCompact_closedBall _ _)
  refine isPLOn_of_local fun x hx => ?_
  have hfc := hf.continuousOn
  by_cases hin : f x ∈ Θ '' interior (modelBox k q ca β)
  · obtain ⟨U, hU, hUeq⟩ := continuousOn_iff'.1 hfc _ hopen
    have hxU : x ∈ U := by
      have : x ∈ f ⁻¹' (Θ '' interior (modelBox k q ca β)) ∩ Cube n := ⟨hin, hx⟩
      rw [hUeq] at this; exact this.1
    refine ⟨U, hU, hxU, fun y => Θ (φ (g (f y))), ?_, fun y hy => ?_⟩
    · have hmapf : MapsTo f (Cube n ∩ U) (Θ '' modelBox k q ca β) := fun y hy => by
        have : y ∈ f ⁻¹' (Θ '' interior (modelBox k q ca β)) ∩ Cube n := by
          rw [hUeq]; exact ⟨hy.2, hy.1⟩
        exact image_mono interior_subset this.1
      have hmapg : MapsTo (fun y => g (f y)) (Cube n ∩ U) (P0 k q ca β ∩ modelBox k q ca β) :=
        fun y hy => by
          have : y ∈ f ⁻¹' (Θ '' interior (modelBox k q ca β)) ∩ Cube n := by
            rw [hUeq]; exact ⟨hy.2, hy.1⟩
          obtain ⟨⟨h1, h2⟩, -⟩ := chart_point hgΘ hP hy.1 this.1
          exact ⟨h1, interior_subset h2⟩
      have h1 : TauCeti.IsPLOn (fun y => g (f y)) (Cube n ∩ U) :=
        hg.comp (hf.isPLOn.mono inter_subset_left) hmapf
      have h2 : TauCeti.IsPLOn (fun y => φ (g (f y))) (Cube n ∩ U) := hφ.isPLOn.comp h1 hmapg
      exact hΘ.isPLOn.comp h2 fun y hy => hφim (mem_image_of_mem _ (hmapg hy))
    · have : y ∈ f ⁻¹' (Θ '' interior (modelBox k q ca β)) ∩ Cube n := by
        rw [hUeq]; exact ⟨hy.2, hy.1⟩
      have h1 : f y ∈ Θ '' interior (modelBox k q ca β) := this.1
      simp only [newSheet, h1, ite_true]
  · have hout : f x ∉ Θ '' cupE k q ca β (-1 / 4) := fun h =>
      hin (image_mono cupE_subset_interior_modelBox h)
    obtain ⟨U, hU, hUeq⟩ := continuousOn_iff'.1 hfc _ hcpt.isClosed.isOpen_compl
    have hxU : x ∈ U := by
      have : x ∈ f ⁻¹' (Θ '' cupE k q ca β (-1 / 4))ᶜ ∩ Cube n := ⟨hout, hx⟩
      rw [hUeq] at this; exact this.1
    refine ⟨U, hU, hxU, f, hf.isPLOn.mono inter_subset_left, fun y hy => ?_⟩
    have : y ∈ f ⁻¹' (Θ '' cupE k q ca β (-1 / 4))ᶜ ∩ Cube n := by
      rw [hUeq]; exact ⟨hy.2, hy.1⟩
    exact newSheet_eq hgΘ hP hφid hy.1 this.1

end NewSheet

/-! ### Where the swap goes -/

/-- `H* = I^{k+1} × ((E × {s₀}) ∪ (∂E × [s₀, 2]))`, `s₀ = −¼`. -/
def HStar (k q ca β : ℕ) : Set (Pt k q ca β) :=
  {z | z.b = 0 ∧ ‖z.x‖ ≤ 1 ∧ z.w ≤ 1 ∧ -1 / 4 ≤ z.s ∧ z.s ≤ 2 ∧ (z.s = -1 / 4 ∨ z.w = 1)}

theorem HStar_subset_interior : HStar k q ca β ⊆ interior (modelBox k q ca β) := by
  intro z hz
  obtain ⟨hb, hx, hw, hs1, hs2, -⟩ := hz
  -- `HStar ⊆ X`, and `X`'s points are interior, as for `cup × E`
  have hcup : z ∈ cupE k q ca β (-1 / 4) ∨ z ∈ interior (modelBox k q ca β) := by
    right
    set O : Set (Pt k q ca β) := {p | -1 / 2 < p.s ∧ p.s < 4 ∧ ‖p.x‖ < 2 ∧ ‖p.y‖ < 2 ∧
      ‖p.a‖ < 2 ∧ ‖p.b‖ < 1}
    have c1 : Continuous fun p : Pt k q ca β => p.s := by unfold Pt.s; fun_prop
    have c2 : Continuous fun p : Pt k q ca β => ‖p.x‖ := by unfold Pt.x; fun_prop
    have c3 : Continuous fun p : Pt k q ca β => ‖p.y‖ := by unfold Pt.y; fun_prop
    have c4 : Continuous fun p : Pt k q ca β => ‖p.a‖ := by unfold Pt.a; fun_prop
    have c5 : Continuous fun p : Pt k q ca β => ‖p.b‖ := by unfold Pt.b; fun_prop
    have hO : IsOpen O := (isOpen_lt continuous_const c1).inter ((isOpen_lt c1 continuous_const).inter
      ((isOpen_lt c2 continuous_const).inter ((isOpen_lt c3 continuous_const).inter
      ((isOpen_lt c4 continuous_const).inter (isOpen_lt c5 continuous_const)))))
    have hOV : O ⊆ modelBox k q ca β := fun p hp =>
      ⟨hp.1.le, hp.2.1.le, hp.2.2.1.le, hp.2.2.2.1.le, hp.2.2.2.2.1.le, hp.2.2.2.2.2.le⟩
    have hy : ‖z.y‖ ≤ 1 := (le_max_left _ _).trans hw
    have ha : ‖z.a‖ ≤ 1 := (le_max_right _ _).trans hw
    exact interior_maximal hOV hO ⟨by linarith, by linarith, by linarith, by linarith,
      by linarith, by rw [hb, norm_zero]; norm_num⟩
  rcases hcup with h | h
  · exact cupE_subset_interior_modelBox h
  · exact h

/-- Inside the box, `P*` is `H*` together with the part of `P₀` off `cup × E`. -/
theorem Pstar_subset :
    Pstar k q ca β (-1 / 4) ∩ modelBox k q ca β ⊆
      HStar k q ca β ∪ ((P0 k q ca β ∩ modelBox k q ca β) \ cupE k q ca β (-1 / 4)) := by
  rintro z ⟨⟨hb, hz⟩, hV⟩
  have hs : -1 / 2 ≤ z.s := hV.1
  have hnotcup : ∀ (_ : ¬ (z.w ≤ 1 ∧ ((‖z.x‖ = 1 ∧ -1 / 4 ≤ z.s ∧ z.s ≤ 2) ∨
      (‖z.x‖ ≤ 1 ∧ z.s = 2)))), z ∉ cupE k q ca β (-1 / 4) := fun h hc => h ⟨hc.2.1, hc.2.2⟩
  rcases hz with h | h | h | h | h | h
  · exfalso; linarith [h.1]
  · obtain ⟨hx, -, hs0⟩ := h
    by_cases hw : z.w ≤ 1
    · rcases hs0.lt_or_eq with hlt | heq
      · right
        refine ⟨⟨⟨hb, Or.inr (Or.inl ⟨hx, by linarith, by linarith⟩)⟩, hV⟩, hnotcup ?_⟩
        rintro ⟨-, ⟨-, h1, -⟩ | ⟨-, h1⟩⟩ <;> linarith
      · left; exact ⟨hb, hx.le, hw, heq.ge, by linarith, Or.inl heq⟩
    · right
      exact ⟨⟨⟨hb, Or.inr (Or.inl ⟨hx, by linarith, by linarith⟩)⟩, hV⟩, hnotcup fun h => hw h.1⟩
  · obtain ⟨hx, hw, hs1, hs2⟩ := h
    rcases hw.lt_or_eq with hlt | heq
    · right
      exact ⟨⟨⟨hb, Or.inr (Or.inl ⟨hx, by linarith, hs2⟩)⟩, hV⟩,
        hnotcup fun h => absurd h.1 (not_le.2 hlt)⟩
    · left; exact ⟨hb, hx.le, heq.ge, hs1, hs2, Or.inr heq.symm⟩
  · obtain ⟨hx, hw, hs2⟩ := h
    rcases hw.lt_or_eq with hlt | heq
    · right
      exact ⟨⟨⟨hb, Or.inr (Or.inr ⟨hx, hs2⟩)⟩, hV⟩, hnotcup fun h => absurd h.1 (not_le.2 hlt)⟩
    · left; exact ⟨hb, hx, heq.ge, by rw [hs2]; norm_num, hs2.le, Or.inr heq.symm⟩
  · obtain ⟨hx, hw, hs0⟩ := h
    left; exact ⟨hb, hx, hw, hs0.ge, by rw [hs0]; norm_num, Or.inl hs0⟩
  · obtain ⟨hx, hw, hs1, hs2⟩ := h
    left; exact ⟨hb, hx, hw.le, hs1, hs2, Or.inr hw⟩

/-- **The swap sends `cup × E` into `H*`.** -/
theorem swap_mem_HStar {φ : Pt k q ca β → Pt k q ca β}
    (hφi : InjOn φ (P0 k q ca β ∩ modelBox k q ca β))
    (hφim : φ '' (P0 k q ca β ∩ modelBox k q ca β) = Pstar k q ca β (-1 / 4) ∩ modelBox k q ca β)
    (hφid : ∀ z ∈ P0 k q ca β ∩ modelBox k q ca β, z ∉ cupE k q ca β (-1 / 4) → φ z = z)
    {z : Pt k q ca β} (hz : z ∈ P0 k q ca β ∩ modelBox k q ca β)
    (hzc : z ∈ cupE k q ca β (-1 / 4)) : φ z ∈ HStar k q ca β := by
  rcases Pstar_subset (hφim ▸ mem_image_of_mem φ hz) with h | ⟨h1, h2⟩
  · exact h
  · exfalso
    have hfix : φ (φ z) = φ z := hφid _ h1 h2
    have : φ z = z := hφi h1 hz hfix
    exact h2 (by rw [this]; exact hzc)

/-! ### Injectivity and properness of the new sheet -/

section NewSheetProps

variable {n : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : (Fin n → ℝ) → G} {Θ : Pt k q ca β → G} {g : G → Pt k q ca β}
  {φ : Pt k q ca β → Pt k q ca β}

omit [NormedAddCommGroup G] [NormedSpace ℝ G] in
/-- The swapped point stays in the open box. -/
theorem swap_mem_interior
    (hφi : InjOn φ (P0 k q ca β ∩ modelBox k q ca β))
    (hφim : φ '' (P0 k q ca β ∩ modelBox k q ca β) = Pstar k q ca β (-1 / 4) ∩ modelBox k q ca β)
    (hφid : ∀ z ∈ P0 k q ca β ∩ modelBox k q ca β, z ∉ cupE k q ca β (-1 / 4) → φ z = z)
    {z : Pt k q ca β} (hz : z ∈ P0 k q ca β ∩ interior (modelBox k q ca β)) :
    φ z ∈ interior (modelBox k q ca β) := by
  have hzV : z ∈ P0 k q ca β ∩ modelBox k q ca β := ⟨hz.1, interior_subset hz.2⟩
  by_cases hc : z ∈ cupE k q ca β (-1 / 4)
  · exact HStar_subset_interior (swap_mem_HStar hφi hφim hφid hzV hc)
  · rw [hφid z hzV hc]; exact hz.2

omit [NormedAddCommGroup G] [NormedSpace ℝ G] in
/-- **The new sheet is injective.** -/
theorem injOn_newSheet (hfi : InjOn f (Cube n)) (hΘi : InjOn Θ (modelBox k q ca β))
    (hgΘ : ∀ z ∈ modelBox k q ca β, g (Θ z) = z)
    (hP : ∀ z ∈ modelBox k q ca β, Θ z ∈ f '' Cube n ↔ z ∈ P0 k q ca β)
    (hφi : InjOn φ (P0 k q ca β ∩ modelBox k q ca β))
    (hφim : φ '' (P0 k q ca β ∩ modelBox k q ca β) = Pstar k q ca β (-1 / 4) ∩ modelBox k q ca β)
    (hφid : ∀ z ∈ P0 k q ca β ∩ modelBox k q ca β, z ∉ cupE k q ca β (-1 / 4) → φ z = z) :
    InjOn (newSheet f Θ g φ) (Cube n) := by
  classical
  intro x hx x' hx' h
  have hmapV : ∀ z ∈ P0 k q ca β ∩ modelBox k q ca β, φ z ∈ modelBox k q ca β := fun z hz =>
    (hφim ▸ mem_image_of_mem φ hz).2
  -- in the chart, the value is `Θ` of an interior point
  have hval : ∀ y ∈ Cube n, f y ∈ Θ '' interior (modelBox k q ca β) →
      newSheet f Θ g φ y = Θ (φ (g (f y))) ∧ φ (g (f y)) ∈ interior (modelBox k q ca β) ∧
        g (f y) ∈ P0 k q ca β ∩ modelBox k q ca β := fun y hy hA => by
    obtain ⟨⟨h1, h2⟩, -⟩ := chart_point hgΘ hP hy hA
    refine ⟨by simp only [newSheet, hA, ite_true], swap_mem_interior hφi hφim hφid ⟨h1, h2⟩,
      ⟨h1, interior_subset h2⟩⟩
  have hoff : ∀ y, f y ∉ Θ '' interior (modelBox k q ca β) → newSheet f Θ g φ y = f y :=
    fun y hA => by simp only [newSheet, hA, ite_false]
  by_cases hA : f x ∈ Θ '' interior (modelBox k q ca β) <;>
    by_cases hA' : f x' ∈ Θ '' interior (modelBox k q ca β)
  · obtain ⟨e1, i1, m1⟩ := hval x hx hA
    obtain ⟨e2, i2, m2⟩ := hval x' hx' hA'
    rw [e1, e2] at h
    have h3 := hΘi (hmapV _ m1) (hmapV _ m2) h
    have h4 := hφi m1 m2 h3
    have h5 := (chart_point hgΘ hP hx hA).2
    have h6 := (chart_point hgΘ hP hx' hA').2
    refine hfi hx hx' ?_
    rw [← h5, ← h6, h4]
  · exfalso
    obtain ⟨e1, i1, -⟩ := hval x hx hA
    rw [e1, hoff x' hA'] at h
    exact hA' ⟨_, i1, h⟩
  · exfalso
    obtain ⟨e2, i2, -⟩ := hval x' hx' hA'
    rw [e2, hoff x hA] at h
    exact hA ⟨_, i2, h.symm⟩
  · rw [hoff x hA, hoff x' hA'] at h
    exact hfi hx hx' h

omit [NormedSpace ℝ G] in
/-- **The new sheet is proper** (the chart lies in the open ball). -/
theorem newSheet_proper (hfm : MapsTo f (Cube n) (closedBall 0 1))
    (hfp : ∀ x ∈ Cube n, f x ∈ sphere 0 1 ↔ x ∈ CubeBd n)
    (hΘb : Θ '' modelBox k q ca β ⊆ ball 0 1) (hgΘ : ∀ z ∈ modelBox k q ca β, g (Θ z) = z)
    (hP : ∀ z ∈ modelBox k q ca β, Θ z ∈ f '' Cube n ↔ z ∈ P0 k q ca β)
    (hφi : InjOn φ (P0 k q ca β ∩ modelBox k q ca β))
    (hφim : φ '' (P0 k q ca β ∩ modelBox k q ca β) = Pstar k q ca β (-1 / 4) ∩ modelBox k q ca β)
    (hφid : ∀ z ∈ P0 k q ca β ∩ modelBox k q ca β, z ∉ cupE k q ca β (-1 / 4) → φ z = z) :
    MapsTo (newSheet f Θ g φ) (Cube n) (closedBall 0 1) ∧
      ∀ x ∈ Cube n, newSheet f Θ g φ x ∈ sphere 0 1 ↔ x ∈ CubeBd n := by
  classical
  have hin : ∀ x ∈ Cube n, f x ∈ Θ '' interior (modelBox k q ca β) →
      newSheet f Θ g φ x ∈ ball (0 : G) 1 := fun x hx hA => by
    obtain ⟨⟨h1, h2⟩, -⟩ := chart_point hgΘ hP hx hA
    have := swap_mem_interior hφi hφim hφid ⟨h1, h2⟩
    simp only [newSheet, hA, ite_true]
    exact hΘb (mem_image_of_mem _ (interior_subset this))
  have hoff : ∀ y, f y ∉ Θ '' interior (modelBox k q ca β) → newSheet f Θ g φ y = f y :=
    fun y hA => by simp only [newSheet, hA, ite_false]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · by_cases hA : f x ∈ Θ '' interior (modelBox k q ca β)
    · exact ball_subset_closedBall (hin x hx hA)
    · rw [hoff x hA]; exact hfm hx
  · by_cases hA : f x ∈ Θ '' interior (modelBox k q ca β)
    · have hb := hin x hx hA
      have hfb : f x ∈ ball (0 : G) 1 := hΘb (image_mono interior_subset hA)
      constructor
      · intro hs
        exact absurd (mem_sphere_zero_iff_norm.1 hs) (ne_of_lt (mem_ball_zero_iff.1 hb))
      · intro hbd
        have := (hfp x hx).2 hbd
        exact absurd (mem_sphere_zero_iff_norm.1 this) (ne_of_lt (mem_ball_zero_iff.1 hfb))
    · rw [hoff x hA]; exact hfp x hx

end NewSheetProps

/-! ### The image of the new sheet -/

section Image

variable {n : ℕ} {G : Type*} {f : (Fin n → ℝ) → G} {Θ : Pt k q ca β → G} {g : G → Pt k q ca β}
  {φ : Pt k q ca β → Pt k q ca β}

/-- `P₀ ∩ V₀′` off `cup × E` is part of `P*`. -/
theorem mem_Pstar_of_not_cupE
    (hφim : φ '' (P0 k q ca β ∩ modelBox k q ca β) = Pstar k q ca β (-1 / 4) ∩ modelBox k q ca β)
    (hφid : ∀ z ∈ P0 k q ca β ∩ modelBox k q ca β, z ∉ cupE k q ca β (-1 / 4) → φ z = z)
    {z : Pt k q ca β} (hz : z ∈ P0 k q ca β ∩ modelBox k q ca β)
    (hc : z ∉ cupE k q ca β (-1 / 4)) : z ∈ Pstar k q ca β (-1 / 4) ∩ modelBox k q ca β := by
  rw [← hφim, ← hφid z hz hc]; exact mem_image_of_mem φ hz

/-- **The image of the new sheet**: `Θ(P* ∩ V₀′)` together with the old sheet off `Θ(V₀′)`. -/
theorem image_newSheet (hΘi : InjOn Θ (modelBox k q ca β))
    (hgΘ : ∀ z ∈ modelBox k q ca β, g (Θ z) = z)
    (hP : ∀ z ∈ modelBox k q ca β, Θ z ∈ f '' Cube n ↔ z ∈ P0 k q ca β)
    (hφim : φ '' (P0 k q ca β ∩ modelBox k q ca β) = Pstar k q ca β (-1 / 4) ∩ modelBox k q ca β)
    (hφid : ∀ z ∈ P0 k q ca β ∩ modelBox k q ca β, z ∉ cupE k q ca β (-1 / 4) → φ z = z) :
    newSheet f Θ g φ '' Cube n =
      Θ '' (Pstar k q ca β (-1 / 4) ∩ modelBox k q ca β) ∪
        (f '' Cube n \ Θ '' modelBox k q ca β) := by
  classical
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_cases hA : f x ∈ Θ '' interior (modelBox k q ca β)
    · obtain ⟨⟨h1, h2⟩, -⟩ := chart_point hgΘ hP hx hA
      left
      simp only [newSheet, hA, ite_true]
      exact mem_image_of_mem Θ (hφim ▸ mem_image_of_mem φ ⟨h1, interior_subset h2⟩)
    · simp only [newSheet, hA, ite_false]
      by_cases hB : f x ∈ Θ '' modelBox k q ca β
      · left
        obtain ⟨z, hzV, hzx⟩ := hB
        have hzP : z ∈ P0 k q ca β := (hP z hzV).1 ⟨x, hx, hzx.symm⟩
        have hzc : z ∉ cupE k q ca β (-1 / 4) := fun hc =>
          hA ⟨z, cupE_subset_interior_modelBox hc, hzx⟩
        exact ⟨z, mem_Pstar_of_not_cupE hφim hφid ⟨hzP, hzV⟩ hzc, hzx⟩
      · exact Or.inr ⟨⟨x, hx, rfl⟩, hB⟩
  · rintro (⟨w, hw, rfl⟩ | ⟨⟨x, hx, rfl⟩, hB⟩)
    · obtain ⟨z, hz, rfl⟩ := (hφim ▸ hw : w ∈ φ '' (P0 k q ca β ∩ modelBox k q ca β))
      obtain ⟨x, hx, hxz⟩ := (hP z hz.2).2 hz.1
      refine ⟨x, hx, ?_⟩
      by_cases hint : z ∈ interior (modelBox k q ca β)
      · have hA : f x ∈ Θ '' interior (modelBox k q ca β) := ⟨z, hint, hxz.symm⟩
        simp only [newSheet, hA, ite_true]
        rw [hxz, hgΘ z hz.2]
      · have hzc : z ∉ cupE k q ca β (-1 / 4) := fun hc =>
          hint (cupE_subset_interior_modelBox hc)
        have hA : f x ∉ Θ '' interior (modelBox k q ca β) := by
          rintro ⟨z', hz', hz'x⟩
          have : z' = z := hΘi (interior_subset hz') hz.2 (hz'x.trans hxz)
          exact hint (this ▸ hz')
        simp only [newSheet, hA, ite_false]
        rw [hφid z hz hzc, hxz]
    · have hA : f x ∉ Θ '' interior (modelBox k q ca β) := fun h =>
        hB (image_mono interior_subset h)
      exact ⟨x, hx, by simp only [newSheet, hA, ite_false]⟩

end Image

end TopComb.MW.LinearFrame
