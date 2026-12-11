module

public import TopComb.Unknot.LMLHudsonGauge
public import TopComb.PLMfd.NbhdCompareFix
public import TopComb.MW.LinearFrame.Cap.PLTools

@[expose] public section

/-!
# Straightening an angular wall near a marked zero section

Two angular functions can differ away from the zero section of a transverse
gauge. A small positive level of the maximum of the transverse gauge and the
positive angular displacement cuts the sharp angular half-space on a whole
neighborhood of the zero section. Relative neighborhood comparison keeps the
entire marked zero section pointwise and the full overlap setwise.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem exists_two_heights {P T Z : Set E} (hP : IsCompactPolyhedron P)
    (hT : IsCompactPolyhedron T) (hZ : IsCompactPolyhedron Z) (tP : T ⊆ P) (zP : Z ⊆ P)
    {h j : E → ℝ} (hp : TauCeti.IsPLOn h P) (jp : TauCeti.IsPLOn j T) (agree : EqOn j h (T ∩ Z)) :
    ∃ u, TauCeti.IsPLOn u P ∧ EqOn u j T ∧ EqOn u h Z := by
  classical
  let v := T.piecewise j h
  have vt : EqOn v j T := fun _ hx => piecewise_eq_of_mem _ _ _ hx
  have vz : EqOn v h Z := by
    intro x hx
    by_cases ht : x ∈ T
    · exact (vt ht).trans (agree ⟨ht,hx⟩)
    · exact piecewise_eq_of_notMem _ _ _ ht
  obtain ⟨u,up,uv⟩ := TopComb.MW.LML.exists_pl_extension hP (hT.union hZ) (union_subset tP zP)
    (isPLOn_union hT hZ (jp.congr vt) ((hp.mono zP).congr vz))
  exact ⟨u,up,fun _ hx => (uv (Or.inl hx)).trans (vt hx),fun _ hx => (uv (Or.inr hx)).trans (vz hx)⟩

private def angularGauge (ρ h : E → ℝ) (t : ℝ) (x : E) := max (ρ x) (max 0 (h x-t))

omit [FiniteDimensional ℝ E] in
private theorem angularGauge_pl {P : Set E} {ρ h : E → ℝ} (rp : TauCeti.IsPLOn ρ P) (hp : TauCeti.IsPLOn h P) (t : ℝ) :
    TauCeti.IsPLOn (angularGauge ρ h t) P := isPLOn_max rp (isPLOn_max (Cap.isPLOn_const 0 _)
      (Cap.isPLOn_sub hp (Cap.isPLOn_const t _)))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem angularGauge_level {ρ h : E → ℝ} (t : ℝ) {ε : ℝ} (he : 0 < ε) {x : E} (hx : ρ x < ε) :
    (angularGauge ρ h t x ≤ ε ↔ h x ≤ t+ε) ∧ (angularGauge ρ h t x < ε ↔ h x < t+ε) := by
  simp only [angularGauge,max_le_iff,max_lt_iff,and_iff_right hx.le,and_iff_right hx,and_iff_right he.le,and_iff_right he]
  constructor <;> constructor <;> intro h <;> linarith

/-- A correction of the full patch fixing its whole zero section. On a relative
neighborhood of each zero point in the overlap, it simultaneously matches the
closed angular side, the open angular side, and hence the angular wall. -/
theorem eventually_correct_angular_overlap {P T Z : Set E} (hP : IsCompactPolyhedron P)
    (hT : IsCompactPolyhedron T) (hZ : IsCompactPolyhedron Z) (tP : T ⊆ P) (zP : Z ⊆ P)
    {h j ρ : E → ℝ} (hp : TauCeti.IsPLOn h P) (jp : TauCeti.IsPLOn j T) (agree : EqOn j h (T ∩ Z))
    (rp : TauCeti.IsPLOn ρ P) (rn : ∀ x ∈ P, 0 ≤ ρ x) (rz : ∀ x ∈ P, ρ x = 0 ↔ x ∈ Z) (t : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ U : PLEquiv P P, U.MapsPair T T ∧
      (∀ x : P, x.val ∈ Z → U.toHomeomorph x = x) ∧
      ∀ x : T, x.val ∈ Z → ∀ᶠ y : T in 𝓝 x,
        (j y ≤ t+ε ↔ h (U.toHomeomorph ⟨y,tP y.2⟩) ≤ t+ε) ∧
        (j y < t+ε ↔ h (U.toHomeomorph ⟨y,tP y.2⟩) < t+ε) := by
  classical
  obtain ⟨a,ap,at',az⟩ := exists_two_heights hP hT hZ tP zP hp jp agree
  let v := angularGauge ρ a t
  let w := angularGauge ρ h t
  have nn (b : E → ℝ) (x : E) : 0 ≤ angularGauge ρ b t x := (le_max_left _ _).trans (le_max_right _ _)
  have same : EqOn v w Z := fun x hx => by simp only [v,w,angularGauge,az hx]
  have zero (x : E) (hx : x ∈ P) : v x = 0 ↔ w x = 0 := by
    by_cases hz : x ∈ Z
    · rw [same hz]
    · have hr := lt_of_le_of_ne (rn x hx) (fun e => hz ((rz x hx).1 e.symm))
      exact iff_of_false (ne_of_gt (hr.trans_le (le_max_left _ _))) (ne_of_gt (hr.trans_le (le_max_left _ _)))
  have H := eventually_exists_sublevel_equiv_fix_agree hP (angularGauge_pl rp ap t) (angularGauge_pl rp hp t)
    (fun x _ => nn a x) (fun x _ => nn h x) zero (V := fun _ : Unit => T) (fun _ => hT) (fun _ => tP) hZ zP same
  filter_upwards [self_mem_nhdsWithin,H] with ε he hε
  have he' : 0 < ε := he
  obtain ⟨F,G,pF,pG,mF,mG,li,ri,lv,mark,fix⟩ := hε
  let U := PLEquiv.ofInverse F G pF pG mF mG li ri
  have uv (y : P) : (U.toHomeomorph y : E) = F y := rfl
  have ufix (y : P) (hy : y.val ∈ Z) : U.toHomeomorph y = y := Subtype.ext (fix y hy).1
  refine ⟨U,fun y => mark () _ y.2,ufix,fun x hx => ?_⟩
  have incl : Continuous (fun y : T => (⟨y,tP y.2⟩ : P)) := continuous_inclusion tP
  have rc : Continuous (fun y : P => ρ y) := continuousOn_iff_continuous_domRestrict.1 rp.continuousOn
  have h₀ : ∀ᶠ y : T in 𝓝 x, ρ y.val < ε :=
    (isOpen_lt (rc.comp incl) continuous_const).mem_nhds (by change ρ x.val < ε; rw [(rz _ (tP x.2)).2 hx]; exact he')
  have h₁ : ∀ᶠ y : T in 𝓝 x, ρ (U.toHomeomorph ⟨y,tP y.2⟩) < ε :=
    (isOpen_lt (rc.comp (U.toHomeomorph.continuous.comp incl)) continuous_const).mem_nhds (by
      change ρ (U.toHomeomorph ⟨x,tP x.2⟩) < ε
      rw [ufix _ hx,(rz _ (tP x.2)).2 hx]
      exact he')
  filter_upwards [h₀,h₁] with y h₀y h₁y
  have src := angularGauge_level (h := a) t he' h₀y
  have dst := angularGauge_level (h := h) t he' h₁y
  have c := lv y (tP y.2)
  rw [← at' y.2]
  exact ⟨src.1.symm.trans (c.1.trans dst.1),src.2.symm.trans (c.2.trans dst.2)⟩

end TopComb.MW.LinearFrame.LML
