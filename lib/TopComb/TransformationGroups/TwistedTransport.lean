module

public import TopComb.TransformationGroups.TwistedBundles
public import Mathlib.Topology.Homotopy.Lifting

/-!
# Transport and homotopy invariance for twisted bundles

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), I (8.13), (8.15), p. 59.
Pullbacks inherit both actions. A bundle map covering the retraction to the upper end of
the cylinder gives an isomorphism of the two endpoint pullbacks. This implication works
for arbitrary topological structure groups. For discrete structure groups the map exists
by covering homotopy lifting, without a numerability hypothesis.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval

namespace TopComb

namespace TwistedBundle

/-- The action on a cylinder is trivial on the interval. -/
abbrev cylinderAction (Γ B : Type*) [Group Γ] [MulAction Γ B] : MulAction Γ (B × I) where
  smul γ z := (γ • z.1, z.2)
  one_smul z := Prod.ext (one_smul Γ z.1) rfl
  mul_smul γ δ z := Prod.ext (mul_smul γ δ z.1) rfl

variable {Γ G X B : Type*} [Group Γ] [Group G] [TopologicalSpace X] [MulAction G X]
  [MulAction Γ X] [MulAction Γ B]

/-- A map equivariant for both groups that covers the retraction to the upper end. -/
def HasTransport (Γ G : Type*) [Group Γ] [Group G] [MulAction Γ X] [MulAction G X]
    (p : X → B × I) : Prop :=
  ∃ T : C(X, X), (∀ x, p (T x) = ((p x).1, 1)) ∧
    (∀ (g : G) x, T (g • x) = g • T x) ∧ (∀ (γ : Γ) x, T (γ • x) = γ • T x)

end TwistedBundle

open TwistedBundle

namespace IsTwistedBundle

variable {Γ G X B Y : Type*} [Group Γ] [Group G] [TopologicalSpace Γ] [TopologicalSpace G]
  [TopologicalSpace X] [TopologicalSpace B] [MulAction G X] [MulAction Γ X] [MulAction Γ B]
  {α : Γ →* MulAut G} {p : X → B} (h : IsTwistedBundle α p)
  [TopologicalSpace Y] [MulAction Γ Y] {f : Y → B} (hf : ∀ (γ : Γ) y, f (γ • y) = γ • f y)

/-- The diagonal action of `Γ` on the bundle pulled back along a `Γ`-map. -/
abbrev pullAction : MulAction Γ (InducedBundle p f) where
  smul γ z := ⟨(γ • z.1.1, γ • z.1.2), by rw [hf, h.proj_smul, z.2]⟩
  one_smul z := Subtype.ext (Prod.ext (one_smul Γ z.1.1) (one_smul Γ z.1.2))
  mul_smul γ δ z := Subtype.ext (Prod.ext (mul_smul γ δ z.1.1) (mul_smul γ δ z.1.2))

/-- Pullback preserves the twisted bundle condition, including joint continuity. -/
theorem pullback [ContinuousSMul Γ Y] (hc : Continuous f) :
    letI := InducedBundle.mulAction (f := f) h.principal.proj_smul
    letI := h.pullAction hf
    IsTwistedBundle α (InducedBundle.proj : InducedBundle p f → Y) := by
  let := InducedBundle.mulAction (f := f) h.principal.proj_smul
  let := h.pullAction hf
  let := h.continuous_fiber
  let := h.continuous_total
  refine ⟨h.continuous_aut, h.principal.inducedBundle hc, ?_, ?_, inferInstance,
    fun _ _ => rfl, fun γ g z => Subtype.ext (Prod.ext rfl (h.twist γ g z.1.2))⟩
  · exact ⟨((InducedBundle.continuous_proj.comp continuous_snd).prodMk
      (continuous_fst.smul (InducedBundle.continuous_toTotal.comp continuous_snd))).subtype_mk _⟩
  · exact ⟨((continuous_fst.smul (InducedBundle.continuous_proj.comp continuous_snd)).prodMk
      (continuous_fst.smul (InducedBundle.continuous_toTotal.comp continuous_snd))).subtype_mk _⟩

variable {f₀ f₁ : Y → B} (h₀ : ∀ (γ : Γ) y, f₀ (γ • y) = γ • f₀ y)
  (h₁ : ∀ (γ : Γ) y, f₁ (γ • y) = γ • f₁ y)

/-- A homeomorphism over the identity on `Y`, equivariant for both groups. -/
def PullbacksIso : Prop :=
  letI := InducedBundle.mulAction (f := f₀) h.principal.proj_smul
  letI := InducedBundle.mulAction (f := f₁) h.principal.proj_smul
  letI := h.pullAction h₀
  letI := h.pullAction h₁
  ∃ e : InducedBundle p f₀ ≃ₜ InducedBundle p f₁,
    (∀ z, InducedBundle.proj (e z) = InducedBundle.proj z) ∧
    (∀ (g : G) z, e (g • z) = g • e z) ∧ (∀ (γ : Γ) z, e (γ • z) = γ • e z)

/-- An equivariant map from one pullback to the original bundle, covering the second map,
identifies the two pullbacks. -/
theorem pullbacksIso_of_map [IsTopologicalGroup G] (hc₀ : Continuous f₀) (hc₁ : Continuous f₁)
    (F : C(InducedBundle p f₀, X)) (hF : ∀ z, p (F z) = f₁ (InducedBundle.proj z))
    (hFG : letI := InducedBundle.mulAction (f := f₀) h.principal.proj_smul
           ∀ (g : G) z, F (g • z) = g • F z)
    (hFΓ : letI := h.pullAction h₀
           ∀ (γ : Γ) z, F (γ • z) = γ • F z) :
    h.PullbacksIso h₀ h₁ := by
  let := InducedBundle.mulAction (f := f₀) h.principal.proj_smul
  let := InducedBundle.mulAction (f := f₁) h.principal.proj_smul
  let := h.pullAction h₀
  let := h.pullAction h₁
  obtain ⟨e, he, he'⟩ := h.principal.isHomeomorph_toInducedBundle (h.principal.inducedBundle hc₀)
    hc₁ ⟨F, hFG⟩ hF
  refine ⟨he'.homeomorph, fun z => (he z).1, e.map_smul, fun γ z => ?_⟩
  refine InducedBundle.ext ((he _).1.trans (congrArg (γ • ·) (he z).1.symm)) ?_
  exact (he _).2.trans ((hFΓ γ z).trans (congrArg (γ • ·) (he z).2.symm))

variable (H : C(Y × I, B)) (hH : ∀ (γ : Γ) y t, H (γ • y, t) = γ • H (y, t))

/-- Transport on the pullback along a homotopy gives the twisted isomorphism in I (8.15).
No discreteness or numerability is needed for this reduction. -/
theorem pullbacksIso_of_transport [IsTopologicalGroup G]
    (hT : letI := cylinderAction Γ Y
          letI := InducedBundle.mulAction (f := H) h.principal.proj_smul
          letI := h.pullAction (f := H) (fun γ z => hH γ z.1 z.2)
          HasTransport Γ G (InducedBundle.proj : InducedBundle p H → Y × I)) :
    h.PullbacksIso (f₀ := fun y => H (y, 0)) (f₁ := fun y => H (y, 1))
      (fun γ y => hH γ y 0) (fun γ y => hH γ y 1) := by
  let := cylinderAction Γ Y
  let := InducedBundle.mulAction (f := H) h.principal.proj_smul
  let := h.pullAction (f := H) (fun γ z => hH γ z.1 z.2)
  obtain ⟨T, ht, htG, htΓ⟩ := hT
  let i : C(InducedBundle p (fun y => H (y, 0)), InducedBundle p H) :=
    ⟨fun z => ⟨((z.1.1, 0), z.1.2), z.2⟩,
      (((InducedBundle.continuous_proj.prodMk continuous_const).prodMk
        InducedBundle.continuous_toTotal)).subtype_mk _⟩
  let F : C(InducedBundle p (fun y => H (y, 0)), X) :=
    ⟨fun z => InducedBundle.toTotal (T (i z)),
      InducedBundle.continuous_toTotal.comp (T.continuous.comp i.continuous)⟩
  refine h.pullbacksIso_of_map _ _ (H.continuous.comp (continuous_id.prodMk continuous_const))
    (H.continuous.comp (continuous_id.prodMk continuous_const)) F (fun z => ?_)
    (fun g z => congrArg InducedBundle.toTotal (htG g (i z)))
    (fun γ z => congrArg InducedBundle.toTotal (htΓ γ (i z)))
  exact (InducedBundle.proj_eq (T (i z))).symm.trans (congrArg H (ht (i z)))

include h in
/-- Principal bundles with discrete structure group are coverings. -/
theorem isCoveringMap [DiscreteTopology G] : IsCoveringMap p := by
  intro b
  obtain ⟨φ, -, hb⟩ := h.principal.exists_chart b
  have he : IsEvenlyCovered p b G :=
    ⟨inferInstance, φ.base, hb, φ.isOpen_base, φ.isOpen_base.preimage h.principal.continuous_proj,
      φ.toHomeomorph.symm.trans (Homeomorph.prodComm _ _), fun z => φ.coe_inv_snd z z.2⟩
  exact he.to_isEvenlyCovered_preimage

section Cylinder

local instance : MulAction Γ (Y × I) := cylinderAction Γ Y

/-- Lift the homotopy `(y,s) ↦ (y,max t s)`. Uniqueness of path lifting makes every lift
commute with both the structure group and the acting group. -/
theorem hasTransport_of_discrete [DiscreteTopology G] {r : X → Y × I}
    (hr : IsTwistedBundle α r) : HasTransport Γ G r := by
  let := hr.continuous_fiber
  let := hr.continuous_total
  have hc := hr.principal.continuous_proj
  let K : C(I × X, Y × I) :=
    ⟨fun z => ((r z.2).1, max z.1 (r z.2).2),
      (hc.comp continuous_snd).fst.prodMk (continuous_fst.max (hc.comp continuous_snd).snd)⟩
  have hK : ∀ x, K (0, x) = r (ContinuousMap.id X x) := fun x =>
    Prod.ext rfl (max_eq_right (show (0 : I) ≤ (r x).2 from (r x).2.2.1))
  let L := hr.isCoveringMap.liftHomotopy K (ContinuousMap.id X) hK
  have hL (t : I) (x : X) : r (L (t, x)) = ((r x).1, max t (r x).2) :=
    congrFun (hr.isCoveringMap.liftHomotopy_lifts K (ContinuousMap.id X) hK) (t, x)
  have hz (x : X) : L (0, x) = x :=
    hr.isCoveringMap.liftHomotopy_zero K (ContinuousMap.id X) hK x
  have hcont (x : X) : Continuous fun t : I => L (t, x) :=
    L.continuous.comp (continuous_id.prodMk continuous_const)
  refine ⟨⟨fun x => L (1, x), L.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    fun x => (hL 1 x).trans (Prod.ext rfl
      (max_eq_left (show (r x).2 ≤ (1 : I) from (r x).2.2.2))), ?_, ?_⟩
  · intro g x
    refine congrFun (hr.isCoveringMap.eq_of_comp_eq (hcont (g • x))
      ((continuous_const_smul g).comp (hcont x)) (funext fun t => ?_) 0
      ((hz _).trans (congrArg (g • ·) (hz x).symm))) 1
    change r (L (t, g • x)) = r (g • L (t, x))
    rw [hL, hr.principal.proj_smul, hr.principal.proj_smul, hL]
  · intro γ x
    refine congrFun (hr.isCoveringMap.eq_of_comp_eq (hcont (γ • x))
      ((continuous_const_smul γ).comp (hcont x)) (funext fun t => ?_) 0
      ((hz _).trans (congrArg (γ • ·) (hz x).symm))) 1
    change r (L (t, γ • x)) = r (γ • L (t, x))
    rw [hL, hr.proj_smul, hr.proj_smul, hL]
    rfl

/-- Homotopic equivariant maps induce isomorphic twisted bundles when the structure
group is discrete. Neither numerability nor compactness of the acting group is needed. -/
theorem pullbacksIso_of_discrete [DiscreteTopology G] [ContinuousSMul Γ Y] :
    h.PullbacksIso (f₀ := fun y => H (y, 0)) (f₁ := fun y => H (y, 1))
      (fun γ y => hH γ y 0) (fun γ y => hH γ y 1) := by
  have : ContinuousSMul Γ (Y × I) :=
    ⟨(continuous_fst.smul (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd)⟩
  let := InducedBundle.mulAction (f := H) h.principal.proj_smul
  let := h.pullAction (f := H) (fun γ z => hH γ z.1 z.2)
  exact h.pullbacksIso_of_transport H hH
    ((h.pullback (f := H) (fun γ z => hH γ z.1 z.2) H.continuous).hasTransport_of_discrete)

end Cylinder
end IsTwistedBundle
end TopComb
