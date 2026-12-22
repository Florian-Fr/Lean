module

public import TopComb.TransformationGroups.TwistedMotion
public import TopComb.TransformationGroups.TwistedClassifyingMetric

/-!
# Transport for numerable twisted bundles

We lift the end of a homotopy in the classifying bundle of I(8.11)–(8.12). A map of
bundles exhibits the original bundle as a pullback, so this suffices to obtain transport on
a cylinder and the homotopy theorem in I(8.13) and I(8.15).
-/

@[expose] public section

noncomputable section

open Topology TopologicalSpace unitInterval

namespace TopComb.IsTwistedBundle

open TwistedBundle

variable {Γ G X B Y Z : Type*} [Group Γ] [Group G] [TopologicalSpace Γ] [TopologicalSpace G]
  [TopologicalSpace X] [TopologicalSpace B] [MulAction G X] [MulAction Γ X] [MulAction Γ B]
  {α : Γ →* MulAut G} {p : X → B} (h : IsTwistedBundle α p)
  [TopologicalSpace Y] [MulAction Γ Y] [ContinuousSMul Γ Y]
  [TopologicalSpace Z] [MulAction Γ Z] [MulAction G Z]
  [CompactSpace Γ] [IsTopologicalGroup G]

section Pull

variable {E D : Type*} [TopologicalSpace E] [TopologicalSpace D] [MetrizableSpace D]
  [MulAction G E] [MulAction Γ E] [MulAction Γ D] {q : E → D}

include h in
/-- Local motion in the target of a bundle map suffices for transport in the source. -/
theorem liftEnd_of_map (k : IsTwistedBundle α q) (m : TwistedMotion Γ G q)
    (φ : C(X, E)) (ψ : C(B, D))
    (φG : ∀ (g : G) x, φ (g • x) = g • φ x)
    (φΓ : ∀ (γ : Γ) x, φ (γ • x) = γ • φ x)
    (ψΓ : ∀ (γ : Γ) b, ψ (γ • b) = γ • ψ b)
    (hcov : ∀ x, q (φ x) = ψ (p x))
    (H : C(Y × I, B)) (hH : ∀ (γ : Γ) y t, H (γ • y, t) = γ • H (y, t))
    (b : C(Z, Y)) (a : C(Z, I)) (f : C(Z, X))
    (hb : ∀ (g : G) z, b (g • z) = b z) (hb' : ∀ (γ : Γ) z, b (γ • z) = γ • b z)
    (ha : ∀ (g : G) z, a (g • z) = a z) (ha' : ∀ (γ : Γ) z, a (γ • z) = a z)
    (hp : ∀ z, p (f z) = H (b z, a z))
    (hf : ∀ (g : G) z, f (g • z) = g • f z) (hf' : ∀ (γ : Γ) z, f (γ • z) = γ • f z) :
    ∃ F : C(Z, X), (∀ z, p (F z) = H (b z, 1)) ∧ (∀ (g : G) z, F (g • z) = g • F z) ∧
      (∀ (γ : Γ) z, F (γ • z) = γ • F z) := by
  obtain ⟨L, hL, hG, hΓ⟩ := m.liftEnd (ψ.comp H)
    (fun γ y t => by simp only [ContinuousMap.comp_apply, hH, ψΓ])
    b a (φ.comp f) hb hb' ha ha'
    (fun z => by simp only [ContinuousMap.comp_apply, hcov, hp])
    (fun g z => by simp only [ContinuousMap.comp_apply, hf, φG])
    (fun γ z => by simp only [ContinuousMap.comp_apply, hf', φΓ])
  let := InducedBundle.mulAction (f := ψ) k.principal.proj_smul
  obtain ⟨e, he, hi⟩ := k.principal.isHomeomorph_toInducedBundle h.principal ψ.continuous
    ⟨φ, φG⟩ hcov
  let w : C(Z, InducedBundle q ψ) :=
    ⟨fun z => ⟨(H (b z, 1), L z), (hL z).symm⟩,
      ((H.continuous.comp (b.continuous.prodMk continuous_const)).prodMk L.continuous).subtype_mk _⟩
  let F : C(Z, X) := ⟨hi.homeomorph.symm ∘ w, hi.homeomorph.symm.continuous.comp w.continuous⟩
  have heF (z : Z) : e (F z) = w z := hi.homeomorph.apply_symm_apply _
  have h₁ (z : Z) : p (F z) = H (b z, 1) :=
    (he _).1.symm.trans (congrArg InducedBundle.proj (heF z))
  have h₂ (z : Z) : φ (F z) = L z :=
    (he _).2.symm.trans (congrArg InducedBundle.toTotal (heF z))
  refine ⟨F, h₁, fun g z => hi.injective ?_, fun γ z => hi.injective ?_⟩
  · apply InducedBundle.ext
    · rw [(he _).1, (he _).1, h.principal.proj_smul, h₁, h₁, hb]
    · exact (he _).2.trans ((h₂ _).trans ((hG g z).trans
        ((congrArg (g • ·) (h₂ z).symm).trans ((φG _ _).symm.trans (he _).2.symm))))
  · apply InducedBundle.ext
    · rw [(he _).1, (he _).1, h.proj_smul, h₁, h₁, hb', hH]
    · exact (he _).2.trans ((h₂ _).trans ((hΓ γ z).trans
        ((congrArg (γ • ·) (h₂ z).symm).trans ((φΓ _ _).symm.trans (he _).2.symm))))

end Pull

variable [IsTopologicalGroup Γ] [CompactSpace G]
  (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)

include hΓ hG

/-- A numerable twisted bundle with compact Lie groups admits equivariant endpoint
lifting over every parameter space. -/
theorem liftEnd_of_numerable
    (hn : h.IsNumerable)
    (H : C(Y × I, B)) (hH : ∀ (γ : Γ) y t, H (γ • y, t) = γ • H (y, t))
    (b : C(Z, Y)) (a : C(Z, I)) (f : C(Z, X))
    (hb : ∀ (g : G) z, b (g • z) = b z) (hb' : ∀ (γ : Γ) z, b (γ • z) = γ • b z)
    (ha : ∀ (g : G) z, a (g • z) = a z) (ha' : ∀ (γ : Γ) z, a (γ • z) = a z)
    (hp : ∀ z, p (f z) = H (b z, a z))
    (hf : ∀ (g : G) z, f (g • z) = g • f z) (hf' : ∀ (γ : Γ) z, f (γ • z) = γ • f z) :
    ∃ F : C(Z, X), (∀ z, p (F z) = H (b z, 1)) ∧ (∀ (g : G) z, F (g • z) = g • F z) ∧
      (∀ (γ : Γ) z, F (γ • z) = γ • F z) := by
  let := leftAction α (JoinTotal α)
  let := rightAction α (JoinTotal α)
  let := joinBaseAction α
  have := joinTotal_metrizableSpace α h.continuous_aut hΓ hG
  have := joinBase_metrizableSpace α h.continuous_aut hΓ hG
  have k := joinTwisted h.continuous_aut
  obtain ⟨m⟩ := k.exists_motion hΓ hG
  obtain ⟨φ, ψ, hφ, hψ, hcov⟩ := exists_join_bundle_map h hn
  apply h.liftEnd_of_map k m φ ψ _ _ hψ hcov H hH b a f hb hb' ha ha' hp hf hf'
  · intro g x
    have hg := hφ (SemidirectProduct.inl g) x
    change φ (g • ((1 : Γ) • x)) = g • φ x at hg
    rwa [one_smul] at hg
  · intro γ x
    have he := hφ (SemidirectProduct.inr γ) x
    change φ ((1 : G) • (γ • x)) = γ • φ x at he
    rwa [one_smul] at he

section Cylinder

local instance numerableCylinderAction : MulAction Γ (Y × I) := cylinderAction Γ Y

/-- Transport to the upper end of the cylinder, tom Dieck I(8.13). -/
theorem hasTransport_of_numerable
    {r : X → Y × I} (hr : IsTwistedBundle α r) (hn : hr.IsNumerable) :
    HasTransport Γ G r := by
  exact hr.liftEnd_of_numerable hΓ hG hn (ContinuousMap.id _) (fun _ _ _ => rfl)
    ⟨fun x => (r x).1, hr.principal.continuous_proj.fst⟩
    ⟨fun x => (r x).2, hr.principal.continuous_proj.snd⟩ (ContinuousMap.id _)
    (fun g x => congrArg Prod.fst (hr.principal.proj_smul g x))
    (fun γ x => congrArg Prod.fst (hr.proj_smul γ x))
    (fun g x => congrArg Prod.snd (hr.principal.proj_smul g x))
    (fun γ x => show (r (γ • x)).2 = (γ • r x).2 from congrArg Prod.snd (hr.proj_smul γ x))
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

end Cylinder

/-- The homotopy theorem for numerable twisted bundles with compact Lie groups,
tom Dieck I(8.15). -/
theorem pullbacksIso_of_numerable
    (hn : h.IsNumerable) (H : C(Y × I, B)) (hH : ∀ (γ : Γ) y t, H (γ • y, t) = γ • H (y, t)) :
    h.PullbacksIso (f₀ := fun y => H (y, 0)) (f₁ := fun y => H (y, 1))
      (fun γ y => hH γ y 0) (fun γ y => hH γ y 1) := by
  let f₀ : Y → B := fun y => H (y, 0)
  let := InducedBundle.mulAction (f := f₀) h.principal.proj_smul
  let := h.pullAction (f := f₀) (fun γ y => hH γ y 0)
  obtain ⟨F, hF, hFG, hFΓ⟩ := h.liftEnd_of_numerable hΓ hG hn H hH
    (Z := InducedBundle p f₀) ⟨InducedBundle.proj, InducedBundle.continuous_proj⟩
    (ContinuousMap.const _ 0) ⟨InducedBundle.toTotal, InducedBundle.continuous_toTotal⟩
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun z => (InducedBundle.proj_eq z).symm) (fun _ _ => rfl) (fun _ _ => rfl)
  exact h.pullbacksIso_of_map _ _ (H.continuous.comp (continuous_id.prodMk continuous_const))
    (H.continuous.comp (continuous_id.prodMk continuous_const)) F hF hFG hFΓ

end TopComb.IsTwistedBundle
