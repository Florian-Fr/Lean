module

public import TopComb.TransformationGroups.TwistedClassification

/-! # Classifying maps of a given numerable twisted bundle -/

@[expose] public section

noncomputable section

namespace TopComb.TwistedBundle

variable {Γ G B X : Type*} [Group Γ] [Group G] [TopologicalSpace Γ] [TopologicalSpace G]
  [IsTopologicalGroup Γ] [IsTopologicalGroup G] [TopologicalSpace B] [MulAction Γ B]
  {α : Γ →* MulAut G} [TopologicalSpace X] [MulAction Γ X] [MulAction G X] {p : X → B}

attribute [local instance] joinΓ joinG joinAct

/-- An equivariant map classifies a twisted bundle if its universal pullback is
isomorphic to the bundle, over the identity and respecting both actions. -/
def Classifies (h : IsTwistedBundle α p) {f : C(B, JoinBase α)}
    (hf : ∀ (γ : Γ) b, f (γ • b) = γ • f b) : Prop :=
  letI := InducedBundle.mulAction (f := f) (joinPrincipal h.continuous_aut).proj_smul
  letI := (joinTwisted h.continuous_aut).pullAction (f := f) hf
  ∃ e : X ≃ₜ InducedBundle (joinProj α) f, (∀ x, (e x).proj = p x) ∧
    (∀ (g : G) x, e (g • x) = g • e x) ∧ ∀ (γ : Γ) x, e (γ • x) = γ • e x

variable [ContinuousSMul Γ B] {h : IsTwistedBundle α p} {f f' : C(B, JoinBase α)}
  {hf : ∀ (γ : Γ) b, f (γ • b) = γ • f b} {hf' : ∀ (γ : Γ) b, f' (γ • b) = γ • f' b}

/-- All classifying maps of a given twisted bundle are equivariantly homotopic.
This direction does not need Lie hypotheses on either group. -/
theorem Classifies.homotopic (hc : Classifies h hf) (hc' : Classifies h hf') :
    ∃ k : f.Homotopy f', ∀ t (γ : Γ) b, k (t, γ • b) = γ • k (t, b) := by
  apply homotopy_of_pullbacksIso h.continuous_aut hf hf'
  obtain ⟨e, he, hg, hγ⟩ := hc
  obtain ⟨e', he', hg', hγ'⟩ := hc'
  refine ⟨e.symm.trans e', ?_, ?_, ?_⟩
  · intro z
    obtain ⟨x, rfl⟩ := e.surjective z
    simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply, he, he']
  · intro g z
    obtain ⟨x, rfl⟩ := e.surjective z
    simp only [← hg, Homeomorph.trans_apply, Homeomorph.symm_apply_apply, hg']
  · intro γ z
    obtain ⟨x, rfl⟩ := e.surjective z
    simp only [← hγ, Homeomorph.trans_apply, Homeomorph.symm_apply_apply, hγ']

/-- A numerable twisted bundle admits a classifying map unique up to equivariant
homotopy. -/
theorem exists_classifies_unique_up_to_homotopy (hn : h.IsNumerable) :
    ∃ (f : C(B, JoinBase α)) (hf : ∀ (γ : Γ) b, f (γ • b) = γ • f b),
      Classifies h hf ∧ ∀ (f' : C(B, JoinBase α)) (hf' : ∀ (γ : Γ) b, f' (γ • b) = γ • f' b),
        Classifies h hf' → ∃ k : f.Homotopy f', ∀ t (γ : Γ) b, k (t, γ • b) = γ • k (t, b) := by
  obtain ⟨f, hf, hc⟩ := exists_iso_join_pullback h hn
  exact ⟨f, hf, hc, fun _ _ hc' => Classifies.homotopic hc hc'⟩

end TopComb.TwistedBundle
