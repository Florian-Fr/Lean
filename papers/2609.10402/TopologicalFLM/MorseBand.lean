module

public import TopologicalFLM.MorseQuotient

@[expose] public section
noncomputable section
namespace TopologicalFLM.EquivariantMorse

open Set Topology TopologicalSpace Module TauCeti ConnectedCover
open scoped Manifold ContDiff
variable {G E M : Type} [Group G] [Fintype G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SecondCountableTopology M]
  [MulAction G M]
local notation "I" => 𝓘(ℝ,E)

variable [ContMDiffConstSMul 𝓘(ℝ,E) ∞ G M]
def sub (U : Set M) (f : M → ℝ) (b : ℝ) := {x ∈ U | f x ≤ b}
def FreeOn (G : Type) [Group G] {M : Type} [MulAction G M] (S : Set M) :=
  ∀ x ∈ S,∀ t : G,t • x = x → t = 1

theorem band_on (density : DensityInput) (lift : CoverLiftInput) (U : Opens M) (hu : Stable G (U : Set M))
    (f : M → ℝ) (hf : ∀ x ∈ U,ContMDiffAt I 𝓘(ℝ) 2 f x)
    (hi : ∀ (t : G) x,x ∈ U → f (t • x) = f x)
    {a b : ℝ} (hab : a < b) (hc : IsCompact (sub U f b)) (hfree : FreeOn G (sub U f b))
    {d} (hd : ∀ x ∈ sub U f b,x ∈ criticalPoints I f → Inertia (E := E) f x d) :
    Band G M (sub U f a) (sub U f b) d := by
  let V : Opens M := ⟨{x ∈ U | f x < b},isOpen_iff_mem_nhds.mpr (fun x hx =>
    Filter.inter_mem (U.isOpen.mem_nhds hx.1) ((hf _ hx.1).continuousAt.eventually_lt continuousAt_const hx.2))⟩
  have hv : Stable G (V : Set M) := fun t x hx => ⟨hu _ _ hx.1,(hi _ _ hx.1).trans_lt hx.2⟩
  have hV (x : V) : x.val ∈ sub U f b := ⟨x.2.1,x.2.2.le⟩
  let _ : MulAction G V := hv.act
  have : IsCancelSMul G V := isCancelSMul_iff_eq_one_of_smul_eq.mpr
    (fun t x he => hfree _ (hV x) t (congrArg Subtype.val he))
  have : ContMDiffConstSMul I ∞ G V := ⟨fun t => by
    apply (TauCeti.ContMDiff.subtypeVal_comp_iff V _).mp
    exact (contMDiff_const_smul («I» := 𝓘(ℝ,E)) (n := ∞) t).comp contMDiff_subtype_val⟩
  let p := (Subtype.val : V → M)
  have hp : IsLocalDiffeomorph I I ∞ p := isLocalDiffeomorph_subtype_val
  let g := f ∘ p
  have hg : ContMDiff I 𝓘(ℝ) 2 g := fun x => (hf _ x.2.1).comp x (contMDiff_subtype_val x)
  have hdim (x : V) (hx : x ∈ criticalPoints I g) : Inertia (E := E) g x d := by
    have hx' := ((hp x).mem_criticalPoints_comp_iff (by simp)).mp hx
    exact (inertia_comp hp f x (hf _ x.2.1) hx' d).mpr (hd x.val (hV x) hx')
  obtain ⟨c,hac,hcb⟩ := exists_between hab
  have hcompact : IsCompact {x : V | g x ≤ c} := by
    have : CompactSpace (sub U f b) := isCompact_iff_compactSpace.mp hc
    have hcont : Continuous (fun x : sub U f b => f x) := continuous_iff_continuousAt.mpr
      (fun x => (hf _ x.2.1).continuousAt.comp continuous_subtype_val.continuousAt)
    have he := (isClosed_le hcont (continuous_const (y := c))).isCompact.image continuous_subtype_val
    rw [Subtype.isCompact_iff]
    convert he using 1
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩;exact ⟨⟨y.val,hV y⟩,hy,rfl⟩
    rintro ⟨y,hy,rfl⟩
    exact ⟨⟨y.val,y.2.1,lt_of_le_of_lt hy hcb⟩,hy,rfl⟩
  obtain ⟨S,hs,hs₁,hs₂,hmodel⟩ := free_band density lift g hg (fun (t : G) x => hi t _ x.2.1) hdim hac hcompact
  let T := p '' S
  have ht : Stable G T := by rintro t _ ⟨y,hy,rfl⟩; exact ⟨t • y,hs t y hy,rfl⟩
  refine ⟨T,ht,fun x hx => ?_,?_,?_⟩
  · let v : V := ⟨x,hx.1,hx.2.trans_lt hab⟩
    exact ⟨v,hs₁ (a := v) hx.2,rfl⟩
  · rintro _ ⟨y,_,rfl⟩; exact hV y
  let _ := ht.act
  let _ := hs.act
  let e : S ≃ₜ T := IsEmbedding.subtypeVal.homeomorphImage S
  exact hmodel.transfer e (fun _ _ => rfl) (fun t x => e.injective (by
    change e (e.symm (t • x)) = t • e (e.symm x)
    simp))

/-- Lemma 10 and Remark 11 in superlevel notation. At a critical point
n - index(f) is the nonnegative inertia of its Hessian. -/
theorem superlevel (density : DensityInput) (lift : CoverLiftInput)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) 2 f) (hi : ∀ (t : G) x,f (t • x) = f x)
    {a b : ℝ} (hab : a < b) (hc : IsCompact {x | a ≤ f x}) (hfree : FreeOn G {x | a ≤ f x})
    {d} (hd : ∀ x ∈ criticalPoints I f, a ≤ f x → finrank ℝ E ≤ d + manifoldMorseIndex I f x) :
    Band G M {x | b ≤ f x} {x | a ≤ f x} d := by
  have eq (c : ℝ) : sub (⊤ : Opens M) (-f) (-c) = {x | c ≤ f x} := by ext; simp [sub]
  rw [←eq a] at hc hfree ⊢
  rw [←eq b]
  refine band_on density lift ⊤ (fun _ _ _ => Set.mem_univ _) (-f) (fun x _ => (hf x).neg)
    (fun t x _ => congrArg Neg.neg (hi t x)) (neg_lt_neg hab) hc hfree ?_
  intro x hx hx'
  rw [eq a] at hx
  rw [criticalPoints_neg] at hx'
  simpa [Inertia] using hd x hx' hx
end TopologicalFLM.EquivariantMorse
