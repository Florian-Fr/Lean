module

public import TopComb.Morse.IndexOfSublevel
public import TauCeti.Geometry.Manifold.Morse.Exhaustion
public import TauCeti.Geometry.Manifold.Morse.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
public import TauCeti.Geometry.Manifold.Instances.Quotient
public import Mathlib.Algebra.Group.Int.Units
public import TopComb.Index.Basic
public import TopComb.Index.DoubleCover

@[expose] public section

/-!
# An index bound for invariant Morse functions

An equivariant map into a strict lower sublevel gives the index bound if a
larger sublevel is compact and its critical indices are bounded. We descend
to the smooth orbit space, choose a regular value in the gap and apply
`indexLE_morse_sublevel`. The ambient action is free, as it will be on
the free locus of the open simplex.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/InvariantMorse.lean`.
-/

noncomputable section
open Set Topology TauCeti
open scoped Manifold ContDiff
namespace TopComb
variable {M Q : Type*} [MetricSpace M] [TopologicalSpace Q]
variable {p : C(M,Q)} {τ : C(M,M)}

def restrictedProjection (p : C(M,Q)) (s : Set Q) : C(p ⁻¹' s,s) :=
  ⟨fun x => ⟨p x, x.property⟩, (p.continuous.comp continuous_subtype_val).subtype_mk _⟩

def restrictedDeck (hp : IsDoubleCover p τ) (s : Set Q) : C(p ⁻¹' s,p ⁻¹' s) :=
  ⟨fun x => ⟨τ x, show p (τ x) ∈ s from (hp.deck x).symm ▸ x.property⟩,
    (τ.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem IsDoubleCover.restrict (hp : IsDoubleCover p τ) (s : Set Q) :
    IsDoubleCover (restrictedProjection p s) (restrictedDeck hp s) where
  covering := hp.covering.restrictPreimage s
  onto := by
    intro y
    obtain ⟨x, hx⟩ := hp.onto y
    exact ⟨⟨x, show p x ∈ s from hx.symm ▸ y.property⟩, Subtype.ext hx⟩
  deck := fun x => Subtype.ext (hp.deck x)
  involutive := fun x => Subtype.ext (hp.involutive x)
  free := fun x he => hp.free x (congrArg Subtype.val he)
  fiber := fun x y he => (hp.fiber x y (congrArg Subtype.val he)).imp Subtype.ext Subtype.ext

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ V H} [I.Boundaryless]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {X : Type*} [TopologicalSpace X] {σ : X → X}

theorem IsDoubleCover.indexLE_of_morse_map [ChartedSpace H Q] [IsManifold I ∞ Q] [T2Space Q]
    (hp : IsDoubleCover p τ) (hloc : IsLocalDiffeomorph I I ∞ p)
    (g : Q → ℝ) (hm : IsMorse I (g ∘ p)) {d : ℕ} {a b : ℝ} (hab : a < b)
    (hc : IsCompact {x | g (p x) ≤ b})
    (hd : ∀ x ∈ criticalPoints I (g ∘ p), g (p x) ≤ b → manifoldMorseIndex I (g ∘ p) x ≤ d)
    (f : C(X,M)) (hf : ∀ x, f (σ x) = τ (f x)) (ha : ∀ x, g (p (f x)) ≤ a) :
    IndexLE σ d := by
  have hg : IsMorse I g := by
    rw [← isMorseOn_univ, isMorseOn_iff_criticalPoints] at hm ⊢
    refine ⟨((hloc.contMDiff_comp_iff hp.onto le_rfl).mp (contMDiffOn_univ.mp hm.1)).contMDiffOn, ?_⟩
    intro y _ hy
    obtain ⟨x,rfl⟩ := hp.onto y
    apply ((hloc x).isManifoldNondegenerateCriticalPoint_comp_iff (by simp)).mp
    exact hm.2 x (mem_univ _) (((hloc x).mem_criticalPoints_comp_iff (by simp)).mpr hy)
  have hcg : IsCompact {y | g y ≤ b} := by
    rw [← hp.onto.image_preimage {y | g y ≤ b}]
    exact hc.image p.continuous
  have hband : IsCompact (g ⁻¹' Icc a b) :=
    hcg.of_isClosed_subset (isClosed_Icc.preimage hg.contMDiff.continuous) (fun _ hx => hx.2)
  obtain ⟨c, ⟨hac, hcb⟩, hreg⟩ := hg.exists_isRegularValue_mem_Ioo hab hband
  let s := {y | g y ≤ c}
  have hcs : IsCompact s := hcg.of_isClosed_subset (isClosed_le hg.contMDiff.continuous continuous_const)
    (fun _ hx => le_trans hx hcb.le)
  have hdim (y : Q) (hy : y ∈ criticalPoints I g) (hyc : g y ≤ c) : manifoldMorseIndex I g y ≤ d := by
    obtain ⟨x, rfl⟩ := hp.onto y
    rw [← (hloc x).manifoldMorseIndex_comp (by simp) (hg.contMDiff.contMDiffAt.of_le (by simp)) hy]
    exact hd x (((hloc x).mem_criticalPoints_comp_iff (by simp)).mpr hy) (hyc.trans hcb.le)
  have hidx := indexLE_morse_sublevel hg hcs hreg hdim (IsDoubleCover.restrict hp s)
  let u : C(X,p ⁻¹' s) := ⟨fun x => ⟨f x, (ha x).trans hac.le⟩, f.continuous.subtype_mk _⟩
  exact hidx.pullback u (fun x => Subtype.ext (hf x))

@[instance_reducible] private def involAction (τ : M → M) (hi : Function.Involutive τ) : MulAction ℤˣ M where
  smul k x := if k = 1 then x else τ x
  one_smul := fun _ => rfl
  mul_smul := by
    intro i j x
    let f (k : ℤˣ) (y : M) := if k = 1 then y else τ y
    change f (i*j) x = f i (f j x)
    rcases Int.units_eq_one_or i with rfl | rfl <;>
      rcases Int.units_eq_one_or j with rfl | rfl <;> simp [f, hi x]

/-- A specialized Morse bound free of any quotient-space hypotheses.
The given invariant function itself must be Morse. -/
theorem indexLE_of_invariant_morse [LocallyCompactSpace M]
    (τ : C(M,M)) (hi : Function.Involutive τ) (hfree : ∀ x, τ x ≠ x) (hsmooth : ContMDiff I I ∞ τ)
    (G : M → ℝ) (hG : IsMorse I G) (hinv : ∀ x, G (τ x) = G x)
    {d : ℕ} {a b : ℝ} (hab : a < b) (hc : IsCompact {x | G x ≤ b})
    (hd : ∀ x ∈ criticalPoints I G, G x ≤ b → manifoldMorseIndex I G x ≤ d)
    (f : C(X,M)) (hf : ∀ x, f (σ x) = τ (f x)) (ha : ∀ x, G (f x) ≤ a) :
    IndexLE σ d := by
  let _ := involAction τ hi
  have hneg (x : M) : (-1 : ℤˣ) • x = τ x := rfl
  have : IsCancelSMul ℤˣ M := ⟨by
    intro i j x he
    rcases Int.units_eq_one_or i with rfl | rfl <;> rcases Int.units_eq_one_or j with rfl | rfl
    · rfl
    · exact (hfree x he.symm).elim
    · exact (hfree x he).elim
    · rfl⟩
  have : ContMDiffConstSMul I ∞ ℤˣ M := ⟨by
    intro k
    rcases Int.units_eq_one_or k with rfl | rfl
    · exact contMDiff_id
    · exact hsmooth⟩
  have : ContinuousConstSMul ℤˣ M := ⟨fun k => (contMDiff_const_smul (I := I) (n := ∞) k).continuous⟩
  let Q' := MulAction.orbitRel.Quotient ℤˣ M
  let π : C(M,Q') := ⟨Quotient.mk _, continuous_quotient_mk'⟩
  have hp : IsDoubleCover π τ :=
    { covering := (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := ℤˣ)
        (E := M)).isCoveringMap
      onto := Quotient.mk_surjective
      deck := fun x => Quotient.sound ⟨-1, hneg x⟩
      involutive := hi
      free := hfree
      fiber := by
        intro x y he
        obtain ⟨k, hk⟩ := Quotient.exact he
        rcases Int.units_eq_one_or k with rfl | rfl
        · exact Or.inl hk.symm
        · exact Or.inr hk.symm }
  let g : Q' → ℝ := Quotient.lift G (by
    intro x y h
    rcases hp.fiber y x (Quotient.sound h) with rfl | rfl
    · rfl
    · exact hinv _)
  exact IsDoubleCover.indexLE_of_morse_map hp (isLocalDiffeomorph_quotientMk (I := I)) g hG hab hc
    hd f hf ha

end TopComb
