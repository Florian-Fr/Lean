module

public import TopComb.TransformationGroups.TwistedBundleLocal
public import TopComb.TransformationGroups.HomogeneousRetract
public import TopComb.TransformationGroups.UniversalSpace

/-!
# Equivariant extension of the translation function

T. tom Dieck, *Transformation Groups*, Chapter I, §8, for compact Lie groups.
On pairs of points in the same fibre the translation function is equivariant for the
semidirect product `(G × G) ⋊ Γ`. Its action on the target `G` is transitive. Thus the
target embeds in an orthogonal representation as an equivariant neighborhood retract,
and the Tietze–Gleason theorem extends the translation to an invariant neighborhood.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction SemidirectProduct

namespace TopComb

/-- An equivariant map from a closed invariant subspace of a normal space into an
orthogonal neighborhood retract extends over an invariant open neighborhood. -/
theorem IsOrthogonalNeighborhoodRetract.exists_extension
    {K X Y : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [TopologicalSpace X] [NormalSpace X] [MulAction K X] [ContinuousSMul K X]
    [TopologicalSpace Y] [MulAction K Y] (hY : IsOrthogonalNeighborhoodRetract K Y)
    {A : Set X} (hA : IsClosed A) (hAK : ∀ k : K, ∀ x ∈ A, k • x ∈ A)
    {f : A → Y} (hf : Continuous f)
    (hfK : ∀ (k : K) (x : A), f ⟨k • x.val, hAK k x.val x.2⟩ = k • f x) :
    ∃ (U : Set X) (F : X → Y), IsOpen U ∧ A ⊆ U ∧ ContinuousOn F U ∧
      (∀ x : A, F x = f x) ∧ (∀ (k : K) x, x ∈ U → k • x ∈ U ∧ F (k • x) = k • F x) := by
  classical
  obtain ⟨m, ρ, e, N, r, hρ, he, heK, hN, heN, hNK, hr, hre, hrK⟩ := hY
  let ψ : X → EuclideanSpace ℝ (Fin m) := fun x => if hx : x ∈ A then e (f ⟨x, hx⟩) else 0
  have hψ (x : X) (hx : x ∈ A) : ψ x = e (f ⟨x, hx⟩) := dite_eq_left hx
  have hc : ContinuousOn ψ A := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h : A.domRestrict ψ = e ∘ f := funext fun x => hψ x x.2
    rw [h]
    exact he.continuous.comp hf
  have hψK (k : K) (x : X) (hx : x ∈ A) : ψ (k • x) = orthogonalOp ρ k (ψ x) := by
    rw [hψ _ (hAK k x hx), hψ _ hx, hfK k ⟨x, hx⟩, heK]
  obtain ⟨Φ, hΦK, hΦA⟩ := exists_orthogonal_extension ρ hρ hA hAK hc hψK
  refine ⟨Φ ⁻¹' N, r ∘ Φ, hN.preimage Φ.continuous, fun x hx => ?_,
    hr.comp Φ.continuous.continuousOn (fun _ hx => hx), fun x => ?_, fun k x hx => ?_⟩
  · rw [mem_preimage, hΦA hx, hψ x hx]
    exact heN (mem_range_self _)
  · rw [Function.comp_apply, hΦA x.2, hψ x x.2, hre]
  · rw [mem_preimage, Function.comp_apply, hΦK]
    exact ⟨hNK k _ hx, hrK k _ hx⟩

namespace TwistedBundle

variable {Γ G : Type*} [Group Γ] [Group G] {α : Γ →* MulAut G}

/-- The simultaneous action by automorphisms on the two structure group factors. -/
def pairAut (α : Γ →* MulAut G) : Γ →* MulAut (G × G) where
  toFun γ := MulEquiv.prodCongr (α γ) (α γ)
  map_one' := by
    ext z <;> simp <;> rfl
  map_mul' a b := by
    ext z <;> simp <;> rfl

/-- The symmetry group of the twisted translation function. -/
abbrev TranslationGroup (α : Γ →* MulAut G) := (G × G) ⋊[pairAut α] Γ

/-- Action on the group of translations by the two structure groups and the twisting group. -/
abbrev translationAction (α : Γ →* MulAut G) : MulAction (TranslationGroup α) G where
  smul a t := a.left.2 * α a.right t * a.left.1⁻¹
  one_smul t := by
    change 1 * α 1 t * 1⁻¹ = t
    simp
  mul_smul a b t := by
    change (a.left.2 * α a.right b.left.2) * α (a.right * b.right) t *
      (a.left.1 * α a.right b.left.1)⁻¹ =
      a.left.2 * α a.right (b.left.2 * α b.right t * b.left.1⁻¹) * a.left.1⁻¹
    rw [map_mul, MulAut.mul_apply, mul_inv_rev, map_mul, map_mul, map_inv]
    simp only [mul_assoc]

theorem isPretransitive_translationAction (α : Γ →* MulAut G) :
    letI := translationAction α
    IsPretransitive (TranslationGroup α) G := by
  let _ := translationAction α
  refine ⟨fun x y => ⟨⟨(1, y * x⁻¹), 1⟩, ?_⟩⟩
  change y * x⁻¹ * α 1 x * 1⁻¹ = y
  simp

variable [TopologicalSpace Γ] [TopologicalSpace G]

theorem continuous_pairAut (hα : Continuous fun z : Γ × G => α z.1 z.2) :
    Continuous fun z : Γ × (G × G) => pairAut α z.1 z.2 :=
  (hα.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
    (hα.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))

theorem continuousSMul_translationAction [IsTopologicalGroup G]
    (hα : Continuous fun z : Γ × G => α z.1 z.2) :
    letI := translationAction α
    ContinuousSMul (TranslationGroup α) G := by
  let _ := translationAction α
  have hl : Continuous fun z : TranslationGroup α × G => z.1.left :=
    continuous_left.comp continuous_fst
  have hr : Continuous fun z : TranslationGroup α × G => z.1.right :=
    continuous_right.comp continuous_fst
  exact ⟨(hl.snd.mul (hα.comp (hr.prodMk continuous_snd))).mul hl.fst.inv⟩

end TwistedBundle

open TwistedBundle

namespace IsTwistedBundle

variable {Γ G X B : Type*} [Group Γ] [Group G] [TopologicalSpace Γ] [TopologicalSpace G]
  [TopologicalSpace X] [TopologicalSpace B] [MulAction G X] [MulAction Γ X] [MulAction Γ B]
  {α : Γ →* MulAut G} {p : X → B} (h : IsTwistedBundle α p)

/-- The twisted action on a pair of points, with independent fibre translations. -/
abbrev pairAction (h : IsTwistedBundle α p) : MulAction (TranslationGroup α) (X × X) where
  smul a z := (a.left.1 • (a.right • z.1), a.left.2 • (a.right • z.2))
  one_smul z := by
    change ((1 : G) • ((1 : Γ) • z.1), (1 : G) • ((1 : Γ) • z.2)) = z
    simp
  mul_smul a b z := by
    change ((a.left.1 * α a.right b.left.1) • ((a.right * b.right) • z.1),
      (a.left.2 * α a.right b.left.2) • ((a.right * b.right) • z.2)) =
      (a.left.1 • (a.right • (b.left.1 • (b.right • z.1))),
       a.left.2 • (a.right • (b.left.2 • (b.right • z.2))))
    simp only [mul_smul, h.twist]

include h

theorem continuousSMul_pairAction :
    letI := h.pairAction
    ContinuousSMul (TranslationGroup α) (X × X) := by
  let _ := h.pairAction
  have := h.continuous_total
  have := h.continuous_fiber
  have hl : Continuous fun z : TranslationGroup α × (X × X) => z.1.left :=
    continuous_left.comp continuous_fst
  have hr : Continuous fun z : TranslationGroup α × (X × X) => z.1.right :=
    continuous_right.comp continuous_fst
  exact ⟨(hl.fst.smul (hr.smul (continuous_fst.comp continuous_snd))).prodMk
    (hl.snd.smul (hr.smul (continuous_snd.comp continuous_snd)))⟩

/-- Equivariance of the translation on pairs in a common fibre. -/
theorem smul_translation_pair (a : TranslationGroup α) (z : translationDomain G X) :
    letI := h.pairAction
    letI := translationAction α
    (a • translationFunction z) • (a • z.val).1 = (a • z.val).2 := by
  change (a.left.2 * α a.right (translationFunction z) * a.left.1⁻¹) •
    (a.left.1 • (a.right • z.val.1)) = a.left.2 • (a.right • z.val.2)
  rw [mul_smul, inv_smul_smul, mul_smul, ← h.twist, translationFunction_smul]

/-- Extension of the translation function for twisted bundles (tom Dieck I §8).
The neighborhood and the extended translation respect the two fibre actions and the
simultaneous action of the twisting group. -/
theorem exists_translation_extension [IsTopologicalGroup Γ] [IsTopologicalGroup G]
    [CompactSpace Γ] [CompactSpace G] [T2Space X] [NormalSpace (X × X)]
    (hΓ : TopologicalGroup.IsFiniteDimRealLieGroup Γ)
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    ∃ (U : Set (X × X)) (τ : X × X → G), IsOpen U ∧
      (∀ x y, p x = p y → (x, y) ∈ U) ∧ ContinuousOn τ U ∧
      (∀ x y, p x = p y → τ (x, y) • x = y) ∧
      (∀ (g g' : G) (γ : Γ) x y, (x, y) ∈ U →
        (g • (γ • x), g' • (γ • y)) ∈ U ∧
        τ (g • (γ • x), g' • (γ • y)) = g' * α γ (τ (x, y)) * g⁻¹) := by
  let _ := h.pairAction
  let _ := translationAction α
  have := h.continuousSMul_pairAction
  have := continuousSMul_translationAction h.continuous_aut
  have := isPretransitive_translationAction α
  have hα₂ := continuous_pairAut h.continuous_aut
  have := TwistedBundle.compactSpace (α := pairAut α)
  have := TwistedBundle.isTopologicalGroup hα₂
  have : T2Space G := hG.1
  have := h.continuous_fiber
  have : T2Space (orbitRel.Quotient G X) := t2Space_orbitRel_quotient
  have : T2Space B := h.principal.orbitHomeomorph.t2Space
  have hK := TwistedBundle.isFiniteDimRealLieGroup hα₂ hΓ (isFiniteDimRealLieGroup_prod hG hG)
  have hY : IsOrthogonalNeighborhoodRetract (TranslationGroup α) G :=
    isOrthogonalNeighborhoodRetract_of_isPretransitive hK
  have hA : IsClosed (translationDomain G X) := by
    have he : translationDomain G X = {z : X × X | p z.1 = p z.2} := by
      ext z
      constructor
      · rintro ⟨g, hg⟩
        change p z.1 = p z.2
        rw [← hg, h.principal.proj_smul]
      · exact h.principal.exists_smul_eq
    rw [he]
    exact isClosed_eq (h.principal.continuous_proj.comp continuous_fst)
      (h.principal.continuous_proj.comp continuous_snd)
  have hAK (a : TranslationGroup α) (z : X × X) (hz : z ∈ translationDomain G X) :
      a • z ∈ translationDomain G X := ⟨_, h.smul_translation_pair a ⟨z, hz⟩⟩
  obtain ⟨U, τ, hU, hAU, hc, hτ, heq⟩ := hY.exists_extension hA hAK
    h.principal.continuous_translationFunction (fun a z =>
      translationFunction_eq (fun _ _ => h.principal.eq_one_of_smul_eq)
        (h.smul_translation_pair a z))
  refine ⟨U, τ, hU, fun _ _ he => hAU (h.principal.exists_smul_eq he), hc,
    fun x y he => ?_, fun g g' γ x y hu => heq ⟨(g, g'), γ⟩ (x, y) hu⟩
  let z : translationDomain G X := ⟨(x, y), h.principal.exists_smul_eq he⟩
  exact (congrArg (fun g : G => g • x) (hτ z)).trans (translationFunction_smul z)

end IsTwistedBundle

end TopComb
