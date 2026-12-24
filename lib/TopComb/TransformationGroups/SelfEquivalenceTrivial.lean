module

public import TopComb.TransformationGroups.SelfEquivalenceTheorem

/-!
# Self-equivalences of `Y(ρ, (Q, f))` for trivial `ρ`: Proposition V.7.2 and Corollary V.7.3

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Proposition V.7.2 and Corollary V.7.3 (pp. 262–263). Let the principal `N`-bundle `P → X₁`,
`N = N(H)/H`, be trivial, `e : N × X₁ ≅ P`, `e(n n', x) = n e(n', x)`. Its automorphisms are the
right translations `e(n, x) ↦ e(n g(x), x)` by maps `g : X₁ → N`.

* `TopComb.preserves_reduction_iff`: Proposition V.7.2. If `e(n, b) ∈ f(Q)` (`τ(b) = S n`), right
  translation by `m` on the fibre over `b ∈ B₁` carries `f(Q)` into itself if and only if
  `m ∈ n⁻¹ S n = τ(b)⁻¹ S τ(b)`.
* `TopComb.pairAut`, `TopComb.pairSecondClassAut`: the automorphism given by a map of pairs
  `g : (X₁, B₁) → (N, S)` when `e(1, b) ∈ f(Q)` for all `b` (`τ` constant `S`).
* `TopComb.pairClassesEquiv`: `[X₁, B₁; N, S] ≅ π₀Γ(Map^G(ρ, ρ); S-Map^G(ξ, ξ))`.
* `TopComb.exists_pairClasses_equiv_selfEquivalenceClasses`: Corollary V.7.3,
  `[X₁, B₁; N, S] ≅ π₀Homeo_X^G(Y)`.
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction TauCeti
open scoped unitInterval TopComb.SecondClassification

namespace TopComb

section Trivial

attribute [local instance] balancedProductSMulLeft

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H K : Subgroup G} (hHK : H ≤ K)
  {B X : Type*} [TopologicalSpace B] [TopologicalSpace X] (c : BoundaryCollar B X)
  {P : Type*} [TopologicalSpace P] [MulAction (NormalizerQuotient H) P] {pP : P → c.regular}
  (hP : HasEquivariantCharts (NormalizerQuotient H) pP)
  {Q : Type*} [TopologicalSpace Q] [MulAction (normalizerInfQuotient hHK) Q] {pQ : Q → B}
  {f : Q → regularTop c hP}
  (hf : IsReduction (normalizerInfQuotient hHK) pQ (regularTopProj c hP) f)
  (e : NormalizerQuotient H × c.regular ≃ₜ P)
  (he : ∀ n n' x, e (n * n', x) = n • e (n', x)) (hep : ∀ n x, pP (e (n, x)) = x)

set_option quotPrecheck false in
local notation "N" => NormalizerQuotient H
set_option quotPrecheck false in
local notation "S" => normalizerInfQuotient hHK

omit [IsTopologicalGroup G] in
include hf he hep in
/-- **The fibre of `f(Q)` in a trivialization**: if `f(q₀) = e(n, b)`, then
`f(Q_b) = {e(s n, b) : s ∈ S}`. -/
theorem exists_reduction_eq {b : B} {n : N} {q₀ : Q} (hq₀ : (f q₀ : P) = e (n, c.top b)) {q : Q}
    (hq : pQ q = b) : ∃ s : S, (f q : P) = e ((s : N) * n, c.top b) := by
  have hb : pQ q₀ = b := c.isEmbedding_top.injective (by
    rw [← pP_reduction hHK c hP hf, hq₀, hep])
  obtain ⟨s, hs⟩ := hf.hasEquivariantCharts.exists_smul_eq (hb.trans hq.symm)
  refine ⟨s, ?_⟩
  rw [← hs, coe_reduction_smul hHK c hP hf, hq₀, he]

omit [IsTopologicalGroup G] in
include hf he hep in
/-- **Proposition V.7.2** (Bredon, *Introduction to Compact Transformation Groups*, p. 262). Let
`ρ` be trivial, `e : N × X₁ ≅ P`, so that the automorphisms of `P` are the right translations by
maps `X₁ → N`, and let `e(n, b) ∈ f(Q)` over `b ∈ B₁`, so that `τ(b) = S n`. Then right
translation by `m ∈ N` on the fibre over `b` carries `f(Q)` into itself, that is, `m` lies in the
fibre of the `S`-subbundle `S-Map^G(ξ, ξ)` at `b`, if and only if `m ∈ τ(b)⁻¹ S τ(b) = n⁻¹ S n`. -/
theorem preserves_reduction_iff {b : B} {n : N} (hn : e (n, c.top b) ∈ range fun q => (f q : P))
    (m : N) :
    (∀ q, pQ q = b → ∃ q', e ((e.symm (f q)).1 * m, c.top b) = f q') ↔
      ∃ s ∈ S, m = n⁻¹ * s * n := by
  obtain ⟨q₀, hq₀⟩ := hn
  replace hq₀ : (f q₀ : P) = e (n, c.top b) := hq₀
  have hb : pQ q₀ = b := c.isEmbedding_top.injective (by
    rw [← pP_reduction hHK c hP hf, hq₀, hep])
  refine ⟨fun h => ?_, fun ⟨s, hs, hm⟩ q hq => ?_⟩
  · obtain ⟨q', hq'⟩ := h q₀ hb
    rw [hq₀, Homeomorph.symm_apply_apply] at hq'
    have hb' : pQ q' = b := c.isEmbedding_top.injective (by
      rw [← pP_reduction hHK c hP hf, ← hq', hep])
    obtain ⟨s, hs⟩ := exists_reduction_eq hHK c hP hf e he hep hq₀ hb'
    rw [hs] at hq'
    have h1 := congrArg Prod.fst (e.injective hq')
    refine ⟨s, s.2, ?_⟩
    change n * m = (s : N) * n at h1
    rw [mul_assoc, ← h1, inv_mul_cancel_left]
  · obtain ⟨s', hs'⟩ := exists_reduction_eq hHK c hP hf e he hep hq₀ hq
    refine ⟨(s' * ⟨s, hs⟩ : S) • q₀, ?_⟩
    rw [hs', Homeomorph.symm_apply_apply, coe_reduction_smul hHK c hP hf, hq₀, ← he, hm]
    congr 2
    simp only [Subgroup.coe_mul, mul_assoc, mul_inv_cancel_left]

/-- **The automorphism `e(n, x) ↦ e(n g(x), x)`** of the trivial bundle `P` given by a map
`g : X₁ → N`. -/
def pairAut (g : C(c.regular, N)) : C(P, P) :=
  ⟨fun p => e ((e.symm p).1 * g (e.symm p).2, (e.symm p).2),
    e.continuous.comp (((continuous_fst.comp e.symm.continuous).mul
      (g.continuous.comp (continuous_snd.comp e.symm.continuous))).prodMk
        (continuous_snd.comp e.symm.continuous))⟩

omit [MulAction N P] in
theorem pairAut_apply_e (g : C(c.regular, N)) (n : N) (x : c.regular) :
    pairAut c e g (e (n, x)) = e (n * g x, x) := by
  change e ((e.symm (e (n, x))).1 * g (e.symm (e (n, x))).2, (e.symm (e (n, x))).2) = _
  rw [Homeomorph.symm_apply_apply]

include he in
theorem pairAut_smul (g : C(c.regular, N)) (k : N) (p : P) :
    pairAut c e g (k • p) = k • pairAut c e g p := by
  obtain ⟨⟨n, x⟩, rfl⟩ := e.surjective p
  rw [← he, pairAut_apply_e, pairAut_apply_e, ← he, mul_assoc]

omit [MulAction N P] in
include hep in
theorem pP_pairAut (g : C(c.regular, N)) (p : P) : pP (pairAut c e g p) = pP p := by
  obtain ⟨⟨n, x⟩, rfl⟩ := e.surjective p
  rw [pairAut_apply_e, hep, hep]

omit [MulAction N P] in
theorem pairAut_pairAut_inv (g : C(c.regular, N)) (p : P) :
    pairAut c e ⟨fun x => (g x)⁻¹, g.continuous.inv⟩ (pairAut c e g p) = p := by
  obtain ⟨⟨n, x⟩, rfl⟩ := e.surjective p
  rw [pairAut_apply_e, pairAut_apply_e]
  change e (n * g x * (g x)⁻¹, x) = _
  rw [mul_inv_cancel_right]

omit [MulAction N P] in
theorem pairAut_inv_pairAut (g : C(c.regular, N)) (p : P) :
    pairAut c e g (pairAut c e ⟨fun x => (g x)⁻¹, g.continuous.inv⟩ p) = p := by
  obtain ⟨⟨n, x⟩, rfl⟩ := e.surjective p
  rw [pairAut_apply_e, pairAut_apply_e]
  change e (n * (g x)⁻¹ * g x, x) = _
  rw [inv_mul_cancel_right]

include hf he hep in
/-- **Maps of pairs `(X₁, B₁) → (N, S)` give automorphisms carrying `f(Q)` into itself** when
`e(1, b) ∈ f(Q)` for all `b ∈ B₁`. -/
theorem isReductionAut_pairAut (hef : ∀ b, e (1, c.top b) ∈ range fun q => (f q : P))
    (g : PairMap c.regular N (range c.top) (S : Set N)) :
    IsReductionAut (T := N) pP (fun q => (f q : P)) (pairAut c e g.1) := by
  refine ⟨⟨⟨⟨⟨pairAut c e g.1, pairAut c e ⟨fun x => (g.1 x)⁻¹, g.1.continuous.inv⟩,
    pairAut_pairAut_inv c e g.1, pairAut_inv_pairAut c e g.1⟩, (pairAut c e g.1).continuous,
    (pairAut c e _).continuous⟩, pairAut_smul c e he g.1, pP_pairAut c e hep g.1⟩, rfl⟩,
    fun q => ?_⟩
  obtain ⟨q₀, hq₀⟩ := hef (pQ q)
  replace hq₀ : (f q₀ : P) = e (1, c.top (pQ q)) := hq₀
  obtain ⟨s, hs⟩ := exists_reduction_eq hHK c hP hf e he hep hq₀ rfl
  have hg : g.1 (c.top (pQ q)) ∈ S := g.2 (mem_range_self _)
  refine ⟨(s * ⟨_, hg⟩ : S) • q₀, ?_⟩
  change pairAut c e g.1 (f q : P) = (f ((s * ⟨_, hg⟩ : S) • q₀) : P)
  rw [hs, pairAut_apply_e, coe_reduction_smul hHK c hP hf, hq₀, ← he, mul_one, mul_one]
  rfl

/-- **The automorphism of `P` given by a map of pairs** `g : (X₁, B₁) → (N, S)`,
`e(n, x) ↦ e(n g(x), x)`, for `e(1, b) ∈ f(Q)` (`τ` constant `S`). -/
def pairSecondClassAut (hef : ∀ b, e (1, c.top b) ∈ range fun q => (f q : P))
    (g : PairMap c.regular N (range c.top) (S : Set N)) : SecondClassAut c hP f :=
  ⟨pairAut c e g.1, isReductionAut_pairAut hHK c hP hf e he hep hef g⟩

omit [IsTopologicalGroup G] in
include hf he hep in
/-- An automorphism `φ` of `P` carrying `f(Q)` into itself is the right translation by the map
`x ↦ e⁻¹(φ(e(1, x)))₁` of pairs `(X₁, B₁) → (N, S)`. -/
theorem mapsTo_autPair (hef : ∀ b, e (1, c.top b) ∈ range fun q => (f q : P))
    (φ : SecondClassAut c hP f) :
    MapsTo (fun x => (e.symm (φ.1 (e (1, x)))).1) (range c.top) (S : Set N) := by
  rintro _ ⟨b, rfl⟩
  obtain ⟨q₀, hq₀⟩ := hef b
  replace hq₀ : (f q₀ : P) = e (1, c.top b) := hq₀
  obtain ⟨q', hq'⟩ := φ.2.2 q₀
  replace hq' : φ.1 (f q₀ : P) = (f q' : P) := hq'
  have hb' : pQ q' = b := c.isEmbedding_top.injective (by
    rw [← pP_reduction hHK c hP hf, ← hq', φ.2.proj, hq₀, hep])
  obtain ⟨s, hs⟩ := exists_reduction_eq hHK c hP hf e he hep hq₀ hb'
  change (e.symm (φ.1 (e (1, c.top b)))).1 ∈ (S : Set N)
  rw [← hq₀, hq', hs, Homeomorph.symm_apply_apply, mul_one]
  exact s.2

/-- The map of pairs `x ↦ e⁻¹(φ(e(1, x)))₁` given by an automorphism `φ`. -/
def autPair (hef : ∀ b, e (1, c.top b) ∈ range fun q => (f q : P))
    (φ : SecondClassAut c hP f) : PairMap c.regular N (range c.top) (S : Set N) :=
  ⟨⟨fun x => (e.symm (φ.1 (e (1, x)))).1, continuous_fst.comp (e.symm.continuous.comp
    (φ.1.continuous.comp (e.continuous.comp (continuous_const.prodMk continuous_id))))⟩,
    mapsTo_autPair hHK c hP hf e he hep hef φ⟩

omit [IsTopologicalGroup G] [MulAction N P] in
include hep in
theorem e_symm_snd (p : P) : (e.symm p).2 = pP p := by
  obtain ⟨⟨n, x⟩, rfl⟩ := e.surjective p
  rw [Homeomorph.symm_apply_apply, hep]

include he hep in
theorem pairAut_autPair (hef : ∀ b, e (1, c.top b) ∈ range fun q => (f q : P))
    (φ : SecondClassAut c hP f) (p : P) :
    pairAut c e (autPair hHK c hP hf e he hep hef φ).1 p = φ.1 p := by
  obtain ⟨⟨n, x⟩, rfl⟩ := e.surjective p
  rw [pairAut_apply_e]
  change e (n * (e.symm (φ.1 (e (1, x)))).1, x) = φ.1 (e (n, x))
  have hx : (e.symm (φ.1 (e (1, x)))).2 = x := by rw [e_symm_snd c e hep, φ.2.proj, hep]
  conv_rhs => rw [← mul_one n, he, φ.2.smul, ← e.apply_symm_apply (φ.1 (e (1, x))), ← he]
  rw [hx]

theorem autPair_pairSecondClassAut (hef : ∀ b, e (1, c.top b) ∈ range fun q => (f q : P))
    (g : PairMap c.regular N (range c.top) (S : Set N)) :
    autPair hHK c hP hf e he hep hef (pairSecondClassAut hHK c hP hf e he hep hef g) = g := by
  refine Subtype.ext (ContinuousMap.ext fun x => ?_)
  change (e.symm (pairAut c e g.1 (e (1, x)))).1 = g.1 x
  rw [pairAut_apply_e, Homeomorph.symm_apply_apply, one_mul]

theorem pairSecondClassAut_autPair (hef : ∀ b, e (1, c.top b) ∈ range fun q => (f q : P))
    (φ : SecondClassAut c hP f) :
    pairSecondClassAut hHK c hP hf e he hep hef (autPair hHK c hP hf e he hep hef φ) = φ :=
  Subtype.ext (ContinuousMap.ext fun p => pairAut_autPair hHK c hP hf e he hep hef φ p)

/-- Homotopic maps of pairs give homotopic automorphisms. -/
theorem pairSecondClassAut_rel (hef : ∀ b, e (1, c.top b) ∈ range fun q => (f q : P))
    {g₀ g₁ : PairMap c.regular N (range c.top) (S : Set N)}
    (h : (pairSetoid c.regular N (range c.top) (S : Set N)).r g₀ g₁) :
    (reductionAutSetoid (T := N) pP fun q => (f q : P)).r
      (pairSecondClassAut hHK c hP hf e he hep hef g₀)
      (pairSecondClassAut hHK c hP hf e he hep hef g₁) := by
  obtain ⟨F⟩ := h
  let g : I → PairMap c.regular N (range c.top) (S : Set N) := fun t => ⟨F.toHomotopy.curry t,
    F.prop t⟩
  refine ⟨⟨⟨⟨fun p => pairAut c e (g p.1).1 p.2, e.continuous.comp
    (((continuous_fst.comp (e.symm.continuous.comp continuous_snd)).mul
      (F.continuous.comp (continuous_fst.prodMk
        (continuous_snd.comp (e.symm.continuous.comp continuous_snd))))).prodMk
          (continuous_snd.comp (e.symm.continuous.comp continuous_snd)))⟩,
    fun p => ?_, fun p => ?_⟩, fun t => isReductionAut_pairAut hHK c hP hf e he hep hef (g t)⟩⟩
  · change pairAut c e (g 0).1 p = pairAut c e g₀.1 p
    congr 2
    exact ContinuousMap.ext fun x => F.apply_zero x
  · change pairAut c e (g 1).1 p = pairAut c e g₁.1 p
    congr 2
    exact ContinuousMap.ext fun x => F.apply_one x

omit [IsTopologicalGroup G] in
/-- Homotopic automorphisms give homotopic maps of pairs. -/
theorem autPair_rel (hef : ∀ b, e (1, c.top b) ∈ range fun q => (f q : P))
    {φ₀ φ₁ : SecondClassAut c hP f}
    (h : (reductionAutSetoid (T := N) pP fun q => (f q : P)).r φ₀ φ₁) :
    (pairSetoid c.regular N (range c.top) (S : Set N)).r (autPair hHK c hP hf e he hep hef φ₀)
      (autPair hHK c hP hf e he hep hef φ₁) := by
  obtain ⟨F⟩ := h
  let φ : I → SecondClassAut c hP f := fun t => ⟨F.toHomotopy.curry t, F.prop t⟩
  refine ⟨⟨⟨⟨fun p => (autPair hHK c hP hf e he hep hef (φ p.1)).1 p.2,
    continuous_fst.comp (e.symm.continuous.comp (F.continuous.comp (continuous_fst.prodMk
      (e.continuous.comp (continuous_const.prodMk continuous_snd)))))⟩,
    fun x => ?_, fun x => ?_⟩, fun t => (autPair hHK c hP hf e he hep hef (φ t)).2⟩⟩
  · change (e.symm (F (0, e (1, x)))).1 = (e.symm (φ₀.1 (e (1, x)))).1
    rw [F.apply_zero]
  · change (e.symm (F (1, e (1, x)))).1 = (e.symm (φ₁.1 (e (1, x)))).1
    rw [F.apply_one]

/-- **`[X₁, B₁; N, S] ≅ π₀Γ(Map^G(ρ, ρ); S-Map^G(ξ, ξ))`** for `ρ` trivial and `τ` constant `S`
(Bredon, *Introduction to Compact Transformation Groups*, proof of Corollary V.7.3, p. 263). -/
def pairClassesEquiv (hef : ∀ b, e (1, c.top b) ∈ range fun q => (f q : P)) :
    PairClasses c.regular N (range c.top) (S : Set N) ≃
      ReductionAutClasses (T := N) pP (fun q => (f q : P)) where
  toFun := Quotient.map (pairSecondClassAut hHK c hP hf e he hep hef)
    fun _ _ h => pairSecondClassAut_rel hHK c hP hf e he hep hef h
  invFun := Quotient.map (autPair hHK c hP hf e he hep hef)
    fun _ _ h => autPair_rel hHK c hP hf e he hep hef h
  left_inv x := by
    induction x using Quotient.inductionOn with
    | h g => exact congrArg (Quotient.mk _) (autPair_pairSecondClassAut hHK c hP hf e he hep hef g)
  right_inv x := by
    induction x using Quotient.inductionOn with
    | h φ => exact congrArg (Quotient.mk _) (pairSecondClassAut_autPair hHK c hP hf e he hep hef φ)

variable [CompactSpace G] {τ : X → OrbitType G}
  (hτH : ∀ x, (∀ b, x ≠ c.onI (b, 0)) → τ x = OrbitType.mk H)
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
  (hτK : ∀ b, τ (c.onI (b, 0)) = OrbitType.mk K)

/-- **Corollary V.7.3** (Bredon, *Introduction to Compact Transformation Groups*, p. 263). Let
`G` be a compact Lie group, `H ⊆ K` closed subgroups, `X` a hereditarily paracompact Hausdorff
space with a collar `c` of its boundary `B`, `P → X₁` a trivial principal `N`-bundle,
`e : N × X₁ ≅ P`, and `f : Q → P|B₁` a reduction to `S` with `e(1, b) ∈ f(Q)` for all `b ∈ B₁`
(`τ` constant `S`), `P` and `Q` Hausdorff. Then `g ↦ [e(n, x) ↦ e(n g(x), x)]` induces a bijection
`[X₁, B₁; N, S] ≅ π₀Homeo_X^G(Y(ρ, (Q, f)))`. -/
theorem exists_pairClasses_equiv_selfEquivalenceClasses [T2Space X]
    (hX : HereditarilyParacompact X) [T2Space P] [T2Space Q]
    (hef : ∀ b, e (1, c.top b) ∈ range fun q => (f q : P)) :
    ∃ F : PairClasses c.regular N (range c.top) (S : Set N) ≃
      SpaceOver.SelfEquivalenceClasses (secondClassSpaceOver hHK c hP hf hG hH hK hτK hτH),
      ∀ g, F (Quotient.mk _ g) = Quotient.mk _ (secondClassSelfEquiv hHK c hP hf hτH hG hH hK hτK
        (pairSecondClassAut hHK c hP hf e he hep hef g)) :=
  ⟨(pairClassesEquiv hHK c hP hf e he hep hef).trans (Equiv.ofBijective _
    (bijective_secondClassSelfEquivClasses hHK c hP hf hτH hG hH hK hτK hX)), fun _ => rfl⟩

end Trivial

end TopComb
