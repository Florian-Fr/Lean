module

public import TopComb.TransformationGroups.UniversalTwistedQuotient

/-!
# Chapter I, Section 8. Comparisons of classifying spaces and the Borel construction

T. tom Dieck, *Transformation Groups* (1987), I(8.15.1), (8.17) and (8.18), pp. 60–62.
Here `EG` is Milnor's countable join, `BG` its orbit space, and `EΓ ×_Γ X` the orbit
space of the diagonal left action. An object of `G-Bun` has a `G`-map to `EG`. The
equivalent numeration by group coordinates is `MilnorJoin.isNumerablePrincipal_iff`,
and `MilnorJoin.exists_map_of_charts` supplies this condition from any numerable atlas.
-/

@[expose] public section

open TopComb TopComb.MilnorJoin TopComb.TwistedBundle MulAction TauCeti

namespace TomDieck

/-- **Proposition I.(8.15.1)** (p. 60). The map `j` covered by the fixed comparison
`EG → E(Γ,G)` and `J = id ×_Γ j` are homotopy equivalences. -/
theorem proposition_I_8_15_1 (Γ G : Type*) [Group Γ] [Group G] [TopologicalSpace Γ]
    [TopologicalSpace G] [IsTopologicalGroup Γ] [IsTopologicalGroup G]
    [CompactSpace Γ] [T2Space G] :
    let α : Γ →* MulAut G := 1
    letI := leftAction α (JoinTotal α)
    letI := rightAction α (JoinTotal α)
    letI := joinBaseAction α
    letI := trivialAction Γ (Base G)
    ∃ (F : C(MilnorJoin G, JoinTotal α)) (j : ContinuousMap.HomotopyEquiv (Base G) (JoinBase α))
      (J : ContinuousMap.HomotopyEquiv (BalancedProduct Γ (MilnorJoin Γ) (Base G))
        (BalancedProduct Γ (MilnorJoin Γ) (JoinBase α))),
      (∀ (g : G) x, F (g • x) = g • F x) ∧ (∀ (γ : Γ) x, γ • F x = F x) ∧
      (∀ x, j (proj G x) = joinProj α (F x)) ∧ (∀ (γ : Γ) b, γ • j b = j b) ∧
      ∀ e b, J (BalancedProduct.mk Γ e b) = BalancedProduct.mk Γ e (j b) :=
  exists_comparisons Γ G

section Quotient

variable {Γ G E X : Type*} [Group Γ] [Group G] [TopologicalSpace Γ] [TopologicalSpace G]
  [TopologicalSpace E] [TopologicalSpace X] [MulAction G E] [MulAction Γ E] [MulAction Γ X]
  {p : E → X} (h : IsTwistedBundle (1 : Γ →* MulAut G) p) [IsTopologicalGroup Γ]

local notation "α₀" => (1 : Γ →* MulAut G)

/-- **Proposition I.(8.17), quotient bundle** (p. 61). The quotient is a numerable
principal space, with canonical identification of its base with `X/Γ`. -/
theorem proposition_I_8_17_quotient [CompactSpace Γ]
    (hn : h.IsNumerable) (hx : IsNumerablePrincipal Γ X) :
    letI := quotientAction h
    IsNumerablePrincipal G (orbitRel.Quotient Γ E) ∧
      ∀ x : E, quotientBase h (Quotient.mk _ (Quotient.mk _ x)) = Quotient.mk _ (p x) :=
  quotient_numerable h hn hx

/-- **Proposition I.(8.17)** (p. 61). The classifying maps can be chosen for the
original and quotient bundles. The two routes through the square are homotopic.
The formula for `u` is the pair `[l,k']` in the balanced product with trivial
action on `BG`. Here `l` denotes the lift to `EΓ` of the classifying map of `X`. -/
theorem proposition_I_8_17 [CompactSpace Γ] [IsTopologicalGroup G] [T2Space G]
    (hn : h.IsNumerable) (hx : IsNumerablePrincipal Γ X) :
    letI := leftAction α₀ (JoinTotal α₀)
    letI := rightAction α₀ (JoinTotal α₀)
    letI := joinBaseAction α₀
    letI := trivialAction Γ (Base G)
    ∃ (F : C(MilnorJoin G, JoinTotal α₀)) (j : ContinuousMap.HomotopyEquiv (Base G) (JoinBase α₀))
      (J : ContinuousMap.HomotopyEquiv (BalancedProduct Γ (MilnorJoin Γ) (Base G))
        (BalancedProduct Γ (MilnorJoin Γ) (JoinBase α₀)))
      (l : C(X, MilnorJoin Γ)) (K : C(E, JoinTotal α₀)) (k : C(X, JoinBase α₀))
      (L : C(E, MilnorJoin G)) (k' : C(orbitRel.Quotient Γ X, Base G))
      (r : ContinuousMap.HomotopyEquiv (BalancedProduct Γ (MilnorJoin Γ) X)
        (orbitRel.Quotient Γ X))
      (u : C(orbitRel.Quotient Γ X, BalancedProduct Γ (MilnorJoin Γ) (Base G)))
      (hk : IsJoinMap h K k),
      (∀ (g : G) x, F (g • x) = g • F x) ∧ (∀ (γ : Γ) x, γ • F x = F x) ∧
      (∀ x, j (proj G x) = joinProj α₀ (F x)) ∧ (∀ (γ : Γ) b, γ • j b = j b) ∧
      (∀ e b, J (BalancedProduct.mk Γ e b) = BalancedProduct.mk Γ e (j b)) ∧
      (∀ (γ : Γ) x, l (γ • x) = γ • l x) ∧
      (∀ (g : G) x, L (g • x) = g • L x) ∧ (∀ (γ : Γ) x, L (γ • x) = L x) ∧
      (∀ x, proj G (L x) = k' (Quotient.mk _ (p x))) ∧
      (∀ e x, r (BalancedProduct.mk Γ e x) = Quotient.mk _ x) ∧
      (∀ x, u (Quotient.mk _ x) = BalancedProduct.mk Γ (l x) (k' (Quotient.mk _ x))) ∧
      (∀ x, trivialBorel Γ (Base G) (u (Quotient.mk _ x)) =
        (proj Γ (l x), k' (Quotient.mk _ x))) ∧
      (borelMap k hk.2.1).Homotopic (J.toFun.comp (u.comp r.toFun)) := by
  obtain ⟨F, j, J, he, hf, hj, hfix, hJ⟩ := exists_comparisons Γ G
  obtain ⟨l, hl⟩ := hx
  obtain ⟨K, k, hk⟩ := exists_join_bundle_map h hn
  obtain ⟨L, k', hL, hi, hc⟩ := quotient_classifying_map h hn l hl
  obtain ⟨r, u, hr, hu, hsq⟩ := comparison_square h F j.toFun he hf hj hfix l hl
    K k hk L k' hL hi hc J.toFun hJ
  refine ⟨F, j, J, l, K, k, L, k', r, u, hk, he, hf, hj, hfix, hJ, hl, hL, hi, hc, hr, hu, ?_, hsq⟩
  intro x
  rw [hu]
  exact trivialBorel_mk _ _

end Quotient

variable {G X Y : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [TopologicalSpace Y] [MulAction G X] [MulAction G Y]

/-- **Proposition I.(8.18)(i)** (p. 62). A morphism of numerable principal spaces
inducing a homotopy equivalence on orbit spaces is a `G`-homotopy equivalence. -/
theorem proposition_I_8_18_i [IsTopologicalGroup G] [ContinuousSMul G X] [ContinuousSMul G Y]
    (hX : IsNumerablePrincipal G X) (hY : IsNumerablePrincipal G Y)
    (f : C(X, Y)) (hf : ∀ (g : G) x, f (g • x) = g • f x)
    (b : ContinuousMap.HomotopyEquiv (orbitRel.Quotient G X) (orbitRel.Quotient G Y))
    (hb : ∀ x, b (Quotient.mk _ x) = Quotient.mk _ (f x)) :
    IsEquivariantHomotopyEquiv G f :=
  equiv_of_orbits hX hY f hf b hb

/-- **Proposition I.(8.18)(ii)** (p. 62). For an equivariant map which is an ordinary
homotopy equivalence, `id × f` on products with `EG` is a `G`-homotopy equivalence. -/
theorem proposition_I_8_18_ii [IsTopologicalGroup G] [ContinuousSMul G X] [ContinuousSMul G Y]
    (f : ContinuousMap.HomotopyEquiv X Y) (hf : ∀ (g : G) x, f (g • x) = g • f x) :
    IsEquivariantHomotopyEquiv G ((ContinuousMap.id (MilnorJoin G)).prodMap f.toFun) :=
  prod_equiv f hf

/-- **Proposition I.(8.18)(iii)** (p. 62). Projection `EG × X → X` is a `G`-homotopy
equivalence for a numerable principal space. -/
theorem proposition_I_8_18_iii (hX : IsNumerablePrincipal G X) :
    IsEquivariantHomotopyEquiv G (ContinuousMap.snd : C(MilnorJoin G × X, X)) :=
  snd_equiv hX

end TomDieck
