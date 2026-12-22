module

public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import TopComb.Cohomology.BorelLocalization
public import TopComb.Cohomology.LocalizationColimit
public import TopComb.Volovikov.Borel

/-!
# Chapter III, Section 3: localization

tom Dieck, *Transformation Groups*, III.3 (pp. 190–192): the algebra of localization
(Proposition (3.1): exactness, the kernel, and direct limits), spaces of finite `S`-type (3.2),
Theorem (3.3), Lemma (3.4) on products of classes vanishing on the members of an open cover,
tautness (3.5) and the localization theorem (3.6).

**Setting.** The book localizes `H*(BG)`-modules at a central multiplicative set
`S ⊆ H*(BG)`. In (3.1) the ring is a commutative ring `R`, `S` a submonoid and `S⁻¹M` is
Mathlib's `LocalizedModule S M`. In (3.4), `G` is a discrete group, `X_G` the Borel construction
of the vendored PaperLib, and cohomology is singular cohomology with coefficients in a
commutative ring `F`; the classes are of one common degree `n`. In (3.2)–(3.6), `G` is a discrete
group, `S` a multiplicative set of homogeneous classes `s ∈ Hᵈ(BG; k)` over a commutative ring `k`
(`TopComb.BorelClass`, `TopComb.IsMultiplicative`), acting on `H*_G(X; M)` by
`s y = p_X^*(s) ⌣ y`, and `S⁻¹` of a map is bijective in the elementwise sense of
`TopComb.IsBorelLocalIso`.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology TauCeti TopComb

namespace TomDieck

section Algebra

variable {R : Type*} [CommRing R] (S : Submonoid R) {M N P : Type*} [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- **Proposition (3.1)**, exactness (p. 190): localization `M ↦ S⁻¹M` is exact. -/
theorem proposition_III_3_1_exact (f : M →ₗ[R] N) (g : N →ₗ[R] P) (h : Function.Exact f g) :
    Function.Exact (LocalizedModule.map S f) (LocalizedModule.map S g) :=
  LocalizedModule.map_exact S f g h

/-- **Proposition (3.1)**, the kernel (p. 190): the kernel of `M → S⁻¹M` is the `S`-torsion of
`M`, the elements annihilated by some `s ∈ S`. -/
theorem proposition_III_3_1_ker (m : M) :
    LocalizedModule.mkLinearMap S M m = 0 ↔ ∃ s : S, s • m = 0 :=
  IsLocalizedModule.eq_zero_iff S (LocalizedModule.mkLinearMap S M)

/-- **Proposition (3.1)(iii)**, colimits (p. 190): localization commutes with direct limits: for
a directed system of `R`-modules `Gᵢ`, the map `lim S⁻¹Gᵢ → S⁻¹(lim Gᵢ)`,
`[m/s] ↦ [m]/s`, is bijective. -/
theorem proposition_III_3_1_iii {ι : Type*} [Preorder ι] [DecidableEq ι] [IsDirectedOrder ι]
    [Nonempty ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module R (G i)]
    (f : ∀ i j, i ≤ j → G i →ₗ[R] G j) [DirectedSystem G (f · · ·)] :
    (∀ i (g : G i) (s : S), localizedModuleDirectLimitMap S f
        (Module.DirectLimit.of R ι (fun i => LocalizedModule S (G i)) (localizedTransition S f) i
          (LocalizedModule.mk g s)) =
        LocalizedModule.mk (Module.DirectLimit.of R ι G f i g) s) ∧
      Function.Bijective (localizedModuleDirectLimitMap S f) :=
  ⟨localizedModuleDirectLimitMap_of_mk S f, bijective_localizedModuleDirectLimitMap S f⟩

end Algebra

section Cover

variable {G Y : Type} [Group G] [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]
  {F : Type} [CommRing F]

/-- **Lemma (3.4)** (p. 191): let `U₁, …, U_m` be an open `G`-invariant cover of `Y` and
`x_j ∈ Hⁿ_G(Y)` classes which restrict to zero in `Hⁿ_G(U_j)`. Then
`x₁ ⌣ ⋯ ⌣ x_m = 0` (the iterated product `TopComb.Volovikov.cupProd`). Stated for classes of
one common degree `n`. -/
theorem lemma_III_3_4 {n m : ℕ}
    (x : Fin m → (TopCat.of (borelSpace G Y)).singularCohomology (𝟙_ (ModuleCat.{0} F)) F
      (𝟙_ (ModuleCat.{0} F)) n)
    (U : Fin m → SubMulAction G Y) (hUo : ∀ j, IsOpen (U j : Set Y))
    (hcover : ∀ y : Y, ∃ j, y ∈ U j)
    (hx : ∀ j, TopCat.singularCohomologyMap
      (TopCat.ofHom (borelMap (Volovikov.subMulActionIncl (U j)))) n (x j) = 0) :
    Volovikov.cupProd (TopCat.of (borelSpace G Y)) n m x = 0 := by
  refine Volovikov.cupProd_eq_zero_of_iUnion_eq_univ x
    (fun j => Set.range (borelMap (Volovikov.subMulActionIncl (U j))))
    (fun j => (Volovikov.isOpenEmbedding_borelMap_subMulActionIncl (U j) (hUo j)).isOpen_range)
    ?_ (fun j => Volovikov.singularCohomologyMap_subtypeVal_range_borelMap_eq_zero (U j) (hUo j)
      _ (hx j))
  refine Set.eq_univ_of_forall fun z => ?_
  obtain ⟨⟨e, y⟩, rfl⟩ := borelMk_surjective z
  obtain ⟨j, hj⟩ := hcover y
  exact Set.mem_iUnion.mpr ⟨j, ⟨borelMk G e ⟨y, hj⟩, by simp [Volovikov.subMulActionIncl]⟩⟩

end Cover

section Localization

variable {G : Type} [Group G] {k : Type} [CommRing k] (S : Set (BorelClass G k))

/-- **Definition (3.2)** (p. 191), with the family `𝔉(S)` (p. 190): `H ∈ 𝔉(S)` if some `s ∈ S`
lies in the kernel of `H*(BG) → H*_G(G/H)`, and a `G`-space `X` is of finite `S`-type if it has a
finite open invariant cover `(U j)` with equivariant maps `U j → G/H j`, `H j ∈ 𝔉(S)`. Stated for
finite covers (the book: a numerable finite-dimensional cover with finitely many `H j`; the proof
of (3.3) reduces to a finite cover by I(6.12)), `G/H` discrete. -/
theorem definition_III_3_2 (X : Type) [TopologicalSpace X] [MulAction G X] :
    (∀ H : Subgroup G, H ∈ borelFamily k S ↔ ∃ s ∈ S, TopCat.singularCohomologyMap
      (TopCat.ofHom (borelBaseProj G (DiscreteOrbit H))) s.1 s.2 = 0) ∧
    (IsFiniteSType k S X ↔ ∃ (r : ℕ) (U : Fin r → SubMulAction G X) (H : Fin r → Subgroup G),
      (∀ j, IsOpen (U j : Set X)) ∧ (∀ x : X, ∃ j, x ∈ U j) ∧ (∀ j, H j ∈ borelFamily k S) ∧
        ∀ j, Nonempty (EquivariantMap G (U j) (DiscreteOrbit (H j)))) :=
  ⟨fun _ => Iff.rfl, Iff.rfl⟩

variable {S} {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- **Theorem (3.3)** (p. 191): if `X` is of finite `S`-type, then `S⁻¹H*_G(X; M) = 0`: some
`s ∈ S` annihilates every class of `H*_G(X; M)`. Stated for `S` multiplicative and the finite covers
of (3.2). -/
theorem theorem_III_3_3 (hS : IsMultiplicative S) (hX : IsFiniteSType k S X)
    (M : ModuleCat.{0} k) :
    ∃ s ∈ S, ∀ q (y : borelCohomology G X (ModuleCat.of k k) k M q),
      borelCupAction k M s.1 q (s.1 + q) rfl s.2 y = 0 :=
  exists_mem_borelCupAction_eq_zero hS hX M

omit [ContinuousConstSMul G X] in
/-- **Definition (3.5)** (p. 192), in the absolute form: an invariant subset `A ⊆ X` is taut with
respect to `H*_G(-; M)` if `colim_V H*_G(V; M) → H*_G(A; M)` is bijective, the colimit over the
open invariant neighbourhoods `V` of `A`: every class of `A` extends to some `V`, and a class of
`V` vanishing on `A` vanishes on some smaller `V'`. (The book uses
`colim_V H*_G(X, V) → H*_G(X, A)`; the two forms correspond under the exact sequences of the
pairs.) -/
theorem definition_III_3_5 (M : ModuleCat.{0} k) (A : SubMulAction G X) :
    IsBorelTaut M A ↔
      (∀ n (y : borelCohomology G A (ModuleCat.of k k) k M n), ∃ (V : SubMulAction G X)
        (hAV : A ≤ V), IsOpen (V : Set X) ∧ ∃ x : borelCohomology G V (ModuleCat.of k k) k M n,
          borelCohomologyMap (subMulActionInclOfLE hAV) n x = y) ∧
      ∀ (V : SubMulAction G X) (hAV : A ≤ V), IsOpen (V : Set X) →
        ∀ n (x : borelCohomology G V (ModuleCat.of k k) k M n),
          borelCohomologyMap (subMulActionInclOfLE hAV) n x = 0 →
          ∃ (V' : SubMulAction G X) (_ : A ≤ V') (hV'V : V' ≤ V), IsOpen (V' : Set X) ∧
            borelCohomologyMap (subMulActionInclOfLE hV'V) n x = 0 :=
  Iff.rfl

/-- **The localization theorem (3.6)** (p. 192): let `A ⊆ X` be closed, invariant and taut, and
`X ∖ A` of finite `S`-type. Then the inclusion `A → X` induces an isomorphism
`S⁻¹H*_G(X; M) ≅ S⁻¹H*_G(A; M)`: the kernel of `H*_G(X; M) → H*_G(A; M)` is `S`-torsion, and for
every class `y` of `A` some `s y`, `s ∈ S`, is the restriction of a class of `X`. Stated for a
discrete group `G`, `S` multiplicative, tautness in the absolute form (3.5) and the finite covers
of (3.2). -/
theorem theorem_III_3_6 (hS : IsMultiplicative S) (M : ModuleCat.{0} k) {A : SubMulAction G X}
    (hA : IsClosed (A : Set X)) (htaut : IsBorelTaut M A)
    (hXA : IsFiniteSType k S (subMulActionCompl A)) :
    (∀ n (x : borelCohomology G X (ModuleCat.of k k) k M n),
      borelCohomologyMap (Volovikov.subMulActionIncl A) n x = 0 →
        ∃ s ∈ S, borelCupAction k M s.1 n (s.1 + n) rfl s.2 x = 0) ∧
    ∀ n (y : borelCohomology G A (ModuleCat.of k k) k M n), ∃ s ∈ S,
      ∃ x : borelCohomology G X (ModuleCat.of k k) k M (s.1 + n),
        borelCohomologyMap (Volovikov.subMulActionIncl A) (s.1 + n) x =
          borelCupAction k M s.1 n (s.1 + n) rfl s.2 y :=
  borelLocalization M hS hA htaut hXA

end Localization

end TomDieck
