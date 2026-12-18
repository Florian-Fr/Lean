module

public import TopComb.Cech.SmithNaturality
public import TopComb.Smith.FreeActions

@[expose] public section

/-!
# Free actions on Čech cohomology spheres

Bredon, *Introduction to Compact Transformation Groups*, Section III.8 (pp. 148–149), in Čech
cohomology, for finitistic paracompact Hausdorff spaces.

* **`π^*` and the comparison with open coverings**
  (`Cech.orbitProjectionCohomology_comp_cohomologyIsoCovering_hom`).
* **Free actions of prime order** (`X^G = ∅`): (7.6) reads `Ȟⁿ_σ(X, A) ≅ Ȟⁿ(X*, A*)`
  (`Cech.smithSigmaOrbitCohomologyIsoOfIsEmpty`); `π^* : Ȟ⁰(X*, A*) → Ȟ⁰(X, A)` is injective
  (`Cech.injective_orbitProjectionCohomology_zero_of_isEmpty`), and `π^* : Ȟⁿ(X*, A*) → Ȟⁿ(X, A)`
  vanishes when `G` acts trivially on `Ȟⁿ(X, A; 𝔽_p)` and `Ȟⁿ⁺¹_τ(X, A; 𝔽_p) = 0`
  (`Cech.orbitProjectionCohomology_eq_zero_of_isEmpty`).
* **The chain of Smith sequences** (`Cech.false_of_smith_chain`): the argument of Bredon, p. 148,
  for an equivariant map `f : X → Y` of free `G`-spaces, `G` of prime order.
* **Theorem III.8.1** (`Cech.not_free_of_card_eq_prime_sq`, `Cech.not_free_zmod_prod`):
  `ℤ_p ⊕ ℤ_p` does not act freely on a finitistic mod `p` Čech cohomology sphere.
* **Theorem III.8.2** (`Cech.isCyclic_of_free`, `Cech.isCyclic_of_free_of_isIntCohomologySphere`):
  abelian subgroups of a finite group acting freely on a finitistic integral Čech cohomology
  sphere are cyclic; an integral Čech cohomology sphere (`Cech.IsIntCohomologySphere`) is a mod `p`
  Čech cohomology sphere for every prime `p` (`Cech.IsIntCohomologySphere.isModCohomologySphere`).
* **Remark on p. 148** (`Cech.card_le_two_of_free_of_even`,
  `Cech.card_le_two_of_free_of_isIntCohomologySphere`): a finite group acting freely on a
  finitistic Čech cohomology sphere of even dimension has order at most `2`, by Euler
  characteristics (Theorem III.7.10).
-/

noncomputable section

open Set CategoryTheory Limits MulAction
open scoped Pointwise

namespace TopComb.Cech

universe u v

section OrbitProjection

variable {G : Type*} [Group G] [Finite G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] [ParacompactSpace X] [T2Space X] {A : Set X} {R : Type v}
  [CommRing R] (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **`π^*` over `G`-coverings and over open coverings**: the map
`π^* : Ȟⁿ(X*, A*; M) → Ȟⁿ(X, A; M)` of (7.8) (`Cech.orbitProjectionCohomology`, with values in the
colimit over the `G`-coverings) followed by Theorem III.6.1 is the map of the orbit map
(`Cech.quotientProjCohomologyMap`). -/
theorem orbitProjectionCohomology_comp_cohomologyIsoCovering_hom :
    orbitProjectionCohomology (A := A) M n ≫ (cohomologyIsoCovering (G := G) .rel A M n).hom =
      quotientProjCohomologyMap G A M n := by
  rw [← cancel_epi (orbitCohomologyIso A M n).hom]
  refine colimit.hom_ext fun 𝒰 => ?_
  rw [ι_orbitCohomologyIso_hom_quotientProjCohomologyMap, ← Category.assoc,
    ← Category.assoc, Category.assoc (colimit.ι _ _), ι_orbitProjectionCohomology]
  exact Category.assoc _ _ _

end OrbitProjection

section FreeOrbit

variable {G : Type*} [Group G] [Finite G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] [ParacompactSpace X] [T2Space X] {A : Set X}
  (hA : ∀ g : G, g • A ⊆ A) {p : ℕ} [Fact p.Prime] {g : G} (M : ModuleCat.{u} (ZMod p))
  (hG : Nat.card G = p) (hg : ∀ h : G, h ∈ Subgroup.zpowers g)

omit [Finite G] [TopologicalSpace X] [ContinuousConstSMul G X] [ParacompactSpace X]
  [T2Space X] in
/-- `π(A ∪ X^G) = π(A)` for a free action. -/
theorem image_union_fixedPoints_of_isEmpty [IsEmpty (fixedPoints G X)] :
    Quotient.mk (orbitRel G X) '' (A ∪ fixedPoints G X) = Quotient.mk (orbitRel G X) '' A := by
  rw [show fixedPoints G X = ∅ from eq_empty_of_isEmpty _, union_empty]

/-- **(7.6) for a free action** (Bredon, (7.6), p. 143, with `X^G = ∅`):
`Ȟⁿ_σ(X, A; M) ≅ Ȟⁿ(X*, A*; M)`, `σ = τ^{p-1}`. -/
def smithSigmaOrbitCohomologyIsoOfIsEmpty [IsEmpty (fixedPoints G X)] (n : ℕ) :
    smithCohomology G X hA .rel p g (p - 1) M n ≅
      cohomology PUnit.{1} (orbitRel.Quotient G X) (Quotient.mk (orbitRel G X) '' A) M n :=
  smithSigmaOrbitCohomologyIso hA M hG hg n ≪≫
    eqToIso (congrArg (fun S => cohomology PUnit.{1} (orbitRel.Quotient G X) S M n)
      image_union_fixedPoints_of_isEmpty)

variable [IsEmpty (fixedPoints G X)] (hAc : IsClosed A)

include hAc in
/-- For a free action, `Ȟⁿ(X*, A* ∪ X^G; 𝔽_p) → Ȟⁿ(X*, A*; 𝔽_p)` is onto: the next term of the
sequence of the triple is `Ȟⁿ(X^G, A^G) = 0`. -/
theorem surjective_orbitTripleProjection_of_isEmpty (n : ℕ) :
    Function.Surjective
      (orbitTripleProjection hA (Smith.fieldCoeff.{0, u} (ZMod p)) n).hom := fun z => by
  have : Subsingleton (cohomology PUnit.{1} ↥(fixedPoints G X) (Subtype.val ⁻¹' A)
      (Smith.fieldCoeff.{0, u} (ZMod p)) n) :=
    Smith.subsingleton_of_rankENat_eq_zero (rankENat_cohomology_of_isEmpty p _ n)
  exact (exact_orbitTripleProjection_restriction hA _ hAc n z).mp (Subsingleton.elim _ _)

include hA hG hg hAc in
/-- **`π^*` is injective in degree `0` for a free action** (Bredon, (7.8), p. 143):
`π^* : Ȟ⁰(X*, A*; 𝔽_p) → Ȟ⁰(X, A; 𝔽_p)`. -/
theorem injective_orbitProjectionCohomology_zero_of_isEmpty :
    Function.Injective
      (orbitProjectionCohomology (G := G) (A := A) (Smith.fieldCoeff.{0, u} (ZMod p)) 0).hom := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
  obtain ⟨w, rfl⟩ := surjective_orbitTripleProjection_of_isEmpty hA hAc 0 z
  have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (orbitTripleProjection_comp_orbitProjectionCohomology hA
      (Smith.fieldCoeff.{0, u} (ZMod p)) hG hg 0)) w
  change (orbitProjectionCohomology _ 0).hom ((orbitTripleProjection hA _ 0).hom w) = _ at e
  rw [hz] at e
  have hw := injective_smithCohomologyProjection_zero hA .rel p _ hG hg
    (Smith.one_le_prime_sub_one p) le_rfl (e.symm.trans (map_zero _).symm)
  have hw0 : w = 0 := (smithSigmaOrbitCohomologyIso hA _ hG hg 0).toLinearEquiv.symm.injective
    (hw.trans (map_zero _).symm)
  rw [hw0, map_zero]

include hA hG hg hAc in
/-- **`π^*` vanishes in degree `n` for a free action with trivial action on `Ȟⁿ(X, A)`**
(Bredon, p. 148): if `g^*` is the identity on `Ȟⁿ(X, A; 𝔽_p)` and `Ȟⁿ⁺¹_τ(X, A; 𝔽_p) = 0`, then
`π^* : Ȟⁿ(X*, A*; 𝔽_p) → Ȟⁿ(X, A; 𝔽_p)` is zero. Every class of `Ȟⁿ_σ(X, A)` comes from
`Ȟⁿ(X, A)` in (7.5), and `σ^* ∘ i^*` vanishes for a trivial action. -/
theorem orbitProjectionCohomology_eq_zero_of_isEmpty {n : ℕ}
    (htriv : cohomologySmul hA .rel (Smith.fieldCoeff.{0, u} (ZMod p)) n g = 𝟙 _)
    (hτ : Subsingleton (smithCohomology G X hA .rel p g 1 (Smith.fieldCoeff.{0, u} (ZMod p))
      (n + 1))) :
    orbitProjectionCohomology (G := G) (A := A) (Smith.fieldCoeff.{0, u} (ZMod p)) n = 0 := by
  have hp1 := Smith.one_le_prime_sub_one p
  refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  obtain ⟨w, rfl⟩ := surjective_orbitTripleProjection_of_isEmpty hA hAc n z
  have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (orbitTripleProjection_comp_orbitProjectionCohomology hA
      (Smith.fieldCoeff.{0, u} (ZMod p)) hG hg n)) w
  change (orbitProjectionCohomology _ n).hom ((orbitTripleProjection hA _ n).hom w) = _ at e
  rw [e]
  set s := (smithSigmaOrbitCohomologyIso hA _ hG hg n).inv.hom w
  obtain ⟨x, hx⟩ := (exact_smithCohomologyInclusion_connecting hA .rel p
    (Smith.fieldCoeff.{0, u} (ZMod p)) hG hg le_rfl hp1 n (s, 0)).mp (Subsingleton.elim _ _)
  change _ = (0 : _ →ₗ[ZMod p] _) _
  rw [LinearMap.zero_apply]
  change (smithCohomologyProjection G X hA .rel p g _ (p - 1) n).hom s = 0
  have h1 : ((smithCohomologyInclusion G X hA .rel p g _ (p - 1) n).hom x).1 = s :=
    congrArg Prod.fst hx
  rw [← h1]
  exact smithCohomologyProjection_inclusion_eq_zero hA .rel g _ n htriv hp1 x

end FreeOrbit

section Chain

variable {H : Type*} [Group H] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction H X] [MulAction H Y] {S : Set X} {T : Set Y} (hS : ∀ c : H, c • S ⊆ S)
  (hT : ∀ c : H, c • T ⊆ T) {p : ℕ} [Fact p.Prime] {g : H} (M : ModuleCat.{u} (ZMod p))
  (hH : Nat.card H = p) (hg : ∀ h : H, h ∈ Subgroup.zpowers g) {f : X → Y} (hf : Continuous f)
  (hfe : ∀ (c : H) x, f (c • x) = c • f x) (hST : S ⊆ f ⁻¹' T)

include hH hg in
/-- **The chain of Smith sequences** (Bredon, proof of Theorem III.8.1, p. 148, in Čech
cohomology): let `G` of prime order `p`, generated by `g`, act on `(X, S)` and `(Y, T)`, and let
`f : (X, S) → (Y, T)` be equivariant. With `ρ_m = σ` for even `m` and `ρ_m = τ` for odd `m`, the
following cannot hold together for some `n`:
* `Ȟᵐ(X, S; M) = 0` for `0 < m < n` and `g^* = 1` on `Ȟ⁰(X, S; M)`, so that the connecting maps
  `Ȟᵐ_{ρ_m}(X, S) → Ȟᵐ⁺¹_{ρ_{m+1}}(X, S)` of (7.5) are injective for `m < n`;
* `Ȟⁿ⁺¹_ρ(Y, T; M) = 0` for all `ρ`, so that `i^* : Ȟⁿ(Y, T) → Ȟⁿ_{ρ_n}(Y, T)` is onto;
* `f^*` is injective on `Ȟ⁰` and zero on `Ȟⁿ`, and `Ȟ⁰_σ(Y, T; M) ≠ 0`.
Indeed, a class of `Ȟ⁰_σ(Y, T)` not killed by `f^*` is carried by the connecting maps, which
commute with `f^*`, to a class of `Ȟⁿ_{ρ_n}(Y, T)` not killed by `f^*`, while `f^* i^* = i^* f^*`
vanishes on `Ȟⁿ(Y, T)`. -/
theorem false_of_smith_chain {n : ℕ}
    (hX : ∀ m, 0 < m → m < n → Subsingleton (cohomology H X S M m))
    (htriv : cohomologySmul hS .rel M 0 g = 𝟙 _)
    (hY : ∀ i, 1 ≤ i → i ≤ p - 1 → Subsingleton (smithCohomology H Y hT .rel p g i M (n + 1)))
    (hinj : Function.Injective (cohomologyMap .rel M 0 hf hfe hST).hom)
    (hzero : cohomologyMap .rel M n hf hfe hST = 0)
    (hne : Nontrivial (smithCohomology H Y hT .rel p g (p - 1) M 0)) : False := by
  have hp2 := (Fact.out : p.Prime).two_le
  have hp1 := Smith.one_le_prime_sub_one p
  -- `i^*` vanishes on the Smith component of `Ȟᵐ(X, S)` for `m < n`
  have h0 : ∀ m, m < n → ∀ j, (m = 0 → j = p - 1) → ∀ z : cohomology H X S M m,
      ((smithCohomologyInclusion H X hS .rel p g M j m).hom z).1 = 0 := by
    intro m hm j hj z
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · obtain rfl := hj rfl
      exact injective_smithCohomologyProjection_zero hS .rel p M hH hg hp1 le_rfl
        ((smithCohomologyProjection_inclusion_eq_zero hS .rel g M 0 htriv hp1 z).trans
          (map_zero _).symm)
    · have := hX m hm0 hm
      rw [Subsingleton.elim z 0, map_zero]
      rfl
  -- the chain of connecting maps
  have claim : ∀ m, m ≤ n → ∀ i, i = (if Even m then p - 1 else 1) →
      ∃ y : smithCohomology H Y hT .rel p g i M m,
        (smithCohomologyMap .rel p g i M m hf hfe hST hS hT).hom y ≠ 0 := by
    intro m
    induction m with
    | zero =>
      intro _ i hi
      simp only [Even.zero, ↓reduceIte] at hi
      subst hi
      obtain ⟨y, hy⟩ := exists_ne (0 : smithCohomology H Y hT .rel p g (p - 1) M 0)
      refine ⟨y, fun h => hy ?_⟩
      have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (smithCohomologyProjection_naturality hS hT .rel g M hf hfe hST (p - 1) 0)) y
      change (smithCohomologyProjection H X hS .rel p g M (p - 1) 0).hom
          ((smithCohomologyMap .rel p g (p - 1) M 0 hf hfe hST hS hT).hom y) =
        (cohomologyMap .rel M 0 hf hfe hST).hom
          ((smithCohomologyProjection H Y hT .rel p g M (p - 1) 0).hom y) at e
      rw [h, map_zero] at e
      exact injective_smithCohomologyProjection_zero hT .rel p M hH hg hp1 le_rfl
        ((hinj (e.symm.trans (map_zero _).symm)).trans (map_zero _).symm)
    | succ m ih =>
      intro hm i hi
      have hi1 : 1 ≤ i := by split_ifs at hi <;> omega
      have hip : i ≤ p - 1 := by split_ifs at hi <;> omega
      have hpi : p - i = if Even m then p - 1 else 1 := by
        rcases Nat.even_or_odd m with h | h
        · have h' : ¬ Even (m + 1) := Nat.not_even_iff_odd.mpr h.add_one
          simp only [h, h', ↓reduceIte] at hi ⊢
          omega
        · have h' : Even (m + 1) := h.add_one
          have h'' : ¬ Even m := Nat.not_even_iff_odd.mpr h
          simp only [h', h'', ↓reduceIte] at hi ⊢
          omega
      obtain ⟨y, hy⟩ := ih (by omega) (p - i) hpi
      refine ⟨(smithCohomologyConnecting H Y hT .rel p g M hH hg hi1 hip m).hom (y, 0),
        fun h => hy ?_⟩
      rw [← smithCohomologyConnecting_naturality hS hT .rel g M hf hfe hST hH hg hi1 hip m y]
        at h
      obtain ⟨z, hz⟩ :=
        (exact_smithCohomologyInclusion_connecting hS .rel p M hH hg hi1 hip m _).mp h
      have h1 := congrArg Prod.fst hz
      rw [h0 m (by omega) (p - i) (fun hm0 => by subst hm0; simpa using hpi) z] at h1
      exact h1.symm
  -- the end of the chain
  obtain ⟨e, he⟩ : ∃ e, e = if Even n then p - 1 else 1 := ⟨_, rfl⟩
  have he1 : 1 ≤ e := by rw [he]; split_ifs <;> omega
  have hep : e ≤ p - 1 := by rw [he]; split_ifs <;> omega
  obtain ⟨y, hy⟩ := claim n le_rfl (p - (p - e)) (by rw [← he]; omega)
  have := hY (p - e) (by omega) (by omega)
  obtain ⟨z, hz⟩ := (exact_smithCohomologyInclusion_connecting hT .rel p M hH hg
    (i := p - e) (by omega) (by omega) n (y, 0)).mp (Subsingleton.elim _ _)
  apply hy
  have h1 : ((smithCohomologyInclusion H Y hT .rel p g M (p - (p - e)) n).hom z).1 = y :=
    congrArg Prod.fst hz
  rw [← h1, ← smithCohomologyInclusion_fst_naturality hS hT .rel g M hf hfe hST, hzero,
    ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]
  rfl

end Chain

section Spheres

variable {X : Type u} [TopologicalSpace X] {p : ℕ} [Fact p.Prime] {n : ℕ}

/-- `Ȟʲ(X; 𝔽_p) = 0` for `j ≠ 0, n` on a mod `p` Čech cohomology `n`-sphere. -/
theorem subsingleton_of_isModCohomologySphere (hsph : IsModCohomologySphere p X n) {j : ℕ}
    (hj0 : j ≠ 0) (hjn : j ≠ n) :
    Subsingleton (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) j) :=
  Smith.subsingleton_of_rankENat_eq_zero (by rw [hsph j]; simp [hj0, hjn])

/-- A mod `p` Čech cohomology sphere is nonempty. -/
theorem nonempty_of_isModCohomologySphere (hsph : IsModCohomologySphere p X n) : Nonempty X := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h0 := hsph 0
  rw [rankENat_cohomology_of_isEmpty p ∅ 0] at h0
  simp only [↓reduceIte] at h0
  split_ifs at h0 <;> norm_num at h0

/-- `Ȟ⁰(X; 𝔽_p)` and `Ȟⁿ(X; 𝔽_p)` have rank `1` on a mod `p` Čech cohomology `n`-sphere,
`n ≠ 0`, computed over the `G`-coverings of a paracompact Hausdorff `G`-space, `G` finite. -/
theorem rank_cohomology_of_isModCohomologySphere {G : Type*} [Group G] [Finite G] [MulAction G X]
    [ContinuousConstSMul G X] [ParacompactSpace X] [T2Space X]
    (hsph : IsModCohomologySphere p X n) (hn : n ≠ 0) {j : ℕ} (hj : j = 0 ∨ j = n) :
    Module.rank (ZMod p) (cohomology G X ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) j) = 1 := by
  have h1 : rankENat (ZMod p) (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) j) =
      1 := by
    rw [hsph j]
    rcases hj with rfl | rfl
    · simp [Ne.symm hn]
    · simp [hn]
  rw [rankENat, Cardinal.toENat_eq_one] at h1
  rw [(cohomologyIsoCovering (G := G) .rel ∅ (Smith.fieldCoeff.{0, u} (ZMod p))
    j).toLinearEquiv.rank_eq]
  exact h1

/-- The total rank of a mod `p` Čech cohomology sphere is finite. -/
theorem tsum_rank_lt_top_of_isModCohomologySphere (hsph : IsModCohomologySphere p X n) :
    ∑' j, rankENat (ZMod p)
      (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) j) < ⊤ := by
  rw [tsum_eq_sum (s := Finset.range (n + 1)) fun j hj => by
    have := subsingleton_of_isModCohomologySphere hsph (j := j)
      (by simp at hj; omega) (by simp at hj; omega)
    exact rankENat_eq_zero]
  exact ENat.sum_lt_top.mpr fun j _ => by rw [hsph j]; exact ENat.natCast_lt_top _

/-- **The Euler characteristic of a mod `p` Čech cohomology `n`-sphere is `1 + (−1)ⁿ`.** -/
theorem gradedEulerChar_of_isModCohomologySphere (hsph : IsModCohomologySphere p X n) :
    gradedEulerChar (ZMod p)
      (fun j => (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) j : Type u)) =
      1 + (-1) ^ n := by
  have hfr : ∀ j, Module.finrank (ZMod p)
      (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) j) =
        (if j = 0 then 1 else 0) + (if j = n then 1 else 0) := fun j => by
    have h := hsph j
    have : FiniteDimensional (ZMod p)
        (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) j) :=
      finiteDimensional_of_rankENat_lt_top (by rw [h]; exact ENat.natCast_lt_top _)
    rw [rankENat_eq_finrank] at h
    exact_mod_cast h
  rw [gradedEulerChar_eq_sum (n + 1) fun j hj =>
    subsingleton_of_isModCohomologySphere hsph (by omega) (by omega)]
  rw [Finset.sum_congr rfl fun j _ => by rw [hfr j]]
  push_cast
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_range]
  simp

end Spheres

section EulerFree

variable {G : Type*} [Group G] [Finite G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] [ParacompactSpace X] [T2Space X] {A : Set X}
  (hA : ∀ g : G, g • A ⊆ A) (hAc : IsClosed A) {p : ℕ} [Fact p.Prime] {g : G}
  (hG : Nat.card G = p) (hg : ∀ h : G, h ∈ Subgroup.zpowers g) [IsEmpty (fixedPoints G X)]

include hA hAc hG hg in
/-- **Floyd's Euler formula for a free action** (Theorem III.7.10 with `X^G = ∅`): for
finitistic `X` with `rk Ȟ*(X, A; 𝔽_p) < ∞`, `rk Ȟ*(X*, A*; 𝔽_p) < ∞` and
`χ(X, A) = p χ(X*, A*)`. -/
theorem gradedEulerChar_eq_mul_of_isEmpty (hX : Finitistic X)
    (hfin : ∑' j, rankENat (ZMod p)
      (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} (ZMod p)) j) < ⊤) :
    ∑' j, rankENat (ZMod p) (cohomology PUnit.{1} (orbitRel.Quotient G X)
        (Quotient.mk (orbitRel G X) '' A) (Smith.fieldCoeff.{0, u} (ZMod p)) j) < ⊤ ∧
      gradedEulerChar (ZMod p)
          (fun j => (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} (ZMod p)) j : Type u)) =
        (p : ℤ) * gradedEulerChar (ZMod p) (fun j => (cohomology PUnit.{1}
          (orbitRel.Quotient G X) (Quotient.mk (orbitRel G X) '' A)
            (Smith.fieldCoeff.{0, u} (ZMod p)) j : Type u)) := by
  obtain ⟨-, h2, h3⟩ := floyd_euler hA (Smith.fieldCoeff.{0, u} (ZMod p)) hAc hG hg hX hfin
  have hfix : gradedEulerChar (ZMod p) (fun j => (fixedPointsCohomology G X p
      (Smith.fieldCoeff.{0, u} (ZMod p)) A j : Type u)) = 0 := by
    rw [gradedEulerChar_eq_sum 0 fun j _ =>
      Smith.subsingleton_of_rankENat_eq_zero (rankENat_cohomology_of_isEmpty p _ j)]
    simp
  rw [hfix, mul_zero, add_zero] at h3
  exact ⟨h2, h3⟩

end EulerFree

section Tower

variable {G : Type*} [Group G] [Finite G] {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] [ParacompactSpace X] [T2Space X] {p : ℕ} [Fact p.Prime]

/-- **A free action of prime order on a mod `p` Čech cohomology sphere of even dimension forces
`p = 2`** (Bredon, p. 148): `2 = χ(X) = p χ(X/G)` (Theorem III.7.10). -/
theorem eq_two_of_free_of_even (hX : Finitistic X) (hG : Nat.card G = p)
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) {n : ℕ} (hsph : IsModCohomologySphere p X n)
    (hn : Even n) : p = 2 := by
  obtain ⟨g, hg⟩ := Smith.exists_generator_of_card_eq_prime hG
  have : IsEmpty (fixedPoints G X) :=
    Smith.isEmpty_fixedPoints_of_free hfree (Smith.ne_one_of_generator hG hg)
  obtain ⟨-, h⟩ := gradedEulerChar_eq_mul_of_isEmpty (fun c => (smul_set_empty (a := c)).subset)
    isClosed_empty hG hg hX (tsum_rank_lt_top_of_isModCohomologySphere hsph)
  rw [gradedEulerChar_of_isModCohomologySphere hsph, hn.neg_one_pow] at h
  have hdvd : (p : ℤ) ∣ 2 := ⟨_, by rw [← h]; norm_num⟩
  have hdvd' : p ∣ 2 := by exact_mod_cast hdvd
  exact (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp hdvd'

/-- **A group with a normal subgroup `A` of order `p` and `|G/A| = p` cannot act freely on a
finitistic mod `p` Čech cohomology sphere of even dimension** (Bredon, p. 148), by Euler
characteristics: `2 = χ(X) = p χ(X/A) = p² χ((X/A)/(G/A))` (Theorem III.7.10). -/
theorem false_of_free_of_even (hX : Finitistic X) (A : Subgroup G) [A.Normal]
    (hA : Nat.card A = p) (hGA : Nat.card (G ⧸ A) = p)
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) {n : ℕ} (hsph : IsModCohomologySphere p X n)
    (hn : Even n) : False := by
  have hp2 := (Fact.out : p.Prime).two_le
  obtain ⟨a, ha⟩ := Smith.exists_generator_of_card_eq_prime hA
  have : IsEmpty (fixedPoints A X) :=
    Smith.isEmpty_fixedPoints_of_free (Smith.free_subgroup hfree A)
      (Smith.ne_one_of_generator hA ha)
  obtain ⟨h1, h2⟩ := gradedEulerChar_eq_mul_of_isEmpty (fun c => (smul_set_empty (a := c)).subset)
    isClosed_empty hA ha hX (tsum_rank_lt_top_of_isModCohomologySphere hsph)
  have : T2Space (orbitRel.Quotient A X) := t2Space_orbitRel_quotient_of_finite
  have : ParacompactSpace (orbitRel.Quotient A X) := paracompactSpace_orbitRel_quotient_of_finite
  obtain ⟨q, hq⟩ := Smith.exists_generator_of_card_eq_prime hGA
  have : IsEmpty (fixedPoints (G ⧸ A) (orbitRel.Quotient A X)) :=
    Smith.isEmpty_fixedPoints_of_free (Smith.free_quotient hfree A)
      (Smith.ne_one_of_generator hGA hq)
  have hT : ∀ c : G ⧸ A, c • (Quotient.mk (orbitRel A X) '' (∅ : Set X)) ⊆
      Quotient.mk (orbitRel A X) '' (∅ : Set X) := fun c => by simp
  have hTc : IsClosed (Quotient.mk (orbitRel A X) '' (∅ : Set X)) := by simp
  obtain ⟨-, h3⟩ := gradedEulerChar_eq_mul_of_isEmpty hT hTc hGA hq
    (finitistic_orbitRel_quotient hX) h1
  rw [gradedEulerChar_of_isModCohomologySphere hsph, hn.neg_one_pow, h3] at h2
  have hp : (2 : ℤ) ≤ p := by exact_mod_cast hp2
  set c := gradedEulerChar (ZMod p) (fun j => (cohomology PUnit.{1}
    (orbitRel.Quotient (G ⧸ A) (orbitRel.Quotient A X))
    (Quotient.mk _ '' (Quotient.mk (orbitRel A X) '' (∅ : Set X)))
    (Smith.fieldCoeff.{0, u} (ZMod p)) j : Type u))
  have hpp : (4 : ℤ) ≤ p * p := by nlinarith
  have h4 : (2 : ℤ) = (p * p) * c := by rw [mul_assoc, ← h2]; norm_num
  rcases le_or_gt c 0 with hc | hc
  · have := mul_nonpos_of_nonneg_of_nonpos (by omega : (0 : ℤ) ≤ p * p) hc
    omega
  · have := le_mul_of_one_le_right (by omega : (0 : ℤ) ≤ p * p) (by omega : (1 : ℤ) ≤ c)
    omega

/-- **A group with a normal subgroup `A` of order `p` and an element `b ∉ A` with `bᵖ = 1` cannot
act freely on a finitistic mod `p` Čech cohomology `n`-sphere, `n ≥ 1`** (Bredon, proof of
Theorem III.8.1, p. 148, in Čech cohomology).

Let `B = ⟨b⟩` and `Y = X/A`, on which `B` acts freely through `G/A`, and let `π : X → Y`.
* `Ȟʲ(Y; 𝔽_p) = 0` for `j > n` (Theorem III.7.9 and (7.6) for `A`, with `X^A = ∅`);
* `A` acts trivially on `Ȟⁿ(X; 𝔽_p) ≅ 𝔽_p`, so `π^* = 0` on `Ȟⁿ(Y; 𝔽_p)`
  (`Cech.orbitProjectionCohomology_eq_zero_of_isEmpty`), and `π^*` is injective on `Ȟ⁰`;
* `Ȟ⁰_σ(Y; 𝔽_p) ≅ Ȟ⁰(Y/B; 𝔽_p) ≠ 0` ((7.6) for `B`);
and the Smith sequences of `B` on `X` and `Y` give a contradiction
(`Cech.false_of_smith_chain`). -/
theorem false_of_free_of_one_le (hX : Finitistic X) (A : Subgroup G) [A.Normal]
    (hA : Nat.card A = p) {b : G} (hbA : b ∉ A) (hbp : b ^ p = 1)
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) {n : ℕ} (hn : 1 ≤ n)
    (hsph : IsModCohomologySphere p X n) : False := by
  have hp1 := Smith.one_le_prime_sub_one p
  have hb1 : b ≠ 1 := fun h => hbA (h ▸ A.one_mem)
  obtain ⟨x₀⟩ := nonempty_of_isModCohomologySphere hsph
  -- the subgroup `A` and `Y = X/A`
  obtain ⟨a, ha⟩ := Smith.exists_generator_of_card_eq_prime hA
  have : IsEmpty (fixedPoints A X) :=
    Smith.isEmpty_fixedPoints_of_free (Smith.free_subgroup hfree A)
      (Smith.ne_one_of_generator hA ha)
  have h0A : ∀ c : A, c • (∅ : Set X) ⊆ ∅ := fun c => (smul_set_empty (a := c)).subset
  have : T2Space (orbitRel.Quotient A X) := t2Space_orbitRel_quotient_of_finite
  have : ParacompactSpace (orbitRel.Quotient A X) := paracompactSpace_orbitRel_quotient_of_finite
  have hXN : ∀ m, n + 1 ≤ m →
      Subsingleton (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) m) :=
    fun m hm => subsingleton_of_isModCohomologySphere hsph (by omega) (by omega)
  -- `Ȟʲ(X/A; 𝔽_p) = 0` for `j > n`
  have hYN : ∀ m, n + 1 ≤ m → Subsingleton (cohomology PUnit.{1} (orbitRel.Quotient A X)
      (Quotient.mk (orbitRel A X) '' ∅) (Smith.fieldCoeff.{0, u} (ZMod p)) m) := by
    intro m hm
    have := subsingleton_smithCohomology_of_finitistic h0A .rel
      (Smith.fieldCoeff.{0, u} (ZMod p)) hA ha hX hXN hp1 le_rfl hm
    exact (smithSigmaOrbitCohomologyIsoOfIsEmpty h0A _ hA ha
      m).toLinearEquiv.toEquiv.symm.subsingleton
  -- `π^*` for `A`
  have hap : a ^ p = 1 := by rw [← hA]; exact pow_card_eq_one'
  have htrivA := cohomologySmul_eq_id_of_rank_eq_one h0A .rel n
    (Smith.fieldCoeff.{0, u} (ZMod p)) hap
    (rank_cohomology_of_isModCohomologySphere hsph (by omega) (Or.inr rfl))
  have hτ : Subsingleton (smithCohomology A X h0A .rel p a 1
      (Smith.fieldCoeff.{0, u} (ZMod p)) (n + 1)) :=
    subsingleton_smithCohomology_of_finitistic h0A .rel _ hA ha hX hXN le_rfl hp1 le_rfl
  have hzeroA := orbitProjectionCohomology_eq_zero_of_isEmpty h0A hA ha isClosed_empty htrivA hτ
  have hinjA := injective_orbitProjectionCohomology_zero_of_isEmpty h0A hA ha isClosed_empty
  -- the subgroup `B = ⟨b⟩`, acting on `X` and, through `G/A`, on `Y`
  let B := Subgroup.zpowers b
  let b' : B := ⟨b, Subgroup.mem_zpowers b⟩
  have hBcard : Nat.card B = p := by rw [Nat.card_zpowers, orderOf_eq_prime hbp hb1]
  have hgB : ∀ h : B, h ∈ Subgroup.zpowers b' := Smith.mem_zpowers_self_zpowers b
  have hb'1 : b' ≠ 1 := fun h => hb1 (congrArg Subtype.val h)
  have hb'p : b' ^ p = 1 := Subtype.ext (by simp [b', hbp])
  let φ : B →* G ⧸ A := (QuotientGroup.mk' A).comp B.subtype
  let _ : MulAction B (orbitRel.Quotient A X) := MulAction.compHom _ φ
  have : ContinuousConstSMul B (orbitRel.Quotient A X) :=
    ⟨fun c => continuous_const_smul (φ c)⟩
  have hfreeY : ∀ (c : B) (y : orbitRel.Quotient A X), c • y = y → c = 1 := by
    intro c y hcy
    have hcA : (c : G) ∈ A :=
      (QuotientGroup.eq_one_iff _).mp (Smith.free_quotient hfree A (φ c) y hcy)
    by_contra hc1
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp
      (Smith.mem_zpowers_of_card_eq_prime hBcard hc1 b')
    apply hbA
    have hb : ((c ^ k : B) : G) = b := congrArg Subtype.val hk
    rw [← hb, Subgroup.coe_zpow]
    exact A.zpow_mem hcA k
  have : IsEmpty (fixedPoints B (orbitRel.Quotient A X)) :=
    Smith.isEmpty_fixedPoints_of_free hfreeY hb'1
  have hf : Continuous (Quotient.mk (orbitRel A X)) := continuous_quotient_mk'
  have hfe : ∀ (c : B) (x : X), Quotient.mk (orbitRel A X) (c • x) =
      c • Quotient.mk (orbitRel A X) x := fun _ _ => rfl
  have hST : (∅ : Set X) ⊆ Quotient.mk (orbitRel A X) ⁻¹' (Quotient.mk (orbitRel A X) '' ∅) :=
    subset_preimage_image _ _
  have h0B : ∀ c : B, c • (∅ : Set X) ⊆ ∅ := fun c => (smul_set_empty (a := c)).subset
  have hT : ∀ c : B, c • (Quotient.mk (orbitRel A X) '' (∅ : Set X)) ⊆
      Quotient.mk (orbitRel A X) '' (∅ : Set X) := fun c => by simp
  -- `π^*` over the `B`-coverings
  have key : ∀ m, cohomologyMap .rel (Smith.fieldCoeff.{0, u} (ZMod p)) m hf hfe hST ≫
      (cohomologyIsoCovering (G := B) .rel ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) m).hom =
      (cohomologyIsoCovering (G := B) .rel _ (Smith.fieldCoeff.{0, u} (ZMod p)) m).hom ≫
        orbitProjectionCohomology (Smith.fieldCoeff.{0, u} (ZMod p)) m ≫
          (cohomologyIsoCovering (G := A) .rel ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) m).hom :=
    fun m => (cohomologyIsoCovering_naturality .rel _ m hf hfe hST).trans
      (congrArg (_ ≫ ·) (orbitProjectionCohomology_comp_cohomologyIsoCovering_hom _ m).symm)
  have hinj : Function.Injective
      (cohomologyMap .rel (Smith.fieldCoeff.{0, u} (ZMod p)) 0 hf hfe hST).hom := by
    refine Function.Injective.of_comp (f := (cohomologyIsoCovering (G := B) .rel (∅ : Set X)
      (Smith.fieldCoeff.{0, u} (ZMod p)) 0).hom.hom) ?_
    have e := congrArg (fun φ => ⇑(ModuleCat.Hom.hom φ)) (key 0)
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp] at e
    rw [e]
    exact (Iso.toLinearEquiv _).injective.comp (hinjA.comp (Iso.toLinearEquiv _).injective)
  have hzero : cohomologyMap .rel (Smith.fieldCoeff.{0, u} (ZMod p)) n hf hfe hST = 0 := by
    rw [← cancel_mono (cohomologyIsoCovering (G := B) .rel (∅ : Set X)
      (Smith.fieldCoeff.{0, u} (ZMod p)) n).hom, key n, hzeroA]
    simp
  -- `Ȟ⁰_σ(Y; 𝔽_p) ≠ 0`
  have hne : Nontrivial (smithCohomology B (orbitRel.Quotient A X) hT .rel p b' (p - 1)
      (Smith.fieldCoeff.{0, u} (ZMod p)) 0) := by
    have : Nonempty (orbitRel.Quotient B (orbitRel.Quotient A X)) :=
      ⟨Quotient.mk _ (Quotient.mk _ x₀)⟩
    have h1 := one_le_rankENat_cohomology_zero p (X := orbitRel.Quotient B (orbitRel.Quotient A X))
    have hset : Quotient.mk (orbitRel B (orbitRel.Quotient A X))
        '' (Quotient.mk (orbitRel A X) '' (∅ : Set X)) = ∅ := by simp
    rw [← hset, ← rankENat_congr
      (smithSigmaOrbitCohomologyIsoOfIsEmpty hT _ hBcard hgB 0).toLinearEquiv] at h1
    by_contra hs
    rw [not_nontrivial_iff_subsingleton] at hs
    rw [rankENat_eq_zero] at h1
    exact absurd h1 (by norm_num)
  refine false_of_smith_chain h0B hT (Smith.fieldCoeff.{0, u} (ZMod p)) hBcard hgB hf hfe hST
    (n := n) (fun m hm0 hmn => ?_) ?_ (fun i hi hip => ?_) hinj hzero hne
  · have := subsingleton_of_isModCohomologySphere hsph (j := m) (by omega) (by omega)
    exact (cohomologyIsoCovering (G := B) .rel ∅ _ m).toLinearEquiv.toEquiv.subsingleton
  · exact cohomologySmul_eq_id_of_rank_eq_one h0B .rel 0 _ hb'p
      (rank_cohomology_of_isModCohomologySphere hsph (by omega) (Or.inl rfl))
  · exact subsingleton_smithCohomology_of_finitistic hT .rel _ hBcard hgB
      (finitistic_orbitRel_quotient hX) hYN hi hip le_rfl

/-- **Theorem III.8.1 for groups of order `p²`** (Bredon, *Introduction to Compact Transformation
Groups*, Theorem III.8.1, p. 148): a noncyclic group of order `p²` (that is, `ℤ_p ⊕ ℤ_p`) cannot
act freely on a finitistic paracompact Hausdorff space that is a mod `p` Čech cohomology
`n`-sphere. -/
theorem not_free_of_card_eq_prime_sq (hX : Finitistic X) (hG : Nat.card G = p ^ 2)
    (hcyc : ¬ IsCyclic G) {n : ℕ} (hsph : IsModCohomologySphere p X n) :
    ¬ ∀ (g : G) (x : X), g • x = x → g = 1 := by
  intro hfree
  obtain ⟨A, hAn, hA, hGA, b, hbA, hbp⟩ := Smith.exists_tower_of_card_eq_prime_sq hG hcyc
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact false_of_free_of_even hX A hA hGA hfree hsph ⟨0, rfl⟩
  · exact false_of_free_of_one_le hX A hA hbA hbp hfree hn hsph

/-- **Theorem III.8.2, mod `p` form** (Bredon, p. 149): if a finite group `G` acts freely on a
finitistic paracompact Hausdorff space that is a mod `p` Čech cohomology `n`-sphere for every
prime `p`, then every abelian subgroup of `G` is cyclic. -/
theorem isCyclic_of_free (hX : Finitistic X) {n : ℕ}
    (hsph : ∀ q : ℕ, q.Prime → IsModCohomologySphere q X n)
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) (H : Subgroup G)
    (hH : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) : IsCyclic H := by
  by_contra hcyc
  obtain ⟨q, hq, S, A, hAn, hA, hSA, b, hbA, hbp⟩ :=
    Smith.exists_tower_of_not_isCyclic (H := H) (fun a b => Subtype.ext (hH _ a.2 _ b.2)) hcyc
  have : Fact q.Prime := ⟨hq⟩
  have hfreeS := Smith.free_subgroup (Smith.free_subgroup hfree H) S
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact false_of_free_of_even (G := S) hX A hA hSA hfreeS (hsph q hq) ⟨0, rfl⟩
  · exact false_of_free_of_one_le (G := S) hX A hA hbA hbp hfreeS hn (hsph q hq)

/-- **Remark on p. 148, mod `p` form** (Bredon, *Introduction to Compact Transformation Groups*,
p. 148): if a finite group `G` acts freely on a finitistic paracompact Hausdorff space that is a
mod `p` Čech cohomology `n`-sphere for every prime `p` dividing `|G|`, and `n` is even, then
`|G| ≤ 2`. For each prime `p ∣ |G|` an element of order `p` gives `p = 2`
(`Cech.eq_two_of_free_of_even`); a subgroup of order `4` would contain a normal subgroup of
order `2`, which `Cech.false_of_free_of_even` excludes. -/
theorem card_le_two_of_free_of_even (hX : Finitistic X) {n : ℕ} (hn : Even n)
    (hsph : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → IsModCohomologySphere q X n)
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) : Nat.card G ≤ 2 := by
  have hpos : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have h2 : ∀ {d : ℕ}, d.Prime → d ∣ Nat.card G → d = 2 := by
    intro d hd hdG
    have : Fact d.Prime := ⟨hd⟩
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := G) d hdG
    exact eq_two_of_free_of_even (G := Subgroup.zpowers z) hX (by rw [Nat.card_zpowers, hz])
      (Smith.free_subgroup hfree _) (hsph d hd hdG) hn
  have hcard := Nat.eq_prime_pow_of_unique_prime_dvd hpos h2
  set k := (Nat.card G).primeFactorsList.length
  by_contra hlt
  push Not at hlt
  have hk : 2 ≤ k := by
    by_contra hk
    push Not at hk
    interval_cases k <;> omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime 2 (n := 2) (G := G)
    (by rw [hcard]; exact pow_dvd_pow 2 hk)
  have hpH : IsPGroup 2 H := IsPGroup.of_card hH
  have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (by rw [hH]; norm_num)
  obtain ⟨A, hAn, hA⟩ := Smith.exists_normal_subgroup_card_eq_prime hpH
  have hHA : Nat.card (H ⧸ A) = 2 := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup A
    rw [hA, hH] at h
    omega
  exact false_of_free_of_even (G := H) hX A hA hHA (Smith.free_subgroup hfree H)
    (hsph 2 Nat.prime_two (hcard ▸ dvd_pow_self 2 (by omega))) hn

end Tower

section ZModProd

variable {p : ℕ} [Fact p.Prime] {X : Type u} [TopologicalSpace X]
  [MulAction (Multiplicative (ZMod p × ZMod p)) X]
  [ContinuousConstSMul (Multiplicative (ZMod p × ZMod p)) X] [ParacompactSpace X] [T2Space X]

/-- **Theorem III.8.1** (Bredon, *Introduction to Compact Transformation Groups*, Theorem III.8.1,
p. 148): `ℤ_p ⊕ ℤ_p` cannot act freely on a finitistic paracompact Hausdorff space that is a mod
`p` Čech cohomology `n`-sphere. -/
theorem not_free_zmod_prod (hX : Finitistic X) {n : ℕ} (hsph : IsModCohomologySphere p X n) :
    ¬ ∀ (g : Multiplicative (ZMod p × ZMod p)) (x : X), g • x = x → g = 1 :=
  not_free_of_card_eq_prime_sq hX Smith.card_zmod_prod Smith.not_isCyclic_zmod_prod hsph

end ZModProd

section Integral

attribute [local instance 2000] ModuleCat.instLinear

variable {X : Type u} [TopologicalSpace X]

/-- `X` is an **integral Čech cohomology `n`-sphere**: `Ȟⁱ(X; ℤ)` is free of rank `1` for `i = 0`
and `i = n` (of rank `2` in degree `0` if `n = 0`) and vanishes otherwise. -/
def IsIntCohomologySphere (X : Type u) [TopologicalSpace X] (n : ℕ) : Prop :=
  ∀ i, Nonempty (cohomology PUnit.{1} X ∅ intCoeff.{u} i ≃ₗ[ℤ]
    (Fin ((if i = 0 then 1 else 0) + (if i = n then 1 else 0)) → ℤ))

/-- **An integral Čech cohomology sphere is a mod `p` Čech cohomology sphere for every prime
`p`**, by the coefficient sequence `0 → ℤ → ℤ → ℤ_p → 0` (Bredon, p. 131): since `Ȟ*(X; ℤ)` is
free, the Bockstein maps vanish and `Ȟⁱ(X; ℤ_p) ≅ Ȟⁱ(X; ℤ) ⊗ ℤ_p`. -/
theorem IsIntCohomologySphere.isModCohomologySphere {n : ℕ} (h : IsIntCohomologySphere X n)
    (p : ℕ) [Fact p.Prime] : IsModCohomologySphere p X n := by
  intro i
  have hp0 := (Fact.out : p.Prime).ne_zero
  -- multiplication by `p` is injective on `Ȟʲ(X; ℤ)`
  have hinj : ∀ j, Function.Injective
      (coefficientMap (G := PUnit.{1}) .rel (∅ : Set X) (p • 𝟙 intCoeff.{u}) j).hom := by
    intro j
    obtain ⟨e⟩ := h j
    refine (injective_iff_map_eq_zero _).mpr fun x hx => e.injective ?_
    rw [coefficientMap_mul_apply] at hx
    rw [map_zero]
    funext k
    have := congrFun (congrArg e hx) k
    rw [map_nsmul, map_zero] at this
    simpa [hp0] using this
  -- reduction is onto `Ȟⁱ(X; ℤ_p)`, with kernel `p Ȟⁱ(X; ℤ)`
  have hsurj : Function.Surjective
      (coefficientMap (G := PUnit.{1}) .rel (∅ : Set X) (reductionCoeff p) i).hom := fun y =>
    (exact_coefficientMap_reduction_bockstein p .rel ∅ i y).mp
      (hinj (i + 1) (((exact_bockstein_coefficientMap_mul p .rel ∅ i _).mpr ⟨y, rfl⟩).trans
        (map_zero _).symm))
  have hker : ∀ z, (coefficientMap (G := PUnit.{1}) .rel (∅ : Set X) (reductionCoeff p) i).hom z
      = 0 ↔ ∃ x, p • x = z := by
    intro z
    rw [(exact_coefficientMap_mul_reduction p .rel ∅ i) z]
    simp only [Set.mem_range, coefficientMap_mul_apply]
  obtain ⟨e⟩ := h i
  obtain ⟨E⟩ := Smith.nonempty_addEquiv_of_free hp0 e.toAddEquiv
    (coefficientMap (G := PUnit.{1}) .rel (∅ : Set X) (reductionCoeff p) i).hom.toAddMonoidHom
    hsurj hker
  let E₁ : (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) i) ≃+ _ :=
    (modCohomologyIso p .rel ∅ i).toLinearEquiv.toAddEquiv.trans E
  let E' := LinearEquiv.ofBijective (E₁.toAddMonoidHom.toZModLinearMap p) E₁.bijective
  have hr := E'.lift_rank_eq
  rw [rank_fin_fun, Cardinal.lift_natCast] at hr
  rw [rankENat, Cardinal.lift_eq_nat_iff.mp hr]
  simp

variable {G : Type*} [Group G] [Finite G] [MulAction G X] [ContinuousConstSMul G X]
  [ParacompactSpace X] [T2Space X]

/-- **Theorem III.8.2** (Bredon, *Introduction to Compact Transformation Groups*, Theorem III.8.2,
p. 149): if a finite group `G` acts freely on a finitistic paracompact Hausdorff space that is an
integral Čech cohomology `n`-sphere, then every abelian subgroup of `G` is cyclic. -/
theorem isCyclic_of_free_of_isIntCohomologySphere (hX : Finitistic X) {n : ℕ}
    (hsph : IsIntCohomologySphere X n) (hfree : ∀ (g : G) (x : X), g • x = x → g = 1)
    (H : Subgroup G) (hH : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) : IsCyclic H :=
  isCyclic_of_free hX (fun q hq => by
    have : Fact q.Prime := ⟨hq⟩
    exact hsph.isModCohomologySphere q) hfree H hH

/-- **Remark on p. 148, integral form** (Bredon, p. 148): a finite group acting freely on a
finitistic paracompact Hausdorff space that is an integral Čech cohomology `n`-sphere with `n`
even has order at most `2`. -/
theorem card_le_two_of_free_of_isIntCohomologySphere (hX : Finitistic X) {n : ℕ} (hn : Even n)
    (hsph : IsIntCohomologySphere X n) (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) :
    Nat.card G ≤ 2 :=
  card_le_two_of_free_of_even hX hn (fun q hq _ => by
    have : Fact q.Prime := ⟨hq⟩
    exact hsph.isModCohomologySphere q) hfree

end Integral

end TopComb.Cech
