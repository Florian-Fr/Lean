module

public import TopComb.EquivariantGoreskyMacPherson.CellularNaturality
public import TopComb.EquivariantGoreskyMacPherson.PairMaps
public import TopComb.Arrangement.ChainConeCohomology
public import TopComb.AcyclicCat.QuotientExamples

/-!
# The cone over an order complex, naturally

For a finite partially ordered set `P` let `coneBall P` be the space of the functions `s ≥ 0` on `P`
with support a chain and sum at most `1`, and let `coneLink P` be the subspace of the functions of
sum `1`, which is the realization of the order complex. This module constructs isomorphisms
`Ȟⁱ(coneBall P, coneLink P; M) ≅ H̃ⁱ⁻¹(Δ(P); M)` for all `i ≥ 0` that are compatible with the order
automorphisms of `P` (`TopComb.EquivariantGM.exists_conePairReducedEquiv`).
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Limits Topology Opposite SSet AbstractSimplicialComplex
open TauCeti.AbstractSimplicialComplex
open scoped Simplicial

namespace TopComb.EquivariantGM

open Cech

section Link

variable {P Q : Type} [PartialOrder P] [Fintype P] [PartialOrder Q] [Fintype Q]
  (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M]

variable (P) in
/-- The realization of the nerve in barycentric coordinates. -/
def nerveLinkHomeomorph : |nerve P| ≃ₜ ↥(coneLink P) :=
  (posetNerveRealizationHomeomorph P).trans (realizationHomeomorphConeLink P)

/-- The isomorphism of the cohomology of the base of the cone with the cohomology of the cellular
cochains is natural for the maps that come from maps of the nerves. -/
theorem linkCohomologyEquiv_naturality (f : nerve P ⟶ nerve Q) (φ : C(coneLink P, coneLink Q))
    (h : ∀ z, nerveLinkHomeomorph Q (SSet.toTop.map f z) = φ (nerveLinkHomeomorph P z)) (n : ℕ)
    (y : cohomology PUnit.{1} ↥(coneLink Q) ∅ (ModuleCat.of R M) n) :
    linkCohomologyEquiv P R M n (pairPull (ModuleCat.of R M) n φ (mapsTo_empty φ ∅) y) =
      cellularMap R M f n (linkCohomologyEquiv Q R M n y) := by
  refine (cellCochainsHomologySingularEquiv R M (nerve P) n).injective ?_
  rw [cellCochainsHomologySingularEquiv_naturality]
  have hc : SSet.toTop.map f ≫ (TopCat.isoOfHomeo (nerveLinkHomeomorph Q)).hom =
      (TopCat.isoOfHomeo (nerveLinkHomeomorph P)).hom ≫ TopCat.ofHom φ :=
    ConcreteCategory.hom_ext _ _ h
  have key : ∀ (P : Type) [PartialOrder P] [Fintype P]
      (y : cohomology PUnit.{1} ↥(coneLink P) ∅ (ModuleCat.of R M) n),
      cellCochainsHomologySingularEquiv R M (nerve P) n (linkCohomologyEquiv P R M n y) =
        TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R M)
          (TopCat.isoOfHomeo (nerveLinkHomeomorph P)).hom n
          (cechToSingular (TopCat.of ↥(coneLink P)) R (ModuleCat.of R M) n y) := fun P _ _ y =>
    (cellCochainsHomologySingularEquiv R M (nerve P) n).apply_symm_apply _
  rw [key, key]
  have h₁ : cechToSingular (TopCat.of ↥(coneLink P)) R (ModuleCat.of R M) n
      (pairPull (ModuleCat.of R M) n φ (mapsTo_empty φ ∅) y) =
      TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R M)
        (TopCat.ofHom φ) n (cechToSingular (TopCat.of ↥(coneLink Q)) R (ModuleCat.of R M) n y) :=
    ConcreteCategory.congr_hom (cohomologyMap_comp_cechToSingular (TopCat.ofHom φ) R
      (ModuleCat.of R M) n) y
  rw [h₁]
  have h₂ := congrArg (fun u => TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R)
    (M := ModuleCat.of R M) u n) hc
  simp only [TopCat.singularCohomologyMap_comp] at h₂
  exact (ConcreteCategory.congr_hom h₂ _).symm

end Link

/-! ### The boundary map of the cone -/

section Boundary

variable {P : Type} [PartialOrder P] [Fintype P] {R : Type} [CommRing R] (M : ModuleCat.{0} R)

theorem continuous_ball_apply (a : P) : Continuous fun s : coneBall P => s.1 a :=
  (continuous_apply a).comp continuous_subtype_val

/-- The action of an order automorphism on the cone. -/
def ballMap (γ : P ≃o P) : C(coneBall P, coneBall P) :=
  ⟨fun s => ⟨fun a => s.1 (γ.symm a), ⟨fun _ => s.2.1.1 _, fun _ _ ha hb =>
      (s.2.1.2 _ _ ha hb).imp γ.symm.le_iff_le.1 γ.symm.le_iff_le.1⟩,
      (Equiv.sum_comp γ.symm.toEquiv s.1).trans_le s.2.2⟩,
    Continuous.subtype_mk (continuous_pi fun a => continuous_ball_apply (γ.symm a)) _⟩

theorem mapsTo_ballMap (γ : P ≃o P) : MapsTo (ballMap γ) (coneLink P) (coneLink P) := fun s hs =>
  (Equiv.sum_comp γ.symm.toEquiv s.1).trans hs

/-- The action of an order automorphism on the base of the cone. -/
def linkMap (γ : P ≃o P) : C(coneLink P, coneLink P) :=
  ⟨fun s => ⟨ballMap γ s.1, mapsTo_ballMap γ s.2⟩, by fun_prop⟩

/-- **The boundary map of the cone**: for `m ≥ 0` there is a surjective homomorphism
`Ȟᵐ(coneLink P; M) → Ȟᵐ⁺¹(coneBall P, coneLink P; M)` that is compatible with the order
automorphisms of `P`, and its kernel consists of the classes that come from a point. -/
theorem exists_boundaryMap (m : ℕ) :
    ∃ d : cohomology PUnit.{1} ↥(coneLink P) ∅ M m →ₗ[R]
        cohomology PUnit.{1} (coneBall P) (coneLink P) M (m + 1),
      Function.Surjective d ∧
      (∀ (γ : P ≃o P) y, d (pairPull M m (linkMap γ) (mapsTo_empty _ ∅) y) =
        pairPull M (m + 1) (ballMap γ) (mapsTo_ballMap γ) (d y)) ∧
      ∀ {Q : Type} [TopologicalSpace Q] [Unique Q] (p : C(coneLink P, Q)) y,
        d y = 0 ↔ ∃ c, y = pairPull M m p (mapsTo_empty p ∅) c := by
  let X := coneBall P
  let S : Set X := coneLink P
  have hS : IsClosed S := isClosed_coneLink
  let j : C(S, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hj : MapsTo j univ S := fun x _ => x.2
  -- the two descriptions of the cohomology of `S`
  let b₁ := innerPull M m j (empty_subset (univ : Set S)) (empty_subset S) hj (mapsTo_empty j ∅)
  have hb₁ : Function.Bijective b₁ :=
    bijective_cohomologyInMap_of_isClosedEmbedding M m (g := j) hS.isClosedEmbedding_subtypeVal
      (S := S) (B := ∅) Subtype.range_coe (empty_subset S) (B' := ∅) rfl
  let b₂ := (cohomologyToIn PUnit.{1} .rel (empty_subset (univ : Set S)) M m).hom
  have hb₂ : Function.Bijective b₂ := by
    have := isIso_cohomologyToIn_univ PUnit.{1} .rel M m (∅ : Set S)
    exact ConcreteCategory.bijective_of_isIso
      (cohomologyToIn PUnit.{1} .rel (empty_subset (univ : Set S)) M m)
  let δ := (cohomologyInConnecting PUnit.{1} .rel (empty_subset S) M m).hom
  let e₁ := LinearEquiv.ofBijective b₁ hb₁
  let d := δ ∘ₗ e₁.symm.toLinearMap ∘ₗ b₂
  have hd : ∀ z y, b₁ z = b₂ y → d y = δ z := fun z y h => by
    change δ (e₁.symm (b₂ y)) = _
    rw [← h]
    exact congrArg δ (e₁.symm_apply_apply z)
  have hz : ∀ y, ∃ z, b₁ z = b₂ y := fun y => hb₁.2 _
  refine ⟨d, fun w => ?_, fun γ y => ?_, fun {Q} _ _ p y => ?_⟩
  · have h₁ := subsingleton_cohomology_coneBall (P := P) M m
    obtain ⟨z, rfl⟩ := (exact_connecting_cohomologyMapOfSubset PUnit.{1} .rel (empty_subset S) M
      m w).1 (Subsingleton.elim _ _)
    obtain ⟨y, hy⟩ := hb₂.2 (b₁ z)
    exact ⟨y, hd z y hy.symm⟩
  · obtain ⟨z, hz⟩ := hz y
    rw [hd z y hz]
    refine Eq.trans (hd (innerPull M m (ballMap γ) (empty_subset S) (empty_subset S)
      (mapsTo_ballMap γ) (mapsTo_empty _ ∅) z) _ ?_) (pairPull_connecting (ballMap γ)
        (empty_subset S) (empty_subset S) (mapsTo_ballMap γ) (mapsTo_empty _ ∅) z).symm
    let k : C(S, X) := (ballMap γ).comp j
    have hk : MapsTo k univ S := fun x _ => mapsTo_ballMap γ x.2
    have h₁ : b₂ (pairPull M m (linkMap γ) (mapsTo_empty _ ∅) y) =
        innerPull M m (linkMap γ) (empty_subset univ) (empty_subset univ) (mapsTo_univ _ _)
          (mapsTo_empty _ ∅) (b₂ y) :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (cohomologyMap_comp_cohomologyToIn
        (G := PUnit.{1}) (k := .rel) (M := M) (n := m) (linkMap γ).continuous
        (punit_equivariant _) (hBA := empty_subset (univ : Set S))
        (hBA' := empty_subset (univ : Set S)) (mapsTo_univ _ _) (mapsTo_empty _ ∅))) y
    rw [h₁, ← hz]
    exact (innerPull_innerPull (k := k) (fun _ => rfl) hj (mapsTo_empty _ ∅) (mapsTo_ballMap γ)
      (mapsTo_empty _ ∅) hk (mapsTo_empty _ ∅) z).trans (innerPull_innerPull (f := linkMap γ)
        (g := j) (k := k) (fun _ => rfl) (mapsTo_univ _ _)
        (mapsTo_empty _ ∅) hj (mapsTo_empty _ ∅) hk
        (mapsTo_empty _ ∅) z).symm
  · obtain ⟨z, hz⟩ := hz y
    rw [hd z y hz]
    -- the restriction from `X` to `S`
    have hres : ∀ x : cohomology PUnit.{1} X ∅ M m,
        b₂ (pairPull M m j (mapsTo_empty j ∅) x) =
          b₁ ((cohomologyToIn PUnit.{1} .rel (empty_subset S) M m).hom x) := fun x =>
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (cohomologyMap_comp_cohomologyToIn
        (G := PUnit.{1}) (k := .rel) (M := M) (n := m) j.continuous
        (punit_equivariant _) (hBA := empty_subset (univ : Set S))
        (hBA' := empty_subset S) hj (mapsTo_empty _ ∅))) x
    let r : C(X, Q) := ContinuousMap.const X default
    have hr : ∀ c, pairPull M m j (mapsTo_empty j ∅) (pairPull M m r (mapsTo_empty r ∅) c) =
        pairPull M m p (mapsTo_empty p ∅) c := fun c =>
      pairPull_pairPull (fun _ => Subsingleton.elim _ _) _ _ _ c
    refine (exact_cohomologyToIn_connecting PUnit.{1} .rel (empty_subset S) M m z).trans
      ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩
      -- `X` is contractible
      obtain ⟨x₀, ⟨H⟩⟩ := id_nullhomotopic X
      let s : C(Q, X) := ContinuousMap.const Q x₀
      have h₁ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (cohomologyMap_eq_of_homotopy
        .rel M m H (A := ∅) (B := ∅) (fun _ => mapsTo_empty _ ∅) (mapsTo_empty _ ∅)
          (mapsTo_empty _ ∅))) x
      have h₂ : x = pairPull M m r (mapsTo_empty r ∅) (pairPull M m s (mapsTo_empty s ∅) x) :=
        (pairPull_id (fun _ => rfl) (mapsTo_empty (ContinuousMap.id X) ∅) x).symm.trans
          (h₁.trans (pairPull_pairPull (fun _ => rfl) (mapsTo_empty r ∅) (mapsTo_empty s ∅)
            (mapsTo_empty _ ∅) x).symm)
      refine ⟨pairPull M m s (mapsTo_empty s ∅) x, hb₂.1 ?_⟩
      rw [← hr, ← h₂, hres]
      exact hz.symm
    · rintro ⟨c, rfl⟩
      refine ⟨pairPull M m r (mapsTo_empty r ∅) c, hb₁.1 ?_⟩
      rw [← hres, hr]
      exact hz.symm

end Boundary

/-! ### The comparison -/

section Main

variable {P : Type} [PartialOrder P] [Fintype P] (R : Type) [CommRing R] (M : Type)
  [AddCommGroup M] [Module R M]

/-- The map of the reduced cohomology of an order complex that is induced by an order
automorphism. -/
abbrev orderReducedMap (γ : P ≃o P) (d : ℤ) :
    augCellCohomology R M (nerve P) d →ₗ[R] augCellCohomology R M (nerve P) d :=
  reducedMap R M (nerveMap γ.monotone.functor) d

theorem nerveLinkHomeomorph_apply (z : |nerve P|) (a : P) :
    (nerveLinkHomeomorph P z).1.1 a = (posetNerveRealizationHomeomorph P z).1 a :=
  congrFun (coe_realizationHomeomorphRange_apply _ (Set.toFinite _)
    (posetNerveRealizationHomeomorph P z)) a

theorem nerveLinkHomeomorph_map (γ : P ≃o P) (z : |nerve P|) :
    nerveLinkHomeomorph P (SSet.toTop.map (nerveMap γ.monotone.functor) z) =
      linkMap γ (nerveLinkHomeomorph P z) := by
  refine Subtype.ext (Subtype.ext (funext fun a => ?_))
  have h := DFunLike.congr_fun (posetNerveRealizationHomeomorph_map γ z) a
  refine (nerveLinkHomeomorph_apply _ a).trans (h.trans ?_)
  refine Eq.trans ?_ (nerveLinkHomeomorph_apply z (γ.symm a)).symm
  have h' := Finsupp.mapDomain_apply_of_injective γ.injective
    (posetNerveRealizationHomeomorph P z).1 (γ.symm a)
  rw [γ.apply_symm_apply] at h'
  exact h'

variable (P) in
/-- **The cohomology of the cone and the reduced cohomology of the order complex**: for every
`m ≥ 0` there is an isomorphism `Ȟᵐ⁺¹(coneBall P, coneLink P; M) ≅ H̃ᵐ(Δ(P); M)` that is
compatible with the order automorphisms of `P`. -/
theorem exists_conePairReducedEquiv_succ (m : ℕ) :
    ∃ e : cohomology PUnit.{1} (coneBall P) (coneLink P) (ModuleCat.of R M) (m + 1) ≃ₗ[R]
        augCellCohomology R M (nerve P) m,
      ∀ (γ : P ≃o P) x, e (pairPull (ModuleCat.of R M) (m + 1) (ballMap γ) (mapsTo_ballMap γ) x) =
        orderReducedMap R M γ m (e x) := by
  obtain ⟨d, hd, hγ, hker⟩ := exists_boundaryMap (P := P) (ModuleCat.of R M) m
  obtain ⟨T, hT, hTγ, hTker⟩ := exists_toReduced R M m
  let ℓ := linkCohomologyEquiv P R M m
  let f : nerve P ⟶ nerve PUnit.{1} :=
    nerveMap (Monotone.functor (f := fun _ : P => PUnit.unit) fun _ _ _ => le_rfl)
  let _ : Unique (coneLink PUnit.{1}) :=
    { default := nerveLinkHomeomorph PUnit.{1} (SSet.toTop.map (𝟙 _) (by
        exact (nerveLinkHomeomorph PUnit.{1}).symm ⟨⟨fun _ => 1, by
          exact ⟨⟨fun _ => zero_le_one, fun _ _ _ _ => Or.inl le_rfl⟩, by simp⟩⟩, by
            simp [coneLink]⟩))
      uniq := fun s => by
        refine Subtype.ext (Subtype.ext (funext fun a => ?_))
        have h : ∀ s : coneLink PUnit.{1}, s.1.1 a = 1 := fun s => by
          have := s.2
          simpa [coneLink] using this
        rw [h, h] }
  let p : C(coneLink P, coneLink PUnit.{1}) := ContinuousMap.const _ default
  have hℓ : ∀ c, ℓ (pairPull (ModuleCat.of R M) m p (mapsTo_empty p ∅) c) =
      cellularMap R M f m (linkCohomologyEquiv PUnit.{1} R M m c) := fun c =>
    linkCohomologyEquiv_naturality R M f p (fun _ => Subsingleton.elim _ _) m c
  have hiff : ∀ y, d y = 0 ↔ T _ (ℓ y) = 0 := fun y => by
    rw [hker p, hTker (nerve P) f]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨_, hℓ c⟩
    · rintro ⟨c, hc⟩
      refine ⟨(linkCohomologyEquiv PUnit.{1} R M m).symm c, ℓ.injective ?_⟩
      rw [hℓ, LinearEquiv.apply_symm_apply, hc]
  obtain ⟨E, hE⟩ := exists_factor R d hd (T (nerve P) ∘ₗ ℓ.toLinearMap) fun a ha => (hiff a).1 ha
  have hE' : Function.Bijective E := by
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
      obtain ⟨y, rfl⟩ := hd x
      exact (hiff y).2 ((hE y).symm.trans hx)
    · intro x
      obtain ⟨z, rfl⟩ := hT _ x
      refine ⟨d (ℓ.symm z), (hE _).trans ?_⟩
      exact congrArg _ (ℓ.apply_symm_apply z)
  refine ⟨LinearEquiv.ofBijective E hE', fun γ x => ?_⟩
  obtain ⟨y, rfl⟩ := hd x
  change E _ = orderReducedMap R M γ m (E _)
  rw [← hγ, hE, hE]
  refine (congrArg (T (nerve P)) (linkCohomologyEquiv_naturality R M _ (linkMap γ)
    (nerveLinkHomeomorph_map γ) m y)).trans ?_
  exact hTγ _ _ _ _

variable (P) in
/-- **The cohomology of the cone and the reduced cohomology of the order complex**: for every
`i ≥ 0` there is an isomorphism `Ȟⁱ(coneBall P, coneLink P; M) ≅ H̃ⁱ⁻¹(Δ(P); M)` that is
compatible with the order automorphisms of `P`. -/
theorem exists_conePairReducedEquiv (i : ℕ) (d : ℤ) (hid : d + 1 = i) :
    ∃ e : cohomology PUnit.{1} (coneBall P) (coneLink P) (ModuleCat.of R M) i ≃ₗ[R]
        augCellCohomology R M (nerve P) d,
      ∀ (γ : P ≃o P) x, e (pairPull (ModuleCat.of R M) i (ballMap γ) (mapsTo_ballMap γ) x) =
        orderReducedMap R M γ d (e x) := by
  cases i with
  | succ m =>
    obtain rfl : d = m := by push_cast at hid; lia
    exact exists_conePairReducedEquiv_succ P R M m
  | zero =>
    obtain rfl : d = -1 := by push_cast at hid; lia
    rcases isEmpty_or_nonempty P with hP | hP
    · have hE : IsEmpty ((nerve P) _⦋0⦌) := ⟨fun v => hP.elim (v.obj 0)⟩
      have hS : IsEmpty ↥(coneLink P) := ⟨fun z => by
        have := z.2
        simp [coneLink] at this⟩
      have h₀ : coneLink P = ∅ := isEmpty_coe_sort.1 hS
      have e : cohomology PUnit.{1} (coneBall P) (coneLink P) (ModuleCat.of R M) 0 ≃ₗ[R]
          augCellCohomology R M (nerve P) (-1) := by
        refine ?_ ≪≫ₗ Cech.pointEquiv (ModuleCat.of R M) ≪≫ₗ
          (augCellCohomologyNegOneEquiv R M (nerve P)).symm
        rw [h₀]
        exact (coneBallEquiv _ 0).symm
      refine ⟨e, fun γ x => ?_⟩
      have h₁ : pairPull (ModuleCat.of R M) 0 (ballMap γ) (mapsTo_ballMap γ) x = x :=
        pairPull_id (fun _ => Subtype.ext (funext fun a => hP.elim a)) _ x
      have h₂ : nerveMap γ.monotone.functor = 𝟙 (nerve P) := by
        obtain rfl : γ = OrderIso.refl P := OrderIso.ext (funext fun a => hP.elim a)
        rfl
      rw [h₁, orderReducedMap, h₂]
      refine ((augCellCohomologyNatEquiv R M (nerve P) (n := 0) rfl).injective ?_).symm
      rw [augCellCohomologyNatEquiv_reducedMap]
      have h₃ : augCellCochainsMap R M (𝟙 (nerve P)) = 𝟙 _ := by
        ext n : 1
        cases n <;> rfl
      rw [h₃, HomologicalComplex.homologyMap_id]
      rfl
    · have hV : Nonempty ((nerve P) _⦋0⦌) := hP.map fun a => nerveEquiv.symm a
      have h₁ := subsingleton_conePair_zero (P := P) (ModuleCat.of R M)
      have h₂ := subsingleton_augCellCohomology_neg_one R M (nerve P)
      exact ⟨⟨0, 0, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩,
        fun _ _ => Subsingleton.elim _ _⟩

end Main

end TopComb.EquivariantGM
