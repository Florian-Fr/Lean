module

public import TopComb.GCW.CellularComparison.SimplexGenerators
public import TopComb.Mackey.BredonHomology.Invariance
public import TopComb.Mackey.OrdinaryTheory.AdditiveChainMaps

/-!
# The Bredon cohomology of relatively free `G`-complexes

Let `G` be a finite group, `M` a Mackey functor on finite `G`-sets and `(X, A)` a relative
`G`-complex such that `G` acts freely on `X ∖ A`. Only the values of `M` on the `G`-maps `G → G`
enter into the Bredon cohomology `Hⁿ(X, A; M)`: it is the equivariant cellular cohomology
`𝔥ⁿ(X, A; M(G))` of the `ℤ[G]`-module `M(G)` (`RelGCWComplex.bredonCellularEquiv`), as in T. tom
Dieck, *Transformation Groups*, II §9, p. 164. Here `g ∈ G` acts on `M(G)` by the restriction along
the right translation `x ↦ x g`.

The proof compares cochains: over the orbit category, a cochain of `(X, A)` with values in `M` is an
equivariant function on the singular simplices of `X` with values in `M(G)`, since the simplices
with nontrivial isotropy group lie in `A` (`RelGCWComplex.freeCochains_bijective`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulAction Opposite Simplicial

namespace TopComb

open FinGSet GSpacePair BurnsideCat

section FreeOrbit

variable (G : Type) [Group G] [Finite G]

/-- The free transitive `G`-set `G`. -/
def freeOrbitSet : OrbitSets G :=
  ⟨finObj G G, (1 : G), fun t : G => ⟨t, mul_one t⟩⟩

variable {G}

/-- The right translation `x ↦ x g` of `G`. -/
def freeOrbitTranslation (g : G) : freeOrbitSet G ⟶ freeOrbitSet G :=
  ObjectProperty.homMk (homOf (X := finObj G G) (Y := finObj G G)
    { toFun := fun x : G => (x * g : G)
      map_smul' := fun a x => mul_assoc a x g })

/-- The `G`-map `G → S`, `x ↦ x s`. -/
def orbitSetPoint {S : OrbitSets G} (s : S.obj.V) : freeOrbitSet G ⟶ S :=
  ObjectProperty.homMk (homOf (X := finObj G G)
    { toFun := fun x : G => x • s
      map_smul' := fun a x => mul_smul a x s })

theorem orbitSetPoint_smul {S : OrbitSets G} (g : G) (s : S.obj.V) :
    orbitSetPoint (g • s) = freeOrbitTranslation g ≫ orbitSetPoint s :=
  ObjectProperty.hom_ext _ (MackeyFunctor.hom_ext_toHom fun x : G => (mul_smul x g s).symm)

theorem orbitSetPoint_comp {S T : OrbitSets G} (f : S ⟶ T) (s : S.obj.V) :
    orbitSetPoint s ≫ f = orbitSetPoint (toHom f.hom s) :=
  ObjectProperty.hom_ext _ (MackeyFunctor.hom_ext_toHom fun x : G => map_smul (toHom f.hom) x s)

/-- If the isotropy group of `s` is trivial, then `G → S`, `x ↦ x s`, is an isomorphism. -/
theorem isIso_orbitSetPoint {S : OrbitSets G} (s : S.obj.V)
    (hs : ∀ g h : G, g • s = h • s → g = h) : IsIso (orbitSetPoint s) := by
  have ht : ∀ t : S.obj.V, ∃ g : G, g • s = t := fun t => by
    obtain ⟨s₀, h₀⟩ := S.property
    obtain ⟨a, rfl⟩ := h₀ s
    obtain ⟨b, rfl⟩ := h₀ t
    exact ⟨b * a⁻¹, by rw [mul_smul, inv_smul_smul]⟩
  choose γ hγ using ht
  refine ⟨ObjectProperty.homMk (homOf (Y := finObj G G)
    { toFun := γ
      map_smul' := fun a t => hs _ _ (by
        rw [hγ]
        change a • t = (a * γ t) • s
        rw [mul_smul, hγ]) }), ?_, ?_⟩
  · exact ObjectProperty.hom_ext _ (MackeyFunctor.hom_ext_toHom fun x : G => hs _ _ (hγ _))
  · exact ObjectProperty.hom_ext _ (MackeyFunctor.hom_ext_toHom hγ)

end FreeOrbit

namespace MackeyFunctor

variable {G : Type} [Group G] [Finite G] (M : MackeyFunctor.{0, 0, 0} G)

/-- **The `ℤ[G]`-module `M(G)`**: `g ∈ G` acts by the restriction along `x ↦ x g`. -/
def freeOrbitModule : Rep ℤ G :=
  Rep.of (X := M.obj (freeOrbitSet G).obj)
    { toFun := fun g => functorIntLinear (M.pull (freeOrbitTranslation g).hom)
      map_one' := LinearMap.ext fun x => by
        have h : (freeOrbitTranslation (1 : G)).hom = 𝟙 _ :=
          MackeyFunctor.hom_ext_toHom fun x : G => mul_one x
        change M.pull (freeOrbitTranslation (1 : G)).hom x = x
        rw [h, M.pull_id]
        rfl
      map_mul' := fun g h => LinearMap.ext fun x => by
        have h1 : (freeOrbitTranslation (g * h)).hom =
            (freeOrbitTranslation g).hom ≫ (freeOrbitTranslation h).hom :=
          MackeyFunctor.hom_ext_toHom fun x : G => (mul_assoc x g h).symm
        change M.pull (freeOrbitTranslation (g * h)).hom x = _
        rw [h1, M.pull_comp_apply]
        rfl }

theorem freeOrbitModule_ρ (g : G) (x : M.obj (freeOrbitSet G).obj) :
    M.freeOrbitModule.ρ g x = M.pull (freeOrbitTranslation g).hom x :=
  rfl

/-- The contravariant part of `M` on the transitive `G`-sets. -/
abbrev orbitCoefficients : (OrbitSets G)ᵒᵖ ⥤ ModuleCat.{0} ℤ :=
  (orbitInclusion G).op ⋙ M.contravariantModule

end MackeyFunctor

namespace RelGCWComplex

variable {G X : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  (K : RelGCWComplex.{0, 0} G C D) (M : MackeyFunctor.{0, 0, 0} G)

/-- The generator of the Bredon chains of the free orbit given by a simplex. -/
def freeSimplex {n : ℕ} (s : K.spacePair.Simplex n) :
    (freeOrbitSet G).obj.V →[G] K.spacePair.Simplex n where
  toFun := fun x : G => x • s
  map_smul' := fun a x => mul_smul a x s

omit [DiscreteTopology G] [T2Space X] in
theorem freeSimplex_comp {n : ℕ} {S : OrbitSets G} (α : S.obj.V →[G] K.spacePair.Simplex n)
    (s : S.obj.V) : α.comp (toHom (orbitSetPoint s).hom) = K.freeSimplex (α s) :=
  MulActionHom.ext fun x : G => map_smul α x s

omit [DiscreteTopology G] [T2Space X] in
/-- The value of a cochain over the orbit category on a simplex. -/
theorem orbitCochain_apply {n : ℕ} (η : ((orbitSystem G).obj K.spacePair).X n ⟶ M.orbitCoefficients)
    {S : OrbitSets G} (α : S.obj.V →[G] K.spacePair.Simplex n) (s : S.obj.V) :
    M.pull (orbitSetPoint s).hom (η.app (op S) (bredonGen K.spacePair n S.obj α)) =
      η.app (op (freeOrbitSet G)) (bredonGen K.spacePair n (freeOrbitSet G).obj
        (K.freeSimplex (α s))) := by
  have h1 := ConcreteCategory.congr_hom (η.naturality (orbitSetPoint s).op)
    (bredonGen K.spacePair n S.obj α)
  refine h1.symm.trans ?_
  refine congrArg (η.app (op (freeOrbitSet G))) ?_
  refine (bredonGen_map (P := K.spacePair) (n := n) (orbitSetPoint s).hom α).trans ?_
  rw [freeSimplex_comp]

omit [DiscreteTopology G] [T2Space X] in
theorem freeSimplex_mem {n : ℕ} {s : K.spacePair.Simplex n}
    (hs : s ∈ K.spacePair.simplexSub n) (x : (freeOrbitSet G).obj.V) :
    K.freeSimplex s x ∈ K.spacePair.simplexSub n :=
  smul_mem_simplexSub (show G from x) hs

/-- The function on simplices given by a cochain over the orbit category defines an equivariant
homomorphism on the singular chains. -/
theorem exists_freeCochain {n : ℕ}
    (η : ((orbitSystem G).obj K.spacePair).X n ⟶ M.orbitCoefficients) :
    ∃ φ : K.singularRep.X n ⟶ M.freeOrbitModule, ∀ s, φ.hom (K.singularGen n s) =
      η.app (op (freeOrbitSet G))
        (bredonGen K.spacePair n (freeOrbitSet G).obj (K.freeSimplex s)) :=
  exists_singularRep_hom (K := K) (M := M.freeOrbitModule) _
    (fun s hs => (congrArg (η.app (op (freeOrbitSet G)))
      (bredonGen_eq_zero (K.freeSimplex_mem hs))).trans (map_zero _)) fun g s => by
    exact (K.orbitCochain_apply M η (K.freeSimplex s) (show G from g)).symm

/-- The equivariant homomorphism on the singular chains given by a cochain over the orbit
category. -/
def freeCochain {n : ℕ} (η : ((orbitSystem G).obj K.spacePair).X n ⟶ M.orbitCoefficients) :
    K.singularRep.X n ⟶ M.freeOrbitModule :=
  (K.exists_freeCochain M η).choose

theorem freeCochain_gen {n : ℕ} (η : ((orbitSystem G).obj K.spacePair).X n ⟶ M.orbitCoefficients)
    (s : K.spacePair.Simplex n) : (K.freeCochain M η).hom (K.singularGen n s) =
      η.app (op (freeOrbitSet G)) (bredonGen K.spacePair n (freeOrbitSet G).obj
        (K.freeSimplex s)) :=
  (K.exists_freeCochain M η).choose_spec s

omit [DiscreteTopology G] [T2Space X] in
theorem face_comp_freeSimplex {n : ℕ} (i : Fin (n + 2)) (s : K.spacePair.Simplex (n + 1)) :
    (K.spacePair.face n i).comp (K.freeSimplex s) = K.freeSimplex (K.spacePair.face n i s) :=
  MulActionHom.ext fun _ => rfl

omit [DiscreteTopology G] [T2Space X] in
theorem orbitCochain_d_gen {n : ℕ}
    (η : ((orbitSystem G).obj K.spacePair).X n ⟶ M.orbitCoefficients)
    (s : K.spacePair.Simplex (n + 1)) :
    (((orbitSystem G).obj K.spacePair).d (n + 1) n ≫ η).app (op (freeOrbitSet G))
        (bredonGen K.spacePair (n + 1) (freeOrbitSet G).obj (K.freeSimplex s)) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • η.app (op (freeOrbitSet G))
        (bredonGen K.spacePair n (freeOrbitSet G).obj
          (K.freeSimplex (K.spacePair.face n i s))) := by
  refine (congrArg (η.app (op (freeOrbitSet G))) (bredonGen_d (P := K.spacePair)
    (S := (freeOrbitSet G).obj) (K.freeSimplex s))).trans ?_
  refine (map_sum (η.app (op (freeOrbitSet G))).hom _ _).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (map_zsmul (η.app (op (freeOrbitSet G))).hom _ _).trans ?_
  rw [face_comp_freeSimplex]

omit [Finite G] in
theorem singularCochain_d_gen {N : Rep ℤ G} {n : ℕ} (φ : K.singularRep.X n ⟶ N)
    (s : K.spacePair.Simplex (n + 1)) :
    (K.singularRep.d (n + 1) n ≫ φ).hom (K.singularGen (n + 1) s) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        φ.hom (K.singularGen n (K.spacePair.face n i s)) := by
  refine (congrArg φ.hom (K.singularGen_d n s)).trans ?_
  refine (map_sum φ.hom.toLinearMap _ _).trans ?_
  exact Finset.sum_congr rfl fun i _ => map_zsmul φ.hom.toLinearMap _ _

/-- The passage from cochains over the orbit category to equivariant singular cochains. -/
def freeCochainMap : AdditiveChainMap (M.orbitCochains.obj (op K.spacePair))
    (repHomComplex K.singularRep M.freeOrbitModule) where
  f n :=
    { toFun := fun η => K.freeCochain M η
      map_zero' := singularRep_hom_ext fun s => K.freeCochain_gen M _ s
      map_add' := fun η η' => singularRep_hom_ext fun s =>
        (K.freeCochain_gen M _ s).trans
          (congrArg₂ (· + ·) (K.freeCochain_gen M η s) (K.freeCochain_gen M η' s)).symm }
  comm i j η := by
    by_cases h : i + 1 = j
    · subst h
      refine singularRep_hom_ext fun s => (K.freeCochain_gen M _ s).trans ?_
      refine (K.orbitCochain_d_gen M η s).trans (Eq.trans ?_
        (K.singularCochain_d_gen (K.freeCochain M η) s).symm)
      exact Finset.sum_congr rfl fun k _ =>
        congrArg _ (K.freeCochain_gen M η (K.spacePair.face i k s)).symm
    · have h1 := ConcreteCategory.congr_hom
        ((M.orbitCochains.obj (op K.spacePair)).shape i j h) η
      have h2 := ConcreteCategory.congr_hom
        ((repHomComplex K.singularRep M.freeOrbitModule).shape i j h) (K.freeCochain M η)
      refine singularRep_hom_ext fun s => ?_
      refine Eq.trans ?_ (congrArg (fun φ : K.singularRep.X j ⟶ M.freeOrbitModule =>
        φ.hom (K.singularGen j s)) h2).symm
      refine (K.freeCochain_gen M _ s).trans ?_
      exact congrArg (fun φ : ((orbitSystem G).obj K.spacePair).X j ⟶ M.orbitCoefficients =>
        φ.app (op (freeOrbitSet G)) (bredonGen K.spacePair j (freeOrbitSet G).obj
          (K.freeSimplex s))) h1

section Free

variable (hfree : ∀ x ∈ C, x ∉ D → stabilizer G x = ⊥)

include hfree

/-- **Bredon cochains of a relatively free `G`-complex** are the equivariant singular cochains with
values in `M(G)`. -/
theorem freeCochains_bijective (n : ℕ) : Function.Bijective ((K.freeCochainMap M).f n) := by
  classical
  -- a `G`-map `α` from a transitive set to the simplices, not all in `A`, is injective
  have hinj : ∀ {S : OrbitSets G} (α : S.obj.V →[G] K.spacePair.Simplex n) (s : S.obj.V),
      α s ∉ K.spacePair.simplexSub n → IsIso (orbitSetPoint s) := fun α s hs =>
    isIso_orbitSetPoint s fun g h hgh => K.smul_simplex_injective hfree hs (by
      rw [← map_smul, ← map_smul, hgh])
  have hpull : ∀ {S : OrbitSets G} (s : S.obj.V), IsIso (orbitSetPoint s) →
      Function.Bijective (M.pull (orbitSetPoint s).hom) := fun s hs => by
    have h1 : (orbitSetPoint s).hom ≫ (inv (orbitSetPoint s)).hom = 𝟙 _ :=
      congrArg (fun f => f.hom) (IsIso.hom_inv_id (orbitSetPoint s))
    have h2 : (inv (orbitSetPoint s)).hom ≫ (orbitSetPoint s).hom = 𝟙 _ :=
      congrArg (fun f => f.hom) (IsIso.inv_hom_id (orbitSetPoint s))
    refine Function.bijective_iff_has_inverse.2 ⟨M.pull (inv (orbitSetPoint s)).hom,
      fun x => ?_, fun x => ?_⟩
    · rw [← M.pull_comp_apply, h2, M.pull_id_apply]
    · rw [← M.pull_comp_apply, h1, M.pull_id_apply]
  constructor
  · intro η η' h
    refine orbitSystem_hom_ext (P := K.spacePair) fun S α => ?_
    by_cases hα : ∀ s, α s ∈ K.spacePair.simplexSub n
    · rw [bredonGen_eq_zero hα]
      exact (map_zero ((show ((orbitSystem G).obj K.spacePair).X n ⟶ M.orbitCoefficients
        from η).app (op S)).hom).trans (map_zero ((show ((orbitSystem G).obj K.spacePair).X n ⟶
          M.orbitCoefficients from η').app (op S)).hom).symm
    · obtain ⟨s, hs⟩ := not_forall.1 hα
      refine (hpull s (hinj α s hs)).1 ?_
      refine (K.orbitCochain_apply M η α s).trans (Eq.trans ?_ (K.orbitCochain_apply M η' α s).symm)
      refine (K.freeCochain_gen M η (α s)).symm.trans (Eq.trans ?_ (K.freeCochain_gen M η' (α s)))
      exact congrArg (fun φ : K.singularRep.X n ⟶ M.freeOrbitModule =>
        φ.hom (K.singularGen n (α s))) h
  · intro ψ₀
    let ψ : K.singularRep.X n ⟶ M.freeOrbitModule := ψ₀
    have hex : ∀ (S : OrbitSets G) (α : S.obj.V →[G] K.spacePair.Simplex n), ∃ v : M.obj S.obj,
        (∀ s, M.pull (orbitSetPoint s).hom v = ψ.hom (K.singularGen n (α s))) ∧
          ((∀ s, α s ∈ K.spacePair.simplexSub n) → v = 0) := by
      intro S α
      by_cases hα : ∀ s, α s ∈ K.spacePair.simplexSub n
      · refine ⟨0, fun s => ?_, fun _ => rfl⟩
        rw [K.singularGen_eq_zero (hα s)]
        exact (map_zero _).trans (map_zero ψ.hom.toLinearMap).symm
      · obtain ⟨s₀, hs₀⟩ := not_forall.1 hα
        obtain ⟨v, hv⟩ := (hpull s₀ (hinj α s₀ hs₀)).2 (ψ.hom (K.singularGen n (α s₀)))
        refine ⟨v, fun s => ?_, fun h => absurd h hα⟩
        obtain ⟨g, rfl⟩ : ∃ g : G, g • s₀ = s := by
          obtain ⟨t, ht⟩ := S.property
          obtain ⟨a, rfl⟩ := ht s₀
          obtain ⟨b, rfl⟩ := ht s
          exact ⟨b * a⁻¹, by rw [mul_smul, inv_smul_smul]⟩
        rw [orbitSetPoint_smul, map_smul, ← K.singularGen_smul]
        refine (M.pull_comp_apply _ _ v).trans ((congrArg _ hv).trans ?_)
        exact (LinearMap.congr_fun (ψ.hom.isIntertwining' g) _).symm
    choose v hv hv0 using hex
    refine ⟨orbitSystemLift M.orbitCoefficients v hv0 fun {S T} f α => ?_, ?_⟩
    · change M.pull f.hom (v T α) = v S (α.comp (toHom f.hom))
      by_cases hα : ∀ t, α t ∈ K.spacePair.simplexSub n
      · rw [hv0 T α hα, hv0 S _ fun s => hα _, map_zero]
      · have hα' : ¬ ∀ s, (α.comp (toHom f.hom)) s ∈ K.spacePair.simplexSub n := fun h => hα
          fun t => by
            obtain ⟨s, _⟩ := S.property
            obtain ⟨t₀, ht₀⟩ := T.property
            obtain ⟨a, ha⟩ := ht₀ (toHom f.hom s)
            obtain ⟨b, rfl⟩ := ht₀ t
            have h1 : b • t₀ = (b * a⁻¹) • toHom f.hom s := by
              rw [← ha, mul_smul, inv_smul_smul]
            rw [h1, map_smul]
            exact smul_mem_simplexSub _ (h s)
        obtain ⟨s, hs⟩ := not_forall.1 hα'
        refine (hpull s (hinj _ s hs)).1 ?_
        rw [hv S _ s, ← M.pull_comp_apply]
        have h2 : (orbitSetPoint s).hom ≫ f.hom = (orbitSetPoint (toHom f.hom s)).hom :=
          congrArg (fun φ => φ.hom) (orbitSetPoint_comp f s)
        rw [h2, hv T α]
        rfl
    · refine singularRep_hom_ext fun s => (K.freeCochain_gen M _ s).trans ?_
      refine (orbitSystemLift_gen _ _ _ _ _ _).trans ?_
      have h1 := hv (freeOrbitSet G) (K.freeSimplex s) (1 : G)
      have h2 : (orbitSetPoint (S := freeOrbitSet G) (1 : G)).hom = 𝟙 _ :=
        MackeyFunctor.hom_ext_toHom fun x : G => mul_one x
      rw [h2, M.pull_id_apply] at h1
      refine h1.trans ?_
      have h3 : K.freeSimplex s (1 : G) = s := one_smul G s
      exact congrArg (fun t => ψ.hom (K.singularGen n t)) h3

/-- **`Hⁿ(X, A; M) ≅ 𝔥ⁿ(X, A; M(G))`**: for a finite group `G`, a Mackey functor `M` and a
relatively free `G`-complex `(X, A)`, the Bredon cohomology is the equivariant cellular cohomology
with coefficients in the `ℤ[G]`-module `M(G)`. -/
def bredonCellularEquiv (n : ℕ) :
    (M.bredonCohomology n).obj (op K.spacePair) ≃+ K.cellularCohomology ℤ M.freeOrbitModule n :=
  ((HomologicalComplex.homologyMapIso (M.orbitCochainsIso.app (op K.spacePair))
    n).toLinearEquiv.toAddEquiv.trans
      (AddEquiv.ofBijective _ ((K.freeCochainMap M).bijective_homologyHom
        (K.freeCochains_bijective M hfree) n))).trans
          (K.singularCellularCohomologyIso hfree M.freeOrbitModule n).toLinearEquiv.toAddEquiv

end Free

end RelGCWComplex

end TopComb
