module

public import TopComb.Mackey.BredonHomology.Invariance
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# The exact sequences of a pair in Bredon homology and cohomology

For a pair `(X, A)` of `G`-spaces, `G` finite, and a Mackey functor `M`, the sequence
`0 → C(A, ∅) → C(X, ∅) → C(X, A) → 0` of the chain complexes II (9.4) of T. tom Dieck,
*Transformation Groups*, de Gruyter 1987, and the dual sequence of the cochain complexes II (9.5)
are short exact: over the orbit category the sequence of chain functors splits in each degree,
since a `G`-map from a transitive `G`-set to the singular simplices of `X` either has values in
the simplices of `A` or misses them.

* `MackeyFunctor.shortExact_bredonSequence`, `MackeyFunctor.shortExact_bredonCosequence`;
* `MackeyFunctor.bredonδ`, `MackeyFunctor.bredonCoδ`: the connecting homomorphisms, as natural
  transformations.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulAction Opposite Simplicial

open scoped Classical

namespace TopComb

universe u

variable {G : Type u} [Group G]

open GSpacePair FinGSet

namespace GSpacePair

variable (P : GSpacePair G) {n : ℕ}

/-- The inclusion `(A, ∅) → (X, ∅)`. -/
abbrev inclMap : (absSub G).obj P ⟶ (absSpace G).obj P :=
  (subToSpace G).app P

/-- The map `(X, ∅) → (X, A)`. -/
abbrev toPairMap : (absSpace G).obj P ⟶ P :=
  (spaceToPair G).app P

theorem not_forall_mem_simplexSub_empty (S : OrbitSets G) {Q : GSpacePair G} (hQ : Q.sub = ∅)
    (α : S.obj.V →[G] Q.Simplex n) : ¬ ∀ s, α s ∈ Q.simplexSub n := fun h => by
  have h1 := h (orbitBase S) (Classical.arbitrary _)
  rw [hQ] at h1
  exact h1

/-- A `G`-map into the simplices of `A` as a `G`-map into the simplices of the space `A`. -/
def corestrictSimplex {S : Action FintypeCat.{u} G} (α : S.V →[G] P.Simplex n)
    (h : ∀ s, α s ∈ P.simplexSub n) : S.V →[G] ((absSub G).obj P).Simplex n where
  toFun s := ⟨fun z => ⟨α s z, h s z⟩, (α s).continuous.subtype_mk _⟩
  map_smul' g s := ContinuousMap.ext fun z => Subtype.ext
    (DFunLike.congr_fun (map_smul α g s) z)

theorem simplexMap_corestrictSimplex {S : Action FintypeCat.{u} G} (α : S.V →[G] P.Simplex n)
    (h : ∀ s, α s ∈ P.simplexSub n) :
    (simplexMap P.inclMap n).comp (P.corestrictSimplex α h) = α :=
  rfl

theorem simplexMap_inclMap_mem {S : Action FintypeCat.{u} G}
    (α : S.V →[G] ((absSub G).obj P).Simplex n) (s : S.V) :
    simplexMap P.inclMap n (α s) ∈ P.simplexSub n :=
  fun z => (α s z).2

theorem corestrictSimplex_simplexMap {S : Action FintypeCat.{u} G}
    (α : S.V →[G] ((absSub G).obj P).Simplex n) :
    P.corestrictSimplex ((simplexMap P.inclMap n).comp α) (P.simplexMap_inclMap_mem α) = α :=
  rfl

/-- On transitive `G`-sets, membership of all values in the simplices of `A` can be tested after
composition. -/
theorem forall_comp_mem_iff {S T : OrbitSets G} (f : S ⟶ T) (α : T.obj.V →[G] P.Simplex n) :
    (∀ s, α.comp (BurnsideCat.toHom f.hom) s ∈ P.simplexSub n) ↔ ∀ t, α t ∈ P.simplexSub n := by
  refine ⟨fun h t => ?_, fun h s => h _⟩
  obtain ⟨g, hg⟩ := Quotient.exact (mk_apply_eq T α t (BurnsideCat.toHom f.hom (orbitBase S)))
  rw [← hg]
  exact smul_mem_simplexSub g (h _)

end GSpacePair

variable (P : GSpacePair G) (n : ℕ)

/-- The composite `C(A, ∅) → C(X, ∅) → C(X, A)` vanishes. -/
theorem bredonSystem_incl_toPair :
    (bredonSystem G).map P.inclMap ≫ (bredonSystem G).map P.toPairMap = 0 := by
  rw [← Functor.map_comp]
  refine HomologicalComplex.hom_ext _ _ fun n => NatTrans.ext (funext fun S =>
    ModuleCat.hom_ext (LinearMap.toAddMonoidHom_injective (bredon_hom_ext
      (P := (absSub G).obj P) (n := n) (S := S.unop) fun α => ?_)))
  exact (bredonGen_mapPair _ α).trans (bredonGen_eq_zero (P.simplexMap_inclMap_mem α))

section Values

variable (S : Action FintypeCat.{u} G) (α : S.V →[G] P.Simplex n)

/-- The chain of `A` given by a `G`-map into the simplices of `X`, if it has values in the
simplices of `A`, and `0` otherwise. -/
def retractValue : (((bredonSystem G).obj ((absSub G).obj P)).X n).obj (op S) :=
  if h : ∀ s, α s ∈ P.simplexSub n then
    bredonGen ((absSub G).obj P) n S (P.corestrictSimplex α h) else 0

/-- The chain of `X` given by a `G`-map into the simplices of `X`, if it does not have values in
the simplices of `A`, and `0` otherwise. -/
def sectionValue : (((bredonSystem G).obj ((absSpace G).obj P)).X n).obj (op S) :=
  if ∀ s, α s ∈ P.simplexSub n then 0 else bredonGen ((absSpace G).obj P) n S α

variable {P n S α}

theorem retractValue_of_mem (h : ∀ s, α s ∈ P.simplexSub n) :
    retractValue P n S α = bredonGen ((absSub G).obj P) n S (P.corestrictSimplex α h) :=
  dite_eq_left h

theorem retractValue_of_not_mem (h : ¬ ∀ s, α s ∈ P.simplexSub n) : retractValue P n S α = 0 :=
  dite_eq_right h

theorem sectionValue_of_mem (h : ∀ s, α s ∈ P.simplexSub n) : sectionValue P n S α = 0 :=
  ite_eq_left h

theorem sectionValue_of_not_mem (h : ¬ ∀ s, α s ∈ P.simplexSub n) :
    sectionValue P n S α = bredonGen ((absSpace G).obj P) n S α :=
  ite_eq_right h

end Values

theorem retractValue_map {S T : OrbitSets G} (f : S ⟶ T) (α : T.obj.V →[G] P.Simplex n) :
    (((bredonSystem G).obj ((absSub G).obj P)).X n).map f.hom.op (retractValue P n T.obj α) =
      retractValue P n S.obj (α.comp (BurnsideCat.toHom f.hom)) := by
  by_cases h : ∀ t, α t ∈ P.simplexSub n
  · rw [retractValue_of_mem h, retractValue_of_mem ((P.forall_comp_mem_iff f α).2 h)]
    exact bredonGen_map f.hom _
  · rw [retractValue_of_not_mem h,
      retractValue_of_not_mem fun h' => h ((P.forall_comp_mem_iff f α).1 h'), map_zero]

theorem sectionValue_map {S T : OrbitSets G} (f : S ⟶ T) (α : T.obj.V →[G] P.Simplex n) :
    (((bredonSystem G).obj ((absSpace G).obj P)).X n).map f.hom.op (sectionValue P n T.obj α) =
      sectionValue P n S.obj (α.comp (BurnsideCat.toHom f.hom)) := by
  by_cases h : ∀ t, α t ∈ P.simplexSub n
  · rw [sectionValue_of_mem h, sectionValue_of_mem ((P.forall_comp_mem_iff f α).2 h), map_zero]
  · rw [sectionValue_of_not_mem h,
      sectionValue_of_not_mem fun h' => h ((P.forall_comp_mem_iff f α).1 h')]
    exact bredonGen_map f.hom _

theorem retractValue_add_sectionValue (S : Action FintypeCat.{u} G) (α : S.V →[G] P.Simplex n) :
    (((bredonSystem G).map P.inclMap).f n).app (op S) (retractValue P n S α) +
      sectionValue P n S α = bredonGen ((absSpace G).obj P) n S α := by
  by_cases h : ∀ t, α t ∈ P.simplexSub n
  · rw [retractValue_of_mem h, sectionValue_of_mem h, add_zero]
    exact bredonGen_mapPair P.inclMap _
  · rw [retractValue_of_not_mem h, sectionValue_of_not_mem h, map_zero, zero_add]

/-- The retraction `C_n(X, ∅) → C_n(A, ∅)` over the orbit category. -/
def orbitSystemRetraction :
    ((orbitSystem G).obj ((absSpace G).obj P)).X n ⟶
      ((orbitSystem G).obj ((absSub G).obj P)).X n :=
  orbitSystemLift _ (fun S α => retractValue P n S.obj α)
    (fun S α h => absurd h (not_forall_mem_simplexSub_empty S rfl α))
    fun f α => retractValue_map P n f α

/-- The section `C_n(X, A) → C_n(X, ∅)` over the orbit category. -/
def orbitSystemSection :
    ((orbitSystem G).obj P).X n ⟶ ((orbitSystem G).obj ((absSpace G).obj P)).X n :=
  orbitSystemLift _ (fun S α => sectionValue P n S.obj α) (fun _ _ h => sectionValue_of_mem h)
    fun f α => sectionValue_map P n f α

theorem orbitSystem_incl_toPair :
    (orbitSystem G).map P.inclMap ≫ (orbitSystem G).map P.toPairMap = 0 := by
  have h := congrArg (((Functor.whiskeringLeft _ _ (ModuleCat.{u} ℤ)).obj
    (orbitInclusion G).op).mapHomologicalComplex (ComplexShape.down ℕ)).map
    (bredonSystem_incl_toPair P)
  rw [Functor.map_comp, Functor.map_zero] at h
  exact h

/-- The sequence `C(A, ∅) → C(X, ∅) → C(X, A)` over the orbit category. -/
def orbitSystemSequence : ShortComplex (ChainComplex ((OrbitSets G)ᵒᵖ ⥤ ModuleCat.{u} ℤ) ℕ) :=
  ShortComplex.mk _ _ (orbitSystem_incl_toPair P)

/-- The sequence of chain functors of a pair splits in each degree over the orbit category. -/
def orbitSystemSplitting :
    ((orbitSystemSequence P).map (HomologicalComplex.eval _ _ n)).Splitting where
  r := orbitSystemRetraction P n
  s := orbitSystemSection P n
  f_r := orbitSystem_hom_ext fun S α => by
    refine (congrArg ((orbitSystemRetraction P n).app (op S))
      (bredonGen_mapPair P.inclMap α)).trans ((orbitSystemLift_gen _ _ _ _ S _).trans ?_)
    exact retractValue_of_mem (P.simplexMap_inclMap_mem α)
  s_g := orbitSystem_hom_ext fun S α => by
    refine (congrArg (((bredonSystem G).map P.toPairMap).f n |>.app (op S.obj))
      (orbitSystemLift_gen _ _ _ _ S α)).trans ?_
    by_cases h : ∀ t, α t ∈ P.simplexSub n
    · exact (congrArg _ (sectionValue_of_mem h)).trans
        ((map_zero _).trans (bredonGen_eq_zero h).symm)
    · exact (congrArg _ (sectionValue_of_not_mem h)).trans (bredonGen_mapPair P.toPairMap _)
  id := orbitSystem_hom_ext fun S α => by
    have h1 : (orbitSystemRetraction P n).app (op S) (bredonGen _ n S.obj α) =
        retractValue P n S.obj α := orbitSystemLift_gen _ _ _ _ S α
    have h2 : (orbitSystemSection P n).app (op S)
        (bredonGen P n S.obj ((simplexMap P.toPairMap n).comp α)) = sectionValue P n S.obj α :=
      orbitSystemLift_gen _ _ _ _ S _
    have h3 := bredonGen_mapPair P.toPairMap α
    refine (congrArg₂ (fun a b : (((bredonSystem G).obj ((absSpace G).obj P)).X n).obj
      (op S.obj) => a + b) (congrArg (((bredonSystem G).map P.inclMap).f n |>.app (op S.obj)) h1)
        ((congrArg ((orbitSystemSection P n).app (op S)) h3).trans h2)).trans ?_
    exact retractValue_add_sectionValue P n S.obj α

theorem shortExact_orbitSystemSequence : (orbitSystemSequence P).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n =>
    (orbitSystemSplitting P n).shortExact

theorem map_comp_eq_map_comp {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {X Y Y' Z : C} {a : X ⟶ Y} {b : Y ⟶ Z} {c : X ⟶ Y'} {d : Y' ⟶ Z} (h : a ≫ b = c ≫ d) :
    F.map a ≫ F.map b = F.map c ≫ F.map d := by
  rw [← F.map_comp, h, F.map_comp]

namespace MackeyFunctor

variable (M : MackeyFunctor.{u, u, u} G)

/-- **The short exact sequence of chain complexes** `0 → C(A, ∅) → C(X, ∅) → C(X, A) → 0` of a pair
of `G`-spaces, for the complexes (9.4) with coefficients in a Mackey functor. -/
def bredonSequence (P : GSpacePair G) : ShortComplex (ChainComplex (ModuleCat.{u + 1} ℤ) ℕ) :=
  ShortComplex.mk (M.bredonChains.map P.inclMap) (M.bredonChains.map P.toPairMap) (by
    have h := congrArg ((functorTensor M.covariantModule).mapHomologicalComplex _).map
      (bredonSystem_incl_toPair P)
    rw [Functor.map_comp, Functor.map_zero] at h
    exact h)

/-- **The short exact sequence of cochain complexes** `0 → C(X, A) → C(X, ∅) → C(A, ∅) → 0` of a
pair of `G`-spaces, for the complexes (9.5) with coefficients in a Mackey functor. -/
def bredonCosequence (P : GSpacePair G) : ShortComplex (CochainComplex (ModuleCat.{u + 1} ℤ) ℕ) :=
  ShortComplex.mk (M.bredonCochains.map P.toPairMap.op) (M.bredonCochains.map P.inclMap.op) (by
    have h := congrArg (fun φ => (TauCeti.ChainComplex.linearYonedaFunctor ℤ
      M.contravariantModule).map (Quiver.Hom.op φ)) (bredonSystem_incl_toPair P)
    rw [op_comp, Functor.map_comp, op_zero, Functor.map_zero] at h
    exact h)

theorem shortExact_bredonSequence (P : GSpacePair G) : (M.bredonSequence P).ShortExact := by
  have h : ((orbitSystemSequence P).map ((functorTensor (orbitInclusion G ⋙
      M.covariantModule)).mapHomologicalComplex _)).ShortExact :=
    HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n =>
      ((orbitSystemSplitting P n).map
        (functorTensor (orbitInclusion G ⋙ M.covariantModule))).shortExact
  exact ShortComplex.shortExact_of_iso (ShortComplex.isoMk
    (M.orbitChainsIso.app ((absSub G).obj P)) (M.orbitChainsIso.app ((absSpace G).obj P))
    (M.orbitChainsIso.app P) (M.orbitChainsIso.hom.naturality P.inclMap).symm
    (M.orbitChainsIso.hom.naturality P.toPairMap).symm) h

theorem shortExact_bredonCosequence (P : GSpacePair G) : (M.bredonCosequence P).ShortExact := by
  have (n : ℕ) : IsSplitMono ((orbitSystemSequence P).f.f n) :=
    ⟨⟨⟨(orbitSystemSplitting P n).r, (orbitSystemSplitting P n).f_r⟩⟩⟩
  have h := TauCeti.ChainComplex.shortExact_map_linearYonedaFunctor ℤ
    ((orbitInclusion G).op ⋙ M.contravariantModule) (shortExact_orbitSystemSequence P)
  exact ShortComplex.shortExact_of_iso (ShortComplex.isoMk
    (M.orbitCochainsIso.symm.app (op P)) (M.orbitCochainsIso.symm.app (op ((absSpace G).obj P)))
    (M.orbitCochainsIso.symm.app (op ((absSub G).obj P)))
    (M.orbitCochainsIso.inv.naturality P.toPairMap.op).symm
    (M.orbitCochainsIso.inv.naturality P.inclMap.op).symm) h

/-- The map of short exact sequences induced by a `G`-map of pairs. -/
def bredonSequenceMap {P Q : GSpacePair G} (h : P ⟶ Q) :
    M.bredonSequence P ⟶ M.bredonSequence Q where
  τ₁ := M.bredonChains.map ((absSub G).map h)
  τ₂ := M.bredonChains.map ((absSpace G).map h)
  τ₃ := M.bredonChains.map h
  comm₁₂ := map_comp_eq_map_comp M.bredonChains ((subToSpace G).naturality h)
  comm₂₃ := map_comp_eq_map_comp M.bredonChains ((spaceToPair G).naturality h)

/-- The map of short exact sequences of cochain complexes induced by a `G`-map of pairs. -/
def bredonCosequenceMap {P Q : GSpacePair G} (h : P ⟶ Q) :
    M.bredonCosequence Q ⟶ M.bredonCosequence P where
  τ₁ := M.bredonCochains.map h.op
  τ₂ := M.bredonCochains.map ((absSpace G).map h).op
  τ₃ := M.bredonCochains.map ((absSub G).map h).op
  comm₁₂ := map_comp_eq_map_comp M.bredonCochains
    (congrArg Quiver.Hom.op ((spaceToPair G).naturality h).symm)
  comm₂₃ := map_comp_eq_map_comp M.bredonCochains
    (congrArg Quiver.Hom.op ((subToSpace G).naturality h).symm)

/-- **The connecting homomorphism** `δ : H_{n+1}(X, A; M) → H_n(A, ∅; M)`, a natural
transformation. -/
def bredonδ (n : ℕ) : M.bredonHomology (n + 1) ⟶ absSub G ⋙ M.bredonHomology n where
  app P := (M.shortExact_bredonSequence P).δ (n + 1) n rfl
  naturality P Q h := by
    have := HomologicalComplex.HomologySequence.δ_naturality (M.bredonSequenceMap h)
      (M.shortExact_bredonSequence P) (M.shortExact_bredonSequence Q) (n + 1) n rfl
    exact this.symm

/-- **The connecting homomorphism** `δ : H^n(A, ∅; M) → H^{n+1}(X, A; M)`, a natural
transformation. -/
def bredonCoδ (n : ℕ) : (absSub G).op ⋙ M.bredonCohomology n ⟶ M.bredonCohomology (n + 1) where
  app P := (M.shortExact_bredonCosequence P.unop).δ n (n + 1) rfl
  naturality P Q h := by
    have := HomologicalComplex.HomologySequence.δ_naturality (M.bredonCosequenceMap h.unop)
      (M.shortExact_bredonCosequence P.unop) (M.shortExact_bredonCosequence Q.unop) n (n + 1) rfl
    exact this.symm

end MackeyFunctor

end TopComb
