module

public import TopComb.FramedManifolds.SphereLoops

@[expose] public section

/-!
# Homotopy fibres with trivial cohomology

Let `g : B → K` be a map of path connected spaces, `k₀ = g(b₀)`, and let `k` be a field. Suppose
that the loop space of `K` at `k₀` has the cohomology of the sphere of dimension `d - 1`, and that
the product with the restriction `x = g^*u ∈ H^d(B; k)` of a class of `K` is an isomorphism
`H^q(B; k) → H^{q+d}(B; k)` for every `q`. Then the homotopy fibre of `g` has no cohomology in
positive degrees (`TopComb.FramedManifolds.subsingleton_absH_endFiber`): by the Thom isomorphism of
the path fibration (`TopComb.FramedManifolds.bijective_pairLerayHirsch_endClass`) the map
`H^m(E, Z) → H^m(E)` of the pair of a mapping path space `E` and the homotopy fibre `Z` is an
isomorphism in the degrees `m ≥ d`.
-/

noncomputable section

open CategoryTheory Limits Set Topology TauCeti AlgebraicTopology Module unitInterval
open scoped Topology.Homotopy

namespace TopComb.FramedManifolds

variable {k : Type} [Field k]

section Exact

variable {X : Type} [TopologicalSpace X] (A : Set X)

/-- The connecting homomorphism `Hⁱ(A; k) → Hⁱ⁺¹(X, A; k)`. -/
def connecting (i : ℕ) : AbsH k A i →ₗ[k] PairH k X A (i + 1) :=
  ((TopPair.ofSubset (X := TopCat.of X) A).singularCohomologyδ (ModuleCat.of k k) k
    (ModuleCat.of k k) i (i + 1) rfl).hom

theorem exists_connecting_eq {i : ℕ} {a : PairH k X A (i + 1)} (ha : toAbs A (i + 1) a = 0) :
    ∃ b, connecting A i b = a :=
  (ShortComplex.moduleCat_exact_iff _).1
    ((TopPair.ofSubset (X := TopCat.of X) A).singularCohomology_exact_relative (ModuleCat.of k k) k
      (ModuleCat.of k k) i (i + 1) rfl) a ha

theorem toAbs_connecting {i : ℕ} (b : AbsH k A i) : toAbs A (i + 1) (connecting A i b) = 0 :=
  ConcreteCategory.congr_hom
    (((TopPair.ofSubset (X := TopCat.of X) A).shortExact_singularCochainComplexShortComplex
      (ModuleCat.of k k) k (ModuleCat.of k k)).δ_comp i (i + 1) rfl) b

theorem exists_absPull_eq {i : ℕ} {b : AbsH k A i} (hb : connecting A i b = 0) :
    ∃ c, absPull (ContinuousMap.subtypeVal A) i c = b :=
  (ShortComplex.moduleCat_exact_iff _).1
    ((TopPair.ofSubset (X := TopCat.of X) A).singularCohomology_exact_subspace (ModuleCat.of k k) k
      (ModuleCat.of k k) i (i + 1) rfl) b hb

/-- **Vanishing of the cohomology of the subspace**: if `Hⁱ(X, A; k) → Hⁱ(X; k)` is onto and
`Hⁱ⁺¹(X, A; k) → Hⁱ⁺¹(X; k)` is injective, then `Hⁱ(A; k) = 0`. -/
theorem subsingleton_absH_of_toAbs {i : ℕ}
    (hs : Function.Surjective (toAbs (k := k) A i))
    (hi : Function.Injective (toAbs (k := k) A (i + 1))) : Subsingleton (AbsH k A i) := by
  refine subsingleton_of_forall_eq 0 fun b => ?_
  obtain ⟨c, rfl⟩ := exists_absPull_eq A (hi ((toAbs_connecting A b).trans (map_zero _).symm))
  exact (absPull_val_eq_zero_iff A i c).2 (hs c)

section Contractible

variable [ContractibleSpace X] {n : ℕ} [PathConnectedSpace A] (hA : HasSphereCohomology k (n + 1) A)

omit [PathConnectedSpace A] in
theorem surjective_connecting (i : ℕ) : Function.Surjective (connecting (k := k) A i) := by
  intro a
  have := subsingleton_cohomologyGroup_of_contractible k (TopCat.of X) i.succ_ne_zero
  exact exists_connecting_eq A (Subsingleton.elim (α := AbsH k X (i + 1)) _ _)

include hA

theorem subsingleton_pairH_of_contractible {q : ℕ} (hq : q ≠ n + 2) :
    Subsingleton (PairH k X A q) := by
  have hA' : Nonempty A := inferInstance
  rcases q with _ | _ | q
  · exact subsingleton_pairH_zero A
  · have := subsingleton_cohomologyGroup_of_contractible k (TopCat.of X) one_ne_zero
    refine (injective_toAbs_of_surjective (k := k) A (i := 0) rfl fun b => ?_).subsingleton
    obtain ⟨r, rfl⟩ := (bijective_cohomologyUnit k (TopCat.of A)).2 b
    exact ⟨cohomologyUnit r, (map_smul _ _ _).trans (congrArg (r • ·) (cohomologyMap_one _))⟩
  · have := hA.subsingleton (q + 1) q.succ_ne_zero (by omega)
    exact (surjective_connecting (k := k) A (q + 1)).subsingleton

omit [PathConnectedSpace A] in
theorem span_eq_top_of_contractible {u : PairH k X A (n + 2)} (hu : u ≠ 0) :
    Submodule.span k {u} = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun a => Submodule.mem_span_singleton.2 ?_
  obtain ⟨b, rfl⟩ := surjective_connecting (k := k) A (n + 1) u
  obtain ⟨c, rfl⟩ := surjective_connecting (k := k) A (n + 1) a
  obtain ⟨r, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' b
    (fun h => hu (by rw [h, map_zero]))).1 hA.finrank_eq c
  exact ⟨r, (map_smul _ _ _).symm⟩

end Contractible

end Exact

section Fibre

variable {B K : Type} [TopologicalSpace B] [TopologicalSpace K]

/-- **The class of the fibre is not zero.** Let `p` be a generalized loop of `B` of dimension
`n + 1` whose map `Sⁿ⁺¹ → B` is `(n + 1)`-connected, and `u ∈ Hⁿ⁺¹(K, g(b₀))` a class with
`g^*u ≠ 0`. Then the class of the fibre pair over `b₀` that is given by `u` is not zero. -/
theorem fiberClass_ne_zero (g : C(B, K)) (b₀ : B) {n : ℕ} (p : Ω^ (Fin (n + 1)) B b₀)
    (hp : (GenLoop.toSphere p).IsNConnected (n + 1)) (u : PairH k K {g b₀} (n + 1))
    (hu : absPull g (n + 1) (toAbs _ _ u) ≠ 0) : fiberClass (g b₀) (g b₀) u ≠ 0 := by
  let L : C(ULift.{0} (Fin (n + 1) → I), PathsFrom (g b₀)) :=
    ⟨fun z => ⟨⟨fun t => g (p fun i => t * z.down i), by fun_prop⟩, by
      refine congrArg g (GenLoop.boundary p _ ⟨0, Or.inl ?_⟩)
      exact zero_mul _⟩, by
      refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
      exact show Continuous fun q : ULift.{0} (Fin (n + 1) → I) × I =>
        g (p fun i => q.2 * q.1.down i) by fun_prop⟩
  have hL (z : ULift.{0} (Fin (n + 1) → I)) : (L z).1 1 = g (p z.down) :=
    congrArg (fun q => g (p q)) (funext fun i => one_mul _)
  have hL' : ∀ z ∈ (ULift.down ⁻¹' Cube.boundary (Fin (n + 1)) : Set (ULift.{0} _)),
      L z ∈ endsAt (g b₀) (g b₀) := fun z hz =>
    (hL z).trans (congrArg g (GenLoop.boundary p _ hz))
  have h₁ : TopPair.ofSubsetMap (X := TopCat.of (ULift.{0} (Fin (n + 1) → I)))
        (Y := TopCat.of (PathsFrom (g b₀))) (TopCat.ofHom L) hL' ≫
      TopPair.ofSubsetMap (Y := TopCat.of K) (TopCat.ofHom (endOf (g b₀))) (B' := {g b₀})
        (fun _ h => h) =
      GenLoop.toCubeBoundaryPairHom p ≫ TopPair.ofSubsetMap (X := TopCat.of B) (Y := TopCat.of K)
        (TopCat.ofHom g) (B := {b₀}) (B' := {g b₀}) (fun _ h => congrArg g h) := by
    refine TopPair.hom_ext_of_fst _ (TopCat.ext fun z => ?_)
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp]
    refine (TopPair.ofSubsetMap_fst_apply _ _ _).trans
      (Eq.trans ?_ (TopPair.ofSubsetMap_fst_apply _ _ _).symm)
    refine (congrArg (endOf (g b₀)) (TopPair.ofSubsetMap_fst_apply _ _ z)).trans ((hL z).trans ?_)
    exact congrArg g (GenLoop.toCubeBoundaryPairHom_fst_apply p z).symm
  have h₂ := ConcreteCategory.congr_hom (TopPair.singularCohomologyMap_comp (R := ModuleCat.of k k)
    (k := k) (M := ModuleCat.of k k) (TopPair.ofSubsetMap (X := TopCat.of (ULift.{0} _))
        (Y := TopCat.of (PathsFrom (g b₀))) (TopCat.ofHom L) hL')
      (TopPair.ofSubsetMap (Y := TopCat.of K) (TopCat.ofHom (endOf (g b₀))) (B' := {g b₀})
        (fun _ h => h)) (n + 1)) u
  have h₃ := ConcreteCategory.congr_hom (TopPair.singularCohomologyMap_comp (R := ModuleCat.of k k)
    (k := k) (M := ModuleCat.of k k) (GenLoop.toCubeBoundaryPairHom p)
      (TopPair.ofSubsetMap (X := TopCat.of B) (Y := TopCat.of K)
        (TopCat.ofHom g) (B := {b₀}) (B' := {g b₀}) (fun _ h => congrArg g h)) (n + 1)) u
  rw [h₁] at h₂
  intro h₀
  have h₄ : pairPull g (A := {b₀}) (B := {g b₀}) (fun _ h => congrArg g h) (n + 1) u = 0 := by
    refine injective_cube p hp (h₃.symm.trans (h₂.trans ?_))
    refine Eq.trans ?_ (map_zero _).symm
    exact (congrArg _ h₀).trans (LinearMap.map_zero (ModuleCat.Hom.hom _))
  refine hu ((toAbs_pairPull g (A := {b₀}) (B := {g b₀}) (fun _ h => congrArg g h)
    (n + 1) u).symm.trans ?_)
  rw [h₄, map_zero]

/-- The paths from `y` to `y` as a subspace of the paths that start at `y`. -/
def endsAtLoopHomeo (y : K) : endsAt y y ≃ₜ Ω K y where
  toFun l := ⟨l.1.1, l.1.2, l.2⟩
  invFun c := ⟨⟨c.toContinuousMap, c.source⟩, c.target⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_rng.2
    (continuous_subtype_val.comp continuous_subtype_val)
  continuous_invFun := (continuous_induced_dom.subtype_mk _).subtype_mk _

variable (g : C(B, K)) (b₀ : B) {n : ℕ} (p : Ω^ (Fin (n + 2)) B b₀)
  (hp : (GenLoop.toSphere p).IsNConnected (n + 2)) (u : PairH k K {g b₀} (n + 2))
  (hu : absPull g (n + 2) (toAbs _ _ u) ≠ 0) [PathConnectedSpace (Ω K (g b₀))]
  (hK : HasSphereCohomology k (n + 1) (Ω K (g b₀)))
  {ι : Type} (V : ι → Set B) (hVo : ∀ i, IsOpen (V i)) (hV : ⋃ i, V i = univ)
  (hVc : ∀ i, (ContinuousMap.subtypeVal (V i)).Homotopic (ContinuousMap.const (V i) b₀))

include hp hu hK hVo hV hVc

/-- The Leray–Hirsch map of the pair of the mapping path space and the homotopy fibre. -/
theorem bijective_pairLerayHirsch_endFiber (m : ℕ) :
    Function.Bijective (pairLerayHirsch (ModuleCat.of k k)
      (TopPair.ofSubset (X := TopCat.of (MappingPathSpace g)) (endFiber g (g b₀)))
      (Y := TopCat.of B) (TopCat.ofHom (MappingPathSpace.proj g))
      (oneClass (endClass g (g b₀) u)) m) := by
  have := contractibleSpace_pathsFrom (g b₀)
  let e := endsAtLoopHomeo (g b₀)
  have : PathConnectedSpace (endsAt (g b₀) (g b₀)) := e.symm.surjective.pathConnectedSpace
    e.symm.continuous
  have h₁ : HasSphereCohomology k (n + 1) (endsAt (g b₀) (g b₀)) :=
    hK.of_bijective' (e : C(endsAt (g b₀) (g b₀), Ω K (g b₀))) (bijective_absPull_homeomorph e)
  have h₂ := fiberClass_ne_zero g b₀ p hp u hu
  exact bijective_pairLerayHirsch_endClass g (g b₀) u b₀ h₂ (span_eq_top_of_contractible _ h₁ h₂)
    (fun q hq => subsingleton_pairH_of_contractible _ h₁ hq) V hVo hV hVc m

/-- **Homotopy fibres with trivial cohomology.** Let `d = n + 2`, let `g : B → K` be a map such that
the loop space of `K` at `g(b₀)` has the cohomology of the sphere of dimension `d - 1`, and let
`u ∈ H^d(K, g(b₀); k)` be a class such that the product with `g^*u ≠ 0` is an isomorphism
`H^q(B; k) → H^{q+d}(B; k)` for every `q`. If `H^q(B; k) = 0` for `0 < q < d`, a generalized loop of
`B` gives a `d`-connected map `S^d → B`, and `B` is covered by open sets whose inclusions are
null-homotopic, then the homotopy fibre of `g` has no cohomology in positive degrees. -/
theorem subsingleton_absH_endFiber
    (hcup : ∀ q m (h : q + (n + 2) = m), Function.Bijective fun a : AbsH k B q =>
      cohomologyCup h a (absPull g (n + 2) (toAbs _ _ u)))
    (hB : ∀ q, q ≠ 0 → q < n + 2 → Subsingleton (AbsH k B q)) (m : ℕ) (hm : m ≠ 0) :
    Subsingleton (AbsH k (endFiber g (g b₀)) m) := by
  have hLH := bijective_pairLerayHirsch_endFiber g b₀ p hp u hu hK V hVo hV hVc
  have h₁ (m : ℕ) (h : m < n + 2) :
      Subsingleton (PairH k (MappingPathSpace g) (endFiber g (g b₀)) m) :=
    subsingleton_pairH_of_lerayHirsch (MappingPathSpace.proj g) _ h (hLH m)
  have h₂ (m : ℕ) (h : m ≠ 0) (h' : m < n + 2) : Subsingleton (AbsH k (MappingPathSpace g) m) :=
    have := hB m h h'
    (bijective_absPull_proj (k := k) g m).2.subsingleton
  have h₃ (m : ℕ) (h : n + 2 ≤ m) :
      Function.Bijective (toAbs (k := k) (endFiber g (g b₀)) m) := by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' h
    have h₄ := (bijective_pairLerayHirsch_oneClass_iff (MappingPathSpace.proj g)
      (endClass g (g b₀) u) rfl).1 (hLH (q + (n + 2)))
    refine (Function.Bijective.of_comp_iff _ h₄).1 ?_
    have h₅ : absPull (⟨fun p => p.1.2 1, by fun_prop⟩ : C(MappingPathSpace g, K)) (n + 2)
        (toAbs _ _ u) = absPull (MappingPathSpace.proj g) (n + 2)
          (absPull g (n + 2) (toAbs _ _ u)) := by
      let H : (g.comp (MappingPathSpace.proj g)).Homotopy
          (⟨fun p => p.1.2 1, by fun_prop⟩ : C(MappingPathSpace g, K)) :=
        { toFun := fun z => z.2.1.2 z.1
          continuous_toFun := by fun_prop
          map_zero_left := fun p => p.2.trans (congrArg g (MappingPathSpace.proj_apply g p)).symm
          map_one_left := fun _ => rfl }
      rw [absPull_absPull, absPull_eq_of_homotopy H]
    have h₆ : ⇑(toAbs (k := k) (endFiber g (g b₀)) (q + (n + 2))) ∘
        cupPull (endFiber g (g b₀)) (MappingPathSpace.proj g) rfl (endClass g (g b₀) u) =
        absPull (MappingPathSpace.proj g) (q + (n + 2)) ∘ fun a =>
          cohomologyCup rfl a (absPull g (n + 2) (toAbs _ _ u)) := by
      funext a
      refine (toAbs_cupPull _ _ rfl _ a).trans ?_
      refine Eq.trans ?_ (cohomologyCup_absPull _ rfl _ _).symm
      refine congrArg _ (Eq.trans ?_ h₅)
      exact toAbs_pairPull _ _ _ _
    rw [h₆]
    exact (bijective_absPull_proj g _).comp (hcup q _ rfl)
  rcases lt_or_ge m (n + 2) with h | h
  · have := h₂ m hm h
    refine subsingleton_absH_of_toAbs _ (Function.surjective_to_subsingleton _) ?_
    rcases (show m + 1 ≤ n + 2 from h).lt_or_eq with h' | h'
    · have := h₁ (m + 1) h'
      exact Function.injective_of_subsingleton _
    · exact (h₃ (m + 1) h'.ge).1
  · exact subsingleton_absH_of_toAbs _ (h₃ m h).2 (h₃ (m + 1) (by omega)).1

end Fibre

end TopComb.FramedManifolds
