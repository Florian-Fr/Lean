module

public import TopComb.EquivariantHomotopy.CohomotopyModules.Operators

/-!
# Stable maps as classes of maps

After suspension with a complex representation a stable map `z ∈ ω₀ᴳ(X; Y)` is the class of a map of
the suspensions: if `z` is represented by `f : S^M ∧ X → S^M ∧ Y`, then the suspension of `z` with
`S^M` is the class of `f` (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, II §6,
p. 142–143).

* `StableClasses.suspend_stableClass_eq_classOfMap`
* `DegreePair.exists_shift_eq_classOfMap`: the version for the groups `ω₀ᴳ(S^U ∧ K; S^V ∧ X)`.
* `StableClasses.suspend_classOfMap`: the suspension of the class of a map.
* `StableClasses.smashSpace_zeroSphere`: the smash product with `S⁰` is the identity.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set OnePoint

universe u v w

namespace TopComb

open PointedGSpace DegreePair

variable {G : Type u} [Group G] {X Y : PointedGSpace.{u} G}

namespace StableClasses

section Real

variable {A B V : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [DistribMulAction G A] [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [DistribMulAction G B]

/-- The suspension maps are compatible with isomorphisms of representations. -/
theorem map_relabel_suspend (e : A ≃ₗ[ℝ] B) (he : ∀ (g : G) a, e (g • a) = g • e a)
    (e' : B ≃ₗ[ℝ] A) (he' : ∀ (g : G) a, e' (g • a) = g • e' a) (h : ∀ b, e (e' b) = b)
    (z : StableClasses X.smul_pt Y.smul_pt) :
    StableClasses.map (PointedGSpace.map (relabel e' he' X)) (PointedGSpace.map (relabel e he Y))
        (suspend A z) =
      (suspend B z : StableClasses (suspBase B X.smul_pt) (suspBase B Y.smul_pt)) := by
  obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
  obtain ⟨f, rfl⟩ := Quotient.exists_rep c
  refine (congrArg _ (suspend_stableClass A _)).trans (Eq.trans ?_ (suspend_stableClass B _).symm)
  refine (map_stableClass _ _ _).trans (congrArg (fun k ↦ stableClass (.mk k)) ?_)
  have h1 : ∀ {Z : PointedGSpace.{u} G} (a : A) (y : RepSuspension G M.Space Z.smul_pt),
      (repSmashMap (suspBase A Z.smul_pt) (suspBase B Z.smul_pt) M.Space
        (PointedGSpace.map (relabel e he Z))).1 (insertPoint Z.smul_pt a y) =
          insertPoint Z.smul_pt (e a) y :=
      fun {Z} a y ↦ by
    induction y using Smash.mk_induction with
    | h m z =>
      rw [insertPoint_mk_onePoint, insertPoint_mk_onePoint]
      rfl
  have h2 : ∀ {Z : PointedGSpace.{u} G} (b : B) (y : RepSuspension G M.Space Z.smul_pt),
      (repSmashMap (suspBase B Z.smul_pt) (suspBase A Z.smul_pt) M.Space
        (PointedGSpace.map (relabel e' he' Z))).1 (insertPoint Z.smul_pt b y) =
          insertPoint Z.smul_pt (e' b) y :=
      fun {Z} a y ↦ by
    induction y using Smash.mk_induction with
    | h m z =>
      rw [insertPoint_mk_onePoint, insertPoint_mk_onePoint]
      rfl
  refine Subtype.ext (EquivariantMap.ext fun y ↦ ?_)
  obtain ⟨b, y, rfl⟩ := exists_insertPoint_eq X.smul_pt y
  refine (congrArg (fun z ↦ (repSmashMap (suspBase A Y.smul_pt) (suspBase B Y.smul_pt) M.Space
    (PointedGSpace.map (relabel e he Y))).1 ((suspendMap A f).1 z)) (h2 b y)).trans ?_
  refine (congrArg (repSmashMap (suspBase A Y.smul_pt) (suspBase B Y.smul_pt) M.Space
    (PointedGSpace.map (relabel e he Y))).1 (suspendMap_insertPoint f (e' b) y)).trans
      ((h1 _ _).trans ?_)
  rw [h]
  exact (suspendMap_insertPoint f b y).symm

/-- The suspension of the class of a map `f` is the class of `id ∧ f`. -/
theorem suspend_classOfMap (f : X ⟶ Y) :
    suspend A (classOfMap X.smul_pt Y.smul_pt (PointedGSpace.map f)) =
      classOfMap (suspBase A X.smul_pt) (suspBase A Y.smul_pt)
        (PointedGSpace.map ((suspension A).map f)) := by
  refine (suspend_stableClass A _).trans (congrArg (fun k ↦ stableClass (.mk k)) ?_)
  refine Subtype.ext (EquivariantMap.ext fun y ↦ ?_)
  obtain ⟨a, y, rfl⟩ := exists_insertPoint_eq X.smul_pt y
  refine (suspendMap_insertPoint _ a y).trans ?_
  induction y using Smash.mk_induction with
  | h m z =>
    rw [insertPoint_mk_onePoint]
    exact insertPoint_mk_onePoint _ _ _

end Real

section Complex

variable {M : Type} [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]
  [DistribMulAction G M] [SMulCommClass G ℂ M]

/-- **The suspension of the class of `f : S^M ∧ X → S^M ∧ Y`** with the complex representation `M`
is the class of the map `f`. -/
theorem suspend_stableClass_eq_classOfMap
    (f : PointedEquivariantMap G (RepSuspension G M X.smul_pt) (RepSuspension G M Y.smul_pt)
      Smash.base Smash.base) :
    suspend M (stableClass (.mk f)) =
      classOfMap (suspBase M X.smul_pt) (suspBase M Y.smul_pt) f := by
  refine (suspend_stableClass M _).trans
    (Eq.trans ?_ (stableClass_mk_repSmashMap (V := M) _ _ f))
  refine congrArg stableClass (assocClasses.injective ?_)
  rw [assocClasses_suspendRep]
  refine (stabClasses_eq_of_complex (swapIso M M ℂ) (.refl ℂ (M × M)) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (.mk f)).trans ?_
  refine congrArg PointedEquivariantHomotopyClasses.mk
    (eq_stabMap_of_translate X.smul_pt Y.smul_pt (.refl ℝ (M × M)) (fun _ _ ↦ rfl) _
      fun u z ↦ ?_).symm
  have h1 : ∀ {Z : PointedGSpace.{u} G} (y : RepSuspension G M Z.smul_pt),
      translate Z.smul_pt (.refl ℝ (M × M)) u y =
        (assocMap Z.smul_pt).1 (Smash.mk (u : OnePoint M) y) := fun {Z} y ↦ by
    induction y using RepSuspension.induction with
    | hbase =>
      rw [translate_base]
      exact (((assocMap Z.smul_pt).1.congr_arg (Smash.mk_right _)).trans
        (assocMap Z.smul_pt).2).symm
    | hmk v x => exact (translate_mk ..).trans (assocMap_mk Z.smul_pt u v x).symm
  rw [h1, h1]
  refine (congrArg (fun y ↦ (assocMap Y.smul_pt).1 ((repSmashMap _ _ M f).1 y))
    (assocInv_assocMap X.smul_pt _)).trans ?_
  rfl

end Complex

/-- The smash product with `S⁰` is the identity. -/
theorem smashSpace_zeroSphere {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [DistribMulAction G A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [FiniteDimensional ℝ B] [DistribMulAction G B]
    (z : StableClasses (suspBase A (ZeroSphere.fix.{u} G)) (suspBase B (ZeroSphere.fix.{u} G))) :
    smashSpace (ZeroSphere.fix.{u} G) z = z := by
  obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
  obtain ⟨f, rfl⟩ := Quotient.exists_rep c
  refine (smashSpace_stableClass _ f).trans (congrArg (fun k ↦ stableClass (.mk k)) ?_)
  refine smashSpace_ext _ fun w a x ↦ (smashSpace_mk _ f w a x).trans ?_
  have h1 : ∀ y, fibreIncl.{u} (ZeroSphere.fix.{u} G) (Sum.inl PUnit.unit)
      (y : SphereSpace.{u} G M.Space B) = y := fun y ↦ by
    obtain ⟨w, a, rfl⟩ := exists_unitSmashPoint_eq y
    exact fibreIncl_mk _ _ w a
  rcases x with x | x
  · exact h1 _
  · have h2 : (Smash.mk w (Smash.mk a (Sum.inr x)) : SphereSpace.{u} G M.Space A) = Smash.base :=
      (congrArg (Smash.mk w) (Smash.mk_right a)).trans (Smash.mk_right w)
    have h3 : ∀ y, fibreIncl.{u} (ZeroSphere.fix.{u} G) (Sum.inr x)
        (y : SphereSpace.{u} G M.Space B) = Smash.base := fun y ↦ by
      obtain ⟨w, a, rfl⟩ := exists_unitSmashPoint_eq y
      exact (fibreIncl_mk _ _ w a).trans
        ((congrArg (Smash.mk w) (Smash.mk_right a)).trans (Smash.mk_right w))
    exact (h3 _).trans ((f.1.congr_arg h2).trans f.2).symm

end StableClasses

namespace DegreePair

variable {K : PointedGSpace.{u} G}

/-- **Each element of `ω₀ᴳ(S^U ∧ K; S^V ∧ X)` becomes the class of a map** after suspension with a
complex representation. -/
theorem exists_shift_eq_classOfMap {P : DegreePair G} (z : P.Classes K X) :
    ∃ (Q : DegreePair G) (D : DegreeHom P Q)
      (h : (suspension Q.1.Space).obj K ⟶ (suspension Q.2.Space).obj X),
      D.shift K X z = StableClasses.classOfMap _ _ (map h) := by
  obtain ⟨M, c, rfl⟩ := exists_stableClass_eq z
  obtain ⟨f, rfl⟩ := Quotient.exists_rep c
  let A : GradedRep G := ⟨M.rep, 0⟩
  let D : DegreeHom P (SumIso.sum A P.1, SumIso.sum A P.2) :=
    ⟨A, SumIso.toSum _ _, SumIso.toSum _ _⟩
  let m := repMarking M.rep
  have hm : ∀ (g : G) a, m.iso.symm (g • a) = g • m.iso.symm a := fun _ _ ↦ rfl
  let k : (suspension M.Space).obj ((suspension P.1.Space).obj K) ⟶
    (suspension M.Space).obj ((suspension P.2.Space).obj X) := f
  refine ⟨_, D, (sphereSumInv K.smul_pt D.φ.lin D.φ.lin_smul : _ ⟶ (suspension A.Space).obj
    ((suspension P.1.Space).obj K)) ≫ relabel m.iso.symm hm _ ≫ k ≫ relabel m.iso m.map_smul _ ≫
      push D.ψ.lin D.ψ.lin_smul X, ?_⟩
  refine (congrArg (StableClasses.map _ _) (StableClasses.map_relabel_suspend
    (X := (suspension P.1.Space).obj K)
    (Y := (suspension P.2.Space).obj X) m.iso m.map_smul m.iso.symm hm
      m.iso.apply_symm_apply (stableClass (.mk f))).symm).trans ?_
  refine (congrArg (fun y ↦ StableClasses.map _ _ (StableClasses.map _ _ y))
    (StableClasses.suspend_stableClass_eq_classOfMap (X := (suspension P.1.Space).obj K)
      (Y := (suspension P.2.Space).obj X) f)).trans ?_
  refine (congrArg _ (StableClasses.map_classOfMap _ _ _ _ _)).trans
    ((StableClasses.map_classOfMap _ _ _ _ _).trans ?_)
  rfl

end DegreePair

end TopComb
