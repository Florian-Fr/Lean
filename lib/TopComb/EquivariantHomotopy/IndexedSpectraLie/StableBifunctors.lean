module

public import TopComb.EquivariantHomotopy.IndexedSpectra.SpectrumTheories
public import TopComb.EquivariantHomotopy.PairTheories.UnstableExact

/-!
# Stable bifunctors on pointed `G`-spaces and their theories

A stable bifunctor `F` (`TopComb.StableBifunctor`) consists of abelian groups `F(X; Y)` for pointed
`G`-spaces `X` and `Y`, contravariant in `X` and covariant in `Y`, which depend only on homotopy
classes of maps, with natural isomorphisms `F(X; Y) ≅ F(S¹ ∧ X; S¹ ∧ Y)` and exact sequences for the
mapping cones in both variables. Examples are the groups `χ₀ᴳ(X; Y)` of a spectrum, over all
representations or over a class of representations.

From these data the constructions of T. tom Dieck, *Transformation Groups*, de Gruyter, 1987,
pp. 140–145, are carried out once:

* `TopComb.StableBifunctor.Graded`: the groups `F_n(X; Y)`, `n ∈ ℤ`, which are `F(S^n ∧ X; Y)` for
  `n > 0` and `F(X; S^{-n} ∧ Y)` for `n < 0`, p. 142.
* `TopComb.StableBifunctor.graded_exact_right`, `TopComb.StableBifunctor.graded_exact_left`: the
  exact sequences (6.3).
* `TopComb.StableBifunctor.suspendRight`, `TopComb.StableBifunctor.suspendLeft`: the natural
  suspension isomorphisms (6.5) and (6.6).
* `TopComb.StableBifunctor.homology`, `TopComb.StableBifunctor.cohomology`: the homology theory
  `Y ↦ F_n(A; Y)` and the cohomology theory `X ↦ F_{-n}(X; A)`, in the sense of (6.7).
* `TopComb.StableBifunctor.Hom`: morphisms of stable bifunctors and the maps which they induce,
  among them transformations of homology theories (`TopComb.StableBifunctor.Hom.homology`).
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory

universe v u₁ u₂ w w' w''

namespace TopComb

open PointedGSpace HomotopySpectrum

open scoped PointedGSpace.HoMap

open PointedGSpace.HoMap

/-- **A stable bifunctor** on pointed `G`-spaces: abelian groups `F(X; Y)`, contravariant in `X` and
covariant in `Y`, homotopy invariant, with natural isomorphisms `F(X; Y) ≅ F(S¹ ∧ X; S¹ ∧ Y)`, which
are exact on the sequences `X → Y → C(f)` in both variables. -/
structure StableBifunctor (G : Type v) [Group G] where
  /-- The groups `F(X; Y)`. -/
  obj : PointedGSpace.{u₁} G → PointedGSpace.{u₂} G → Type w
  [group : ∀ X Y, AddCommGroup (obj X Y)]
  /-- The homomorphism `F(X; Y) → F(X'; Y')` of homotopy classes `X' → X` and `Y → Y'`. -/
  map : ∀ {X X' : PointedGSpace.{u₁} G} {Y Y' : PointedGSpace.{u₂} G}, HoMap X' X → HoMap Y Y' →
    obj X Y →+ obj X' Y'
  map_id : ∀ {X : PointedGSpace.{u₁} G} {Y : PointedGSpace.{u₂} G} (z : obj X Y),
    map (HoMap.id X) (HoMap.id Y) z = z
  map_map : ∀ {X X' X'' : PointedGSpace.{u₁} G} {Y Y' Y'' : PointedGSpace.{u₂} G}
    (α : HoMap X' X) (α' : HoMap X'' X') (β : HoMap Y Y') (β' : HoMap Y' Y'') (z : obj X Y),
    map α' β' (map α β z) = map (α ⊚ α') (β' ⊚ β) z
  /-- The suspension isomorphisms `F(X; Y) ≅ F(S¹ ∧ X; S¹ ∧ Y)`. -/
  suspendOne : ∀ (X : PointedGSpace.{u₁} G) (Y : PointedGSpace.{u₂} G),
    obj X Y ≃+ obj (susp (TrivialRep G 1) X) (susp (TrivialRep G 1) Y)
  suspendOne_map : ∀ {X X' : PointedGSpace.{u₁} G} {Y Y' : PointedGSpace.{u₂} G}
    (α : HoMap X' X) (β : HoMap Y Y') (z : obj X Y), suspendOne X' Y' (map α β z) =
      map (hoRight (repSphere G (TrivialRep G 1)) α) (hoRight (repSphere G (TrivialRep G 1)) β)
        (suspendOne X Y z)
  exact_right : ∀ (A : PointedGSpace.{u₁} G) {X Y : PointedGSpace.{u₂} G} (f : X ⟶ Y),
    Function.Exact (map (HoMap.id A) (of (PointedGSpace.map f)))
      (map (HoMap.id A) (of (PointedGSpace.map (coneIncl f))))
  exact_left : ∀ (A : PointedGSpace.{u₂} G) {X Y : PointedGSpace.{u₁} G} (f : X ⟶ Y),
    Function.Exact (map (of (PointedGSpace.map (coneIncl f))) (HoMap.id A))
      (map (of (PointedGSpace.map f)) (HoMap.id A))

namespace StableBifunctor

attribute [instance] StableBifunctor.group

variable {G : Type v} [Group G] (F : StableBifunctor.{v, u₁, u₂, w} G)

/-! ### Constant maps and exactness after a suspension -/

theorem coneIncl_comp {X Y : PointedGSpace.{u₁} G} (f : X ⟶ Y) :
    of (PointedGSpace.map (coneIncl f)) ⊚ of (PointedGSpace.map f) = zero X (cone f) :=
  of_eq_of_homotopic (MappingCone.incl_comp_homotopic X.smul_pt f)

/-- The constant map `Y → Y'` induces zero. -/
theorem map_zero_right {X X' : PointedGSpace.{u₁} G} {Y Y' : PointedGSpace.{u₂} G}
    (α : HoMap X' X) (z : F.obj X Y) : F.map α (zero Y Y') z = 0 := by
  have h1 : of (PointedGSpace.map (coneIncl (𝟙 Y))) = zero Y (cone (𝟙 Y)) :=
    (comp_id _).symm.trans (coneIncl_comp (𝟙 Y))
  have h2 : F.map (HoMap.id X) (zero Y (cone (𝟙 Y))) z = 0 := by
    rw [← h1]
    exact (F.exact_right X (𝟙 Y) z).2 ⟨z, F.map_id z⟩
  rw [← comp_id α, ← zero_comp (C := Y') (zero Y (cone (𝟙 Y))), ← id_comp α, comp_assoc, comp_id,
    ← F.map_map, h2, map_zero]

/-- The constant map `X' → X` induces zero. -/
theorem map_zero_left {X X' : PointedGSpace.{u₁} G} {Y Y' : PointedGSpace.{u₂} G}
    (β : HoMap Y Y') (z : F.obj X Y) : F.map (zero X' X) β z = 0 := by
  have h1 : of (PointedGSpace.map (coneIncl (𝟙 X'))) = zero X' (cone (𝟙 X')) :=
    (comp_id _).symm.trans (coneIncl_comp (𝟙 X'))
  have h2 : ∀ z : F.obj (cone (𝟙 X')) Y', F.map (zero X' (cone (𝟙 X'))) (HoMap.id Y') z = 0 :=
    fun z ↦ by
      have h3 := (F.exact_left Y' (𝟙 X') (F.map (of (PointedGSpace.map (coneIncl (𝟙 X'))))
        (HoMap.id Y') z)).2 ⟨z, rfl⟩
      rw [← h1]
      exact (F.map_id _).symm.trans h3
  rw [← comp_zero (A := X') (zero (cone (𝟙 X')) X), ← id_comp β, ← F.map_map, h2]

/-- Exactness of `F(A; S ∧ X) → F(A; S ∧ Y) → F(A; S ∧ C(f))`, `S` locally compact. -/
theorem exact_right_smash (S : PointedGSpace.{0} G) [LocallyCompactSpace S]
    (A : PointedGSpace.{u₁} G) {X Y : PointedGSpace.{u₂} G} (f : X ⟶ Y) : Function.Exact
      (F.map (HoMap.id A) (hoRight S (of (PointedGSpace.map f))))
      (F.map (HoMap.id A) (hoRight S (of (PointedGSpace.map (coneIncl f))))) := by
  let f' : S.smash X ⟶ S.smash Y := mapRight S (PointedGSpace.map f)
  obtain ⟨q, hq⟩ := exists_smashCone S f f' rfl
  intro z
  constructor
  · intro hz
    refine (F.exact_right A f' z).1 ?_
    rw [← hq, ← comp_id (HoMap.id A), ← F.map_map, hz, map_zero]
  · rintro ⟨w, rfl⟩
    rw [F.map_map, ← hoRight_comp, coneIncl_comp, hoRight_zero, F.map_zero_right]

/-- Exactness of `F(S ∧ C(f); A) → F(S ∧ Y; A) → F(S ∧ X; A)`, `S` locally compact. -/
theorem exact_left_smash (S : PointedGSpace.{0} G) [LocallyCompactSpace S]
    (A : PointedGSpace.{u₂} G) {X Y : PointedGSpace.{u₁} G} (f : X ⟶ Y) : Function.Exact
      (F.map (hoRight S (of (PointedGSpace.map (coneIncl f)))) (HoMap.id A))
      (F.map (hoRight S (of (PointedGSpace.map f))) (HoMap.id A)) := by
  let f' : S.smash X ⟶ S.smash Y := mapRight S (PointedGSpace.map f)
  obtain ⟨q, hq⟩ := exists_smashCone S f f' rfl
  intro z
  constructor
  · intro hz
    obtain ⟨w, rfl⟩ := (F.exact_left A f' z).1 hz
    exact ⟨F.map q (HoMap.id A) w, by rw [F.map_map, hq, comp_id]⟩
  · rintro ⟨w, rfl⟩
    rw [F.map_map, ← hoRight_comp, coneIncl_comp, hoRight_zero, F.map_zero_left]

/-! ### The graded groups -/

/-- **The groups** `F_n(X; Y)`, `n ∈ ℤ`: `F(S^n ∧ X; Y)` for `n > 0`, `F(X; Y)` for `n = 0` and
`F(X; S^{-n} ∧ Y)` for `n < 0`; compare T. tom Dieck, *Transformation Groups*, p. 142. -/
def Graded (X : PointedGSpace.{u₁} G) (Y : PointedGSpace.{u₂} G) : ℤ → Type w
  | .ofNat 0 => F.obj X Y
  | .ofNat (n + 1) => F.obj (susp (TrivialRep G (n + 1)) X) Y
  | .negSucc n => F.obj X (susp (TrivialRep G (n + 1)) Y)

instance instAddCommGroupGraded (X : PointedGSpace.{u₁} G) (Y : PointedGSpace.{u₂} G) :
    ∀ n : ℤ, AddCommGroup (F.Graded X Y n)
  | .ofNat 0 => F.group X Y
  | .ofNat (n + 1) => F.group (susp (TrivialRep G (n + 1)) X) Y
  | .negSucc n => F.group X (susp (TrivialRep G (n + 1)) Y)

section Graded

variable {X X' X'' : PointedGSpace.{u₁} G} {Y Y' Y'' : PointedGSpace.{u₂} G}

/-- **The homomorphism** `F_n(X; Y) → F_n(X'; Y')` of homotopy classes `X' → X` and `Y → Y'`. -/
def gradedMap (α : HoMap X' X) (β : HoMap Y Y') : ∀ n : ℤ, F.Graded X Y n →+ F.Graded X' Y' n
  | .ofNat 0 => F.map α β
  | .ofNat (n + 1) => F.map (hoRight (repSphere G (TrivialRep G (n + 1))) α) β
  | .negSucc n => F.map α (hoRight (repSphere G (TrivialRep G (n + 1))) β)

theorem gradedMap_id (n : ℤ) (z : F.Graded X Y n) :
    F.gradedMap (HoMap.id X) (HoMap.id Y) n z = z :=
  match n with
  | .ofNat 0 => F.map_id z
  | .ofNat (_ + 1) => (congrArg (fun α ↦ F.map α (HoMap.id Y) z) hoRight_id).trans (F.map_id z)
  | .negSucc _ => (congrArg (fun β ↦ F.map (HoMap.id X) β z) hoRight_id).trans (F.map_id z)

theorem gradedMap_gradedMap (α : HoMap X' X) (α' : HoMap X'' X') (β : HoMap Y Y')
    (β' : HoMap Y' Y'') (n : ℤ) (z : F.Graded X Y n) :
    F.gradedMap α' β' n (F.gradedMap α β n z) = F.gradedMap (α ⊚ α') (β' ⊚ β) n z :=
  match n with
  | .ofNat 0 => F.map_map α α' β β' z
  | .ofNat (_ + 1) => (F.map_map _ _ β β' z).trans
      (congrArg (fun α ↦ F.map α (β' ⊚ β) z) (hoRight_comp _ _).symm)
  | .negSucc _ => (F.map_map α α' _ _ z).trans
      (congrArg (fun β ↦ F.map (α ⊚ α') β z) (hoRight_comp _ _).symm)

/-- The isomorphism `F(X; Y) ≅ F(X'; Y')` of homotopy equivalences `X' ≃ X` and `Y ≃ Y'`. -/
def mapEquiv (α : HoMap X' X) (α' : HoMap X X') (hα : α ⊚ α' = HoMap.id X)
    (hα' : α' ⊚ α = HoMap.id X') (β : HoMap Y Y') (β' : HoMap Y' Y) (hβ : β ⊚ β' = HoMap.id Y')
    (hβ' : β' ⊚ β = HoMap.id Y) : F.obj X Y ≃+ F.obj X' Y' where
  __ := F.map α β
  invFun := F.map α' β'
  left_inv z := (F.map_map _ _ _ _ z).trans (by rw [hα, hβ', F.map_id])
  right_inv z := (F.map_map _ _ _ _ z).trans (by rw [hα', hβ, F.map_id])

section Congr

variable {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] [NormedAddCommGroup C]
  [NormedSpace ℝ C] [DistribMulAction G A] [DistribMulAction G B] [DistribMulAction G C]

variable (X Y) in
/-- The isomorphism `F(S^A ∧ S^B ∧ X; Y) ≅ F(S^C ∧ X; Y)` of an isomorphism `A ⊕ B ≅ C`. -/
def congrLeft (k : (A × B) ≃ₗ[ℝ] C) (hk : ∀ (g : G) p, k (g • p) = g • k p) :
    F.obj (susp A (susp B X)) Y ≃+ F.obj (susp C X) Y :=
  F.mapEquiv (of (sumInv k hk X)) (of (sumMap k hk X)) (of_sumInv_comp_of_sumMap k hk X)
    (of_sumMap_comp_of_sumInv k hk X) (HoMap.id Y) (HoMap.id Y) (comp_id _) (comp_id _)

variable (X Y) in
/-- The isomorphism `F(X; S^A ∧ S^B ∧ Y) ≅ F(X; S^C ∧ Y)` of an isomorphism `A ⊕ B ≅ C`. -/
def congrRight (k : (A × B) ≃ₗ[ℝ] C) (hk : ∀ (g : G) p, k (g • p) = g • k p) :
    F.obj X (susp A (susp B Y)) ≃+ F.obj X (susp C Y) :=
  F.mapEquiv (HoMap.id X) (HoMap.id X) (comp_id _) (comp_id _) (of (sumMap k hk Y))
    (of (sumInv k hk Y)) (of_sumMap_comp_of_sumInv k hk Y) (of_sumInv_comp_of_sumMap k hk Y)

end Congr

variable (X Y) in
/-- **The suspension isomorphism** `σ : F_n(X; Y) ≅ F_{n+1}(X; S¹ ∧ Y)`; compare T. tom Dieck,
*Transformation Groups*, (6.5), p. 143. For `n < 0` it is the identity, up to the identification
`S^{-n} = S^{-n-1} ∧ S¹`, and for `n ≥ 0` it is the given suspension isomorphism. -/
def suspendRight : ∀ n : ℤ, F.Graded X Y n ≃+ F.Graded X (susp (TrivialRep G 1) Y) (n + 1)
  | .ofNat 0 => F.suspendOne X Y
  | .ofNat (n + 1) => (F.suspendOne (susp (TrivialRep G (n + 1)) X) Y).trans
      (F.congrLeft X (susp (TrivialRep G 1) Y) (trivialSum' G (n + 1)) fun _ _ ↦ rfl)
  | .negSucc 0 => AddEquiv.refl (F.obj X (susp (TrivialRep G 1) Y))
  | .negSucc (n + 1) => (F.congrRight X Y (trivialSum G (n + 1) 1) fun _ _ ↦ rfl).symm

variable (X Y) in
/-- **The suspension isomorphism** `F_{n+1}(X; Y) ≅ F_n(S¹ ∧ X; Y)`; compare T. tom Dieck,
*Transformation Groups*, (6.6), p. 143, where `F^m = F_{-m}` and `m = -(n + 1)`. -/
def suspendLeft : ∀ n : ℤ, F.Graded X Y (n + 1) ≃+ F.Graded (susp (TrivialRep G 1) X) Y n
  | .ofNat 0 => AddEquiv.refl (F.obj (susp (TrivialRep G 1) X) Y)
  | .ofNat (n + 1) => (F.congrLeft X Y (trivialSum G (n + 1) 1) fun _ _ ↦ rfl).symm
  | .negSucc 0 => F.suspendOne X Y
  | .negSucc (n + 1) => (F.suspendOne X (susp (TrivialRep G (n + 1)) Y)).trans
      (F.congrRight (susp (TrivialRep G 1) X) Y (trivialSum' G (n + 1)) fun _ _ ↦ rfl)

/-- **Naturality of the suspension isomorphisms** `F_n(X; Y) ≅ F_{n+1}(X; S¹ ∧ Y)`. -/
theorem suspendRight_gradedMap (α : HoMap X' X) (β : HoMap Y Y') (n : ℤ) (z : F.Graded X Y n) :
    F.suspendRight X' Y' n (F.gradedMap α β n z) =
      F.gradedMap α (hoRight (repSphere G (TrivialRep G 1)) β) (n + 1) (F.suspendRight X Y n z) :=
  match n with
  | .ofNat 0 => F.suspendOne_map α β z
  | .ofNat (n + 1) => by
    refine (congrArg (F.map _ _) (F.suspendOne_map _ β z)).trans ?_
    refine (F.map_map _ _ _ _ _).trans (Eq.trans ?_ (F.map_map _ _ _ _ _).symm)
    rw [of_sumInv_naturality, id_comp, comp_id]
    rfl
  | .negSucc 0 => rfl
  | .negSucc (n + 1) => by
    refine (F.map_map _ _ _ _ _).trans (Eq.trans ?_ (F.map_map _ _ _ _ _).symm)
    rw [of_sumInv_naturality, id_comp, comp_id]

/-- **Naturality of the suspension isomorphisms** `F_{n+1}(X; Y) ≅ F_n(S¹ ∧ X; Y)`. -/
theorem suspendLeft_gradedMap (α : HoMap X' X) (β : HoMap Y Y') (n : ℤ)
    (z : F.Graded X Y (n + 1)) : F.suspendLeft X' Y' n (F.gradedMap α β (n + 1) z) =
      F.gradedMap (hoRight (repSphere G (TrivialRep G 1)) α) β n (F.suspendLeft X Y n z) :=
  match n with
  | .ofNat 0 => rfl
  | .ofNat (n + 1) => by
    refine (F.map_map _ _ _ _ _).trans (Eq.trans ?_ (F.map_map _ _ _ _ _).symm)
    rw [of_sumMap_naturality, id_comp, comp_id]
  | .negSucc 0 => F.suspendOne_map α β z
  | .negSucc (n + 1) => by
    refine (congrArg (F.map _ _) (F.suspendOne_map α _ z)).trans ?_
    refine (F.map_map _ _ _ _ _).trans (Eq.trans ?_ (F.map_map _ _ _ _ _).symm)
    rw [of_sumMap_naturality, id_comp, comp_id]
    rfl

end Graded

/-! ### The exact sequences of a mapping cone -/

/-- **Exactness in the second variable**: `F_n(A; X) → F_n(A; Y) → F_n(A; C(f))` is exact for each
`n`; compare T. tom Dieck, *Transformation Groups*, (6.3), p. 142. -/
theorem graded_exact_right (A : PointedGSpace.{u₁} G) {X Y : PointedGSpace.{u₂} G} (f : X ⟶ Y)
    (n : ℤ) : Function.Exact (F.gradedMap (HoMap.id A) (of (PointedGSpace.map f)) n)
      (F.gradedMap (HoMap.id A) (of (PointedGSpace.map (coneIncl f))) n) :=
  match n with
  | .ofNat 0 => F.exact_right A f
  | .ofNat (n + 1) => by
    have h := F.exact_right (susp (TrivialRep G (n + 1)) A) f
    rw [← hoRight_id] at h
    exact h
  | .negSucc n => F.exact_right_smash (repSphere G (TrivialRep G (n + 1))) A f

/-- **Exactness in the first variable**: `F_n(C(f); A) → F_n(Y; A) → F_n(X; A)` is exact for each
`n`; compare T. tom Dieck, *Transformation Groups*, (6.3), p. 142. -/
theorem graded_exact_left (A : PointedGSpace.{u₂} G) {X Y : PointedGSpace.{u₁} G} (f : X ⟶ Y)
    (n : ℤ) : Function.Exact (F.gradedMap (of (PointedGSpace.map (coneIncl f))) (HoMap.id A) n)
      (F.gradedMap (of (PointedGSpace.map f)) (HoMap.id A) n) :=
  match n with
  | .ofNat 0 => F.exact_left A f
  | .ofNat (n + 1) => F.exact_left_smash (repSphere G (TrivialRep G (n + 1))) A f
  | .negSucc n => by
    have h := F.exact_left (susp (TrivialRep G (n + 1)) A) f
    rw [← hoRight_id] at h
    exact h

/-! ### The theories of a stable bifunctor -/

section Theories

/-- **The homology theory** `Y ↦ F_n(A; Y)` of a stable bifunctor, in the sense of T. tom Dieck,
*Transformation Groups*, (6.7), p. 144. -/
def homology (C : ObjectProperty (PointedGSpace.{u₂} G)) (A : PointedGSpace.{u₁} G) :
    UnstableHomologyTheory.{u₂, v, w} C where
  h n :=
    { obj := fun Y ↦ .of (F.Graded A Y.obj n)
      map := fun f ↦ AddCommGrpCat.ofHom
        (F.gradedMap (HoMap.id A) (of (PointedGSpace.map f.hom)) n)
      map_id := fun _ ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext (F.gradedMap_id n))
      map_comp := fun f g ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦
        (F.gradedMap_gradedMap (HoMap.id A) (HoMap.id A) (of (PointedGSpace.map f.hom))
          (of (PointedGSpace.map g.hom)) n z).symm) }
  σ n Y _ := AddCommGrpCat.ofHom (F.suspendRight A Y.obj n).toAddMonoidHom
  σ_naturality n _ _ f _ _ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦
    F.suspendRight_gradedMap (HoMap.id A) (of (PointedGSpace.map f.hom)) n z)
  homotopy_invariance n _ _ _ _ hfg := congrArg
    (fun β ↦ AddCommGrpCat.ofHom (F.gradedMap (HoMap.id A) β n)) (of_eq_of_homotopic hfg)
  isIso_σ n Y _ := isIso_ofHom_addEquiv (F.suspendRight A Y.obj n)
  exact n _ _ f _ := F.graded_exact_right A f.hom n

/-- The identification of the groups `F_m(X; Y)` and `F_n(X; Y)` for `m = n`. -/
def gradedCongr {X : PointedGSpace.{u₁} G} {Y : PointedGSpace.{u₂} G} {m n : ℤ} (h : m = n) :
    F.Graded X Y m ≃+ F.Graded X Y n := h ▸ AddEquiv.refl _

theorem gradedCongr_gradedMap {X X' : PointedGSpace.{u₁} G} {Y Y' : PointedGSpace.{u₂} G}
    (α : HoMap X' X) (β : HoMap Y Y') {m n : ℤ} (h : m = n) (z : F.Graded X Y m) :
    F.gradedCongr h (F.gradedMap α β m z) = F.gradedMap α β n (F.gradedCongr h z) := by
  subst h
  rfl

/-- The suspension isomorphism `F^n(X; A) ≅ F^{n+1}(S¹ ∧ X; A)`, where `F^n = F_{-n}`. -/
def cohomologySuspension (X : PointedGSpace.{u₁} G) (A : PointedGSpace.{u₂} G) (n : ℤ) :
    F.Graded X A (-n) ≃+ F.Graded (susp (TrivialRep G 1) X) A (-(n + 1)) :=
  (F.gradedCongr (by ring)).trans (F.suspendLeft X A (-(n + 1)))

/-- **The cohomology theory** `X ↦ F^n(X; A) = F_{-n}(X; A)` of a stable bifunctor; compare
T. tom Dieck, *Transformation Groups*, p. 145. -/
def cohomology (C : ObjectProperty (PointedGSpace.{u₁} G)) (A : PointedGSpace.{u₂} G) :
    UnstableCohomologyTheory.{u₁, v, w} C where
  h n :=
    { obj := fun X ↦ .of (F.Graded X.unop.obj A (-n))
      map := fun f ↦ AddCommGrpCat.ofHom
        (F.gradedMap (of (PointedGSpace.map f.unop.hom)) (HoMap.id A) (-n))
      map_id := fun _ ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext (F.gradedMap_id (-n)))
      map_comp := fun f g ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦
        (F.gradedMap_gradedMap (of (PointedGSpace.map f.unop.hom))
          (of (PointedGSpace.map g.unop.hom)) (HoMap.id A) (HoMap.id A) (-n) z).symm) }
  σ n X _ := AddCommGrpCat.ofHom (F.cohomologySuspension X.obj A n).toAddMonoidHom
  σ_naturality n _ _ f _ _ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦
    (congrArg (F.suspendLeft _ _ _)
      (F.gradedCongr_gradedMap (of (PointedGSpace.map f.hom)) (HoMap.id A) (by ring) z)).trans
        (F.suspendLeft_gradedMap (of (PointedGSpace.map f.hom)) (HoMap.id A) (-(n + 1)) _))
  homotopy_invariance n _ _ _ _ hfg := congrArg
    (fun α ↦ AddCommGrpCat.ofHom (F.gradedMap α (HoMap.id A) (-n))) (of_eq_of_homotopic hfg)
  isIso_σ n X _ := isIso_ofHom_addEquiv (F.cohomologySuspension X.obj A n)
  exact n _ _ f _ := F.graded_exact_left A f.hom (-n)

end Theories

/-! ### Morphisms -/

/-- **A morphism of stable bifunctors**: natural homomorphisms `F(X; Y) → F'(X; Y)` which commute
with the suspension isomorphisms. -/
structure Hom (F : StableBifunctor.{v, u₁, u₂, w} G) (F' : StableBifunctor.{v, u₁, u₂, w'} G) where
  /-- The homomorphisms `F(X; Y) → F'(X; Y)`. -/
  app : ∀ (X : PointedGSpace.{u₁} G) (Y : PointedGSpace.{u₂} G), F.obj X Y →+ F'.obj X Y
  app_map : ∀ {X X' : PointedGSpace.{u₁} G} {Y Y' : PointedGSpace.{u₂} G} (α : HoMap X' X)
    (β : HoMap Y Y') (z : F.obj X Y), app X' Y' (F.map α β z) = F'.map α β (app X Y z)
  app_suspendOne : ∀ (X : PointedGSpace.{u₁} G) (Y : PointedGSpace.{u₂} G) (z : F.obj X Y),
    app _ _ (F.suspendOne X Y z) = F'.suspendOne X Y (app X Y z)

namespace Hom

variable {F} {F' : StableBifunctor.{v, u₁, u₂, w'} G} (t : Hom F F')

/-- The homomorphisms `F_n(X; Y) → F'_n(X; Y)` of a morphism of stable bifunctors. -/
def graded (X : PointedGSpace.{u₁} G) (Y : PointedGSpace.{u₂} G) :
    ∀ n : ℤ, F.Graded X Y n →+ F'.Graded X Y n
  | .ofNat 0 => t.app X Y
  | .ofNat (n + 1) => t.app (susp (TrivialRep G (n + 1)) X) Y
  | .negSucc n => t.app X (susp (TrivialRep G (n + 1)) Y)

variable {X X' : PointedGSpace.{u₁} G} {Y Y' : PointedGSpace.{u₂} G}

theorem bijective_graded (h : ∀ X Y, Function.Bijective (t.app X Y)) (n : ℤ) :
    Function.Bijective (t.graded X Y n) :=
  match n with
  | .ofNat 0 => h _ _
  | .ofNat (_ + 1) => h _ _
  | .negSucc _ => h _ _

theorem graded_gradedMap (α : HoMap X' X) (β : HoMap Y Y') (n : ℤ) (z : F.Graded X Y n) :
    t.graded X' Y' n (F.gradedMap α β n z) = F'.gradedMap α β n (t.graded X Y n z) :=
  match n with
  | .ofNat 0 => t.app_map α β z
  | .ofNat (_ + 1) => t.app_map _ β z
  | .negSucc _ => t.app_map α _ z

/-- The homomorphisms commute with the suspension isomorphisms `F_n(X; Y) ≅ F_{n+1}(X; S¹ ∧ Y)`. -/
theorem graded_suspendRight (n : ℤ) (z : F.Graded X Y n) :
    t.graded X (susp (TrivialRep G 1) Y) (n + 1) (F.suspendRight X Y n z) =
      F'.suspendRight X Y n (t.graded X Y n z) :=
  match n with
  | .ofNat 0 => t.app_suspendOne X Y z
  | .ofNat (_ + 1) => (t.app_map _ _ _).trans (congrArg (F'.map _ _) (t.app_suspendOne _ _ z))
  | .negSucc 0 => rfl
  | .negSucc (_ + 1) => t.app_map _ _ z

/-- The homomorphisms commute with the suspension isomorphisms `F_{n+1}(X; Y) ≅ F_n(S¹ ∧ X; Y)`. -/
theorem graded_suspendLeft (n : ℤ) (z : F.Graded X Y (n + 1)) :
    t.graded (susp (TrivialRep G 1) X) Y n (F.suspendLeft X Y n z) =
      F'.suspendLeft X Y n (t.graded X Y (n + 1) z) :=
  match n with
  | .ofNat 0 => rfl
  | .ofNat (_ + 1) => t.app_map _ _ z
  | .negSucc 0 => t.app_suspendOne X Y z
  | .negSucc (_ + 1) => (t.app_map _ _ _).trans (congrArg (F'.map _ _) (t.app_suspendOne _ _ z))

/-- The composite of two morphisms of stable bifunctors. -/
def comp {F'' : StableBifunctor.{v, u₁, u₂, w''} G} (t' : Hom F' F'') (t : Hom F F') :
    Hom F F'' where
  app X Y := (t'.app X Y).comp (t.app X Y)
  app_map α β z := (congrArg (t'.app _ _) (t.app_map α β z)).trans (t'.app_map α β _)
  app_suspendOne X Y z :=
    (congrArg (t'.app _ _) (t.app_suspendOne X Y z)).trans (t'.app_suspendOne X Y _)

/-- The inverse of a morphism of stable bifunctors which consists of isomorphisms. -/
def inverse (h : ∀ X Y, Function.Bijective (t.app X Y)) : Hom F' F where
  app X Y := (AddEquiv.ofBijective (t.app X Y) (h X Y)).symm.toAddMonoidHom
  app_map α β z := (AddEquiv.symm_apply_eq _).2 <| ((t.app_map α β _).trans
    (congrArg (F'.map α β) (AddEquiv.apply_symm_apply (.ofBijective _ (h _ _)) z))).symm
  app_suspendOne X Y z := (AddEquiv.symm_apply_eq _).2 <| ((t.app_suspendOne X Y _).trans
    (congrArg (F'.suspendOne X Y) (AddEquiv.apply_symm_apply (.ofBijective _ (h _ _)) z))).symm

theorem inverse_app_app (h : ∀ X Y, Function.Bijective (t.app X Y)) (z : F.obj X Y) :
    (t.inverse h).app X Y (t.app X Y z) = z :=
  AddEquiv.symm_apply_apply (.ofBijective _ (h X Y)) z

theorem bijective_inverse (h : ∀ X Y, Function.Bijective (t.app X Y))
    (X : PointedGSpace.{u₁} G) (Y : PointedGSpace.{u₂} G) :
    Function.Bijective ((t.inverse h).app X Y) :=
  (AddEquiv.ofBijective (t.app X Y) (h X Y)).symm.bijective

/-- **The transformation of homology theories** of a morphism of stable bifunctors. -/
def homology (C : ObjectProperty (PointedGSpace.{u₂} G)) (A : PointedGSpace.{u₁} G) :
    UnstableHomologyTheory.Transformation (F.homology C A) (F'.homology C A) where
  t n Y := t.graded A Y.obj n
  naturality n _ _ f z := t.graded_gradedMap (HoMap.id A) (of (PointedGSpace.map f.hom)) n z
  σ_comm n _ _ z := t.graded_suspendRight n z

end Hom

end StableBifunctor

end TopComb
