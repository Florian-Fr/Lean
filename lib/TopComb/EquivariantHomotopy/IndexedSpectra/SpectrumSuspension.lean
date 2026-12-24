module

public import TopComb.EquivariantHomotopy.IndexedSpectra.Spectrum

/-!
# The suspension isomorphisms of a spectrum

Let `E` be a homotopy spectrum over a group `G`. For pointed `G`-spaces `X` and `Y` let
`E.Classes X Y` be the direct limit of the groups `[S^V ∧ X, E(V) ∧ Y]⁰_G`; this is the group
`χ₀ᴳ(X; Y)` of T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, p. 142.

For a real representation `A` the maps `[S^V ∧ X, E(V) ∧ Y] → [S^V ∧ S^A ∧ X, E(V) ∧ S^A ∧ Y]`,
suspension with `S^A` followed by the exchange of factors, induce a natural homomorphism
`σ_A : χ₀ᴳ(X; Y) → χ₀ᴳ(S^A ∧ X; S^A ∧ Y)` (`TopComb.HomotopySpectrum.suspend`). If the orbits of `G`
on `A` are bounded, then `σ_A` is an isomorphism (`TopComb.HomotopySpectrum.bijective_suspend`);
see (6.4), p. 143. The condition holds for finite groups and for compact groups with continuous
action. It is used for the homotopy inverse of the exchange `S^A ∧ (E(V) ∧ Y) → E(V) ∧ (S^A ∧ Y)`,
whose inverse need not be continuous for arbitrary spaces `E(V)` and `Y`.
-/

@[expose] public section

noncomputable section

open Set Topology OnePoint

universe v u u₁ u₂ u₃ u₄

namespace TopComb

open ComplexRep PointedGSpace StableSystem

open scoped PointedGSpace.HoMap

open PointedGSpace.HoMap

variable {G : Type v} [Group G]

/-! ### Real representations and the exchange -/

namespace PointedGSpace

section Real

variable {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] [NormedAddCommGroup C]
  [NormedSpace ℝ C] [DistribMulAction G A] [DistribMulAction G B]
  [DistribMulAction G C] (φ : (A × B) ≃ₗ[ℝ] C) (hφ : ∀ (g : G) p, φ (g • p) = g • φ p)

/-- The exchange of `S^C` with a space is the composite of the exchanges with `S^B` and `S^A`, for
an isomorphism `A ⊕ B ≅ C`. -/
theorem exchHo_sumMap [FiniteDimensional ℝ C] (S : PointedGSpace.{u₁} G)
    (X : PointedGSpace.{u₂} G) :
    exchHo (repSphere G C) S X ⊚ of (sumMap φ hφ (S.smash X)) =
      hoRight S (of (sumMap φ hφ X)) ⊚ exchHo (repSphere G A) S (susp B X) ⊚
        hoRight (repSphere G A) (exchHo (repSphere G B) S X) := by
  refine of_eq_of₃ (f₀ := (exchange (repSphere G C) S X).comp (sumMap φ hφ (S.smash X)))
    (f₁ := (mapRight S (sumMap φ hφ X)).comp ((exchange (repSphere G A) S (susp B X)).comp
      (mapRight (repSphere G A) (exchange (repSphere G B) S X)))) fun u v s x ↦ ?_
  refine (congrArg (exchange (repSphere G C) S X).1 (sumMap_smk φ hφ (S.smash X) u v
    (smk s x))).trans ?_
  exact congrArg (smk (B := susp C X) s) (sumMap_smk φ hφ X u v x).symm

/-- The exchange of a locally compact space `S` with `S^C` is the composite of the exchanges with
`S^A` and `S^B`, for an isomorphism `A ⊕ B ≅ C`. -/
theorem exchHo_sumMap' (S : PointedGSpace.{u₁} G) [LocallyCompactSpace S]
    (X : PointedGSpace.{u₂} G) :
    exchHo S (repSphere G C) X ⊚ hoRight S (of (sumMap φ hφ X)) =
      of (sumMap φ hφ (S.smash X)) ⊚ hoRight (repSphere G A) (exchHo S (repSphere G B) X) ⊚
        exchHo S (repSphere G A) (susp B X) := by
  refine of_eq_of₃ (f₀ := (exchange S (repSphere G C) X).comp (mapRight S (sumMap φ hφ X)))
    (f₁ := (sumMap φ hφ (S.smash X)).comp ((mapRight (repSphere G A)
      (exchange S (repSphere G B) X)).comp (exchange S (repSphere G A) (susp B X))))
      fun s u v x ↦ ?_
  refine (congrArg (fun z ↦ (exchange S (repSphere G C) X).1 (smk (B := susp C X) s z))
    (sumMap_smk φ hφ X u v x)).trans ?_
  exact (sumMap_smk φ hφ (S.smash X) u v (smk s x)).symm

end Real

/-- **The homotopy inverse of the exchange** for the sphere of a representation with bounded
orbits. -/
theorem exists_exchHo_inverse (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [DistribMulAction G A] [SMulCommClass G ℝ A]
    (hA : HasBoundedOrbits G A) (E : PointedGSpace.{u₁} G) (Y : PointedGSpace.{u₂} G) :
    ∃ r : HoMap (E.smash (susp A Y)) (susp A (E.smash Y)),
      exchHo (repSphere G A) E Y ⊚ r = HoMap.id _ ∧ r ⊚ exchHo (repSphere G A) E Y = HoMap.id _ :=
  ⟨of (exchangeInv _ (hasCollapse_repSphere A hA) E Y), exchange_comp_exchangeInv _ _ E Y,
    exchangeInv_comp_exchange _ _ E Y⟩

end PointedGSpace

/-! ### The groups `χ₀ᴳ(X; Y)` -/

namespace HomotopySpectrum

variable (E : HomotopySpectrum.{v, u} G)

/-- **The abelian group** `χ₀ᴳ(X; Y)` of a spectrum `χ = E` (T. tom Dieck, *Transformation Groups*,
p. 142): the direct limit of the groups `[S^V ∧ X, E(V) ∧ Y]⁰_G`. -/
abbrev Classes (X : PointedGSpace.{u₁} G) (Y : PointedGSpace.{u₂} G) : Type (max v u₁ u u₂) :=
  SpectrumClasses X (E.smash Y)

variable {E} {X X' X'' : PointedGSpace.{u₁} G} {Y Y' Y'' : PointedGSpace.{u₂} G}
  {U V W : ComplexRep G}

/-- The element of `χ₀ᴳ(X; Y)` which is represented by a class in `[S^V ∧ X, E(V) ∧ Y]⁰_G`. -/
def rep (c : HoMap (susp V X) ((E.space V).smash Y)) : E.Classes X Y :=
  SpectrumClasses.rep (B := E.smash Y) c

theorem exists_rep_eq (z : E.Classes X Y) :
    ∃ (V : ComplexRep G) (c : HoMap (susp V X) ((E.space V).smash Y)), rep c = z :=
  SpectrumClasses.exists_rep_eq z

/-- The map `b_{W,V} : [S^V ∧ X, E(V) ∧ Y]⁰_G → [S^W ∧ X, E(W) ∧ Y]⁰_G` of an isomorphism
`U ⊕ V ≅ W` (T. tom Dieck, *Transformation Groups*, p. 141–142). -/
def bond (e : (U.prod V).Iso W) (c : HoMap (susp V X) ((E.space V).smash Y)) :
    HoMap (susp W X) ((E.space W).smash Y) :=
  hoLeft Y (E.str e) ⊚ assocHo (repSphere G U) (E.space V) Y ⊚ stabHo e c

theorem str_comp_stabHo (e : (U.prod V).Iso W) (c : HoMap (susp V X) ((E.space V).smash Y)) :
    (E.smash Y).str e ⊚ stabHo e c = bond e c := comp_assoc _ _ _

@[simp]
theorem rep_bond (e : (U.prod V).Iso W) (c : HoMap (susp V X) ((E.space V).smash Y)) :
    rep (bond e c) = rep c :=
  (congrArg rep (str_comp_stabHo e c)).symm.trans
    (SpectrumClasses.rep_str_stabHo (B := E.smash Y) e c)

theorem bond_eq (e : (U.prod V).Iso W) (c : HoMap (susp V X) ((E.space V).smash Y)) :
    bond e c = hoLeft Y (E.str e) ⊚ assocHo (repSphere G U) (E.space V) Y ⊚
      hoRight (repSphere G U) c ⊚ splitHo e X := rfl

theorem bond_zero (e : (U.prod V).Iso W) :
    bond (E := E) e (zero (susp V X) ((E.space V).smash Y)) = zero _ _ := by
  rw [bond_eq, hoRight_zero, zero_comp, comp_zero, comp_zero]

theorem rep_add (c d : HoMap (susp ((line G).prod V) X) ((E.space _).smash Y)) :
    rep (c + d) = (rep c + rep d : E.Classes X Y) := SpectrumClasses.rep_add (B := E.smash Y) c d

theorem rep_zero (V : ComplexRep G) :
    rep (zero (susp V X) ((E.space V).smash Y)) = (0 : E.Classes X Y) :=
  SpectrumClasses.rep_zero (B := E.smash Y) V

theorem exists_bond_eq_zero {c : HoMap (susp V X) ((E.space V).smash Y)}
    (h : (rep c : E.Classes X Y) = 0) :
    ∃ (U W : ComplexRep G) (e : (U.prod V).Iso W), bond e c = zero _ _ := by
  obtain ⟨U, W, e, h⟩ := SpectrumClasses.exists_eq_zero (B := E.smash Y) h
  exact ⟨U, W, e, (str_comp_stabHo e c).symm.trans h⟩

/-- **The homomorphism** `χ₀ᴳ(X; Y) → χ₀ᴳ(X'; Y')` of homotopy classes `X' → X` and `Y → Y'`. -/
def mapHom (α : HoMap X' X) (β : HoMap Y Y') : E.Classes X Y →+ E.Classes X' Y' :=
  SpectrumClasses.map α (E.smashHom β)

@[simp]
theorem mapHom_rep (α : HoMap X' X) (β : HoMap Y Y')
    (c : HoMap (susp V X) ((E.space V).smash Y)) : mapHom α β (rep c : E.Classes X Y) =
      rep (hoRight (E.space V) β ⊚ c ⊚ hoRight (repSphere G V) α) :=
  SpectrumClasses.map_rep α (E.smashHom β) c

@[simp]
theorem mapHom_id (z : E.Classes X Y) : mapHom (HoMap.id X) (HoMap.id Y) z = z := by
  obtain ⟨V, c, rfl⟩ := exists_rep_eq z
  rw [mapHom_rep, hoRight_id, hoRight_id, id_comp, comp_id]

theorem mapHom_mapHom (α : HoMap X' X) (α' : HoMap X'' X') (β : HoMap Y Y') (β' : HoMap Y' Y'')
    (z : E.Classes X Y) : mapHom α' β' (mapHom α β z) = mapHom (α ⊚ α') (β' ⊚ β) z := by
  obtain ⟨V, c, rfl⟩ := exists_rep_eq z
  simp only [mapHom_rep, hoRight_comp, comp_assoc]

theorem mapHom_zero_right (α : HoMap X' X) (z : E.Classes X Y) :
    mapHom α (zero Y Y') z = 0 := by
  obtain ⟨V, c, rfl⟩ := exists_rep_eq z
  rw [mapHom_rep, hoRight_zero, zero_comp, rep_zero]

theorem mapHom_zero_left (β : HoMap Y Y') (z : E.Classes X Y) :
    mapHom (zero X' X) β z = 0 := by
  obtain ⟨V, c, rfl⟩ := exists_rep_eq z
  rw [mapHom_rep, hoRight_zero, comp_zero, comp_zero, rep_zero]

/-- The isomorphism `χ₀ᴳ(X; Y) ≅ χ₀ᴳ(X'; Y')` of homotopy equivalences `X' ≃ X` and `Y ≃ Y'`. -/
def mapEquiv (α : HoMap X' X) (α' : HoMap X X') (hα : α ⊚ α' = HoMap.id X)
    (hα' : α' ⊚ α = HoMap.id X') (β : HoMap Y Y') (β' : HoMap Y' Y) (hβ : β ⊚ β' = HoMap.id Y')
    (hβ' : β' ⊚ β = HoMap.id Y) : E.Classes X Y ≃+ E.Classes X' Y' where
  __ := mapHom α β
  invFun := mapHom α' β'
  left_inv z := (mapHom_mapHom _ _ _ _ z).trans (by rw [hα, hβ', mapHom_id])
  right_inv z := (mapHom_mapHom _ _ _ _ z).trans (by rw [hα', hβ, mapHom_id])

/-! ### The suspension homomorphisms -/

section Suspend

variable (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [DistribMulAction G A]

/-- The map `[S^V ∧ X, E(V) ∧ Y] → [S^V ∧ S^A ∧ X, E(V) ∧ S^A ∧ Y]`: suspension with `S^A` followed
by the exchange of factors (T. tom Dieck, *Transformation Groups*, p. 143). -/
def suspendRep (c : HoMap (susp V X) ((E.space V).smash Y)) :
    HoMap (susp V (susp A X)) ((E.space V).smash (susp A Y)) :=
  exchHo (repSphere G A) (E.space V) Y ⊚ hoRight (repSphere G A) c ⊚
    exchHo (repSphere G V) (repSphere G A) X

/-- The maps `suspendRep` are compatible with the maps `b_{W,V}`. -/
theorem suspendRep_bond (e : (U.prod V).Iso W) (c : HoMap (susp V X) ((E.space V).smash Y)) :
    suspendRep A (bond e c) = bond e (suspendRep A c) := by
  have h1 := hoRight_splitHo_exchHo e (repSphere G A) X
  have h2 := (exchHo_hoRight_hoRight (repSphere G U) (A := repSphere G A) c).symm
  have h3 := exchHo_hoRight_hoLeft (repSphere G A) (B := Y) (E.str e)
  have h4 := exchHo_assocHo (repSphere G A) (repSphere G U) (E.space V) Y
  rw [suspendRep, bond_eq, bond_eq, suspendRep]
  simp only [hoRight_comp, comp_assoc]
  rw [h1, comp_eq_comp_left h2, comp_eq_comp_left h3]
  refine congrArg (hoLeft (susp A Y) (E.str e) ⊚ ·) ?_
  rw [← comp_assoc (assocHo _ _ _), ← h4]
  simp only [comp_assoc]

theorem suspendRep_zero :
    suspendRep (E := E) A (zero (susp V X) ((E.space V).smash Y)) = zero _ _ := by
  rw [suspendRep, hoRight_zero, zero_comp, comp_zero]

omit [NormedSpace ℝ A] [FiniteDimensional ℝ A] in
/-- Suspension with `S^A` preceded by the exchange is additive. -/
theorem hoRight_add_comp_exchHo {B : PointedGSpace.{u₃} G}
    (c d : HoMap (susp ((line G).prod V) X) B) :
    hoRight (repSphere G A) (c + d) ⊚ exchHo (repSphere G ((line G).prod V)) (repSphere G A) X =
      hoRight (repSphere G A) c ⊚ exchHo _ (repSphere G A) X +
        hoRight (repSphere G A) d ⊚ exchHo _ (repSphere G A) X := by
  induction c using Quotient.inductionOn with
  | h f =>
  induction d using Quotient.inductionOn with
  | h g =>
    let P : Pinch G (∞ : OnePoint ((line G).prod V)) := complexPinch G V
    let M : PointedEquivariantMap G (susp ((line G).prod V) X) B _ _ →
        PointedEquivariantMap G (susp ((line G).prod V) (susp A X)) (susp A B) _ _ := fun k ↦
      (mapRight (repSphere G A) k).comp
        (exchange (repSphere G ((line G).prod V)) (repSphere G A) X)
    have hM : ∀ k s a x, (M k).1 (smk (A := repSphere G ((line G).prod V)) s
        (smk (A := repSphere G A) a x)) =
          smk (A := repSphere G A) a (k.1 (smk (A := repSphere G ((line G).prod V)) s x)) :=
      fun _ _ _ _ ↦ rfl
    have h : M (pinchAdd P OnePoint.isClosed_infty B.smul_pt f g) =
        pinchAdd P OnePoint.isClosed_infty (susp A B).smul_pt (M f) (M g) := by
      refine hom_ext₂ fun s a x ↦ (hM _ s a x).trans ?_
      rcases P.disj s with h | h
      · refine Eq.trans ?_ (pinchAdd_of_left P _ _ _ _ h (smk (A := repSphere G A) a x)).symm
        refine Eq.trans ?_ (hM g _ a x).symm
        exact congrArg (smk (A := repSphere G A) a)
          (pinchAdd_of_left P OnePoint.isClosed_infty B.smul_pt f g h x)
      · refine Eq.trans ?_ (pinchAdd_of_right P _ _ _ _ h (smk (A := repSphere G A) a x)).symm
        refine Eq.trans ?_ (hM f _ a x).symm
        exact congrArg (smk (A := repSphere G A) a)
          (pinchAdd_of_right P OnePoint.isClosed_infty B.smul_pt f g h x)
    exact congrArg of h

/-- The suspension map as a function; see `TopComb.HomotopySpectrum.suspend`. -/
def suspendFun : E.Classes X Y → E.Classes (susp A X) (susp A Y) :=
  limMap (T := ((E.smash Y).system X).toStableSystem)
    (T' := ((E.smash (susp A Y)).system (susp A X)).toStableSystem)
    (fun V (c : HoMap (susp V X) ((E.space V).smash Y)) ↦ suspendRep A c)
    fun {_ V _} e (c : HoMap (susp V X) ((E.space V).smash Y)) ↦
      ((congrArg (suspendRep A) (str_comp_stabHo e c)).trans (suspendRep_bond A e c)).trans
        (str_comp_stabHo e (suspendRep A c)).symm

theorem suspendFun_rep (c : HoMap (susp V X) ((E.space V).smash Y)) :
    suspendFun A (rep c : E.Classes X Y) = rep (suspendRep A c) :=
  limMap_cls (T := ((E.smash Y).system X).toStableSystem)
    (T' := ((E.smash (susp A Y)).system (susp A X)).toStableSystem) _ _ c

/-- **The suspension homomorphism** `σ_A : χ₀ᴳ(X; Y) → χ₀ᴳ(S^A ∧ X; S^A ∧ Y)` (T. tom Dieck,
*Transformation Groups*, p. 143). -/
def suspend : E.Classes X Y →+ E.Classes (susp A X) (susp A Y) where
  toFun := suspendFun A
  map_zero' := by rw [← rep_zero (line G), suspendFun_rep, suspendRep_zero, rep_zero]
  map_add' := AdditiveSystem.limMap_add (T := (E.smash Y).system X)
    (T' := (E.smash (susp A Y)).system (susp A X)) _ _
    fun V (c d : HoMap (susp ((line G).prod V) X) ((E.space _).smash Y)) ↦
      (congrArg (exchHo _ _ _ ⊚ ·) (hoRight_add_comp_exchHo A c d)).trans (comp_add _ _ _)

@[simp]
theorem suspend_rep (c : HoMap (susp V X) ((E.space V).smash Y)) :
    suspend A (rep c : E.Classes X Y) = rep (suspendRep A c) := suspendFun_rep A c

/-- **Naturality of the suspension homomorphisms.** -/
theorem suspend_mapHom (α : HoMap X' X) (β : HoMap Y Y') (z : E.Classes X Y) :
    suspend A (mapHom α β z) =
      mapHom (hoRight (repSphere G A) α) (hoRight (repSphere G A) β) (suspend A z) := by
  obtain ⟨V, c, rfl⟩ := exists_rep_eq z
  rw [mapHom_rep, suspend_rep, suspend_rep, mapHom_rep, suspendRep, suspendRep]
  have h1 := (exchHo_hoRight_hoRight (repSphere G V) (A := repSphere G A) α).symm
  have h2 := exchHo_hoRight_hoRight (repSphere G A) (A := E.space V) β
  simp only [hoRight_comp, comp_assoc]
  rw [h1, comp_eq_comp_left h2]

variable {A}

/-- The suspension homomorphism of a sum of representations. -/
theorem suspend_suspend {B C : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [FiniteDimensional ℝ B] [DistribMulAction G B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    [FiniteDimensional ℝ C] [DistribMulAction G C] (φ : (A × B) ≃ₗ[ℝ] C)
    (hφ : ∀ (g : G) p, φ (g • p) = g • φ p) (z : E.Classes X Y) :
    mapHom (of (sumInv φ hφ X)) (of (sumMap φ hφ Y)) (suspend A (suspend B z)) = suspend C z := by
  obtain ⟨V, c, rfl⟩ := exists_rep_eq z
  rw [suspend_rep, suspend_rep, suspend_rep, mapHom_rep]
  refine congrArg _ ?_
  have h1 := exchHo_sumMap φ hφ (E.space V) Y
  have h2 := exchHo_sumMap' φ hφ (repSphere G V) X
  have h3 := of_sumMap_naturality φ hφ c
  have h4 : hoRight (repSphere G V) (of (sumMap φ hφ X)) ⊚
      hoRight (repSphere G V) (of (sumInv φ hφ X)) = HoMap.id _ := by
    rw [← hoRight_comp, of_sumMap_comp_of_sumInv, hoRight_id]
  have h5 : suspendRep C c ⊚ hoRight (repSphere G V) (of (sumMap φ hφ X)) =
      hoRight (E.space V) (of (sumMap φ hφ Y)) ⊚ suspendRep A (suspendRep B c) := by
    simp only [suspendRep, hoRight_comp, comp_assoc]
    rw [h2, ← comp_eq_comp_left h3, comp_eq_comp_left h1]
    simp only [comp_assoc]
  rw [← comp_assoc, ← h5, comp_assoc, h4, comp_id]

end Suspend

/-! ### The suspension isomorphisms -/

section Isomorphism

/-- **Bijectivity for complex representations** (T. tom Dieck, *Transformation Groups*, (6.4),
p. 143). The inverse is induced by the structure maps `S^A ∧ E(V) → E(A ⊕ V)`. -/
theorem bijective_suspend_complex (A : ComplexRep G) (hA : HasBoundedOrbits G A) :
    Function.Bijective (suspend A : E.Classes X Y →+ E.Classes (susp A X) (susp A Y)) := by
  have : SMulCommClass G ℝ A := ⟨fun g x a ↦ smul_comm g (x : ℂ) a⟩
  choose r hr hr' using fun V : ComplexRep G ↦ exists_exchHo_inverse (G := G) A hA (E.space V) Y
  let D : ∀ {V : ComplexRep G}, HoMap (susp V (susp A X)) ((E.space V).smash (susp A Y)) →
      HoMap (susp (A.prod V) X) ((E.space (A.prod V)).smash Y) := fun {V} c ↦
    hoLeft Y (E.str (.refl _)) ⊚ assocHo (repSphere G A) (E.space V) Y ⊚ r V ⊚ c ⊚
      exchHo (repSphere G A) (repSphere G V) X ⊚ splitHo (.refl _) X
  have h1 : ∀ {V : ComplexRep G} (c : HoMap (susp V X) ((E.space V).smash Y)),
      D (suspendRep A c) = bond (.refl _) c := fun {V} c ↦ by
    rw [bond_eq]
    simp only [D, suspendRep, comp_assoc]
    rw [← comp_assoc (exchHo _ _ X) (exchHo _ _ X), exchHo_exchHo, id_comp, ← comp_assoc (r V), hr',
      id_comp]
  have h2 : ∀ {V : ComplexRep G} (c : HoMap (susp V (susp A X)) ((E.space V).smash (susp A Y))),
      suspendRep A (D c) = bond (.refl _) c := fun {V} c ↦ by
    have k1 := hoRight_splitHo_exchHo (.refl (A.prod V)) (repSphere G A) X
    have k2 : hoRight (repSphere G A) (exchHo (repSphere G A) (repSphere G V) X) ⊚
        hoRight (repSphere G A) (exchHo (repSphere G V) (repSphere G A) X) = HoMap.id _ := by
      rw [← hoRight_comp, exchHo_exchHo, hoRight_id]
    have k3 := exchHo_hoRight_hoLeft (repSphere G A) (B := Y) (E.str (.refl (A.prod V)))
    have k4 := exchHo_assocHo (repSphere G A) (repSphere G A) (E.space V) Y
    have k5 : hoRight (repSphere G A) (exchHo (repSphere G A) (E.space V) Y) ⊚
        hoRight (repSphere G A) (r V) = HoMap.id _ := by
      rw [← hoRight_comp, hr, hoRight_id]
    rw [exchHo_self, comp_id] at k4
    rw [exchHo_self, id_comp] at k1
    rw [bond_eq]
    simp only [D, suspendRep, hoRight_comp, comp_assoc]
    rw [k1, ← comp_assoc (hoRight _ (exchHo _ _ X)), k2, id_comp, comp_eq_comp_left k3,
      comp_eq_comp_left k4, ← comp_assoc (hoRight _ (exchHo _ _ Y)), k5, id_comp]
  have h0 : ∀ {V : ComplexRep G}, D (zero (susp V (susp A X)) ((E.space V).smash (susp A Y))) =
      zero _ _ := fun {V} ↦ by simp only [D, zero_comp, comp_zero]
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
    obtain ⟨V, c, rfl⟩ := exists_rep_eq z
    rw [suspend_rep] at hz
    obtain ⟨U, W, e, h⟩ := exists_bond_eq_zero hz
    rw [← suspendRep_bond] at h
    rw [← rep_bond e c, ← rep_bond (.refl (A.prod W)) (bond e c), ← h1, h, h0, rep_zero]
  · intro z
    obtain ⟨V, c, rfl⟩ := exists_rep_eq z
    exact ⟨rep (D c), by rw [suspend_rep, h2, rep_bond]⟩

/-- **Proposition (6.4)** of T. tom Dieck, *Transformation Groups*, p. 143: for a real
representation `A` with bounded orbits the suspension homomorphism `σ_A` is an isomorphism. For the
proof the composite `σ_A σ_A` is identified with `σ_{A ⊕ A}`, and `A ⊕ A` carries a complex
structure. -/
theorem bijective_suspend (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [DistribMulAction G A] [SMulCommClass G ℝ A]
    (hA : HasBoundedOrbits G A) :
    Function.Bijective (suspend A : E.Classes X Y →+ E.Classes (susp A X) (susp A Y)) := by
  obtain ⟨B, k, hk⟩ := exists_complexModule_prod_self G A
  have hB : HasBoundedOrbits G B.toRep := fun b ↦ by
    obtain ⟨p, rfl⟩ := k.surjective b
    obtain ⟨C, hC⟩ := hA.prod hA p
    refine ⟨‖(k.toContinuousLinearEquiv : (A × A) →L[ℝ] B.Space)‖ * C, ?_⟩
    rintro _ ⟨g, rfl⟩
    change ‖g • k p‖ ≤ _
    rw [← hk]
    exact ((k.toContinuousLinearEquiv : (A × A) →L[ℝ] B.Space).le_opNorm (g • p)).trans
      (mul_le_mul_of_nonneg_left (hC ⟨g, rfl⟩) (norm_nonneg _))
  have h : ∀ (X : PointedGSpace.{u₁} G) (Y : PointedGSpace.{u₂} G), Function.Bijective
      fun z : E.Classes X Y ↦ suspend A (suspend A z) := fun X Y ↦ by
    let e : E.Classes (susp A (susp A X)) (susp A (susp A Y)) ≃+
        E.Classes (susp B.toRep X) (susp B.toRep Y) :=
      mapEquiv (of (sumInv k hk X)) (of (sumMap k hk X)) (of_sumInv_comp_of_sumMap k hk X)
        (of_sumMap_comp_of_sumInv k hk X) (of (sumMap k hk Y)) (of (sumInv k hk Y))
        (of_sumMap_comp_of_sumInv k hk Y) (of_sumInv_comp_of_sumMap k hk Y)
    refine (Function.Bijective.of_comp_iff' e.bijective _).1 ?_
    have h1 : (e ∘ fun z : E.Classes X Y ↦ suspend A (suspend A z)) = suspend B.toRep :=
      funext fun z ↦ suspend_suspend (A := A) (B := A) (C := B.toRep) k hk z
    exact h1 ▸ bijective_suspend_complex B.toRep hB
  have hi : ∀ (X : PointedGSpace.{u₁} G) (Y : PointedGSpace.{u₂} G), Function.Injective
      (suspend A : E.Classes X Y →+ E.Classes (susp A X) (susp A Y)) := fun X Y z z' hz ↦
    (h X Y).1 (congrArg (suspend A) hz)
  refine ⟨hi X Y, fun z ↦ ?_⟩
  obtain ⟨w, hw⟩ := (h X Y).2 (suspend A z)
  exact ⟨w, hi _ _ hw⟩

end Isomorphism

end HomotopySpectrum

end TopComb
