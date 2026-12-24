module

public import TopComb.EquivariantHomotopy.IndexedSpectra.SpectrumSuspension
public import TopComb.EquivariantHomotopy.StableTheory.HomologyTheories

/-!
# The homology and cohomology theories of a spectrum

Let `E` be a homotopy spectrum over a group `G`, for instance the underlying homotopy spectrum of a
spectrum in the sense of T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, (6.2).

* `TopComb.HomotopySpectrum.exact_right`, `TopComb.HomotopySpectrum.exact_left`: the exact sequences
  of a pointed `G`-map `f : X → Y` and its mapping cone for the groups `χ₀ᴳ`; the sequences for the
  groups `χ_nᴳ` are `TopComb.HomotopySpectrum.graded_exact_right` and
  `TopComb.HomotopySpectrum.graded_exact_left`; see (6.3), p. 142.
* `TopComb.HomotopySpectrum.Graded`: the groups `χ_nᴳ(X; Y)`, `n ∈ ℤ`, p. 142.
* `TopComb.HomotopySpectrum.gradedSuspendRight`, `TopComb.HomotopySpectrum.gradedSuspendLeft`: the
  suspension isomorphisms (6.5) and (6.6), p. 143.
* `TopComb.HomotopySpectrum.homology`, `TopComb.HomotopySpectrum.cohomology`: the groups
  `χ_nᴳ(A; Y)` form a homology theory in `Y`, and `χ_Gⁿ(X; A)` form a cohomology theory in `X`.
-/

@[expose] public section

noncomputable section

open Set Topology OnePoint CategoryTheory

universe v u u₁ u₂ u₃ u₄

namespace TopComb

open ComplexRep PointedGSpace StableSystem

open scoped PointedGSpace.HoMap

open PointedGSpace.HoMap

variable {G : Type v} [Group G]

theorem hasBoundedOrbits_trivialRep (n : ℕ) : HasBoundedOrbits G (TrivialRep G n) := fun x ↦
  ⟨‖x‖, by
    rintro _ ⟨g, rfl⟩
    exact le_refl ‖x‖⟩

namespace HomotopySpectrum

variable {E : HomotopySpectrum.{v, u} G}

/-! ### Exactness in the second variable -/

section Right

open unitInterval

variable {A : PointedGSpace.{u₁} G} {X Y : PointedGSpace.{u₂} G}

/-- The maps `b_{W,V}` are natural in the second variable. -/
theorem bond_hoRight {U V W : ComplexRep G} (e : (U.prod V).Iso W) (β : HoMap X Y)
    (c : HoMap (susp V A) ((E.space V).smash X)) :
    bond e (hoRight (E.space V) β ⊚ c) = hoRight (E.space W) β ⊚ bond e c := by
  rw [bond_eq, bond_eq, hoRight_comp, comp_assoc, ← comp_assoc (assocHo _ _ _),
    assocHo_hoRight_hoRight, comp_assoc, ← comp_assoc (hoLeft Y _), hoLeft_hoRight, comp_assoc]

/-- The maps `b_{W,V}` are natural in the first variable. -/
theorem bond_comp_hoRight {A' : PointedGSpace.{u₁} G} {U V W : ComplexRep G}
    (e : (U.prod V).Iso W) (α : HoMap A' A) (c : HoMap (susp V A) ((E.space V).smash X)) :
    bond e (c ⊚ hoRight (repSphere G V) α) = bond e c ⊚ hoRight (repSphere G W) α := by
  rw [bond, bond, stabHo_comp_hoRight, comp_assoc, comp_assoc]

/-- The maps `F ∧ r_s` of a continuous family `r_s` depend continuously on `s`. -/
theorem continuous_mapRight_family (F : PointedGSpace.{u} G) {Z : PointedGSpace.{u₁} G}
    {Z' : PointedGSpace.{u₂} G} {r : I → PointedEquivariantMap G Z Z' Z.pt Z'.pt}
    (hr : Continuous fun p : I × Z ↦ (r p.1).1 p.2) :
    Continuous fun p : I × F.smash Z ↦ (mapRight F (r p.1)).1 p.2 := by
  refine Smash.continuous_prod ?_
  have h : Continuous fun p : I × (F × Z) ↦ (p.2.1, (r p.1).1 p.2.2) :=
    (continuous_fst.comp continuous_snd).prodMk
      (hr.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  exact Collapse.continuous_mk.comp h

/-- **Lifting after one suspension**: if the composite of `h : Z → F ∧ Y` with `F ∧ P(f)` is
null-homotopic, then the suspension of `h` factors up to homotopy through `F ∧ S¹ ∧ f`. -/
theorem exists_factor_suspension (F : PointedGSpace.{u} G) {Z : PointedGSpace.{u₁} G} (f : X ⟶ Y)
    {c : HoMap Z (F.smash Y)}
    (hc : hoRight F (of (PointedGSpace.map (coneIncl f))) ⊚ c = zero _ _) :
    ∃ k : HoMap (susp (TrivialRep G 1) Z) (F.smash (susp (TrivialRep G 1) X)),
      hoRight F (hoRight (repSphere G (TrivialRep G 1)) (of (PointedGSpace.map f))) ⊚ k =
        exchHo (repSphere G (TrivialRep G 1)) F Y ⊚ hoRight (repSphere G (TrivialRep G 1)) c := by
  induction c using Quotient.inductionOn with
  | h h =>
    let S1 := repSphere G (TrivialRep G 1)
    let R : I → PointedEquivariantMap G (F.smash (cone f)) (F.smash (S1.smash Y))
        (F.smash (cone f)).pt (F.smash (S1.smash Y)).pt := fun s ↦
      mapRight (B := cone f) (B' := S1.smash Y) F (MappingCone.coneShift X.smul_pt Y.smul_pt f s)
    let Q : PointedEquivariantMap G (F.smash (cone f)) (F.smash (S1.smash X))
        (F.smash (cone f)).pt (F.smash (S1.smash X)).pt :=
      mapRight (B := cone f) (B' := S1.smash X) F (MappingCone.coneCollapse X.smul_pt f)
    let P := mapRight F (PointedGSpace.map (coneIncl f))
    let T := mapRight F (mapRight S1 (PointedGSpace.map f))
    have hcone := MappingCone.continuous_coneShift (G := G) X.smul_pt Y.smul_pt f
    have hQ : ∀ w, Q.1 (P.1 w) = (F.smash (S1.smash X)).pt := fun w ↦ by
      induction w using Smash.mk_induction with
      | h a y => exact (congrArg (smk (B := S1.smash X) a)
          (MappingCone.coneCollapse_incl X.smul_pt f y)).trans (Smash.mk_right a)
    have hR : Continuous fun p : I × F.smash (cone f) ↦ (R p.1).1 p.2 :=
      continuous_mapRight_family (Z := cone f) (Z' := S1.smash Y) F hcone
    have hR0 : R 0 = T.comp Q := (congrArg (mapRight (B := cone f) (B' := S1.smash Y) F)
      (MappingCone.coneShift_zero X.smul_pt Y.smul_pt f)).trans (hom_ext fun _ _ ↦ rfl)
    have hR1 : ∀ w, (R 1).1 w = (F.smash (S1.smash Y)).pt := fun w ↦ by
      induction w using Smash.mk_induction with
      | h a y => exact (congrArg (fun r : PointedEquivariantMap G (cone f) (S1.smash Y) _ _ ↦
          smk (B := S1.smash Y) a (r.1 y))
            (MappingCone.coneShift_one X.smul_pt Y.smul_pt f)).trans (Smash.mk_right a)
    let e := (exchange S1 F Y).comp (mapRight S1 h)
    have he : ∀ t z, (R (σ t)).1 (P.1 (h.1 z)) = e.1 (smk (A := S1) (lineCoord G t) z) :=
      fun t z ↦ by
        change (R (σ t)).1 (P.1 (h.1 z)) =
          (exchange S1 F Y).1 (smk (A := S1) (B := F.smash Y) (lineCoord G t) (h.1 z))
        generalize h.1 z = w
        induction w using Smash.mk_induction with
        | h a y =>
          refine (congrArg (smk (B := S1.smash Y) a)
            (MappingCone.coneShift_incl X.smul_pt Y.smul_pt f (σ t) y)).trans ?_
          rw [symm_symm]
          rfl
    obtain ⟨k, hk⟩ := exists_factor_of_homotopic Z.smul_pt (F.smash (S1.smash Y)).smul_pt
      (F.smash (S1.smash X)).smul_pt (F.smash (cone f)).smul_pt (Quotient.exact hc) hQ hR hR0 hR1 he
    exact ⟨of k, of_eq_of_homotopic hk⟩

/-- **Exactness in the second variable**: `χ₀ᴳ(A; X) → χ₀ᴳ(A; Y) → χ₀ᴳ(A; C(f))` is exact. -/
theorem exact_right (f : X ⟶ Y) : Function.Exact
    (mapHom (HoMap.id A) (of (PointedGSpace.map f)) : E.Classes A X →+ E.Classes A Y)
    (mapHom (HoMap.id A) (of (PointedGSpace.map (coneIncl f))) : _ →+ E.Classes A (cone f)) := by
  intro z
  constructor
  · intro hz
    obtain ⟨V, c, rfl⟩ := exists_rep_eq z
    rw [mapHom_rep, hoRight_id, comp_id] at hz
    obtain ⟨U, W, e, h⟩ := exists_bond_eq_zero hz
    rw [bond_hoRight] at h
    rw [← rep_bond e]
    generalize bond e c = d at h
    obtain ⟨k, hk⟩ := exists_factor_suspension _ f h
    obtain ⟨w, hw⟩ := (bijective_suspend (E := E) (X := A) (Y := X) (TrivialRep G 1)
      (hasBoundedOrbits_trivialRep 1)).2
        (rep (k ⊚ exchHo (repSphere G W) (repSphere G (TrivialRep G 1)) A))
    refine ⟨w, (bijective_suspend (TrivialRep G 1) (hasBoundedOrbits_trivialRep 1)).1 ?_⟩
    rw [suspend_mapHom, hw, mapHom_rep, hoRight_id, hoRight_id, comp_id, ← comp_assoc, hk,
      suspend_rep, suspendRep, comp_assoc]
  · rintro ⟨w, rfl⟩
    have h : of (PointedGSpace.map (coneIncl f)) ⊚ of (PointedGSpace.map f) = zero X (cone f) :=
      of_eq_of_homotopic (MappingCone.incl_comp_homotopic X.smul_pt f)
    rw [mapHom_mapHom, h, mapHom_zero_right]

/-- The map `C(S ∧ f) ← S ∧ C(f)` on homotopy classes, with its compatibility. -/
theorem exists_smashCone (S : PointedGSpace.{u₃} G) [LocallyCompactSpace S] (f : X ⟶ Y)
    (f' : S.smash X ⟶ S.smash Y)
    (hf' : PointedGSpace.map f' = mapRight S (PointedGSpace.map f)) :
    ∃ q : HoMap (S.smash (cone f)) (cone f'),
      q ⊚ hoRight S (of (PointedGSpace.map (coneIncl f))) =
        of (PointedGSpace.map (coneIncl f')) := by
  obtain rfl : f' = mapRight S (PointedGSpace.map f) := hf'
  exact ⟨of (B := cone (X := S.smash X) (Y := S.smash Y) (mapRight S (PointedGSpace.map f)))
    (MappingCone.smashCone X.smul_pt f S.smul_pt Y.smul_pt),
    congrArg of (MappingCone.smashCone_comp_smashMap_incl X.smul_pt f)⟩

/-- Exactness of `χ₀ᴳ(A; S ∧ X) → χ₀ᴳ(A; S ∧ Y) → χ₀ᴳ(A; S ∧ C(f))`. -/
theorem exact_right_smash (S : PointedGSpace.{0} G) [LocallyCompactSpace S] (f : X ⟶ Y) :
    Function.Exact
    (mapHom (HoMap.id A) (hoRight S (of (PointedGSpace.map f))) :
      E.Classes A (S.smash X) →+ E.Classes A (S.smash Y))
    (mapHom (HoMap.id A) (hoRight S (of (PointedGSpace.map (coneIncl f)))) : _ →+
      E.Classes A (S.smash (cone f))) := by
  let f' : S.smash X ⟶ S.smash Y := mapRight S (PointedGSpace.map f)
  obtain ⟨q, hq⟩ := exists_smashCone S f f' rfl
  intro z
  constructor
  · intro hz
    refine (exact_right f' z).1 ?_
    rw [← hq, ← comp_id (HoMap.id A), ← mapHom_mapHom, hz, map_zero]
  · rintro ⟨w, rfl⟩
    have h : of (PointedGSpace.map (coneIncl f)) ⊚ of (PointedGSpace.map f) = zero X (cone f) :=
      of_eq_of_homotopic (MappingCone.incl_comp_homotopic X.smul_pt f)
    rw [mapHom_mapHom, ← hoRight_comp, h, hoRight_zero, mapHom_zero_right]

end Right

/-! ### Exactness in the first variable -/

section Left

variable {A : PointedGSpace.{u₁} G} {X Y : PointedGSpace.{u₂} G}

/-- **Exactness in the first variable**: `χ₀ᴳ(C(f); A) → χ₀ᴳ(Y; A) → χ₀ᴳ(X; A)` is exact. -/
theorem exact_left (f : X ⟶ Y) : Function.Exact
    (mapHom (of (PointedGSpace.map (coneIncl f))) (HoMap.id A) :
      E.Classes (cone f) A →+ E.Classes Y A)
    (mapHom (of (PointedGSpace.map f)) (HoMap.id A) : _ →+ E.Classes X A) := by
  intro z
  constructor
  · intro hz
    obtain ⟨V, c, rfl⟩ := exists_rep_eq z
    rw [mapHom_rep, hoRight_id, id_comp] at hz
    obtain ⟨U, W, e, h⟩ := exists_bond_eq_zero hz
    rw [bond_comp_hoRight] at h
    rw [← rep_bond e]
    generalize bond e c = d at h
    induction d using Quotient.inductionOn with
    | h d =>
      obtain ⟨H, hH⟩ := MappingCone.exists_extension X.smul_pt f
        ((E.space W).smash A).smul_pt d (Quotient.exact h)
      refine ⟨rep (V := W) (of (A := susp W (cone f)) H), ?_⟩
      rw [mapHom_rep, hoRight_id, id_comp]
      exact congrArg (fun r : PointedEquivariantMap G (susp W Y) _ _ _ ↦ rep (of r)) hH
  · rintro ⟨w, rfl⟩
    have h : of (PointedGSpace.map (coneIncl f)) ⊚ of (PointedGSpace.map f) = zero X (cone f) :=
      of_eq_of_homotopic (MappingCone.incl_comp_homotopic X.smul_pt f)
    rw [mapHom_mapHom, h, mapHom_zero_left]

/-- Exactness of `χ₀ᴳ(S ∧ C(f); A) → χ₀ᴳ(S ∧ Y; A) → χ₀ᴳ(S ∧ X; A)`. -/
theorem exact_left_smash (S : PointedGSpace.{0} G) [LocallyCompactSpace S] (f : X ⟶ Y) :
    Function.Exact
    (mapHom (hoRight S (of (PointedGSpace.map (coneIncl f)))) (HoMap.id A) :
      E.Classes (S.smash (cone f)) A →+ E.Classes (S.smash Y) A)
    (mapHom (hoRight S (of (PointedGSpace.map f))) (HoMap.id A) : _ →+
      E.Classes (S.smash X) A) := by
  let f' : S.smash X ⟶ S.smash Y := mapRight S (PointedGSpace.map f)
  obtain ⟨q, hq⟩ := exists_smashCone S f f' rfl
  intro z
  constructor
  · intro hz
    obtain ⟨w, rfl⟩ := (exact_left f' z).1 hz
    exact ⟨mapHom q (HoMap.id A) w, by rw [mapHom_mapHom, hq, comp_id]⟩
  · rintro ⟨w, rfl⟩
    have h : of (PointedGSpace.map (coneIncl f)) ⊚ of (PointedGSpace.map f) = zero X (cone f) :=
      of_eq_of_homotopic (MappingCone.incl_comp_homotopic X.smul_pt f)
    rw [mapHom_mapHom, ← hoRight_comp, h, hoRight_zero, mapHom_zero_left]

end Left

/-! ### The graded groups -/

section Graded

variable (E) in
/-- **The groups** `χ_nᴳ(X; Y)` (T. tom Dieck, *Transformation Groups*, p. 142):
`χ₀ᴳ(S^n ∧ X; Y)` for `n > 0`, `χ₀ᴳ(X; Y)` for `n = 0` and `χ₀ᴳ(X; S^{-n} ∧ Y)` for `n < 0`. -/
def Graded (X : PointedGSpace.{u₁} G) (Y : PointedGSpace.{u₂} G) : ℤ → Type (max v u₁ u u₂)
  | .ofNat 0 => E.Classes X Y
  | .ofNat (n + 1) => E.Classes (susp (TrivialRep G (n + 1)) X) Y
  | .negSucc n => E.Classes X (susp (TrivialRep G (n + 1)) Y)

instance instAddCommGroupGraded (X : PointedGSpace.{u₁} G) (Y : PointedGSpace.{u₂} G) :
    ∀ n : ℤ, AddCommGroup (E.Graded X Y n)
  | .ofNat 0 => inferInstanceAs (AddCommGroup (E.Classes X Y))
  | .ofNat (n + 1) => inferInstanceAs (AddCommGroup (E.Classes (susp (TrivialRep G (n + 1)) X) Y))
  | .negSucc n => inferInstanceAs (AddCommGroup (E.Classes X (susp (TrivialRep G (n + 1)) Y)))

variable {X X' X'' : PointedGSpace.{u₁} G} {Y Y' Y'' : PointedGSpace.{u₂} G}

/-- **The homomorphism** `χ_nᴳ(X; Y) → χ_nᴳ(X'; Y')` of homotopy classes `X' → X` and `Y → Y'`. -/
def gradedMap (α : HoMap X' X) (β : HoMap Y Y') : ∀ n : ℤ, E.Graded X Y n →+ E.Graded X' Y' n
  | .ofNat 0 => mapHom (E := E) α β
  | .ofNat (n + 1) => mapHom (E := E) (hoRight (repSphere G (TrivialRep G (n + 1))) α) β
  | .negSucc n => mapHom (E := E) α (hoRight (repSphere G (TrivialRep G (n + 1))) β)

theorem gradedMap_id (n : ℤ) (z : E.Graded X Y n) :
    gradedMap (HoMap.id X) (HoMap.id Y) n z = z :=
  match n with
  | .ofNat 0 => mapHom_id (E := E) z
  | .ofNat (_ + 1) => (congrArg (fun α ↦ mapHom (E := E) α (HoMap.id Y) z) hoRight_id).trans
      (mapHom_id z)
  | .negSucc _ => (congrArg (fun β ↦ mapHom (E := E) (HoMap.id X) β z) hoRight_id).trans
      (mapHom_id z)

theorem gradedMap_gradedMap (α : HoMap X' X) (α' : HoMap X'' X') (β : HoMap Y Y')
    (β' : HoMap Y' Y'') (n : ℤ) (z : E.Graded X Y n) :
    gradedMap α' β' n (gradedMap α β n z) = gradedMap (α ⊚ α') (β' ⊚ β) n z :=
  match n with
  | .ofNat 0 => mapHom_mapHom (E := E) α α' β β' z
  | .ofNat (_ + 1) => (mapHom_mapHom (E := E) _ _ β β' z).trans
      (congrArg (fun α ↦ mapHom (E := E) α (β' ⊚ β) z) (hoRight_comp _ _).symm)
  | .negSucc _ => (mapHom_mapHom (E := E) α α' _ _ z).trans
      (congrArg (fun β ↦ mapHom (E := E) (α ⊚ α') β z) (hoRight_comp _ _).symm)

variable (X Y) in
/-- The suspension isomorphism `σ₁ : χ₀ᴳ(X; Y) ≅ χ₀ᴳ(S¹ ∧ X; S¹ ∧ Y)`. -/
def suspendOneEquiv :
    E.Classes X Y ≃+ E.Classes (susp (TrivialRep G 1) X) (susp (TrivialRep G 1) Y) :=
  AddEquiv.ofBijective (suspend (TrivialRep G 1))
    (bijective_suspend (TrivialRep G 1) (hasBoundedOrbits_trivialRep 1))

section Congr

variable {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] [NormedAddCommGroup C]
  [NormedSpace ℝ C] [DistribMulAction G A] [DistribMulAction G B] [DistribMulAction G C]

variable (X Y) in
/-- The isomorphism `χ₀ᴳ(S^A ∧ S^B ∧ X; Y) ≅ χ₀ᴳ(S^C ∧ X; Y)` of an isomorphism `A ⊕ B ≅ C`. -/
def congrLeft (k : (A × B) ≃ₗ[ℝ] C) (hk : ∀ (g : G) p, k (g • p) = g • k p) :
    E.Classes (susp A (susp B X)) Y ≃+ E.Classes (susp C X) Y :=
  mapEquiv (of (sumInv k hk X)) (of (sumMap k hk X)) (of_sumInv_comp_of_sumMap k hk X)
    (of_sumMap_comp_of_sumInv k hk X) (HoMap.id Y) (HoMap.id Y) (comp_id _) (comp_id _)

variable (X Y) in
/-- The isomorphism `χ₀ᴳ(X; S^A ∧ S^B ∧ Y) ≅ χ₀ᴳ(X; S^C ∧ Y)` of an isomorphism `A ⊕ B ≅ C`. -/
def congrRight (k : (A × B) ≃ₗ[ℝ] C) (hk : ∀ (g : G) p, k (g • p) = g • k p) :
    E.Classes X (susp A (susp B Y)) ≃+ E.Classes X (susp C Y) :=
  mapEquiv (HoMap.id X) (HoMap.id X) (comp_id _) (comp_id _) (of (sumMap k hk Y))
    (of (sumInv k hk Y)) (of_sumMap_comp_of_sumInv k hk Y) (of_sumInv_comp_of_sumMap k hk Y)

end Congr

variable (X Y) in
/-- **The suspension isomorphism** `σ : χ_nᴳ(X; Y) ≅ χ_{n+1}ᴳ(X; S¹ ∧ Y)` (T. tom Dieck,
*Transformation Groups*, (6.5), p. 143): for `n < 0` it is the identity, up to the identification
`S^{-n} = S^{-n-1} ∧ S¹`, and for `n ≥ 0` it is the map `σ₁`. -/
def gradedSuspendRight : ∀ n : ℤ,
    E.Graded X Y n ≃+ E.Graded X (susp (TrivialRep G 1) Y) (n + 1)
  | .ofNat 0 => suspendOneEquiv X Y
  | .ofNat (n + 1) => (suspendOneEquiv (susp (TrivialRep G (n + 1)) X) Y).trans
      (congrLeft X (susp (TrivialRep G 1) Y) (trivialSum' G (n + 1)) fun _ _ ↦ rfl)
  | .negSucc 0 => AddEquiv.refl (E.Classes X (susp (TrivialRep G 1) Y))
  | .negSucc (n + 1) => (congrRight X Y (trivialSum G (n + 1) 1) fun _ _ ↦ rfl).symm

variable (X Y) in
/-- **The suspension isomorphism** `χ_{n+1}ᴳ(X; Y) ≅ χ_nᴳ(S¹ ∧ X; Y)`, which in the upper notation
is `χ_Gᵐ(X; Y) ≅ χ_G^{m+1}(S¹ ∧ X; Y)` for `m = -(n + 1)` (T. tom Dieck, *Transformation Groups*,
(6.6), p. 143). -/
def gradedSuspendLeft : ∀ n : ℤ,
    E.Graded X Y (n + 1) ≃+ E.Graded (susp (TrivialRep G 1) X) Y n
  | .ofNat 0 => AddEquiv.refl (E.Classes (susp (TrivialRep G 1) X) Y)
  | .ofNat (n + 1) => (congrLeft X Y (trivialSum G (n + 1) 1) fun _ _ ↦ rfl).symm
  | .negSucc 0 => suspendOneEquiv X Y
  | .negSucc (n + 1) => (suspendOneEquiv X (susp (TrivialRep G (n + 1)) Y)).trans
      (congrRight (susp (TrivialRep G 1) X) Y (trivialSum' G (n + 1)) fun _ _ ↦ rfl)

/-- **Naturality of the suspension isomorphisms** `χ_nᴳ(X; Y) ≅ χ_{n+1}ᴳ(X; S¹ ∧ Y)`. -/
theorem gradedSuspendRight_naturality (α : HoMap X' X) (β : HoMap Y Y') (n : ℤ)
    (z : E.Graded X Y n) : gradedSuspendRight X' Y' n (gradedMap α β n z) =
      gradedMap α (hoRight (repSphere G (TrivialRep G 1)) β) (n + 1)
        (gradedSuspendRight X Y n z) :=
  match n with
  | .ofNat 0 => suspend_mapHom (E := E) (TrivialRep G 1) α β z
  | .ofNat (n + 1) => by
    refine (congrArg (mapHom (E := E) _ _)
      (suspend_mapHom (E := E) (TrivialRep G 1) _ β z)).trans ?_
    refine (mapHom_mapHom (E := E) _ _ _ _ _).trans
      (Eq.trans ?_ (mapHom_mapHom (E := E) _ _ _ _ _).symm)
    rw [of_sumInv_naturality, id_comp, comp_id]
    rfl
  | .negSucc 0 => rfl
  | .negSucc (n + 1) => by
    refine (mapHom_mapHom (E := E) _ _ _ _ _).trans
      (Eq.trans ?_ (mapHom_mapHom (E := E) _ _ _ _ _).symm)
    rw [of_sumInv_naturality, id_comp, comp_id]

/-- **Naturality of the suspension isomorphisms** `χ_{n+1}ᴳ(X; Y) ≅ χ_nᴳ(S¹ ∧ X; Y)`. -/
theorem gradedSuspendLeft_naturality (α : HoMap X' X) (β : HoMap Y Y') (n : ℤ)
    (z : E.Graded X Y (n + 1)) : gradedSuspendLeft X' Y' n (gradedMap α β (n + 1) z) =
      gradedMap (hoRight (repSphere G (TrivialRep G 1)) α) β n (gradedSuspendLeft X Y n z) :=
  match n with
  | .ofNat 0 => rfl
  | .ofNat (n + 1) => by
    refine (mapHom_mapHom (E := E) _ _ _ _ _).trans
      (Eq.trans ?_ (mapHom_mapHom (E := E) _ _ _ _ _).symm)
    rw [of_sumMap_naturality, id_comp, comp_id]
  | .negSucc 0 => suspend_mapHom (E := E) (TrivialRep G 1) α β z
  | .negSucc (n + 1) => by
    refine (congrArg (mapHom (E := E) _ _)
      (suspend_mapHom (E := E) (TrivialRep G 1) α _ z)).trans ?_
    refine (mapHom_mapHom (E := E) _ _ _ _ _).trans
      (Eq.trans ?_ (mapHom_mapHom (E := E) _ _ _ _ _).symm)
    rw [of_sumMap_naturality, id_comp, comp_id]
    rfl

end Graded

/-! ### The graded exact sequences -/

section GradedExact

variable (A : PointedGSpace.{u₁} G) {X Y : PointedGSpace.{u₂} G} (f : X ⟶ Y)

/-- **Proposition (6.3), first sequence** of T. tom Dieck, *Transformation Groups*, p. 142:
`χ_nᴳ(A; X) → χ_nᴳ(A; Y) → χ_nᴳ(A; C(f))` is exact for each `n`. -/
theorem graded_exact_right (n : ℤ) : Function.Exact
    (gradedMap (HoMap.id A) (of (PointedGSpace.map f)) n : E.Graded A X n →+ E.Graded A Y n)
    (gradedMap (HoMap.id A) (of (PointedGSpace.map (coneIncl f))) n : _ →+
      E.Graded A (cone f) n) :=
  match n with
  | .ofNat 0 => exact_right (E := E) f
  | .ofNat (n + 1) => by
    have h := exact_right (E := E) (A := susp (TrivialRep G (n + 1)) A) f
    rw [← hoRight_id] at h
    exact h
  | .negSucc n => exact_right_smash (E := E) (repSphere G (TrivialRep G (n + 1))) f

/-- **Proposition (6.3), second sequence** of T. tom Dieck, *Transformation Groups*, p. 142:
`χ_nᴳ(C(f); A) → χ_nᴳ(Y; A) → χ_nᴳ(X; A)` is exact for each `n`. -/
theorem graded_exact_left (n : ℤ) : Function.Exact
    (gradedMap (of (PointedGSpace.map (coneIncl f))) (HoMap.id A) n :
      E.Graded (cone f) A n →+ E.Graded Y A n)
    (gradedMap (of (PointedGSpace.map f)) (HoMap.id A) n : _ →+ E.Graded X A n) :=
  match n with
  | .ofNat 0 => exact_left (E := E) f
  | .ofNat (n + 1) => exact_left_smash (E := E) (repSphere G (TrivialRep G (n + 1))) f
  | .negSucc n => by
    have h := exact_left (E := E) (A := susp (TrivialRep G (n + 1)) A) f
    rw [← hoRight_id] at h
    exact h

end GradedExact

/-! ### The theories of a spectrum -/

section Theories

variable (E) (C : ObjectProperty (PointedGSpace.{u₂} G)) (A : PointedGSpace.{u₁} G)

theorem of_map_comp {X Y Z : PointedGSpace.{u₂} G} (f : X ⟶ Y) (g : Y ⟶ Z) :
    of (PointedGSpace.map (f ≫ g)) = of (PointedGSpace.map g) ⊚ of (PointedGSpace.map f) := rfl

/-- **The homology theory of a spectrum**: the functors `Y ↦ χ_nᴳ(A; Y)`. -/
def homology : UnstableHomologyTheory.{u₂, v, max v u₁ u u₂} C where
  h n :=
    { obj := fun Y ↦ .of (E.Graded A Y.obj n)
      map := fun f ↦ AddCommGrpCat.ofHom
        (gradedMap (HoMap.id A) (of (PointedGSpace.map f.hom)) n)
      map_id := fun _ ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext (gradedMap_id n))
      map_comp := fun f g ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦
        (gradedMap_gradedMap (HoMap.id A) (HoMap.id A) (of (PointedGSpace.map f.hom))
          (of (PointedGSpace.map g.hom)) n z).symm) }
  σ n Y _ := AddCommGrpCat.ofHom (gradedSuspendRight A Y.obj n).toAddMonoidHom
  σ_naturality n _ _ f _ _ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦
    gradedSuspendRight_naturality (HoMap.id A) (of (PointedGSpace.map f.hom)) n z)
  homotopy_invariance n _ _ _ _ hfg := congrArg
    (fun β ↦ AddCommGrpCat.ofHom (gradedMap (E := E) (HoMap.id A) β n)) (of_eq_of_homotopic hfg)
  isIso_σ n Y _ := isIso_ofHom_addEquiv (gradedSuspendRight A Y.obj n)
  exact n _ _ f _ := graded_exact_right A f.hom n

/-- The identification of the groups `χ_mᴳ(X; Y)` and `χ_nᴳ(X; Y)` for `m = n`. -/
def gradedCongr {X : PointedGSpace.{u₁} G} {Y : PointedGSpace.{u₂} G} {m n : ℤ} (h : m = n) :
    E.Graded X Y m ≃+ E.Graded X Y n := h ▸ AddEquiv.refl _

theorem gradedCongr_naturality {X X' : PointedGSpace.{u₁} G} {Y Y' : PointedGSpace.{u₂} G}
    (α : HoMap X' X) (β : HoMap Y Y') {m n : ℤ} (h : m = n) (z : E.Graded X Y m) :
    gradedCongr E h (gradedMap α β m z) = gradedMap α β n (gradedCongr E h z) := by
  subst h
  rfl

/-- The suspension isomorphism `χ_Gⁿ(X; A) ≅ χ_Gⁿ⁺¹(S¹ ∧ X; A)`, where `χ_Gⁿ = χ_{-n}ᴳ`. -/
def cohomologySuspension (X : PointedGSpace.{u₂} G) (n : ℤ) :
    E.Graded X A (-n) ≃+ E.Graded (susp (TrivialRep G 1) X) A (-(n + 1)) :=
  (gradedCongr E (by ring)).trans (gradedSuspendLeft X A (-(n + 1)))

/-- **The cohomology theory of a spectrum**: the functors `X ↦ χ_Gⁿ(X; A) = χ_{-n}ᴳ(X; A)`. -/
def cohomology : UnstableCohomologyTheory.{u₂, v, max v u₂ u u₁} C where
  h n :=
    { obj := fun X ↦ .of (E.Graded X.unop.obj A (-n))
      map := fun f ↦ AddCommGrpCat.ofHom
        (gradedMap (of (PointedGSpace.map f.unop.hom)) (HoMap.id A) (-n))
      map_id := fun _ ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext (gradedMap_id (-n)))
      map_comp := fun f g ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦
        (gradedMap_gradedMap (of (PointedGSpace.map f.unop.hom)) (of (PointedGSpace.map g.unop.hom))
          (HoMap.id A) (HoMap.id A) (-n) z).symm) }
  σ n X _ := AddCommGrpCat.ofHom (cohomologySuspension E A X.obj n).toAddMonoidHom
  σ_naturality n _ _ f _ _ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦
    (congrArg (gradedSuspendLeft _ _ _)
      (gradedCongr_naturality E (of (PointedGSpace.map f.hom)) (HoMap.id A) (by ring) z)).trans
        (gradedSuspendLeft_naturality (of (PointedGSpace.map f.hom)) (HoMap.id A) (-(n + 1)) _))
  homotopy_invariance n _ _ _ _ hfg := congrArg
    (fun α ↦ AddCommGrpCat.ofHom (gradedMap (E := E) α (HoMap.id A) (-n))) (of_eq_of_homotopic hfg)
  isIso_σ n X _ := isIso_ofHom_addEquiv (cohomologySuspension E A X.obj n)
  exact n _ _ f _ := graded_exact_left A f.hom (-n)

end Theories

end HomotopySpectrum

end TopComb
