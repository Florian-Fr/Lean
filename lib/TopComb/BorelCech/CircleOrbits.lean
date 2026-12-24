module

public import TopComb.BorelCech.CircleGysin
public import TopComb.BorelCech.GysinOrbitMaps
public import TopComb.Cech.ClosedMapLocal
public import TopComb.Cech.ClosedMapTaut
public import TopComb.Cech.SmithGysinGeneral

/-!
# The orbit space and the Borel construction for circle actions

Let the circle act on a paracompact Hausdorff space `X` with finitistic orbit space `X*`, let `F` be
the fixed set and `L ⊆ X*` closed with `F ⊆ L`. For
coefficients in a module `M` over a `ℚ`-algebra the projection `EG ×_G X → X*` induces an
isomorphism `Ȟⁿ(X*, L; M) ≅ Ȟⁿ_G(X, π⁻¹L; M)` (Bredon, *Introduction to Compact Transformation
Groups*, Proposition VII.1.1, p. 371, for the circle). The argument does not use the theorem of
Vietoris and Begle: by the slice theorem every orbit outside `F` has a neighbourhood over which the
isotropy groups lie in a finite group `μ_m`; there the circle `S¹/μ_m` acts freely on the quotients
by `μ_m`, whose rational cohomology is that of the spaces, and the Gysin sequences of `P/μ_m` and
`(E_N × P)/μ_m` are compared. A closed `C ⊆ X*` disjoint from `F` is finitistic, so that these local
statements give the statement over `C` (`Cech.isBijectiveOver_of_local`); then
`BorelCech.toOrbitsOver` is treated by excision and tautness.

* `BorelCech.bijective_orbitQuotientMap_rational`: equivariant maps of circle actions with finite
  isotropy groups.
* `BorelCech.exists_isOpen_stabilizer_le_circleRoots`: the isotropy groups near an orbit.
* `BorelCech.toOrbitsOver`: the projection `E ×_G X → X*`.
* `BorelCech.fromOrbits`: `φ^* : Ȟⁿ(X*, S*; M) → Ȟⁿ_G(X, S; M)`.
* `BorelCech.bijective_fromOrbits_circle`: Proposition VII.1.1 for the circle.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TopComb.Cech TopComb.JoinStages Pointwise

universe u v

namespace TopComb.BorelCech

/-! ### Finite isotropy groups -/

section Finite

/-- **Equivariant maps and the quotients by** `μ_m`: `P'/μ_m → P/μ_m`. -/
def rootsQuotMap {P P' : Type u} [TopologicalSpace P] [MulAction Circle P] [TopologicalSpace P']
    [MulAction Circle P'] (m : ℕ) {f : P' → P} (hf : Continuous f)
    (hfe : ∀ (g : Circle) x, f (g • x) = g • f x) : C(RootsQuot P' m, RootsQuot P m) :=
  EvenThom.orbitQuotientMap (G := circleRoots m) hf fun g x => hfe g x

variable {P P' : Type u} [TopologicalSpace P] [MulAction Circle P] [TopologicalSpace P']
  [MulAction Circle P'] {m : ℕ} {f : P' → P} (hf : Continuous f)
  (hfe : ∀ (g : Circle) x, f (g • x) = g • f x)

theorem rootsQuotMap_rootsMk (x : P') : rootsQuotMap m hf hfe (rootsMk x) = rootsMk (f x) :=
  rfl

theorem rootsQuotMap_smul [NeZero m] (z : Circle) (ξ : RootsQuot P' m) :
    rootsQuotMap m hf hfe (z • ξ) = z • rootsQuotMap m hf hfe ξ := by
  obtain ⟨w, rfl⟩ := exists_pow_eq_circle (Nat.pos_of_neZero m) z
  induction ξ using Quotient.inductionOn with
  | h x =>
    change rootsQuotMap m hf hfe (w ^ m • rootsMk x) = w ^ m • rootsQuotMap m hf hfe (rootsMk x)
    rw [pow_smul_rootsMk, rootsQuotMap_rootsMk, rootsQuotMap_rootsMk, pow_smul_rootsMk, hfe]

/-- **The circle acts freely on `P/μ_m`** if the isotropy groups of `P` lie in `μ_m`. -/
theorem rootsQuot_free [NeZero m] [ContinuousSMul Circle P] [T1Space P]
    (hm : ∀ x : P, stabilizer Circle x ≤ circleRoots m) (z : Circle) (ξ : RootsQuot P m)
    (hz : z • ξ = ξ) : z = 1 := by
  by_cases hξ : ξ ∈ fixedPoints Circle (RootsQuot P m)
  · induction ξ using Quotient.inductionOn with
    | h x =>
      have hx : x ∈ fixedPoints Circle P := (rootsMk_mem_fixedPoints_iff (N := m)).1 hξ
      obtain ⟨w, rfl⟩ := exists_pow_eq_circle (Nat.pos_of_neZero m) z
      exact mem_circleRoots.1 (hm x (hx w))
  · exact rootsQuot_semifree (fun x _ => hm x) z ξ hξ hz

variable [ContinuousSMul Circle P] [T2Space P] [ParacompactSpace P] [ContinuousSMul Circle P']
  [T2Space P'] [ParacompactSpace P'] {R : Type v} [CommRing R] [Algebra ℚ R]
  (M : ModuleCat.{max u v} R)

/-- `Ȟⁿ(P/μ_m, S; M) → Ȟⁿ(P, ρ⁻¹S; M)` is bijective for `S` invariant and coefficients in a
`ℚ`-algebra. -/
theorem bijective_rootsMk [NeZero m] {S : Set (RootsQuot P m)}
    (hS : ∀ g : Circle, g • (rootsMk ⁻¹' S : Set P) ⊆ rootsMk ⁻¹' S) (n : ℕ) :
    Function.Bijective (Cech.cohomologyMap .rel M n (rootsMk (X := P) (N := m)).continuous
      (punit_equivariant _) (subset_rfl : rootsMk ⁻¹' S ⊆ _)).hom := by
  have key : ∀ S' : Set (RootsQuot P m), rootsMk '' (rootsMk ⁻¹' S : Set P) = S' →
      ∀ h : rootsMk ⁻¹' S ⊆ rootsMk ⁻¹' S', Function.Bijective (Cech.cohomologyMap .rel M n
        (rootsMk (X := P) (N := m)).continuous (punit_equivariant _) h).hom := by
    rintro _ rfl _
    exact bijective_rootsMkCohomologyMap (N := m) M n hS
  exact key S (image_preimage_eq S Quotient.mk_surjective) subset_rfl

/-- **Equivariant maps of circle actions with finite isotropy groups**: let the isotropy groups of
`P` lie in `μ_m`, let `P/S¹` be finitistic and `M` a module over a `ℚ`-algebra. If the equivariant
map `f : P' → P` induces bijections `Ȟⁿ(P, π⁻¹K; M) → Ȟⁿ(P', f⁻¹π⁻¹K; M)` for `n < N`, the map of
the orbit spaces induces bijections `Ȟⁿ(P/S¹, K; M) → Ȟⁿ(P'/S¹, f̄⁻¹K; M)` for `n < N`. -/
theorem bijective_orbitQuotientMap_rational {P P' : Type} [TopologicalSpace P] [MulAction Circle P]
    [TopologicalSpace P'] [MulAction Circle P'] {m : ℕ} [NeZero m] {f : P' → P} (hf : Continuous f)
    (hfe : ∀ (g : Circle) x, f (g • x) = g • f x) [ContinuousSMul Circle P] [T2Space P]
    [ParacompactSpace P] [ContinuousSMul Circle P'] [T2Space P'] [ParacompactSpace P']
    {R : Type v} [CommRing R] [Algebra ℚ R] (M : ModuleCat.{v} R)
    (hm : ∀ x : P, stabilizer Circle x ≤ circleRoots m)
    (hB : Finitistic (orbitRel.Quotient Circle P)) {K : Set (orbitRel.Quotient Circle P)}
    (hK : IsClosed K) {N : ℕ}
    (H : ∀ n < N, Function.Bijective (Cech.cohomologyMap .rel M n hf (punit_equivariant f)
      (subset_rfl : f ⁻¹' (orbitMk Circle P ⁻¹' K) ⊆ _)).hom) (n : ℕ) (hn : n < N) :
    Function.Bijective (Cech.cohomologyMap .rel M n (EvenThom.orbitQuotientMap hf hfe).continuous
      (punit_equivariant _) (subset_rfl : EvenThom.orbitQuotientMap hf hfe ⁻¹' K ⊆ _)).hom := by
  have := t2Space_rootsQuot (X := P) (N := m)
  have := paracompactSpace_rootsQuot (X := P) (N := m)
  have := t2Space_rootsQuot (X := P') (N := m)
  have := paracompactSpace_rootsQuot (X := P') (N := m)
  let e := rootsQuotOrbitHomeomorph (X := P) (N := m)
  let e' := rootsQuotOrbitHomeomorph (X := P') (N := m)
  let F := rootsQuotMap m hf hfe
  have hcover : HasSliceCover Circle (RootsQuot P m) :=
    .of_finitistic isFiniteDimRealLieGroup_circle (rootsQuot_free hm)
      (finitistic_rootsQuot_orbit hB)
  -- the comparison for the quotients by `μ_m`
  have H' : ∀ n < N, Function.Bijective (Cech.cohomologyMap .rel M n F.continuous
      (punit_equivariant F) (subset_rfl : F ⁻¹' (orbitMk Circle _ ⁻¹' (e ⁻¹' K)) ⊆ _)).hom := by
    intro n hn
    have h₁ := bijective_rootsMk (P := P) (m := m) M (S := orbitMk Circle _ ⁻¹' (e ⁻¹' K)) (by
      rintro g _ ⟨x, hx, rfl⟩
      exact (congrArg (· ∈ K) (orbitMk_smul g x)).mpr hx) n
    have h₂ := bijective_rootsMk (P := P') (m := m) M
      (S := F ⁻¹' (orbitMk Circle _ ⁻¹' (e ⁻¹' K))) (by
      rintro g _ ⟨x, hx, rfl⟩
      refine (congrArg (· ∈ K) ?_).mpr hx
      exact (congrArg (orbitMk Circle P) (hfe g x)).trans (orbitMk_smul g (f x))) n
    refine (Function.Bijective.of_comp_iff' h₂ _).1 ?_
    refine (congrArg Function.Bijective (funext fun x => ?_)).mpr ((H n hn).comp h₁)
    have hc : Continuous fun y : P' => (rootsMk (f y) : RootsQuot P m) := rootsMk.continuous.comp hf
    exact (cohomologyMap_cohomologyMap_apply M n rootsMk.continuous F.continuous hc (fun _ => rfl)
      _ _ (fun _ h => h) x).trans (cohomologyMap_cohomologyMap_apply M n hf rootsMk.continuous hc
        (fun _ => rfl) _ _ (fun _ h => h) x).symm
  have key := bijective_orbitQuotientMap (isThomGroup_circle R) hcover F.continuous
    (rootsQuotMap_smul hf hfe) M (hK.preimage e.continuous) H' n hn
  -- the orbit spaces
  have h₁ := Cech.bijective_cohomologyMap_homeomorph M n e (B := K) rfl
  have hsq : ∀ ξ, EvenThom.orbitQuotientMap hf hfe (e' ξ) =
      e (EvenThom.orbitQuotientMap F.continuous (rootsQuotMap_smul hf hfe) ξ) := fun ξ => by
    induction ξ using Quotient.inductionOn with
    | h ξ => induction ξ using Quotient.inductionOn with
      | h x => rfl
  have h₂ := Cech.bijective_cohomologyMap_homeomorph M n e'
    (B := EvenThom.orbitQuotientMap hf hfe ⁻¹' K)
    (A := EvenThom.orbitQuotientMap F.continuous (rootsQuotMap_smul hf hfe) ⁻¹' (e ⁻¹' K))
    (Set.ext fun ξ => iff_of_eq (congrArg (· ∈ K) (hsq ξ)))
  refine (Function.Bijective.of_comp_iff' h₂ _).1 ?_
  refine (congrArg Function.Bijective (funext fun x => ?_)).mpr (key.comp h₁)
  have hc := (EvenThom.orbitQuotientMap hf hfe).continuous.comp e'.continuous
  exact (cohomologyMap_cohomologyMap_apply M n e'.continuous
    (EvenThom.orbitQuotientMap hf hfe).continuous hc (fun _ => rfl)
    _ _ (fun ξ h => (congrArg (· ∈ K) (hsq ξ)).mpr h) x).trans
      (cohomologyMap_cohomologyMap_apply M n
        (EvenThom.orbitQuotientMap F.continuous (rootsQuotMap_smul hf hfe)).continuous e.continuous
        hc (fun ξ => (hsq ξ).symm) _ _ (fun ξ h => (congrArg (· ∈ K) (hsq ξ)).mpr h) x).symm

end Finite

/-! ### The projection to the orbit space -/

section Orbits

variable (G : Type) [Group G] (E X : Type) [TopologicalSpace E] [MulAction G E]
  [TopologicalSpace X] [MulAction G X]

/-- **The projection** `φ : E ×_G X → X/G`, `[e, x] ↦ Gx` (Bredon, *Introduction to Compact
Transformation Groups*, p. 370). -/
def toOrbitsOver : C(AssocSpace G E X, orbitRel.Quotient G X) :=
  EvenThom.orbitQuotientMap (f := (Prod.snd : E × X → X)) continuous_snd fun _ _ => rfl

variable {X}

theorem toOrbitsOver_mk (p : E × X) :
    toOrbitsOver G E X (orbitMk G (E × X) p) = orbitMk G X p.2 :=
  rfl

theorem orbitSet_subset_preimage_toOrbitsOver (S : Set X) :
    orbitSet G E S ⊆ toOrbitsOver G E X ⁻¹' (orbitMk G X '' S) := by
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨p.2, hp, rfl⟩

variable {R : Type v} [CommRing R]

/-- **The map** `φ^* : Ȟⁿ(X/G, S/G; M) → Ȟⁿ(E ×_G X, E ×_G S; M)` of the projection to the orbit
space. -/
def fromOrbitsOver (S : Set X) (M : ModuleCat.{v} R) (n : ℕ) :
    Cech.cohomology PUnit.{1} (orbitRel.Quotient G X) (orbitMk G X '' S) M n ⟶
      cohomologyOver G E X S M n :=
  Cech.cohomologyMap .rel M n (toOrbitsOver G E X).continuous (punit_equivariant _)
    (orbitSet_subset_preimage_toOrbitsOver G E S)

/-- **The map** `φ^* : Ȟⁿ(X*, S*; M) → Ȟⁿ_G(X, S; M)` of the projection `EG ×_G X → X*` (Bredon,
*Introduction to Compact Transformation Groups*, p. 370). -/
abbrev fromOrbits [TopologicalSpace G] (S : Set X) (M : ModuleCat.{v} R) (n : ℕ) :
    Cech.cohomology PUnit.{1} (orbitRel.Quotient G X) (orbitMk G X '' S) M n ⟶
      cohomology G X S M n :=
  fromOrbitsOver G (MilnorJoin G) S M n

variable {G E}

/-- The maps `φ^*` are compatible with equivariant maps `E → E'`. -/
theorem mapOver_fromOrbitsOver {E' : Type} [TopologicalSpace E'] [MulAction G E'] (i : C(E, E'))
    (hi : ∀ (g : G) x, i (g • x) = MonoidHom.id G g • i x) (S : Set X) (M : ModuleCat.{v} R) (n : ℕ)
    (x : Cech.cohomology PUnit.{1} (orbitRel.Quotient G X) (orbitMk G X '' S) M n) :
    (mapOver (MonoidHom.id G) i (.id X) hi (fun _ _ => rfl) (subset_refl S) M n).hom
        ((fromOrbitsOver G E' S M n).hom x) = (fromOrbitsOver G E S M n).hom x :=
  cohomologyMap_cohomologyMap_apply M n _ _ (toOrbitsOver G E X).continuous
    (fun z => Quotient.inductionOn z fun _ => rfl) _ _ _ x

/-- The restriction to a smaller subset. -/
theorem mapOfSubsetOver_fromOrbitsOver {S S' : Set X} (h : S' ⊆ S) (M : ModuleCat.{v} R) (n : ℕ)
    (x : Cech.cohomology PUnit.{1} (orbitRel.Quotient G X) (orbitMk G X '' S) M n) :
    (mapOfSubsetOver E h M n).hom ((fromOrbitsOver G E S M n).hom x) =
      (fromOrbitsOver G E S' M n).hom ((Cech.cohomologyMap .rel M n continuous_id
        (punit_equivariant _) (image_mono h)).hom x) :=
  (cohomologyMap_cohomologyMap_apply M n _ _ (toOrbitsOver G E X).continuous
    (fun z => Quotient.inductionOn z fun _ => rfl) _ _
      ((orbitSet_mono h).trans (orbitSet_subset_preimage_toOrbitsOver G E S)) x).trans
    (cohomologyMap_cohomologyMap_apply M n (toOrbitsOver G E X).continuous continuous_id
      (toOrbitsOver G E X).continuous (fun _ => rfl) _ _ _ x).symm

/-- **The projection** `E ×_G X → X/G` **is closed** for compact `E`. -/
theorem isClosedMap_toOrbitsOver [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [ContinuousSMul G X] [CompactSpace E] : IsClosedMap (toOrbitsOver G E X) :=
  .of_comp_surjective (f := orbitMk G (E × X)) Quotient.mk_surjective (orbitMk G (E × X)).continuous
    ((isClosedMap_orbitRel_mk : IsClosedMap (orbitMk G X)).comp isClosedMap_snd_of_compactSpace)

end Orbits

/-! ### Proposition VII.1.1 for the circle -/

section Circle

variable {X : Type} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X] [T2Space X]
  [ParacompactSpace X] {R : Type v} [CommRing R] [Algebra ℚ R] (M : ModuleCat.{v} R)

/-- The part of `E × X` over a set `C` of orbits of `X` is `E × π⁻¹(C)`. -/
def overHomeomorph {G : Type} [Group G] {E X : Type} [TopologicalSpace E] [MulAction G E]
    [TopologicalSpace X] [MulAction G X] (C : Set (orbitRel.Quotient G X)) :
    orbitPreimage (toOrbitsOver G E X ⁻¹' C) ≃ₜ E × orbitPreimage C where
  toFun p := (p.1.1, ⟨p.1.2, p.2⟩)
  invFun p := ⟨(p.1, p.2.1), p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

omit [ParacompactSpace X] in
/-- **The isotropy groups near an orbit**: every point `x` with isotropy group other than `S¹` has
an invariant neighbourhood all of whose isotropy groups lie in one group `μ_m`, `m > 0`; the slice
theorem gives the subgroups of the finite group `S¹_x`, since `S¹` is commutative. -/
theorem exists_isOpen_stabilizer_le_circleRoots [CompletelyRegularSpace X] {x : X}
    (hx : stabilizer Circle x ≠ ⊤) : ∃ m : ℕ, 0 < m ∧ ∃ W : Set (orbitRel.Quotient Circle X),
      IsOpen W ∧ orbitMk Circle X x ∈ W ∧
        ∀ y, orbitMk Circle X y ∈ W → stabilizer Circle y ≤ circleRoots m := by
  obtain ⟨m, hm₀, hm⟩ := exists_pow_eq_one_of_isClosed_circle
    (isClosed_stabilizer_of_continuousSMul x) hx
  obtain ⟨S, hS⟩ := exists_isSlice_of_isFiniteDimRealLieGroup isFiniteDimRealLieGroup_circle x
  have hSo : IsOpen ((univ : Set Circle) • S) := ((isSlice_iff hS.mem).1 hS).2.1
  have hinv : ∀ (g : Circle) y, g • y ∈ (univ : Set Circle) • S → y ∈ (univ : Set Circle) • S := by
    rintro g y ⟨h, -, s, hs, hsy⟩
    exact ⟨g⁻¹ * h, trivial, s, hs, (mul_smul _ _ _).trans (inv_smul_eq_iff.2 hsy)⟩
  refine ⟨m, hm₀, orbitMk Circle X '' ((univ : Set Circle) • S), isOpenMap_quotient_mk'_mul _ hSo,
    ⟨x, ⟨1, trivial, x, hS.mem, one_smul _ _⟩, rfl⟩, fun y ⟨z, hz, hzy⟩ g hg => hm g ?_⟩
  obtain ⟨h, hh⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact hzy))
  obtain ⟨k, -, s, hs, rfl⟩ := hinv h y (hh ▸ hz)
  refine hS.mem_stabilizer hs ?_
  have hg' : (g * k) • s = k • s := by rw [mul_smul]; exact hg
  rw [mul_comm, mul_smul] at hg'
  exact mem_of_eq_of_mem (smul_left_cancel k hg') hs

/-- **The orbit space and the stages over a set of orbits with bounded isotropy groups**: let
`C ⊆ X*` be closed and finitistic, and let the isotropy groups of the points over `C` lie in `μ_m`.
For coefficients in a module over a `ℚ`-algebra, `K ⊆ X*` closed and `n < N` the projection
`E_N ×_G π⁻¹(C) → C` induces a bijection of `Ȟⁿ(C, K ∩ C; M)`. -/
theorem isBijectiveOver_toOrbitsOver_stage {m : ℕ} [NeZero m] {C : Set (orbitRel.Quotient Circle X)}
    (hC : IsClosed C) (hCf : Finitistic C)
    (hm : ∀ x : X, orbitMk Circle X x ∈ C → stabilizer Circle x ≤ circleRoots m)
    {K : Set (orbitRel.Quotient Circle X)} (hK : IsClosed K) (N : ℕ) :
    IsBijectiveOver M (toOrbitsOver Circle (stage Circle N) X).continuous K N C := by
  intro n hn
  let q := toOrbitsOver Circle (stage Circle N) X
  suffices H : ∀ D : Set C, IsClosed D → Function.Bijective (Cech.cohomologyMap .rel M n
      (q.continuous.restrictPreimage (s := C)) (punit_equivariant _)
      (subset_rfl : C.restrictPreimage q ⁻¹' D ⊆ _)).hom from
    H _ (hK.preimage continuous_subtype_val)
  intro D hD
  let f : orbitPreimage (q ⁻¹' C) → orbitPreimage C := fun p => ⟨p.1.2, p.2⟩
  have hf : Continuous f := by fun_prop
  have hP : IsClosed (orbitMk Circle X ⁻¹' C) := hC.preimage (orbitMk Circle X).continuous
  have hP' : IsClosed (orbitMk Circle (stage Circle N × X) ⁻¹' (q ⁻¹' C)) :=
    (hC.preimage q.continuous).preimage (orbitMk Circle _).continuous
  have : ParacompactSpace (orbitPreimage C) := hP.isClosedEmbedding_subtypeVal.paracompactSpace
  have : ParacompactSpace (orbitPreimage (q ⁻¹' C)) :=
    hP'.isClosedEmbedding_subtypeVal.paracompactSpace
  let e := orbitPreimageQuotientHomeomorph C
  let e' := orbitPreimageQuotientHomeomorph (q ⁻¹' C)
  have key := bijective_orbitQuotientMap_rational (m := m) (N := N) hf (fun _ _ => rfl) M
    (fun x => ?_) (hCf.of_homeomorph e.symm) (hD.preimage e.continuous)
    (fun k hk => ?_) n hn
  · refine bijective_cohomologyMap_of_homeomorph M n e'.symm e.symm q.continuous.restrictPreimage
      (EvenThom.orbitQuotientMap hf fun _ _ => rfl).continuous (fun ξ => ?_)
      (e.symm_preimage_preimage D) key
    obtain ⟨ξ, rfl⟩ := e'.surjective ξ
    rw [Homeomorph.symm_apply_apply, Homeomorph.eq_symm_apply]
    induction ξ using Quotient.inductionOn with
    | h x => rfl
  · exact fun g hg => hm x.1 x.2 (congrArg Subtype.val hg)
  · exact bijective_cohomologyMap_of_comp M k (overHomeomorph (E := stage Circle N) C).continuous
      continuous_snd hf (fun _ => rfl) subset_rfl subset_rfl subset_rfl
      (Cech.bijective_cohomologyMap_homeomorph M k (overHomeomorph (E := stage Circle N) C) rfl)
      (bijective_cohomologyMap_stage_snd_pair Circle
        ((hD.preimage e.continuous).preimage (orbitMk Circle _).continuous) hk)

/-- **Proposition VII.1.1 for the circle, over the stages** (Bredon, *Introduction to Compact
Transformation Groups*, p. 371): let `X*` be finitistic and `L ⊆ X*` closed with `F ⊆ L`. For
coefficients in a module over a `ℚ`-algebra and `n < N` the projection `E_N ×_G X → X*` induces a
bijection `Ȟⁿ(X*, L; M) → Ȟⁿ(E_N ×_G X, φ⁻¹(L); M)`. -/
theorem bijective_toOrbitsOver_stage
    (hB : Finitistic (orbitRel.Quotient Circle X)) {L : Set (orbitRel.Quotient Circle X)}
    (hL : IsClosed L) (hFL : orbitMk Circle X '' fixedPoints Circle X ⊆ L) {n N : ℕ} (hn : n < N) :
    Function.Bijective (Cech.cohomologyMap .rel M n
      (toOrbitsOver Circle (stage Circle N) X).continuous (punit_equivariant _)
      (subset_rfl : toOrbitsOver Circle (stage Circle N) X ⁻¹' L ⊆ _)).hom := by
  have : T2Space (orbitRel.Quotient Circle X) := t2Space_orbitRel_quotient
  have : ParacompactSpace (orbitRel.Quotient Circle X) := paracompactSpace_orbitRel_quotient
  have : T2Space (AssocSpace Circle (stage Circle N) X) := t2Space_orbitRel_quotient
  have : ParacompactSpace (AssocSpace Circle (stage Circle N) X) :=
    paracompactSpace_orbitRel_quotient
  have hF : IsClosed (orbitMk Circle X '' fixedPoints Circle X) :=
    isClosedMap_orbitMk_circle _ TauCeti.isClosed_fixedPoints_of_continuousConstSMul
  refine bijective_cohomologyMap_of_closedMap M n _ (isClosedMap_toOrbitsOver) hF hL hFL
    fun C hC hCF D hD => ?_
  obtain ⟨K, hK, rfl⟩ := isClosed_induced_iff.1 hD
  refine isBijectiveOver_of_local (toOrbitsOver Circle (stage Circle N) X).continuous hK hC
    (hB.subtype_of_isClosed hC) (fun ξ hξ => ?_) n hn
  induction ξ using Quotient.inductionOn with
  | h x =>
    obtain ⟨m, hm₀, W, hW, hx, hm⟩ := exists_isOpen_stabilizer_le_circleRoots (x := x) fun h =>
      hCF.notMem_of_mem_left hξ
        ⟨x, fun g => (h ▸ Subgroup.mem_top g : g ∈ stabilizer Circle x), rfl⟩
    have : NeZero m := ⟨hm₀.ne'⟩
    exact ⟨W, hW, hx, fun D hD _ hDW => isBijectiveOver_toOrbitsOver_stage M hD
      (hB.subtype_of_isClosed hD) (fun y hy => hm y (hDW hy)) hK N⟩

/-- **Proposition VII.1.1 for the circle** (Bredon, *Introduction to Compact Transformation Groups*,
p. 371): let the circle act on the paracompact Hausdorff space `X` with finitistic orbit space, let
`B ⊆ X` be closed and invariant with `F ⊆ B`, and let `M` be a module over a `ℚ`-algebra. Then
`φ^* : Ȟⁿ(X*, B*; M) → Ȟⁿ_G(X, B; M)` is bijective for all `n`. -/
theorem bijective_fromOrbits_circle
    (hB : Finitistic (orbitRel.Quotient Circle X)) {B : SubMulAction Circle X}
    (hBc : IsClosed (B : Set X)) (hFB : fixedPoints Circle X ⊆ B) (n : ℕ) :
    Function.Bijective (fromOrbits Circle (B : Set X) M n).hom := by
  have hL := isClosedMap_orbitMk_circle _ hBc
  have h₁ := bijective_toOrbitsOver_stage M hB hL (image_mono hFB) n.lt_succ_self
  have hS : orbitSet Circle (stage Circle (n + 1)) (B : Set X) =
      toOrbitsOver Circle (stage Circle (n + 1)) X ⁻¹' (orbitMk Circle X '' B) := by
    refine (orbitSet_subset_preimage_toOrbitsOver _ _ _).antisymm fun z hz => ?_
    induction z using Quotient.inductionOn with
    | h p =>
      obtain ⟨b, hb, hbp⟩ := hz
      obtain ⟨g, hg⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact hbp))
      refine mk_mem_orbitSet_of_mem ?_
      have := B.smul_mem g⁻¹ hb
      rwa [← hg, inv_smul_smul] at this
  have h₂ : Function.Bijective
      (fromOrbitsOver Circle (stage Circle (n + 1)) (B : Set X) M n).hom :=
    bijective_cohomologyMap_of_comp M n continuous_id (toOrbitsOver _ _ _).continuous
      (toOrbitsOver _ _ _).continuous (fun _ => rfl) hS.subset subset_rfl _
      (bijective_cohomologyMap_id_of_eq hS _) h₁
  refine (Function.Bijective.of_comp_iff' (bijective_toStage B hBc n.lt_succ_self) _).1 ?_
  exact (congrArg Function.Bijective (funext fun x =>
    mapOver_fromOrbitsOver (stageMap Circle (n + 1)) (fun _ _ => rfl) (B : Set X) M n x)).mpr h₂

end Circle

end TopComb.BorelCech
