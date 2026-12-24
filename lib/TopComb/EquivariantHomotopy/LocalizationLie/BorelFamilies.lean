module

public import TopComb.EquivariantHomotopy.LocalizationLie.ClassAnnihilators
public import TopComb.ClassifyingSpaces.CircleActions.JoinBorel
public import TopComb.ClassifyingSpaces.CircleActions.OrbitCovers

/-!
# Localization in Borel cohomology with the family of a module theory

Let `G` be a topological group, `X_G = (EG × X)/G` the Borel construction with Milnor's join `EG`,
`k` a commutative ring and `M` a `k`-module. The cohomology `H*_G(X; M) = H*(X_G; M)` is a module
over `H*(BG; k)`. For a multiplicative set `S` of homogeneous classes of `H*(BG; k)` we consider the
set of subgroups `H` such that multiplication by some `s ∈ S` annihilates `H*_G(G/H; M)`.

* `TopComb.JoinBorel.annihilatorFamily`: this set of subgroups;
* `TopComb.JoinBorel.zeroFamily`: the subgroups `H` such that some `s ∈ S` is zero in
  `H*_G(G/H; k)`, III.(3.2);
* `TopComb.JoinBorel.localization_of_nhds`: a form of the localization theorem which uses finite
  covers of the complements of the neighbourhoods of the closed subset;
* `TopComb.JoinBorel.localization_of_orbitCover`: the localization theorem III.(3.6);
* `TopComb.JoinBorel.localization_of_relGCWComplex`: the localization theorem III.(3.8).

The definition of the family is that of T. tom Dieck, *Transformation Groups*, de Gruyter, 1987,
III.(3.15), Exercise 4.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology MulAction AlgebraicTopology TauCeti

namespace TopComb.JoinBorel

open ClassLocalization (BaseClass IsMultiplicativeSet)
open PairLocalization (H)

section Action

variable {G : Type} [Group G] [TopologicalSpace G] {k : Type} [CommRing k] (M : ModuleCat.{0} k)
  {X Y Z : Type} [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y] [MulAction G Y]
  [TopologicalSpace Z] [MulAction G Z] {n m l : ℕ}

/-- The Borel cohomology group `Hⁿ(X_G; M)` of a `G`-space with coefficients in a module. -/
abbrev ModuleCohomology (G X : Type) [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [MulAction G X] (n : ℕ) : ModuleCat.{0} k :=
  H M (TopCat.of (Space G X)) n

/-- The homomorphism `Hⁿ(Y_G; M) → Hⁿ(X_G; M)` of an equivariant map `X → Y`. -/
abbrev modulePull (f : EquivariantMap G X Y) (n : ℕ) :
    ModuleCohomology M G Y n →ₗ[k] ModuleCohomology M G X n :=
  PairLocalization.pull M (TopCat.ofHom (induced f)) n

/-- The product `y ↦ s y` with a homogeneous class `s` of `H*(BG; k)`. -/
def baseMul (s : BaseClass (TopCat.of (MilnorJoin.Base G)) k) (h : s.1 + n = m) :
    ModuleCohomology M G X n →ₗ[k] ModuleCohomology M G X m :=
  ClassLocalization.mul (PairLocalization.pull (ModuleCat.of k k) (TopCat.ofHom (proj G X)) s.1 s.2)
    h

variable {M}

/-- Functoriality of the homomorphisms induced by `G`-maps. -/
theorem modulePull_comp (g : EquivariantMap G Y Z) (f : EquivariantMap G X Y)
    (z : ModuleCohomology M G Z n) :
    modulePull M (g.comp f) n z = modulePull M f n (modulePull M g n z) := by
  refine Eq.trans ?_ (ClassLocalization.pull_pull (TopCat.ofHom (induced f))
    (TopCat.ofHom (induced g)) z).symm
  rw [← TopCat.ofHom_comp, ← induced_comp]

/-- The identity induces the identity. -/
theorem modulePull_id : modulePull M (EquivariantMap.id G X) n = LinearMap.id := by
  refine LinearMap.ext fun z ↦ ?_
  change PairLocalization.pull M (TopCat.ofHom (induced (EquivariantMap.id G X))) n z = z
  rw [induced_id]
  exact ClassLocalization.pull_id z

/-- Homotopic `G`-maps induce the same homomorphism. -/
theorem modulePull_eq_of_homotopic [IsTopologicalGroup G] [ContinuousConstSMul G X]
    {f g : EquivariantMap G X Y} (h : EquivariantHomotopic f g) (n : ℕ) :
    modulePull M f n = modulePull M g n := by
  obtain ⟨H⟩ := induced_homotopic h
  exact congrArg ModuleCat.Hom.hom (TopCat.Homotopy.congr_singularCohomologyMap
    (f := TopCat.ofHom (induced f)) (g := TopCat.ofHom (induced g)) H (ModuleCat.of k k) k M n)

/-- The classes of `BG` are compatible with equivariant maps. -/
theorem pull_pull_proj (f : EquivariantMap G X Y) {d : ℕ}
    (c : H (ModuleCat.of k k) (TopCat.of (MilnorJoin.Base G)) d) :
    PairLocalization.pull (ModuleCat.of k k) (TopCat.ofHom (induced f)) d
      (PairLocalization.pull (ModuleCat.of k k) (TopCat.ofHom (proj G Y)) d c) =
      PairLocalization.pull (ModuleCat.of k k) (TopCat.ofHom (proj G X)) d c := by
  rw [ClassLocalization.pull_pull, ← TopCat.ofHom_comp, proj_comp_induced]

/-- Pullbacks are homomorphisms of modules over `H*(BG; k)`. -/
theorem modulePull_baseMul (f : EquivariantMap G X Y)
    (s : BaseClass (TopCat.of (MilnorJoin.Base G)) k) (h : s.1 + n = m)
    (y : ModuleCohomology M G Y n) :
    modulePull M f m (baseMul M s h y) = baseMul M s h (modulePull M f n y) := by
  refine (ClassLocalization.pull_mul _ _ h y).trans ?_
  rw [pull_pull_proj]
  rfl

end Action

/-! ### The families of subgroups -/

section Family

variable {G : Type} [Group G] [TopologicalSpace G] {k : Type} [CommRing k]

/-- **The isotropy family of the module theory `H*_G(-; M)`** (T. tom Dieck, *Transformation
Groups*, III.(3.15), Exercise 4): the subgroups `H` such that multiplication by some `s ∈ S`
annihilates `H*_G(G/H; M)`. -/
def annihilatorFamily (M : ModuleCat.{0} k)
    (S : Set (BaseClass (TopCat.of (MilnorJoin.Base G)) k)) : Set (Subgroup G) :=
  {H | ∃ s ∈ S, ∀ (n m : ℕ) (h : s.1 + n = m) (y : ModuleCohomology M G (G ⧸ H) n),
    baseMul M s h y = 0}

/-- **The family `𝔉(S)`** (T. tom Dieck, *Transformation Groups*, III.(3.2)): the subgroups `H`
such that some `s ∈ S` lies in the kernel of `H*(BG; k) → H*_G(G/H; k)`. -/
def zeroFamily (S : Set (BaseClass (TopCat.of (MilnorJoin.Base G)) k)) : Set (Subgroup G) :=
  {H | ∃ s ∈ S, PairLocalization.pull (ModuleCat.of k k) (TopCat.ofHom (proj G (G ⧸ H))) s.1 s.2
    = 0}

/-- The family `𝔉(S)` is contained in the family of every module theory. -/
theorem zeroFamily_subset_annihilatorFamily (M : ModuleCat.{0} k)
    (S : Set (BaseClass (TopCat.of (MilnorJoin.Base G)) k)) :
    zeroFamily S ⊆ annihilatorFamily M S := by
  rintro K ⟨s, hs, h⟩
  refine ⟨s, hs, fun n m hm y ↦ ?_⟩
  rw [baseMul, h, ClassLocalization.mul, map_zero]
  rfl

/-- For the module `M = k` the two families agree. -/
theorem annihilatorFamily_self (S : Set (BaseClass (TopCat.of (MilnorJoin.Base G)) k)) :
    annihilatorFamily (ModuleCat.of k k) S = zeroFamily S := by
  refine Subset.antisymm ?_ (zeroFamily_subset_annihilatorFamily _ S)
  rintro K ⟨s, hs, h⟩
  refine ⟨s, hs, ?_⟩
  have h1 := h 0 s.1 rfl (TopCat.singularCohomologyZeroOne _)
  exact ((TopCat.of _).singularCup_singularCohomologyZeroOne_right (k := k) (add_zero s.1)
    _).symm.trans h1

end Family

/-! ### Local isomorphisms and tautness -/

section Localization

variable {G : Type} [Group G] [TopologicalSpace G] {k : Type} [CommRing k] (M : ModuleCat.{0} k)
  {X Y : Type} [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y] [MulAction G Y]

/-- **`S`-local isomorphisms.** The map `f : X → Y` induces an isomorphism
`S⁻¹H*_G(Y; M) → S⁻¹H*_G(X; M)`, stated for elements: a class in the kernel of `f^*` is annihilated
by some `s ∈ S`, and for each class `y` of `X` some multiple `s y`, `s ∈ S`, is in the image. -/
def IsLocalIso (S : Set (BaseClass (TopCat.of (MilnorJoin.Base G)) k)) (f : EquivariantMap G X Y) :
    Prop :=
  (∀ n (x : ModuleCohomology M G Y n), modulePull M f n x = 0 →
    ∃ s ∈ S, ∀ m (h : s.1 + n = m), baseMul M s h x = 0) ∧
  ∀ n (y : ModuleCohomology M G X n), ∃ s ∈ S, ∀ m (h : s.1 + n = m),
    ∃ x, modulePull M f m x = baseMul M s h y

/-- **Tautness** (T. tom Dieck, *Transformation Groups*, III.(3.5), in the absolute form) for
coefficients in a module: the map `colim_V H*_G(V; M) → H*_G(A; M)` over the open invariant
neighbourhoods `V` of `A` is bijective. -/
def IsModuleTaut (A : SubMulAction G X) : Prop :=
  (∀ n (y : ModuleCohomology M G A n), ∃ (V : SubMulAction G X) (hAV : A ≤ V),
    IsOpen (V : Set X) ∧ ∃ x, modulePull M (subMulActionInclOfLE hAV) n x = y) ∧
  ∀ (V : SubMulAction G X) (hAV : A ≤ V), IsOpen (V : Set X) →
    ∀ n (x : ModuleCohomology M G V n), modulePull M (subMulActionInclOfLE hAV) n x = 0 →
      ∃ (V' : SubMulAction G X) (_ : A ≤ V') (hV'V : V' ≤ V), IsOpen (V' : Set X) ∧
        modulePull M (subMulActionInclOfLE hV'V) n x = 0

/-- **Equivariant cofibrations are taut** (T. tom Dieck, *Transformation Groups*, III.(3.8)). -/
theorem isModuleTaut_of_cofibration [IsTopologicalGroup G] [ContinuousSMul G X]
    (A : SubMulAction G X) (h : IsGCofibration G (A : Set X)) : IsModuleTaut M A := by
  constructor
  · intro n y
    obtain ⟨V, ha, ho, r, hr⟩ := exists_open_retraction A h
    have e : r.comp (subMulActionInclOfLE ha) = EquivariantMap.id G A := by
      ext x
      exact hr _ x.property
    exact ⟨V, ha, ho, modulePull M r n y, by rw [← modulePull_comp, e, modulePull_id]; rfl⟩
  · intro V ha hv n x hx
    obtain ⟨U, hU, hu, ho, r, _, hr⟩ := exists_open_homotopy_retraction A h V ha hv
    exact ⟨U, hU, hu, ho, by rw [modulePull_eq_of_homotopic hr, modulePull_comp, hx, map_zero]⟩

/-- For the module `M = k` the condition is `TopComb.JoinBorel.IsTaut`. -/
theorem isModuleTaut_self_iff {A : SubMulAction G X} :
    IsModuleTaut (ModuleCat.of k k) A ↔ IsTaut k A := Iff.rfl

variable {M} [IsTopologicalGroup G] [ContinuousConstSMul G X]

/-- Let `U` be an open invariant subset with an equivariant map to `G/K`, where `s ∈ H*(BG; k)`
annihilates `H*_G(G/K; M)`. Then `s²` kills the open subset `U_G ⊆ X_G`. -/
theorem kills_range_incl {U : SubMulAction G X} (hU : IsOpen (U : Set X)) {K : Subgroup G}
    (f : EquivariantMap G U (G ⧸ K)) (s : BaseClass (TopCat.of (MilnorJoin.Base G)) k)
    (hs : ∀ (n m : ℕ) (h : s.1 + n = m) (y : ModuleCohomology M G (G ⧸ K) n), baseMul M s h y = 0) :
    ClassLocalization.Kills M (PairLocalization.pull (ModuleCat.of k k)
      (TopCat.ofHom (proj G X)) _ (ClassLocalization.cup s.2 s.2)) (range (incl U)) := by
  refine ClassLocalization.kills_range (isOpenEmbedding_incl U hU).isEmbedding ?_
  rw [pull_pull_proj, ← pull_pull_proj f, ClassLocalization.pull_cup, ClassLocalization.pull_cup]
  exact ClassLocalization.kills_cup_self _ hs _ _

/-- Finitely many open invariant sets `U i` with equivariant maps to orbits `G/K i`, `K i` in the
family of `H*_G(-; M)`, have a common `s ∈ S` which is a denominator for the restriction to each
open invariant `V` with `X = V ∪ ⋃ U i`. -/
theorem exists_denominator {S : Set (BaseClass (TopCat.of (MilnorJoin.Base G)) k)}
    (hS : IsMultiplicativeSet S) {ι : Type*} [Finite ι] (U : ι → SubMulAction G X)
    (hU : ∀ i, IsOpen (U i : Set X)) (K : ι → Subgroup G) (hK : ∀ i, K i ∈ annihilatorFamily M S)
    (hf : ∀ i, Nonempty (EquivariantMap G (U i) (G ⧸ K i))) :
    ∃ s ∈ S, ∀ V : SubMulAction G X, IsOpen (V : Set X) → (∀ x, x ∈ V ∨ ∃ i, x ∈ U i) →
      (∀ (n m : ℕ) (h : s.1 + n = m) (x : ModuleCohomology M G X n),
        modulePull M (Volovikov.subMulActionIncl V) n x = 0 → baseMul M s h x = 0) ∧
      ∀ (n m : ℕ) (h : s.1 + n = m) (y : ModuleCohomology M G V n), ∃ x,
        modulePull M (Volovikov.subMulActionIncl V) m x = baseMul M s h y := by
  obtain ⟨s, hs, H⟩ := ClassLocalization.exists_kernel_and_extension_isOpenEmbedding (M := M) hS
    (TopCat.ofHom (proj G X)) (fun i ↦ range (incl (U i)))
    (fun i ↦ (isOpenEmbedding_incl _ (hU i)).isOpen_range) (fun i ↦ by
      obtain ⟨t, ht, h⟩ := hK i
      exact ⟨_, hS.cup_mem t ht t ht, kills_range_incl (hU i) (hf i).some t h⟩)
  refine ⟨s, hs, fun V hV hcov ↦ ?_⟩
  obtain ⟨h1, h2⟩ := H (Space G V) (incl V) (isOpenEmbedding_incl V hV) fun z ↦ by
    induction z using Quotient.inductionOn with | _ z
    refine (hcov z.2).imp (mk_mem_range_incl V z).2 fun ⟨i, hi⟩ ↦ ⟨i, ?_⟩
    exact (mk_mem_range_incl _ z).2 hi
  refine ⟨h1, fun n m h y ↦ ?_⟩
  obtain ⟨x, hx⟩ := h2 n m h y
  refine ⟨x, hx.trans ?_⟩
  rw [← TopCat.ofHom_comp, proj_comp_induced]
  rfl

variable {S : Set (BaseClass (TopCat.of (MilnorJoin.Base G)) k)} {A : SubMulAction G X}

/-- **Localization, the form with neighbourhoods.** Let `A` be taut for `H*_G(-; M)`. For each open
invariant neighbourhood `V` of `A` let `X` be the union of `V` and finitely many open invariant sets
with equivariant maps to orbits `G/K`, `K` in the family of `H*_G(-; M)`. Then
`S⁻¹H*_G(X; M) → S⁻¹H*_G(A; M)` is an isomorphism. -/
theorem localization_of_nhds (hS : IsMultiplicativeSet S) (htaut : IsModuleTaut M A)
    (hcov : ∀ V : SubMulAction G X, A ≤ V → IsOpen (V : Set X) →
      ∃ (r : ℕ) (U : Fin r → SubMulAction G X) (K : Fin r → Subgroup G),
        (∀ i, IsOpen (U i : Set X)) ∧ (∀ x, x ∈ V ∨ ∃ i, x ∈ U i) ∧
        (∀ i, K i ∈ annihilatorFamily M S) ∧
        ∀ i, Nonempty (EquivariantMap G (U i) (G ⧸ K i))) :
    IsLocalIso M S (Volovikov.subMulActionIncl A) := by
  have hres {V : SubMulAction G X} (h : A ≤ V) {n : ℕ} (x : ModuleCohomology M G X n) :
      modulePull M (subMulActionInclOfLE h) n (modulePull M (Volovikov.subMulActionIncl V) n x) =
        modulePull M (Volovikov.subMulActionIncl A) n x := (modulePull_comp _ _ x).symm
  refine ⟨fun n x hx ↦ ?_, fun n y ↦ ?_⟩
  · have hT : A ≤ (⊤ : SubMulAction G X) := le_top
    obtain ⟨V, hAV, hV, hVo, h⟩ := htaut.2 ⊤ hT isOpen_univ n _ ((hres hT x).trans hx)
    rw [← modulePull_comp] at h
    obtain ⟨r, U, K, hU, hc, hK, hf⟩ := hcov V hAV hVo
    obtain ⟨s, hs, H⟩ := exists_denominator hS U hU K hK hf
    exact ⟨s, hs, fun m hm ↦ (H V hVo hc).1 n m hm x h⟩
  · obtain ⟨V, hAV, hVo, z, rfl⟩ := htaut.1 n y
    obtain ⟨r, U, K, hU, hc, hK, hf⟩ := hcov V hAV hVo
    obtain ⟨s, hs, H⟩ := exists_denominator hS U hU K hK hf
    refine ⟨s, hs, fun m hm ↦ ?_⟩
    obtain ⟨x, hx⟩ := (H V hVo hc).2 n m hm z
    exact ⟨x, by rw [← hres hAV, hx, modulePull_baseMul]⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousConstSMul G X] in
/-- An open invariant subset of an open invariant set `W`, as a subset of `X`, together with its
equivariant map. -/
theorem exists_image_orbitMap {W : SubMulAction G X} (hW : IsOpen (W : Set X))
    (U : SubMulAction G W) (hU : IsOpen (U : Set W)) {Y : Type} [TopologicalSpace Y] [MulAction G Y]
    (f : EquivariantMap G U Y) :
    ∃ U' : SubMulAction G X, (U' : Set X) = Subtype.val '' (U : Set W) ∧ IsOpen (U' : Set X) ∧
      Nonempty (EquivariantMap G U' Y) := by
  let U' : SubMulAction G X := {
    carrier := Subtype.val '' (U : Set W)
    smul_mem' := by
      rintro g x ⟨v, hv, rfl⟩
      exact ⟨g • v, U.smul_mem g hv, rfl⟩ }
  have h (x : U') : ∃ hx : x.val ∈ W, (⟨x.val, hx⟩ : W) ∈ U := by
    obtain ⟨_, v, hv, rfl⟩ := x
    exact ⟨v.2, hv⟩
  let g : EquivariantMap G U' U := {
    toFun x := ⟨⟨x.val, (h x).1⟩, (h x).2⟩
    continuous_toFun := by fun_prop
    map_smul' _ _ := rfl }
  exact ⟨U', rfl, hW.isOpenEmbedding_subtypeVal.isOpenMap _ hU, ⟨f.comp g⟩⟩

/-- **The localization theorem** (T. tom Dieck, *Transformation Groups*, III.(3.6)) with the family
of III.(3.15), Exercise 4, for an arbitrary topological group. Let `A` be closed and taut, and let
`X ∖ A` have a finite cover by open invariant sets `U i` with equivariant maps `U i → G/K i`, where
some `s ∈ S` annihilates `H*_G(G/K i; M)`. Then `S⁻¹H*_G(X; M) → S⁻¹H*_G(A; M)` is an
isomorphism. -/
theorem localization_of_orbitCover (hS : IsMultiplicativeSet S) (hA : IsClosed (A : Set X))
    (htaut : IsModuleTaut M A) {r : ℕ} (U : Fin r → SubMulAction G (subMulActionCompl A))
    (K : Fin r → Subgroup G) (hU : ∀ i, IsOpen (U i : Set (subMulActionCompl A)))
    (hcov : ∀ x, ∃ i, x ∈ U i) (hK : ∀ i, K i ∈ annihilatorFamily M S)
    (hf : ∀ i, Nonempty (EquivariantMap G (U i) (G ⧸ K i))) :
    IsLocalIso M S (Volovikov.subMulActionIncl A) := by
  choose U' hU' hU'o hf' using fun i ↦ exists_image_orbitMap hA.isOpen_compl (U i) (hU i)
    (hf i).some
  refine localization_of_nhds hS htaut fun V hAV _ ↦ ⟨r, U', K, hU'o, fun x ↦ ?_, hK, hf'⟩
  by_cases hx : x ∈ A
  · exact Or.inl (hAV hx)
  · obtain ⟨i, hi⟩ := hcov ⟨x, hx⟩
    refine Or.inr ⟨i, ?_⟩
    change x ∈ (U' i : Set X)
    rw [hU' i]
    exact ⟨_, hi, rfl⟩

omit [ContinuousConstSMul G X] in
/-- **Localization for complexes** (T. tom Dieck, *Transformation Groups*, III.(3.8)) with the
family of III.(3.15), Exercise 4, for an arbitrary topological group. Let `(X, A)` be a relative
`G`-complex of finite dimension with finitely many isotropy groups of cells, and for each of these
groups `K` let some `s ∈ S` annihilate `H*_G(G/K; M)`. Then `S⁻¹H*_G(X; M) → S⁻¹H*_G(A; M)` is an
isomorphism. -/
theorem localization_of_relGCWComplex [ContinuousSMul G X] (hS : IsMultiplicativeSet S)
    (C : RelGCWComplex G univ (A : Set X)) {d : ℕ} (hd : C.skeletonLT d = univ)
    (hfin : {K | ∃ n, ∃ j : C.cell n, C.isotropy n j = K}.Finite)
    (h : ∀ n (j : C.cell n), C.isotropy n j ∈ annihilatorFamily M S) :
    IsLocalIso M S (Volovikov.subMulActionIncl A) := by
  obtain ⟨r, U, K, hU, hcov, hK, hf⟩ := exists_orbitCover C hd hfin
  refine localization_of_orbitCover hS C.isClosed_base
    (isModuleTaut_of_cofibration M A C.isGCofibration) U K hU hcov (fun i ↦ ?_) hf
  obtain ⟨n, j, hj⟩ := hK i
  exact hj ▸ h n j

end Localization

end TopComb.JoinBorel
