module

public import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative
public import TopComb.Cohomology.LerayHirschCover
public import TopComb.Volovikov.Borel

/-!
# The localization theorem in Borel cohomology

Let `G` be a discrete group and `S` a multiplicative set of homogeneous classes `s ∈ Hᵈ(BG; k)`,
acting on Borel cohomology `H*_G(X; M)` by `s y = p_X^*(s) ⌣ y` (`borelCupAction`). This file
proves the localization theorem of T. tom Dieck, *Transformation Groups* (de Gruyter, 1987),
III.(3.6), p. 192, with its ingredients:

* `TopComb.exists_singularCohomologyπ_eq_singularCup`, `TopComb.singularCup_eq_zero_of_union`:
  if `c` vanishes on an open set `U` and `x` on an open set `V` with `U ∪ V = Y`, then
  `c ⌣ x = 0`, for classes of different degrees and coefficients (the relative cup product
  argument of III.(3.4));
* `TopComb.exists_singularCohomologyMap_eq_singularCup`: if `c` vanishes on an open set `W`, and
  `f : Z → Y` is an open embedding whose image and `W` cover `Y`, then for every class `z` of `Z`
  the class `f^*c ⌣ z` extends to `Y` (Mayer–Vietoris);
* `TopComb.borelFamily`: the family `𝔉(S)` of subgroups `H` for which some `s ∈ S` vanishes in
  `H*_G(G/H)`; `TopComb.IsFiniteSType`: a `G`-space covered by finitely many open invariant sets
  with equivariant maps to orbits `G/H`, `H ∈ 𝔉(S)`;
* `TopComb.exists_mem_borelBaseProj_eq_zero`: on a space of finite `S`-type some `s ∈ S`
  vanishes in `H*_G(X)`, so `H*_G(X)` is `S`-torsion (III.(3.3));
* `TopComb.IsBorelTaut`: tautness of an invariant subset `A ⊆ X`, in the absolute form: the
  canonical map `colim_V H*_G(V) → H*_G(A)` over the open invariant neighbourhoods `V` of `A` is
  bijective, stated elementwise;
* `TopComb.borelLocalization`: **the localization theorem**: for `A` closed and taut with `X ∖ A`
  of finite `S`-type, the restriction `H*_G(X) → H*_G(A)` becomes bijective after inverting `S`:
  its kernel is `S`-torsion, and `s y` lies in its image for every class `y` and some `s ∈ S`
  (`TopComb.IsBorelLocalIso`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Topology Set TauCeti AlgebraicTopology

namespace TopComb

/-! ### Products of classes vanishing on the members of an open cover -/

section Cup

variable {k : Type} [CommRing k] (M : ModuleCat.{0} k)

/-- **Relative cup products of open sets**, for two classes of arbitrary degrees: if `c`
restricts to zero on the open set `U` and `x` on the open set `V`, then `c ⌣ x` comes from
`H*(Y, U ∪ V)`. -/
theorem exists_singularCohomologyπ_eq_singularCup {Y : TopCat.{0}} {U V : Set Y} (hU : IsOpen U)
    (hV : IsOpen V) {p q n : ℕ} (h : p + q = n)
    (c : Y.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p)
    (x : Y.singularCohomology (ModuleCat.of k k) k M q)
    (hc : TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.subtypeVal U)) p c = 0)
    (hx : TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.subtypeVal V)) q x = 0) :
    ∃ z, (TopPair.ofSubset (U ∪ V)).singularCohomologyπ (ModuleCat.of k k) k M n z =
      Y.singularCup k (R := ModuleCat.of k k) (M := ModuleCat.of k k) (λ_ (ModuleCat.of k k)).inv
      (λ_ M).hom p q n h c x := by
  have hexc := (TopPair.ofSubset U).singularCohomology_exact_space (ModuleCat.of k k) k
    (ModuleCat.of k k) p
  rw [ShortComplex.moduleCat_exact_iff] at hexc
  obtain ⟨zc, hzc⟩ := hexc c hc
  have hexx := (TopPair.ofSubset V).singularCohomology_exact_space (ModuleCat.of k k) k M q
  rw [ShortComplex.moduleCat_exact_iff] at hexx
  obtain ⟨zx, hzx⟩ := hexx x hx
  have hU' : IsOpen ((↑) ⁻¹' U : Set ↥(U ∪ V)) := hU.preimage continuous_subtype_val
  have hV' : IsOpen ((↑) ⁻¹' V : Set ↥(U ∪ V)) := hV.preimage continuous_subtype_val
  refine ⟨TopCat.singularRelativeCup k (λ_ (ModuleCat.of k k)).inv (λ_ M).hom U V hU' hV' p q n h
    zc zx, ?_⟩
  rw [TopCat.singularCohomologyπ_singularRelativeCup]
  have e1 : (TopPair.ofSubset U).singularCohomologyπ (𝟙_ (ModuleCat k)) k (𝟙_ (ModuleCat k)) p zc =
    c := hzc
  rw [e1, hzx]

/-- If `c` vanishes on the open set `U`, `x` on the open set `V`, and `U ∪ V = Y`, then
`c ⌣ x = 0` (tom Dieck, III.(3.4), for two classes of arbitrary degrees). -/
theorem singularCup_eq_zero_of_union {Y : TopCat.{0}} {U V : Set Y} (hU : IsOpen U)
    (hV : IsOpen V) (hUV : U ∪ V = univ) {p q n : ℕ} (h : p + q = n)
    (c : Y.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p)
    (x : Y.singularCohomology (ModuleCat.of k k) k M q)
    (hc : TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.subtypeVal U)) p c = 0)
    (hx : TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.subtypeVal V)) q x = 0) :
    Y.singularCup k (R := ModuleCat.of k k) (M := ModuleCat.of k k) (λ_ (ModuleCat.of k k)).inv
      (λ_ M).hom p q n h c x = 0 := by
  obtain ⟨z, hz⟩ := exists_singularCohomologyπ_eq_singularCup M hU hV h c x hc hx
  rw [← hz]
  clear hz
  revert z
  rw [hUV]
  intro z
  exact ConcreteCategory.congr_hom (TopPair.singularCohomologyπ_ofSubset_univ _ _) z

end Cup

/-! ### Open embeddings -/

section Embedding

variable {k : Type} [CommRing k] (M : ModuleCat.{0} k) {Z Y : Type} [TopologicalSpace Z]
  [TopologicalSpace Y] {f : C(Z, Y)} (hf : IsOpenEmbedding f)

theorem singularCohomologyMap_comp_apply {X' : Type} [TopologicalSpace X'] (g : C(X', Z))
    (f : C(Z, Y)) {n : ℕ} (x : (TopCat.of Y).singularCohomology (ModuleCat.of k k) k M n) :
    TopCat.singularCohomologyMap (TopCat.ofHom (f.comp g)) n x =
      TopCat.singularCohomologyMap (TopCat.ofHom g) n
        (TopCat.singularCohomologyMap (TopCat.ofHom f) n x) := by
  rw [TopCat.ofHom_comp, TopCat.singularCohomologyMap_comp]
  rfl

/-- The homeomorphism of `Z` onto the image of an open embedding, as a continuous map. -/
abbrev rangeMap : C(Z, range f) :=
  ⟨hf.toIsEmbedding.toHomeomorph, hf.toIsEmbedding.toHomeomorph.continuous⟩

/-- The inverse of `rangeMap`. -/
abbrev rangeInv : C(range f, Z) :=
  ⟨hf.toIsEmbedding.toHomeomorph.symm, hf.toIsEmbedding.toHomeomorph.symm.continuous⟩

theorem subtypeVal_comp_rangeMap : (ContinuousMap.subtypeVal (range f)).comp (rangeMap hf) = f :=
  rfl

theorem comp_rangeInv : f.comp (rangeInv hf) = ContinuousMap.subtypeVal (range f) := by
  ext z
  change ((hf.toIsEmbedding.toHomeomorph (hf.toIsEmbedding.toHomeomorph.symm z)) : Y) = z
  rw [Homeomorph.apply_symm_apply]

theorem rangeInv_comp_rangeMap : (rangeInv hf).comp (rangeMap hf) = ContinuousMap.id Z := by
  ext z
  exact hf.toIsEmbedding.toHomeomorph.symm_apply_apply z

include hf in
/-- A class whose pullback along an open embedding vanishes restricts to zero on its image. -/
theorem singularCohomologyMap_subtypeVal_range_eq_zero {n : ℕ}
    (x : (TopCat.of Y).singularCohomology (ModuleCat.of k k) k M n)
    (hx : TopCat.singularCohomologyMap (TopCat.ofHom f) n x = 0) :
    TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.subtypeVal (range f))) n x = 0 := by
  rw [← comp_rangeInv hf, singularCohomologyMap_comp_apply, hx, map_zero]

/-- **Extension of a class by Mayer–Vietoris.** Let `Y = U ∪ W` be an open cover, `a` a class of
`U` vanishing on `U ∩ W`. Then `a` extends to `Y`. -/
theorem exists_singularCohomologyMap_eq_of_inter {U W : Set Y} (hU : IsOpen U) (hW : IsOpen W)
    (hUW : U ∪ W = univ) {n : ℕ} (a : (TopCat.of U).singularCohomology (ModuleCat.of k k) k M n)
    (ha : TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.inclusion
      (inter_subset_left (s := U) (t := W)))) n a = 0) :
    ∃ x : (TopCat.of Y).singularCohomology (ModuleCat.of k k) k M n,
      TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.subtypeVal U)) n x = a := by
  have hex := exact_baseToProd_baseFromProd (Y := TopCat.of Y) (U := U) (V := W) (M := M) hU hW
    hUW n
  obtain ⟨x, hx⟩ := (hex (a, 0)).1 (by simp [ha])
  exact ⟨x, congrArg Prod.fst hx⟩

include hf in
/-- **Extension of a product.** Let `f : Z → Y` be an open embedding and `W ⊆ Y` open with
`f(Z) ∪ W = Y`. If `c ∈ Hᵖ(Y; k)` restricts to zero on `W`, then for every `z ∈ H^q(Z; M)` the
class `f^*c ⌣ z` is the pullback of a class of `Y`. -/
theorem exists_singularCohomologyMap_eq_singularCup {W : Set Y} (hW : IsOpen W)
    (hcov : range f ∪ W = univ) {p q n : ℕ} (h : p + q = n)
    (c : (TopCat.of Y).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p)
    (hc : TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.subtypeVal W)) p c = 0)
    (z : (TopCat.of Z).singularCohomology (ModuleCat.of k k) k M q) :
    ∃ x : (TopCat.of Y).singularCohomology (ModuleCat.of k k) k M n,
      TopCat.singularCohomologyMap (TopCat.ofHom f) n x =
        (TopCat.of Z).singularCup k (R := ModuleCat.of k k) (M := ModuleCat.of k k)
          (λ_ (ModuleCat.of k k)).inv (λ_ M).hom p q n h
          (TopCat.singularCohomologyMap (TopCat.ofHom f) p c) z := by
  have heS : ∀ {r : ℕ} (w : (TopCat.of Z).singularCohomology (ModuleCat.of k k) k M r),
      TopCat.singularCohomologyMap (TopCat.ofHom (rangeMap hf)) r
        (TopCat.singularCohomologyMap (TopCat.ofHom (rangeInv hf)) r w) = w := by
    intro r w
    rw [← singularCohomologyMap_comp_apply, rangeInv_comp_rangeMap]
    exact ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_id _ r) w
  obtain ⟨x, hx⟩ := exists_singularCohomologyMap_eq_of_inter M hf.isOpen_range hW hcov
    ((TopCat.of (range f)).singularCup k (R := ModuleCat.of k k) (M := ModuleCat.of k k)
      (λ_ (ModuleCat.of k k)).inv (λ_ M).hom p q n h
      (TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.subtypeVal (range f))) p c)
      (TopCat.singularCohomologyMap (TopCat.ofHom (rangeInv hf)) q z)) (by
    rw [← TopCat.singularCup_naturality, ← singularCohomologyMap_comp_apply]
    have : (ContinuousMap.subtypeVal (range f)).comp (ContinuousMap.inclusion
        (inter_subset_left (s := range f) (t := W))) =
        (ContinuousMap.subtypeVal W).comp (ContinuousMap.inclusion inter_subset_right) := rfl
    rw [this, singularCohomologyMap_comp_apply, hc, map_zero, map_zero, LinearMap.zero_apply])
  refine ⟨x, ?_⟩
  rw [← subtypeVal_comp_rangeMap hf, singularCohomologyMap_comp_apply, hx,
    ← TopCat.singularCup_naturality, heS, ← singularCohomologyMap_comp_apply,
    subtypeVal_comp_rangeMap]

end Embedding

/-! ### Borel cohomology of invariant subsets -/

section Subsets

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]

/-- The inclusion `A → V` of invariant subsets `A ⊆ V`, as an equivariant map. -/
def subMulActionInclOfLE {A V : SubMulAction G X} (h : A ≤ V) : EquivariantMap G A V where
  toFun a := ⟨a, h a.2⟩
  continuous_toFun := by fun_prop
  map_smul' _ _ := rfl

/-- The complement of an invariant subset. -/
def subMulActionCompl (A : SubMulAction G X) : SubMulAction G X where
  carrier := (A : Set X)ᶜ
  smul_mem' g x hx hgx := hx (by simpa using A.smul_mem g⁻¹ hgx)

omit [TopologicalSpace X] in
@[simp]
theorem mem_subMulActionCompl {A : SubMulAction G X} {x : X} :
    x ∈ subMulActionCompl A ↔ x ∉ A :=
  Iff.rfl

end Subsets

/-! ### Multiplicative sets, the family `𝔉(S)` and spaces of finite `S`-type -/

section Family

variable (G : Type) [Group G] (k : Type) [CommRing k]

/-- A homogeneous class of `H*(BG; k)`: a degree `d` and a class in `Hᵈ(BG; k)`. -/
abbrev BorelClass : Type :=
  Σ d : ℕ, (TopCat.of (classifyingSpace G)).singularCohomology (ModuleCat.of k k) k
    (ModuleCat.of k k) d

variable {G k}

/-- A set `S` of homogeneous classes of `H*(BG; k)` is **multiplicative** if it contains `1` and
is closed under cup products. -/
structure IsMultiplicative (S : Set (BorelClass G k)) : Prop where
  one_mem : ⟨0, (TopCat.of (classifyingSpace G)).singularCohomologyZeroOne⟩ ∈ S
  mul_mem : ∀ a ∈ S, ∀ b ∈ S, ∀ (n : ℕ) (h : a.1 + b.1 = n),
    (⟨n, (TopCat.of (classifyingSpace G)).singularCup k (R := ModuleCat.of k k)
      (M := ModuleCat.of k k) (λ_ (ModuleCat.of k k)).inv (λ_ (ModuleCat.of k k)).hom a.1 b.1 n h
      a.2 b.2⟩ : BorelClass G k) ∈ S

/-- **The multiplicative set generated by a class `t`**, `S = {1, t, t², …}`: the classes obtained
from `1` and `t` by cup products. -/
inductive BorelClass.Powers (t : BorelClass G k) : BorelClass G k → Prop
  | one : BorelClass.Powers t ⟨0, (TopCat.of (classifyingSpace G)).singularCohomologyZeroOne⟩
  | self : BorelClass.Powers t t
  | mul (a b : BorelClass G k) (n : ℕ) (h : a.1 + b.1 = n) :
      BorelClass.Powers t a → BorelClass.Powers t b →
      BorelClass.Powers t ⟨n, (TopCat.of (classifyingSpace G)).singularCup k (R := ModuleCat.of k k)
        (M := ModuleCat.of k k) (λ_ (ModuleCat.of k k)).inv (λ_ (ModuleCat.of k k)).hom a.1 b.1 n h
        a.2 b.2⟩

/-- The powers of a class form a multiplicative set. -/
theorem BorelClass.isMultiplicative_powers (t : BorelClass G k) :
    IsMultiplicative {a | BorelClass.Powers t a} :=
  ⟨.one, fun a ha b hb n h => .mul a b n h ha hb⟩

variable {X : Type} [TopologicalSpace X] [MulAction G X]

/-- The pullback of a homogeneous class to `H*_G(X; k)` along `p_X : X_G → BG` vanishes. -/
def BorelClass.VanishesOn (s : BorelClass G k) (X : Type) [TopologicalSpace X] [MulAction G X] :
    Prop :=
  TopCat.singularCohomologyMap (TopCat.ofHom (borelBaseProj G X)) s.1 s.2 = 0

/-- The orbit `G/H` with the discrete topology (the quotient topology of a discrete group). -/
def DiscreteOrbit (H : Subgroup G) : Type :=
  G ⧸ H

instance (H : Subgroup G) : TopologicalSpace (DiscreteOrbit H) := ⊥

instance (H : Subgroup G) : DiscreteTopology (DiscreteOrbit H) := ⟨rfl⟩

instance (H : Subgroup G) : MulAction G (DiscreteOrbit H) :=
  inferInstanceAs (MulAction G (G ⧸ H))

variable (k) in
/-- **The family `𝔉(S)`** (tom Dieck, p. 190): the subgroups `H` such that some `s ∈ S` lies in
the kernel of `H*(BG) → H*_G(G/H)`. -/
def borelFamily (S : Set (BorelClass G k)) : Set (Subgroup G) :=
  {H | ∃ s ∈ S, s.VanishesOn (DiscreteOrbit H)}

variable (k) in
/-- **A space of finite `S`-type** (tom Dieck, (3.2), for a finite cover): `X` is covered by
finitely many open invariant sets `U j` with equivariant maps `U j → G/H j`, `H j ∈ 𝔉(S)`
(`G/H` discrete). -/
def IsFiniteSType (S : Set (BorelClass G k)) (X : Type) [TopologicalSpace X] [MulAction G X] :
    Prop :=
  ∃ (r : ℕ) (U : Fin r → SubMulAction G X) (H : Fin r → Subgroup G),
    (∀ j, IsOpen (U j : Set X)) ∧ (∀ x : X, ∃ j, x ∈ U j) ∧ (∀ j, H j ∈ borelFamily k S) ∧
      ∀ j, Nonempty (EquivariantMap G (U j) (DiscreteOrbit (H j)))

end Family

section Vanishing

variable {G : Type} [Group G] {k : Type} [CommRing k] {S : Set (BorelClass G k)}

/-- A product of classes vanishes on `X` as soon as one of the factors does. -/
theorem BorelClass.vanishesOn_mul {X : Type} [TopologicalSpace X] [MulAction G X]
    (a b : BorelClass G k) (n : ℕ) (h : a.1 + b.1 = n) (hab : a.VanishesOn X ∨ b.VanishesOn X) :
    BorelClass.VanishesOn (⟨n, (TopCat.of (classifyingSpace G)).singularCup k
      (R := ModuleCat.of k k) (M := ModuleCat.of k k) (λ_ (ModuleCat.of k k)).inv
      (λ_ (ModuleCat.of k k)).hom a.1 b.1 n h a.2 b.2⟩ : BorelClass G k) X := by
  unfold BorelClass.VanishesOn at hab ⊢
  rw [← TopCat.singularCup_naturality]
  rcases hab with hab | hab
  · rw [hab, map_zero, LinearMap.zero_apply]
  · rw [hab, map_zero]

/-- For finitely many spaces `X j`, if each has a class of `S` vanishing on it, then a single
class of `S` vanishes on all of them. -/
theorem exists_mem_forall_vanishesOn (hS : IsMultiplicative S) {r : ℕ} (X : Fin r → Type)
    [∀ j, TopologicalSpace (X j)] [∀ j, MulAction G (X j)]
    (h : ∀ j, ∃ s ∈ S, s.VanishesOn (X j)) : ∃ s ∈ S, ∀ j, s.VanishesOn (X j) := by
  induction r with
  | zero => exact ⟨_, hS.one_mem, fun j => j.elim0⟩
  | succ r ih =>
    obtain ⟨s₀, hs₀, h₀⟩ := h 0
    obtain ⟨s', hs', h'⟩ := ih (fun j => X j.succ) fun j => h j.succ
    refine ⟨_, hS.mul_mem s₀ hs₀ s' hs' _ rfl, fun j => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) j
    · exact BorelClass.vanishesOn_mul s₀ s' _ rfl (Or.inl h₀)
    · exact BorelClass.vanishesOn_mul s₀ s' _ rfl (Or.inr (h' i))

/-- The `m`-th power `s^m` of a class of a multiplicative set lies in the set. -/
theorem cupProd_mem (hS : IsMultiplicative S) (s : BorelClass G k) (hs : s ∈ S) :
    ∀ m : ℕ, (⟨s.1 * m, Volovikov.cupProd (TopCat.of (classifyingSpace G)) s.1 m
      (fun _ => s.2)⟩ : BorelClass G k) ∈ S
  | 0 => hS.one_mem
  | m + 1 => hS.mul_mem s hs _ (cupProd_mem hS s hs m) _ (by ring)

variable {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- If `s` vanishes on each member of a finite open invariant cover of `X`, then `s^m` vanishes
on `X`, `m` the number of members. -/
theorem vanishesOn_cupProd {m : ℕ} (s : BorelClass G k) (U : Fin m → SubMulAction G X)
    (hUo : ∀ j, IsOpen (U j : Set X)) (hcover : ∀ x : X, ∃ j, x ∈ U j)
    (hs : ∀ j, s.VanishesOn (U j)) :
    BorelClass.VanishesOn (⟨s.1 * m, Volovikov.cupProd (TopCat.of (classifyingSpace G)) s.1 m
      (fun _ => s.2)⟩ : BorelClass G k) X :=
  Volovikov.singularCohomologyMap_borelBaseProj_cupProd_eq_zero (fun _ => s.2) U hUo hcover hs

end Vanishing

section FiniteSType

variable {G : Type} [Group G] {k : Type} [CommRing k] {S : Set (BorelClass G k)}

/-- A class vanishing on `Y` vanishes on every `G`-space with an equivariant map to `Y`. -/
theorem BorelClass.VanishesOn.of_equivariantMap {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [MulAction G X] [MulAction G Y] {s : BorelClass G k}
    (hs : s.VanishesOn Y) (f : EquivariantMap G X Y) : s.VanishesOn X := by
  unfold BorelClass.VanishesOn at hs ⊢
  rw [← borelBaseProj_comp_borelMap f, singularCohomologyMap_comp_apply, hs, map_zero]

variable {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- **III.(3.3), the vanishing class**: on a space of finite `S`-type some `s ∈ S` vanishes in
`H*_G(X; k)`. -/
theorem exists_mem_vanishesOn (hS : IsMultiplicative S) (hX : IsFiniteSType k S X) :
    ∃ s ∈ S, s.VanishesOn X := by
  obtain ⟨r, U, H, hUo, hcov, hH, hf⟩ := hX
  obtain ⟨s, hs, hsU⟩ := exists_mem_forall_vanishesOn hS (fun j => U j) fun j => by
    obtain ⟨s, hs, hsH⟩ := hH j
    exact ⟨s, hs, hsH.of_equivariantMap (hf j).some⟩
  exact ⟨_, cupProd_mem hS s hs r, vanishesOn_cupProd s U hUo hcov hsU⟩

/-- **III.(3.3)**: on a space of finite `S`-type, `H*_G(X; M)` is `S`-torsion: some `s ∈ S`
annihilates every class. -/
theorem exists_mem_borelCupAction_eq_zero (hS : IsMultiplicative S) (hX : IsFiniteSType k S X)
    (M : ModuleCat.{0} k) :
    ∃ s ∈ S, ∀ q (y : borelCohomology G X (ModuleCat.of k k) k M q),
      borelCupAction k M s.1 q (s.1 + q) rfl s.2 y = 0 := by
  obtain ⟨s, hs, hsX⟩ := exists_mem_vanishesOn hS hX
  refine ⟨s, hs, fun q y => ?_⟩
  have h0 : borelBaseCohomologyPullback G X (ModuleCat.of k k) k (ModuleCat.of k k) s.1 s.2 =
      (0 : (TopCat.of (borelSpace G X)).singularCohomology (ModuleCat.of k k) k
        (ModuleCat.of k k) s.1) := hsX
  rw [borelCupAction_apply, h0, map_zero]
  rfl

end FiniteSType

/-! ### Tautness and the localization theorem -/

section Localization

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] {k : Type} [CommRing k] (M : ModuleCat.{0} k)

/-- **`S`-local isomorphisms.** A `G`-map `f : Y → Z` induces a bijection
`S⁻¹H*_G(Z; M) → S⁻¹H*_G(Y; M)` (`S` multiplicative), stated elementwise: the kernel of
`f^* : H*_G(Z; M) → H*_G(Y; M)` is `S`-torsion, and for every class `y` of `Y` some `s y`,
`s ∈ S`, lies in the image of `f^*`. -/
def IsBorelLocalIso (S : Set (BorelClass G k)) {Y Z : Type} [TopologicalSpace Y]
    [TopologicalSpace Z] [MulAction G Y] [MulAction G Z] (f : EquivariantMap G Y Z) : Prop :=
  (∀ n (x : borelCohomology G Z (ModuleCat.of k k) k M n), borelCohomologyMap f n x = 0 →
    ∃ s ∈ S, borelCupAction k M s.1 n (s.1 + n) rfl s.2 x = 0) ∧
  ∀ n (y : borelCohomology G Y (ModuleCat.of k k) k M n), ∃ s ∈ S,
    ∃ x : borelCohomology G Z (ModuleCat.of k k) k M (s.1 + n),
      borelCohomologyMap f (s.1 + n) x = borelCupAction k M s.1 n (s.1 + n) rfl s.2 y

/-- **Tautness** (tom Dieck, (3.5), in the absolute form): an invariant subset `A ⊆ X` is taut
with respect to `H*_G(-; M)` if the canonical map `colim_V H*_G(V; M) → H*_G(A; M)`, over the
open invariant neighbourhoods `V` of `A`, is bijective. Elementwise: every class of `A` extends
to some `V`, and a class of `V` vanishing on `A` vanishes on some smaller `V'`. -/
def IsBorelTaut (A : SubMulAction G X) : Prop :=
  (∀ n (y : borelCohomology G A (ModuleCat.of k k) k M n), ∃ (V : SubMulAction G X) (hAV : A ≤ V),
    IsOpen (V : Set X) ∧ ∃ x : borelCohomology G V (ModuleCat.of k k) k M n,
      borelCohomologyMap (subMulActionInclOfLE hAV) n x = y) ∧
  ∀ (V : SubMulAction G X) (hAV : A ≤ V), IsOpen (V : Set X) →
    ∀ n (x : borelCohomology G V (ModuleCat.of k k) k M n),
      borelCohomologyMap (subMulActionInclOfLE hAV) n x = 0 →
      ∃ (V' : SubMulAction G X) (_ : A ≤ V') (hV'V : V' ≤ V), IsOpen (V' : Set X) ∧
        borelCohomologyMap (subMulActionInclOfLE hV'V) n x = 0

omit [ContinuousConstSMul G X] in
theorem subMulActionIncl_comp_inclOfLE {A V : SubMulAction G X} (h : A ≤ V) :
    (Volovikov.subMulActionIncl V).comp (subMulActionInclOfLE h) =
      Volovikov.subMulActionIncl A :=
  rfl

omit [ContinuousConstSMul G X] in
theorem inclOfLE_comp_inclOfLE {A V W : SubMulAction G X} (h : A ≤ V) (h' : V ≤ W) :
    (subMulActionInclOfLE h').comp (subMulActionInclOfLE h) = subMulActionInclOfLE (h.trans h') :=
  rfl

/-- A class of `X_G` whose pullback to `V_G`, `V` open and invariant, vanishes restricts to zero on
the open set `V_G ⊆ X_G`. -/
theorem borel_restrict_range_eq_zero {V : SubMulAction G X} (hV : IsOpen (V : Set X)) {n : ℕ}
    (x : borelCohomology G X (ModuleCat.of k k) k M n)
    (hx : borelCohomologyMap (Volovikov.subMulActionIncl V) n x = 0) :
    TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.subtypeVal
      (range (borelMap (Volovikov.subMulActionIncl V))))) n x = 0 :=
  singularCohomologyMap_subtypeVal_range_eq_zero M
    (Volovikov.isOpenEmbedding_borelMap_subMulActionIncl V hV) x hx

/-- A neighborhood form of localization. For each neighborhood of the taut subset
it suffices to kill a denominator on an open set covering the rest of the space.
In particular, no single denominator for the entire complement is required. -/
theorem borelLocalization_of_openCover {S : Set (BorelClass G k)} {A : SubMulAction G X}
    (htaut : IsBorelTaut M A)
    (hcover : ∀ V : SubMulAction G X, A ≤ V → IsOpen (V : Set X) →
      ∃ U : SubMulAction G X, IsOpen (U : Set X) ∧ (∀ x, x ∈ V ∨ x ∈ U) ∧
        ∃ s ∈ S, s.VanishesOn U) :
    IsBorelLocalIso M S (Volovikov.subMulActionIncl A) := by
  have haux (V : SubMulAction G X) (hAV : A ≤ V) (hVo : IsOpen (V : Set X)) :
      ∃ (s : BorelClass G k) (_ : s ∈ S) (W : Set (borelSpace G X)), IsOpen W ∧
        range (borelMap (Volovikov.subMulActionIncl V)) ∪ W = univ ∧
        TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.subtypeVal W)) s.1
          (TopCat.singularCohomologyMap (TopCat.ofHom (borelBaseProj G X)) s.1 s.2) = 0 := by
    obtain ⟨U, hU, hcov, s, hs, hsv⟩ := hcover V hAV hVo
    refine ⟨s, hs, _, (Volovikov.isOpenEmbedding_borelMap_subMulActionIncl U hU).isOpen_range,
      eq_univ_of_forall fun z => ?_, ?_⟩
    · obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective z
      rcases hcov x with hx | hx
      · exact Or.inl ⟨borelMk G e ⟨x, hx⟩, by simp⟩
      · exact Or.inr ⟨borelMk G e ⟨x, hx⟩, by simp⟩
    · apply singularCohomologyMap_subtypeVal_range_eq_zero (ModuleCat.of k k)
        (Volovikov.isOpenEmbedding_borelMap_subMulActionIncl U hU)
      rw [← singularCohomologyMap_comp_apply, borelBaseProj_comp_borelMap]
      exact hsv
  refine ⟨fun n x hx => ?_, fun n y => ?_⟩
  · -- the kernel is `S`-torsion
    have htop : A ≤ ⊤ := le_top
    obtain ⟨V', hAV', hV'V, hV'o, hV'⟩ := htaut.2 ⊤ htop isOpen_univ n
      (borelCohomologyMap (Volovikov.subMulActionIncl ⊤) n x) (by
        rw [← ConcreteCategory.comp_apply, ← borelCohomologyMap_comp,
          subMulActionIncl_comp_inclOfLE]
        exact hx)
    rw [← ConcreteCategory.comp_apply, ← borelCohomologyMap_comp,
      subMulActionIncl_comp_inclOfLE] at hV'
    have hx' := borel_restrict_range_eq_zero M hV'o x hV'
    obtain ⟨s, hs, W, hW, hcov, hc⟩ := haux V' hAV' hV'o
    refine ⟨s, hs, ?_⟩
    rw [borelCupAction_apply]
    exact singularCup_eq_zero_of_union M hW
      (Volovikov.isOpenEmbedding_borelMap_subMulActionIncl V' hV'o).isOpen_range
      ((union_comm _ _).trans hcov) rfl _ x hc hx'
  · -- every class becomes extendable after multiplication by `s`
    obtain ⟨V, hAV, hVo, xV, hxV⟩ := htaut.1 n y
    obtain ⟨s, hs, W, hW, hcov, hc⟩ := haux V hAV hVo
    obtain ⟨x, hx⟩ := exists_singularCohomologyMap_eq_singularCup M
      (Volovikov.isOpenEmbedding_borelMap_subMulActionIncl V hVo) hW hcov rfl _ hc xV
    refine ⟨s, hs, x, ?_⟩
    have hcomp : borelCohomologyMap (Volovikov.subMulActionIncl A) (s.1 + n) x =
        borelCohomologyMap (subMulActionInclOfLE hAV) (s.1 + n)
          (TopCat.singularCohomologyMap (TopCat.ofHom (borelMap (Volovikov.subMulActionIncl V)))
            (s.1 + n) x) := by
      rw [← subMulActionIncl_comp_inclOfLE hAV, borelCohomologyMap_comp]
      rfl
    rw [hcomp, hx, ← singularCohomologyMap_comp_apply, borelBaseProj_comp_borelMap, ← hxV]
    exact (borelCupAction_borelCohomologyMap k M (subMulActionInclOfLE hAV) s.1 n (s.1 + n) rfl
      s.2 xV).symm

/-- **The localization theorem**, tom Dieck, III.(3.6): let `S` be multiplicative, `A ⊆ X` a
closed invariant subset which is taut with respect to `H*_G(-; M)`, and `X ∖ A` of finite
`S`-type. Then the inclusion `A → X` induces an isomorphism `S⁻¹H*_G(X; M) ≅ S⁻¹H*_G(A; M)`. -/
theorem borelLocalization {S : Set (BorelClass G k)} (hS : IsMultiplicative S)
    {A : SubMulAction G X} (hA : IsClosed (A : Set X)) (htaut : IsBorelTaut M A)
    (hXA : IsFiniteSType k S (subMulActionCompl A)) :
    IsBorelLocalIso M S (Volovikov.subMulActionIncl A) := by
  apply borelLocalization_of_openCover M htaut
  intro V hAV _
  refine ⟨subMulActionCompl A, hA.isOpen_compl, fun x => ?_, exists_mem_vanishesOn hS hXA⟩
  exact (em (x ∈ A)).imp (fun hx => hAV hx) id

end Localization

end TopComb
