module

public import TopComb.Cohomology.PairLocalization
public import TopComb.Cohomology.AnnihilatorLocalization.Square
public import TauCeti.AlgebraicTopology.Cohomology.Excision
public import TauCeti.AlgebraicTopology.Cohomology.Point

/-!
# Localization along open sets with annihilated cohomology, over an arbitrary base

Let `M` be a module over a commutative ring `k` and `c ∈ Hᵈ(E; k)`. We say that `c` kills a subset
`D ⊆ E` if the pullback of `c` along each map `f : Z → E` with image in `D` annihilates `H*(Z; M)`
(`TopComb.ClassLocalization.Kills`).

* `TopComb.ClassLocalization.Kills.union`: if `c` and `c'` kill the open sets `D` and `D'`, then a
  product of these classes kills `D ∪ D'`;
* `TopComb.ClassLocalization.kernel_and_extension`: if `E = V ∪ D` for open sets `V` and `D`, and
  `c` kills `D`, then `c²` annihilates the kernel of `H*(E; M) → H*(V; M)`, and `c² y` extends to
  `E` for each class `y` of `V`;
* `TopComb.ClassLocalization.exists_kernel_and_extension`: the same for a multiplicative set `S` of
  classes of a base `B` of `E` and finitely many open sets which are killed by classes of `S`.

The base `B` is an arbitrary space. For the classifying space of a discrete group the results are
contained in `TopComb.CoverLocalization`; here they are used for the classifying spaces of
topological groups. They belong to T. tom Dieck, *Transformation Groups*, de Gruyter, 1987,
III.(3.3)–(3.8) and III.(3.15), Exercise 4.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology Topology Set

namespace TopComb.ClassLocalization

open PairLocalization (H R pull rel forget delta)

variable {k : Type} [CommRing k] {M : ModuleCat.{0} k}

local notation "𝕜" => (ModuleCat.of k k)

variable {X Y : TopCat.{0}} {P Q : TopPair.{0}} {d e n m l : ℕ}

/-! ### Products with classes of the ring of coefficients -/

/-- The product `y ↦ c ⌣ y` on `H*(X; M)` with a class `c ∈ Hᵈ(X; k)`. -/
def mul (c : H 𝕜 X d) (h : d + n = m) : H M X n →ₗ[k] H M X m :=
  X.singularCup k (λ_ 𝕜).inv (λ_ M).hom d n m h c

/-- The product `y ↦ c ⌣ y` on the relative cohomology of a pair. -/
def relMul (c : H 𝕜 P.fst d) (h : d + n = m) : R M P n →ₗ[k] R M P m :=
  P.singularCup k (λ_ 𝕜).inv (λ_ M).hom d n m h c

/-- The product of two classes of `H*(X; k)`. -/
abbrev cup (c : H 𝕜 X d) (c' : H 𝕜 X e) : H 𝕜 X (d + e) :=
  X.singularCup k (λ_ 𝕜).inv (λ_ 𝕜).hom d e _ rfl c c'

/-- Associativity: `(c c') x = c (c' x)`. -/
theorem mul_cup (c : H 𝕜 X d) (c' : H 𝕜 X e) (h : e + n = m) (h' : d + m = l)
    (h'' : d + e + n = l) (x : H M X n) : mul (cup c c') h'' x = mul c h' (mul c' h x) :=
  X.singularCup_assoc k (by monoidal) (by monoidal) rfl h'' h h' _ _ _

/-- Induced homomorphisms are compatible with the products: `f^*(c x) = f^*(c) f^*(x)`. -/
theorem pull_mul (f : X ⟶ Y) (c : H 𝕜 Y d) (h : d + n = m) (x : H M Y n) :
    pull M f _ (mul c h x) = mul (pull 𝕜 f d c) h (pull M f n x) :=
  (TopCat.singularCup_naturality f k (λ_ 𝕜).inv (λ_ M).hom _ _ _ h _ _).symm

/-- Induced homomorphisms are multiplicative: `f^*(c c') = f^*(c) f^*(c')`. -/
theorem pull_cup (f : X ⟶ Y) (c : H 𝕜 Y d) (c' : H 𝕜 Y e) :
    pull 𝕜 f _ (cup c c') = cup (pull 𝕜 f d c) (pull 𝕜 f e c') :=
  (TopCat.singularCup_naturality f k (λ_ 𝕜).inv (λ_ 𝕜).hom _ _ _ rfl _ _).symm

/-- Functoriality: `f^* g^* = (g f)^*`. -/
theorem pull_pull {Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : H M Z n) :
    pull M f n (pull M g n x) = pull M (f ≫ g) n x := by
  unfold PairLocalization.pull
  rw [TopCat.singularCohomologyMap_comp]
  rfl

/-- The identity induces the identity. -/
theorem pull_id (x : H M X n) : pull M (𝟙 X) n x = x :=
  ConcreteCategory.congr_hom
    (TopCat.singularCohomologyMap_id (R := 𝕜) (k := k) (M := M) X n) x

/-- The homomorphisms induced by maps of pairs are compatible with the products. -/
theorem rel_relMul (f : Q ⟶ P) (c : H 𝕜 P.fst d) (h : d + n = m) (x : R M P n) :
    rel M f _ (relMul c h x) = relMul (pull 𝕜 (TopPair.Hom.fst f) d c) h (rel M f n x) :=
  (TopPair.singularCup_naturality k f (λ_ 𝕜).inv (λ_ M).hom _ _ _ h _ _).symm

/-- The map from relative to absolute cohomology is compatible with the products. -/
theorem forget_relMul (c : H 𝕜 P.fst d) (h : d + n = m) (x : R M P n) :
    forget M P _ (relMul c h x) = mul c h (forget M P n x) :=
  TopPair.singularCohomologyπ_singularCup k P (λ_ 𝕜).inv (λ_ M).hom _ _ _ h _ _

/-- The connecting homomorphism is compatible with the products up to the sign `(-1)^d`. -/
theorem relMul_delta (c : H 𝕜 P.fst d) (x : H M P.snd n) :
    relMul c rfl (delta M P n x) =
      ((-1 : ℤ) ^ d) • delta M P _ (mul (pull 𝕜 P.map d c) rfl x) := by
  have he := TopPair.singularCohomologyδ_singularCup k P (λ_ 𝕜).inv (λ_ M).hom
    rfl rfl rfl rfl c x
  refine Eq.trans ?_ (congrArg (((-1 : ℤ) ^ d) • ·) he).symm
  rw [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_zsmul]
  rfl

/-- If `c` annihilates the cohomology of both spaces of a pair, then multiplying twice by `c`
annihilates the relative cohomology. -/
theorem relMul_relMul_eq_zero (c : H 𝕜 P.fst d)
    (h₁ : ∀ (n m : ℕ) (h : d + n = m) (x : H M P.fst n), mul c h x = 0)
    (h₂ : ∀ (n m : ℕ) (h : d + n = m) (x : H M P.snd n), mul (pull 𝕜 P.map d c) h x = 0)
    (h : d + n = m) (h' : d + m = l) (x : R M P n) : relMul c h' (relMul c h x) = 0 := by
  have h3 : forget M P m (relMul c h x) = 0 := by rw [forget_relMul, h₁]
  subst h'
  cases m with
  | zero => rw [PairLocalization.forget_zero_inj h3, map_zero]
  | succ m =>
    obtain ⟨y, hy⟩ := PairLocalization.lift_delta h3
    rw [← hy, relMul_delta, h₂, map_zero, smul_zero]

/-- Let `f : Q → P` be a map of pairs which induces an isomorphism of cohomology. If the pullback of
`c` annihilates the cohomology of both spaces of `Q`, then multiplying twice by `c` annihilates
`H*(P; M)`. -/
theorem relMul_relMul_eq_zero_of_isIso (f : Q ⟶ P)
    (hf : ∀ n, IsIso (TopPair.singularCohomologyMap (R := 𝕜) (k := k) (M := M) f n))
    (c : H 𝕜 P.fst d) (h₁ : ∀ (n m : ℕ) (h : d + n = m) (x : H M Q.fst n),
      mul (pull 𝕜 (TopPair.Hom.fst f) d c) h x = 0)
    (h₂ : ∀ (n m : ℕ) (h : d + n = m) (x : H M Q.snd n),
      mul (pull 𝕜 (Q.map ≫ TopPair.Hom.fst f) d c) h x = 0)
    (h : d + n = m) (h' : d + m = l) (z : R M P n) : relMul c h' (relMul c h z) = 0 := by
  have := hf l
  refine (ConcreteCategory.bijective_of_isIso
    (TopPair.singularCohomologyMap (R := 𝕜) (k := k) (M := M) f l)).1 ?_
  refine Eq.trans ?_ (map_zero _).symm
  refine (rel_relMul f c h' _).trans ((congrArg _ (rel_relMul f c h z)).trans ?_)
  refine relMul_relMul_eq_zero _ h₁ (fun n m h x ↦ ?_) h h' _
  rw [pull_pull]
  exact h₂ n m h x

/-- If multiplying twice by `c` annihilates the cohomology of the pair `(E, V)`, then `c²`
annihilates the kernel of `H*(E; M) → H*(V; M)`, and `c² y` extends to `E` for each class `y` of
`V`. -/
theorem kernel_and_extension_of_pair (c : H 𝕜 P.fst d)
    (key : ∀ (n m l : ℕ) (h : d + n = m) (h' : d + m = l) (z : R M P n),
      relMul c h' (relMul c h z) = 0) :
    (∀ (n m : ℕ) (h : d + d + n = m) (x : H M P.fst n), pull M P.map n x = 0 →
      mul (cup c c) h x = 0) ∧
    ∀ (n m : ℕ) (h : d + d + n = m) (y : H M P.snd n), ∃ x : H M P.fst m,
      pull M P.map m x = mul (pull 𝕜 P.map _ (cup c c)) h y := by
  refine ⟨fun n m h x hx ↦ ?_, fun n m h y ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := PairLocalization.lift_forget (P := P) hx
    have h2 := congrArg (forget M P m) (key _ _ _ (show d + n = _ from rfl) (by omega) z)
    rw [forget_relMul, forget_relMul, map_zero] at h2
    exact (mul_cup c c rfl (by omega) h _).trans h2
  · let c' := pull 𝕜 P.map d c
    have h1 : delta M P _ (mul c' rfl (mul c' (n := n) rfl y)) = 0 := by
      have h2 := key _ (d + n + 1) (d + (d + n) + 1) rfl rfl (delta M P n y)
      have h3 := relMul_delta (P := P) c y
      have h4 := relMul_delta (P := P) c (mul c' (n := n) rfl y)
      rw [h3, map_zsmul, h4, smul_smul] at h2
      rcases neg_one_pow_eq_or ℤ d with h3 | h3 <;> rw [h3] at h2 <;> simpa using h2
    obtain ⟨x, hx⟩ := PairLocalization.lift_restrict h1
    obtain rfl : d + (d + n) = m := by omega
    refine ⟨x, hx.trans ?_⟩
    rw [pull_cup]
    exact (mul_cup c' c' rfl rfl h y).symm

/-! ### Subsets with annihilated cohomology -/

variable {E : Type} [TopologicalSpace E]

/-- **A class which kills a subset.** The pullback of `c` along each map `f : Z → E` with image in
`D` annihilates `H*(Z; M)`. -/
def Kills (M : ModuleCat.{0} k) (c : H 𝕜 (TopCat.of E) d) (D : Set E) : Prop :=
  ∀ (Z : Type) [TopologicalSpace Z] (f : C(Z, E)), (∀ z, f z ∈ D) →
    ∀ (n m : ℕ) (h : d + n = m) (x : H M (TopCat.of Z) n),
      mul (pull 𝕜 (TopCat.ofHom f) d c) h x = 0

/-- If `c` kills a set, then it kills each subset. -/
theorem Kills.mono {c : H 𝕜 (TopCat.of E) d} {D D' : Set E} (h : Kills M c D) (hD : D' ⊆ D) :
    Kills M c D' := fun Z _ f hf ↦ h Z f fun z ↦ hD (hf z)

/-- If `c` kills `D` and `g` maps `D'` to `D`, then `g^*(c)` kills `D'`. -/
theorem Kills.comp {F : Type} [TopologicalSpace F] {c : H 𝕜 (TopCat.of E) d} {D : Set E}
    (h : Kills M c D) (g : C(F, E)) {D' : Set F} (hg : ∀ x ∈ D', g x ∈ D) :
    Kills M (pull 𝕜 (TopCat.ofHom g) d c) D' := fun Z _ f hf n m hm x ↦ by
  rw [pull_pull]
  exact h Z (g.comp f) (fun z ↦ hg _ (hf z)) n m hm x

/-- If `c` annihilates `H*(Z; M)` for a space `Z`, then the square of the pullback of `c` along a
map `U → Z` kills all of `U`. -/
theorem kills_cup_self {Z : TopCat.{0}} (c : H 𝕜 Z d)
    (hc : ∀ (n m : ℕ) (h : d + n = m) (x : H M Z n), mul c h x = 0) (g : TopCat.of E ⟶ Z)
    (D : Set E) : Kills M (cup (pull 𝕜 g d c) (pull 𝕜 g d c)) D := by
  intro W _ f _ n m h x
  rw [pull_cup, mul_cup _ _ (m := d + n) rfl (by omega), pull_pull]
  exact singularCup_square_eq_zero _ c hc _ _ x

/-- The pair `(E, V)`. -/
abbrev openPair (V : Set E) : TopPair.{0} := TopPair.ofSubset (X := TopCat.of E) V

/-- The inclusion of pairs `(D, V ∩ D) → (E, V)`. -/
def openPairIncl (V D : Set E) :
    TopPair.ofSubset (X := TopCat.of D) (Subtype.val ⁻¹' V) ⟶ openPair V :=
  TopPair.ofHom (X := TopPair.ofSubset (X := TopCat.of D) (Subtype.val ⁻¹' V)) (Y := openPair V)
    (TopCat.ofHom (ContinuousMap.subtypeVal D))
    (TopCat.ofHom (⟨fun x ↦ ⟨x.1.1, x.2⟩, by fun_prop⟩ :
      C(↥(Subtype.val ⁻¹' V : Set D), V))) (TopCat.ext fun _ ↦ rfl)

/-- **Excision**: for open sets `V` and `D` with union `E` the inclusion `(D, V ∩ D) → (E, V)`
induces an isomorphism of cohomology. -/
theorem isIso_openPairIncl {V D : Set E} (hV : IsOpen V) (hD : IsOpen D)
    (hE : ∀ x, x ∈ V ∨ x ∈ D) (n : ℕ) : IsIso (TopPair.singularCohomologyMap (R := 𝕜) (k := k)
      (M := M) (openPairIncl V D) n) := by
  have h0 (x : D) (y : V) (h : (y : E) = x) : ∃ z : ↥(Subtype.val ⁻¹' V : Set D), z.1 = x :=
    ⟨⟨x, show (x : E) ∈ V from h ▸ y.2⟩, rfl⟩
  refine TopPair.isIso_singularCohomologyMap_of_open_cover (openPairIncl V D)
    (IsEmbedding.subtypeVal (p := (· ∈ D))) (fun x hx ↦ Exists.elim hx fun y hy ↦ h0 x y hy)
    (fun i : Bool ↦ if i then V else D) ?_ ?_ ?_ n
  · rintro (_ | _)
    exacts [hD, hV]
  · refine eq_univ_of_forall fun (x : E) ↦ mem_iUnion.2 ?_
    rcases hE x with hx | hx
    exacts [⟨true, hx⟩, ⟨false, hx⟩]
  · rintro (_ | _)
    · exact Or.inr fun (x : E) hx ↦ ⟨(⟨x, hx⟩ : D), rfl⟩
    · exact Or.inl fun (x : E) hx ↦ ⟨(⟨x, hx⟩ : V), rfl⟩

/-- Let `j : F → E` be an embedding. If the pullback of `c` to `F` annihilates `H*(Z; M)` for each
map `Z → F`, then `c` kills the image of `j`. -/
theorem kills_range {F : Type} [TopologicalSpace F] {j : C(F, E)} (hj : IsEmbedding j)
    {c : H 𝕜 (TopCat.of E) d} (hc : Kills M (pull 𝕜 (TopCat.ofHom j) d c) univ) :
    Kills M c (range j) := by
  intro Z _ f hf n m h x
  let g : C(Z, F) := (hj.toHomeomorph.symm : C(range j, F)).comp ⟨fun z ↦ ⟨f z, hf z⟩, by fun_prop⟩
  have hg : j.comp g = f := ContinuousMap.ext fun z ↦
    congrArg Subtype.val (hj.toHomeomorph.apply_symm_apply ⟨f z, hf z⟩)
  have h1 := hc Z g (fun _ ↦ mem_univ _) n m h x
  rw [pull_pull, ← TopCat.ofHom_comp, hg] at h1
  exact h1

/-- **Localization along an open set.** Let `E = V ∪ D` with open sets `V` and `D`, and let the
class `c` kill `D`. Then `c²` annihilates the kernel of `H*(E; M) → H*(V; M)`, and `c² y` extends to
`E` for each class `y` of `V`. -/
theorem kernel_and_extension {V D : Set E} (hV : IsOpen V) (hD : IsOpen D)
    (hE : ∀ x, x ∈ V ∨ x ∈ D) {c : H 𝕜 (TopCat.of E) d} (hc : Kills M c D) :
    (∀ (n m : ℕ) (h : d + d + n = m) (x : H M (TopCat.of E) n),
      pull M (TopCat.ofHom (ContinuousMap.subtypeVal V)) n x = 0 → mul (cup c c) h x = 0) ∧
    ∀ (n m : ℕ) (h : d + d + n = m) (y : H M (TopCat.of V) n), ∃ x : H M (TopCat.of E) m,
      pull M (TopCat.ofHom (ContinuousMap.subtypeVal V)) m x =
        mul (pull 𝕜 (TopCat.ofHom (ContinuousMap.subtypeVal V)) _ (cup c c)) h y := by
  refine kernel_and_extension_of_pair (P := openPair V) c fun n m l ↦
    relMul_relMul_eq_zero_of_isIso (openPairIncl V D)
      (fun n ↦ isIso_openPairIncl (M := M) hV hD hE n) c
      (hc D (ContinuousMap.subtypeVal D) fun z ↦ z.2) ?_
  exact hc _ ((ContinuousMap.subtypeVal D).comp (ContinuousMap.subtypeVal (Subtype.val ⁻¹' V)))
    fun z ↦ z.1.2

/-- If the classes `c` and `c'` kill the open sets `D` and `D'`, then `c² c'` kills `D ∪ D'`. -/
theorem Kills.union {D D' : Set E} (hD : IsOpen D) (hD' : IsOpen D') {c : H 𝕜 (TopCat.of E) d}
    {c' : H 𝕜 (TopCat.of E) e} (hc : Kills M c D) (hc' : Kills M c' D') :
    Kills M (cup (cup c c) c') (D ∪ D') := by
  intro Z _ f hf n m h x
  rw [pull_cup, mul_cup _ _ (m := e + n) rfl (by omega), pull_cup]
  refine (kernel_and_extension (hD'.preimage f.continuous) (hD.preimage f.continuous)
    (fun z ↦ (hf z).symm) (hc.comp f fun _ h ↦ h)).1 _ _ _ _ ?_
  rw [pull_mul, pull_pull]
  exact hc' _ (f.comp (ContinuousMap.subtypeVal _)) (fun z ↦ z.2) _ _ _ _

/-! ### Multiplicative sets of classes of a base -/

/-- A homogeneous class of `H*(B; k)`: a degree `d` and a class in `Hᵈ(B; k)`. -/
abbrev BaseClass (B : TopCat.{0}) (k : Type) [CommRing k] : Type :=
  Σ d : ℕ, H (ModuleCat.of k k) B d

variable {B : TopCat.{0}}

/-- A set of homogeneous classes of `H*(B; k)` is multiplicative if it contains `1` and is closed
under products. -/
structure IsMultiplicativeSet (S : Set (BaseClass B k)) : Prop where
  one_mem : ⟨0, B.singularCohomologyZeroOne⟩ ∈ S
  cup_mem : ∀ a ∈ S, ∀ b ∈ S, (⟨a.1 + b.1, cup a.2 b.2⟩ : BaseClass B k) ∈ S

/-- **Localization along finitely many open sets.** Let `ρ : E → B` be a map, `S` a multiplicative
set of classes of `B`, and `D i` finitely many open sets which are killed by the pullbacks of
classes of `S`. There is `s ∈ S` with the following property. If `E` is the union of the sets `D i`
and an open set `V`, then the pullback of `s` annihilates the kernel of `H*(E; M) → H*(V; M)`, and
`s y` extends to `E` for each class `y` of `V`. -/
theorem exists_kernel_and_extension {S : Set (BaseClass B k)} (hS : IsMultiplicativeSet S)
    (ρ : TopCat.of E ⟶ B) {ι : Type*} [Finite ι] (D : ι → Set E) (hD : ∀ i, IsOpen (D i))
    (hs : ∀ i, ∃ s ∈ S, Kills M (pull 𝕜 ρ s.1 s.2) (D i)) :
    ∃ s ∈ S, ∀ V : Set E, IsOpen V → (∀ x, x ∈ V ∨ ∃ i, x ∈ D i) →
    (∀ (n m : ℕ) (h : s.1 + n = m) (x : H M (TopCat.of E) n),
      pull M (TopCat.ofHom (ContinuousMap.subtypeVal V)) n x = 0 →
        mul (pull 𝕜 ρ s.1 s.2) h x = 0) ∧
    ∀ (n m : ℕ) (h : s.1 + n = m) (y : H M (TopCat.of V) n), ∃ x : H M (TopCat.of E) m,
      pull M (TopCat.ofHom (ContinuousMap.subtypeVal V)) m x =
        mul (pull 𝕜 (TopCat.ofHom (ContinuousMap.subtypeVal V) ≫ ρ) s.1 s.2) h y := by
  have key (F : Set ι) (hF : F.Finite) :
      ∃ s ∈ S, Kills M (pull 𝕜 ρ s.1 s.2) (⋃ i ∈ F, D i) := by
    induction F, hF using Set.Finite.induction_on with
    | empty =>
      refine ⟨_, hS.one_mem, fun Z _ f hf n m h x ↦ ?_⟩
      have : IsEmpty (TopCat.of Z) := ⟨fun z ↦ by simpa using hf z⟩
      have := ModuleCat.subsingleton_of_isZero
        (isZero_singularCohomology_of_isEmpty 𝕜 k M (TopCat.of Z) m)
      exact Subsingleton.elim _ _
    | insert _ _ ih =>
      obtain ⟨s, hs', h⟩ := ih
      rename_i i F _ _
      obtain ⟨t, ht, h'⟩ := hs i
      refine ⟨_, hS.cup_mem _ (hS.cup_mem t ht t ht) s hs', ?_⟩
      rw [biUnion_insert, pull_cup, pull_cup]
      exact h'.union (hD i) (isOpen_biUnion fun i _ ↦ hD i) h
  obtain ⟨s, hs', h⟩ := key univ finite_univ
  rw [biUnion_univ] at h
  refine ⟨_, hS.cup_mem s hs' s hs', fun V hV hE ↦ ?_⟩
  have h' := kernel_and_extension hV (isOpen_iUnion hD) (fun x ↦ (hE x).imp id mem_iUnion.2) h
  simpa only [← pull_pull, pull_cup] using h'

/-- The form of `TopComb.ClassLocalization.exists_kernel_and_extension` for open embeddings
`j : F → E` such that `E` is the union of the image of `j` and the sets `D i`. -/
theorem exists_kernel_and_extension_isOpenEmbedding {S : Set (BaseClass B k)}
    (hS : IsMultiplicativeSet S) (ρ : TopCat.of E ⟶ B) {ι : Type*} [Finite ι] (D : ι → Set E)
    (hD : ∀ i, IsOpen (D i)) (hs : ∀ i, ∃ s ∈ S, Kills M (pull 𝕜 ρ s.1 s.2) (D i)) :
    ∃ s ∈ S, ∀ (F : Type) [TopologicalSpace F] (j : C(F, E)), IsOpenEmbedding j →
      (∀ x, x ∈ range j ∨ ∃ i, x ∈ D i) →
    (∀ (n m : ℕ) (h : s.1 + n = m) (x : H M (TopCat.of E) n),
      pull M (TopCat.ofHom j) n x = 0 → mul (pull 𝕜 ρ s.1 s.2) h x = 0) ∧
    ∀ (n m : ℕ) (h : s.1 + n = m) (y : H M (TopCat.of F) n), ∃ x : H M (TopCat.of E) m,
      pull M (TopCat.ofHom j) m x = mul (pull 𝕜 (TopCat.ofHom j ≫ ρ) s.1 s.2) h y := by
  obtain ⟨s, hs', h⟩ := exists_kernel_and_extension hS ρ D hD hs
  refine ⟨s, hs', fun F _ j hj hE ↦ ?_⟩
  obtain ⟨h1, h2⟩ := h (range j) hj.isOpen_range hE
  let e : F ≃ₜ range j := hj.isEmbedding.toHomeomorph
  let a : TopCat.of F ⟶ TopCat.of (range j) := TopCat.ofHom e
  let b : TopCat.of (range j) ⟶ TopCat.of F := TopCat.ofHom e.symm
  let i : TopCat.of (range j) ⟶ TopCat.of E := TopCat.ofHom (ContinuousMap.subtypeVal (range j))
  have hai : a ≫ i = TopCat.ofHom j := rfl
  have hbj : b ≫ TopCat.ofHom j = i :=
    TopCat.ext fun z ↦ congrArg Subtype.val (e.apply_symm_apply z)
  have hab : a ≫ b = 𝟙 _ := TopCat.ext fun z ↦ e.symm_apply_apply z
  refine ⟨fun n m h x hx ↦ h1 n m h x ?_, fun n m h y ↦ ?_⟩
  · change pull M i n x = 0
    rw [← hbj, ← pull_pull, hx, map_zero]
  · obtain ⟨x, hx⟩ := h2 n m h (pull M b n y)
    refine ⟨x, ?_⟩
    have h3 := congrArg (pull M a m) hx
    change pull M a m (pull M i m x) = pull M a m (mul (pull 𝕜 (i ≫ ρ) s.1 s.2) h _) at h3
    rw [pull_pull, hai, pull_mul, pull_pull, pull_pull, hab, pull_id, ← Category.assoc, hai] at h3
    exact h3

end TopComb.ClassLocalization
