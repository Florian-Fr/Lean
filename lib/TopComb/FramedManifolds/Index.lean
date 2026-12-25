module

public import TopComb.FramedManifolds.Signature
public import TopComb.FramedManifolds.Transfer

@[expose] public section

/-!
# The index of a space and of a pair of spaces

Let `μ` be a linear functional on `H²ᵐ(X; ℝ)`. The **index** of `X` with respect to `μ` is the index
of the quadratic form `a ↦ μ(a ⌣ a)` on `Hᵐ(X; ℝ)`, `TopComb.FramedManifolds.cupIndex`. For a closed
oriented manifold of dimension `2m`, `m` even, and the evaluation `μ` on the fundamental class this
is the index of the manifold. For a subspace `A` of `X` and a functional `μ` on `H²ᵐ(X, A; ℝ)` the
index of the pair is the index of the form `a ↦ μ(j^*a ⌣ a)` on `Hᵐ(X, A; ℝ)`, where
`j^* : Hᵐ(X, A; ℝ) → Hᵐ(X; ℝ)`, `TopComb.FramedManifolds.pairIndex`. For a compact oriented manifold
with boundary `A` and the evaluation `μ` on the fundamental class this is the index of the manifold.

* `TopComb.FramedManifolds.pairIndex_comp_pairPull`: invariance under maps of pairs that induce an
  isomorphism in the middle degree;
* `TopComb.FramedManifolds.cupIndex_eq_add`: **additivity**. Let `U`, `V` be open with `U ∪ V = X`.
  If `Hᵐ(X, U) ⊕ Hᵐ(X, V) → Hᵐ(X)` is bijective, then the index of `X` is the sum of the indices of
  `(X, U)` and `(X, V)`;
* `TopComb.FramedManifolds.bijective_toAbs_coprod`: this holds if `U ∩ V` has no cohomology in the
  degrees `m - 1` and `m`, for example if `U ∩ V` has the homotopy type of a homology sphere of
  dimension `2m - 1`, `m ≥ 2`, or if it is empty.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits Set Topology Module TauCeti

namespace TopComb.FramedManifolds

section Classes

variable {k : Type} [CommRing k] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Set X} {B : Set Y} {p q n : ℕ}

/-- The homomorphism `Hⁿ(X, A; k) → Hⁿ(X; k)`. -/
def toAbs (A : Set X) (n : ℕ) : PairH k X A n →ₗ[k] AbsH k X n :=
  ((TopPair.ofSubset (X := TopCat.of X) A).singularCohomologyπ (ModuleCat.of k k) k
    (ModuleCat.of k k) n).hom

theorem toAbs_pairPull (f : C(X, Y)) (hf : MapsTo f A B) (n : ℕ) (a : PairH k Y B n) :
    toAbs A n (pairPull f hf n a) = absPull f n (toAbs B n a) :=
  TopPair.singularCohomologyπ_singularCohomologyMap_ofSubsetMap (TopCat.ofHom f) hf n a

theorem absPull_id (n : ℕ) (x : AbsH k X n) : absPull (ContinuousMap.id X) n x = x :=
  ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_id (R := ModuleCat.of k k)
    (k := k) (M := ModuleCat.of k k) (TopCat.of X) n) x

/-- Homeomorphisms induce isomorphisms. -/
theorem bijective_absPull_homeomorph (e : X ≃ₜ Y) (n : ℕ) :
    Function.Bijective (absPull (k := k) (e : C(X, Y)) n) := by
  refine Function.bijective_iff_has_inverse.2
    ⟨absPull (e.symm : C(Y, X)) n, fun y => ?_, fun x => ?_⟩
  · have h : (e : C(X, Y)).comp (e.symm : C(Y, X)) = ContinuousMap.id Y :=
      ContinuousMap.ext e.apply_symm_apply
    rw [absPull_absPull, h, absPull_id]
  · have h : (e.symm : C(Y, X)).comp (e : C(X, Y)) = ContinuousMap.id X :=
      ContinuousMap.ext e.symm_apply_apply
    rw [absPull_absPull, h, absPull_id]

/-- **Exactness** of `Hⁿ(X, A; k) → Hⁿ(X; k) → Hⁿ(A; k)`. -/
theorem absPull_val_eq_zero_iff (A : Set X) (n : ℕ) (x : AbsH k X n) :
    absPull (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)) n x = 0 ↔
      ∃ a : PairH k X A n, toAbs A n a = x := by
  constructor
  · exact (ShortComplex.moduleCat_exact_iff _).1
      ((TopPair.ofSubset (X := TopCat.of X) A).singularCohomology_exact_space (ModuleCat.of k k) k
        (ModuleCat.of k k) n) x
  · rintro ⟨a, rfl⟩
    exact ConcreteCategory.congr_hom
      ((TopPair.ofSubset (X := TopCat.of X) A).singularCohomologyπ_comp_singularCohomologyMap
        (ModuleCat.of k k) k (ModuleCat.of k k) n) a

/-- If `Hⁱ(A; k) = 0` for `i = n - 1`, then `Hⁿ(X, A; k) → Hⁿ(X; k)` is injective. -/
theorem injective_toAbs (A : Set X) {i n : ℕ} (hi : i + 1 = n) [Subsingleton (AbsH k A i)] :
    Function.Injective (toAbs (k := k) A n) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff _).1
    ((TopPair.ofSubset (X := TopCat.of X) A).singularCohomology_exact_relative (ModuleCat.of k k) k
      (ModuleCat.of k k) i n hi) a ha
  rw [← hb]
  have hb0 : b = 0 := Subsingleton.elim (α := AbsH k A i) _ _
  rw [hb0]
  exact map_zero _

theorem bijective_toAbs_empty (n : ℕ) : Function.Bijective (toAbs (k := k) (∅ : Set X) n) := by
  have : IsEmpty (TopPair.ofSubset (X := TopCat.of X) (∅ : Set X)).snd :=
    inferInstanceAs (IsEmpty (∅ : Set X))
  exact (ConcreteCategory.isIso_iff_bijective
    ((TopPair.ofSubset (X := TopCat.of X) (∅ : Set X)).singularCohomologyπ (ModuleCat.of k k) k
      (ModuleCat.of k k) n)).1 inferInstance

/-- The product `(a, b) ↦ j^*a ⌣ b` of the classes of a pair, `j^* : Hᵖ(X, A; k) → Hᵖ(X; k)`. -/
def pairCup (A : Set X) (h : p + q = n) :
    PairH k X A p →ₗ[k] PairH k X A q →ₗ[k] PairH k X A n :=
  (cupPull A (ContinuousMap.id X) h).flip ∘ₗ toAbs A p

theorem toAbs_pairCup (h : p + q = n) (a : PairH k X A p) (b : PairH k X A q) :
    toAbs A n (pairCup A h a b) = cohomologyCup h (toAbs A p a) (toAbs A q b) := by
  have h₀ : absPull (ContinuousMap.id X) p (toAbs A p a) = toAbs A p a := absPull_id p _
  have h₁ := TopPair.pullbackCup_apply (M := ModuleCat.of k k)
    (TopPair.ofSubset (X := TopCat.of X) A) (TopCat.ofHom (ContinuousMap.id X)) h b (toAbs A p a)
  have h₂ := TopPair.singularCohomologyπ_singularCup k (TopPair.ofSubset (X := TopCat.of X) A)
    (λ_ (𝟙_ (ModuleCat.{0} k))).inv (ρ_ (𝟙_ (ModuleCat.{0} k))).hom p q n h
    (absPull (ContinuousMap.id X) p (toAbs A p a)) b
  refine (congrArg (toAbs A n) h₁).trans (h₂.trans ?_)
  rw [h₀, ← unitors_equal]
  rfl

theorem pairPull_pairCup (f : C(X, Y)) (hf : MapsTo f A B) (h : p + q = n) (a : PairH k Y B p)
    (b : PairH k Y B q) :
    pairPull f hf n (pairCup B h a b) = pairCup A h (pairPull f hf p a) (pairPull f hf q b) := by
  have h₁ : pairPull f hf n (cupPull B (ContinuousMap.id Y) h b (toAbs B p a)) =
      cupPull A f h (pairPull f hf q b) (toAbs B p a) := pairPull_cupPull f hf _ h b _
  have h₂ : cupPull A f h (pairPull f hf q b) (toAbs B p a) =
      cupPull A (ContinuousMap.id X) h (pairPull f hf q b) (absPull f p (toAbs B p a)) :=
    cupPull_comp (ContinuousMap.id X) f h _ _
  rw [← toAbs_pairPull f hf] at h₂
  exact h₁.trans h₂

/-- **Vanishing of products**: if `U` and `V` are open with `U ∪ V = X`, then the product of a class
of `(X, U)` and a class of `(X, V)` is zero in the cohomology of `X`. -/
theorem cohomologyCup_toAbs_eq_zero {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = univ) (h : p + q = n) (a : PairH k X U p) (b : PairH k X V q) :
    cohomologyCup h (toAbs U p a) (toAbs V q b) = 0 := by
  have h₁ := TopCat.singularCohomologyπ_singularRelativeCup (X := TopCat.of X) k
    (λ_ (𝟙_ (ModuleCat.{0} k))).inv (λ_ (𝟙_ (ModuleCat.{0} k))).hom U V
    (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val) p q n h a b
  refine Eq.trans h₁.symm ?_
  have : Subsingleton (PairH k X (U ∪ V) n) := hUV ▸ subsingleton_pairH_univ n
  exact (congrArg (toAbs (U ∪ V) n) (Subsingleton.elim (α := PairH k X (U ∪ V) n) _ 0)).trans
    (map_zero _)

/-- **Splitting of the cohomology.** Let `U`, `V` be open with `U ∪ V = X` and let
`Hⁱ(U ∩ V; k) = Hⁿ(U ∩ V; k) = 0` for `i = n - 1`. Then `Hⁿ(X, U; k) ⊕ Hⁿ(X, V; k) → Hⁿ(X; k)` is
bijective. -/
theorem bijective_toAbs_coprod {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    {i n : ℕ} (hi : i + 1 = n) (h₁ : Subsingleton (AbsH k (U ∩ V : Set X) i))
    (h₂ : Subsingleton (AbsH k (U ∩ V : Set X) n)) :
    Function.Bijective ((toAbs (k := k) U n).coprod (toAbs V n)) := by
  -- The restriction `Hⁿ(X, U) → Hⁿ(V)` is bijective, by excision.
  have key (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
      (h₁ : Subsingleton (AbsH k (U ∩ V : Set X) i))
      (h₂ : Subsingleton (AbsH k (U ∩ V : Set X) n)) :
      Function.Bijective (absPull (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X)) n ∘ₗ
        toAbs (k := k) U n) := by
    obtain ⟨K, rfl⟩ : ∃ K, U = Kᶜ := ⟨Uᶜ, (compl_compl U).symm⟩
    let ι : C(V, X) := ⟨Subtype.val, continuous_subtype_val⟩
    let A : Set V := Subtype.val ⁻¹' Kᶜ
    have hA : MapsTo ι A Kᶜ := fun x hx => hx
    let e : A ≃ₜ (Kᶜ ∩ V : Set X) :=
      { toFun x := ⟨x.1.1, x.2, x.1.2⟩
        invFun x := ⟨⟨x.1, x.2.2⟩, x.2.1⟩
        left_inv _ := rfl
        right_inv _ := rfl }
    have hs (j : ℕ) (hj : Subsingleton (AbsH k (Kᶜ ∩ V : Set X) j)) : Subsingleton (AbsH k A j) :=
      (bijective_absPull_homeomorph (k := k) e j).2.subsingleton
    have hs₁ := hs i h₁
    have hs₂ := hs n h₂
    have b₁ : Function.Bijective (toAbs (k := k) A n) :=
      ⟨injective_toAbs A hi, fun x => (absPull_val_eq_zero_iff A n x).1 (Subsingleton.elim _ _)⟩
    have b₂ : Function.Bijective (pairPull (k := k) ι hA n) :=
      bijective_pairPull_of_isOpenEmbedding hV.isOpenEmbedding_subtypeVal
        (isOpen_compl_iff.1 hU) (fun x hx => ⟨⟨x, (hUV ▸ mem_univ x : x ∈ Kᶜ ∪ V).resolve_left
          fun h => h hx⟩, rfl⟩) hA (fun x hx => hx) n
    have h : absPull ι n ∘ₗ toAbs (k := k) Kᶜ n = toAbs A n ∘ₗ pairPull ι hA n :=
      LinearMap.ext fun a => (toAbs_pairPull ι hA n a).symm
    rw [h]
    exact b₁.comp b₂
  have kU := key U V hU hV hUV h₁ h₂
  have kV := key V U hV hU ((union_comm V U).trans hUV) (inter_comm U V ▸ h₁) (inter_comm U V ▸ h₂)
  have zU (a : PairH k X U n) :
      absPull (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) n (toAbs U n a) = 0 :=
    (absPull_val_eq_zero_iff U n _).2 ⟨a, rfl⟩
  have zV (a : PairH k X V n) :
      absPull (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X)) n (toAbs V n a) = 0 :=
    (absPull_val_eq_zero_iff V n _).2 ⟨a, rfl⟩
  refine ⟨(injective_iff_map_eq_zero _).2 fun ⟨a, b⟩ h => ?_, fun x => ?_⟩
  · rw [LinearMap.coprod_apply] at h
    have ha : a = 0 := kU.1 (by
      have := congrArg (absPull (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X)) n) h
      rw [map_add, zV, add_zero, map_zero] at this
      rw [map_zero]
      exact this)
    have hb : b = 0 := kV.1 (by
      have := congrArg (absPull (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) n) h
      rw [map_add, zU, zero_add, map_zero] at this
      rw [map_zero]
      exact this)
    rw [ha, hb, Prod.mk_zero_zero]
  · obtain ⟨a, ha⟩ := kU.2 (absPull (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X)) n x)
    obtain ⟨b, hb⟩ := (absPull_val_eq_zero_iff V n (x - toAbs U n a)).1 (by
      rw [map_sub, sub_eq_zero]
      exact ha.symm)
    exact ⟨(a, b), by rw [LinearMap.coprod_apply, hb]; exact add_sub_cancel _ _⟩

end Classes

section Index

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y} {m d : ℕ}

/-- The quadratic form `a ↦ μ(a ⌣ a)` on `Hᵐ(X; ℝ)` of a functional `μ` on `H²ᵐ(X; ℝ)`. -/
def cupForm (h : m + m = d) (μ : AbsH ℝ X d →ₗ[ℝ] ℝ) : QuadraticForm ℝ (AbsH ℝ X m) :=
  LinearMap.BilinMap.toQuadraticMap ((cohomologyCup h).compr₂ μ)

@[simp]
theorem cupForm_apply (h : m + m = d) (μ : AbsH ℝ X d →ₗ[ℝ] ℝ) (a : AbsH ℝ X m) :
    cupForm h μ a = μ (cohomologyCup h a a) := rfl

/-- The quadratic form `a ↦ μ(j^*a ⌣ a)` on `Hᵐ(X, A; ℝ)` of a functional `μ` on `H²ᵐ(X, A; ℝ)`. -/
def pairForm (A : Set X) (h : m + m = d) (μ : PairH ℝ X A d →ₗ[ℝ] ℝ) :
    QuadraticForm ℝ (PairH ℝ X A m) :=
  LinearMap.BilinMap.toQuadraticMap ((pairCup A h).compr₂ μ)

@[simp]
theorem pairForm_apply (h : m + m = d) (μ : PairH ℝ X A d →ₗ[ℝ] ℝ) (a : PairH ℝ X A m) :
    pairForm A h μ a = μ (pairCup A h a a) := rfl

/-- **The index of a space** `X` with respect to a functional `μ` on `H²ᵐ(X; ℝ)`: the index of the
form `a ↦ μ(a ⌣ a)` on `Hᵐ(X; ℝ)`. -/
def cupIndex (h : m + m = d) (μ : AbsH ℝ X d →ₗ[ℝ] ℝ) : ℤ := quadIndex (cupForm h μ)

/-- **The index of a pair** `(X, A)` with respect to a functional `μ` on `H²ᵐ(X, A; ℝ)`: the index
of the form `a ↦ μ(j^*a ⌣ a)` on `Hᵐ(X, A; ℝ)`, `j^* : Hᵐ(X, A; ℝ) → Hᵐ(X; ℝ)`. -/
def pairIndex (A : Set X) (h : m + m = d) (μ : PairH ℝ X A d →ₗ[ℝ] ℝ) : ℤ :=
  quadIndex (pairForm A h μ)

/-- **Change of the orientation**: the index changes its sign. -/
theorem cupIndex_neg (h : m + m = d) (μ : AbsH ℝ X d →ₗ[ℝ] ℝ) :
    cupIndex h (-μ) = -cupIndex h μ := by
  rw [cupIndex, cupIndex, ← quadIndex_neg]
  rfl

/-- The index with respect to a positive multiple of `μ`. -/
theorem cupIndex_smul_of_pos (h : m + m = d) (μ : AbsH ℝ X d →ₗ[ℝ] ℝ) {c : ℝ} (hc : 0 < c) :
    cupIndex h (c • μ) = cupIndex h μ :=
  quadIndex_smul_of_pos (cupForm h μ) hc

/-- If the index with respect to `μ` is `0`, then so is the index with respect to `c μ`, `c ∈ ℝ`. -/
theorem cupIndex_smul_eq_zero (h : m + m = d) {μ : AbsH ℝ X d →ₗ[ℝ] ℝ} (hμ : cupIndex h μ = 0)
    (c : ℝ) : cupIndex h (c • μ) = 0 :=
  quadIndex_smul_eq_zero hμ c

/-- **Change of the orientation** of a pair: the index changes its sign. -/
theorem pairIndex_neg (h : m + m = d) (μ : PairH ℝ X A d →ₗ[ℝ] ℝ) :
    pairIndex A h (-μ) = -pairIndex A h μ := by
  rw [pairIndex, pairIndex, ← quadIndex_neg]
  rfl

/-- The index of a pair with respect to a positive multiple of `μ`. -/
theorem pairIndex_smul_of_pos (h : m + m = d) (μ : PairH ℝ X A d →ₗ[ℝ] ℝ) {c : ℝ} (hc : 0 < c) :
    pairIndex A h (c • μ) = pairIndex A h μ :=
  quadIndex_smul_of_pos (pairForm A h μ) hc

/-- **Invariance of the index**: let `f : X → Y` induce an isomorphism
`Hᵐ(Y; ℝ) ≅ Hᵐ(X; ℝ)`. The index of `Y` with respect to `μ ∘ f^*` is the index of `X` with respect
to `μ`. -/
theorem cupIndex_comp_absPull (h : m + m = d) (f : C(X, Y))
    (hf : Function.Bijective (absPull (k := ℝ) f m)) (μ : AbsH ℝ X d →ₗ[ℝ] ℝ) :
    cupIndex h (μ ∘ₗ absPull f d) = cupIndex h μ :=
  quadIndex_eq_of_linearEquiv (LinearEquiv.ofBijective _ hf) fun a =>
    congrArg μ (cohomologyMap_cup (TopCat.ofHom f) h a a).symm

/-- **Invariance of the index of a pair**: let `f : (X, A) → (Y, B)` induce an isomorphism
`Hᵐ(Y, B; ℝ) ≅ Hᵐ(X, A; ℝ)`. The index of `(Y, B)` with respect to `μ ∘ f^*` is the index of
`(X, A)` with respect to `μ`. -/
theorem pairIndex_comp_pairPull (h : m + m = d) (f : C(X, Y)) (hf : MapsTo f A B)
    (hb : Function.Bijective (pairPull (k := ℝ) f hf m)) (μ : PairH ℝ X A d →ₗ[ℝ] ℝ) :
    pairIndex B h (μ ∘ₗ pairPull f hf d) = pairIndex A h μ :=
  quadIndex_eq_of_linearEquiv (LinearEquiv.ofBijective _ hb) fun a =>
    congrArg μ (pairPull_pairCup f hf h a a).symm

/-- If `Hᵐ(X, A; ℝ) → Hᵐ(X; ℝ)` is bijective, for example if `Hᵐ⁻¹(A) = Hᵐ(A) = 0`, then the index
of `X` with respect to `μ` is the index of `(X, A)` with respect to `μ ∘ j^*`. -/
theorem pairIndex_comp_toAbs (h : m + m = d) (hb : Function.Bijective (toAbs (k := ℝ) A m))
    (μ : AbsH ℝ X d →ₗ[ℝ] ℝ) : pairIndex A h (μ ∘ₗ toAbs A d) = cupIndex h μ :=
  quadIndex_eq_of_linearEquiv (LinearEquiv.ofBijective _ hb) fun a =>
    congrArg μ (toAbs_pairCup h a a).symm

/-- **Additivity of the index.** Let `U`, `V` be open subsets of `X` with `U ∪ V = X` such that
`Hᵐ(X, U; ℝ) ⊕ Hᵐ(X, V; ℝ) → Hᵐ(X; ℝ)` is bijective. The index of `X` with respect to `μ` is the sum
of the indices of `(X, U)` and `(X, V)` with respect to the functionals induced by `μ`. -/
theorem cupIndex_eq_add {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (h : m + m = d) [FiniteDimensional ℝ (AbsH ℝ X m)]
    (hb : Function.Bijective ((toAbs (k := ℝ) U m).coprod (toAbs V m)))
    (μ : AbsH ℝ X d →ₗ[ℝ] ℝ) :
    cupIndex h μ = pairIndex U h (μ ∘ₗ toAbs U d) + pairIndex V h (μ ∘ₗ toAbs V d) := by
  let e := LinearEquiv.ofBijective _ hb
  have := e.symm.finiteDimensional
  have : FiniteDimensional ℝ (PairH ℝ X U m) := Module.Finite.of_surjective
    (LinearMap.fst ℝ (PairH ℝ X U m) (PairH ℝ X V m)) LinearMap.fst_surjective
  have : FiniteDimensional ℝ (PairH ℝ X V m) := Module.Finite.of_surjective
    (LinearMap.snd ℝ (PairH ℝ X U m) (PairH ℝ X V m)) LinearMap.snd_surjective
  rw [pairIndex, pairIndex, ← quadIndex_prod]
  refine (quadIndex_eq_of_linearEquiv e fun ⟨a, b⟩ => ?_).symm
  have h₁ := cohomologyCup_toAbs_eq_zero hU hV hUV h a b
  have h₂ := cohomologyCup_toAbs_eq_zero hV hU ((union_comm V U).trans hUV) h b a
  change μ (cohomologyCup h (toAbs U m a + toAbs V m b) (toAbs U m a + toAbs V m b)) =
    μ (toAbs U d (pairCup U h a a)) + μ (toAbs V d (pairCup V h b b))
  rw [toAbs_pairCup, toAbs_pairCup, map_add, LinearMap.map_add₂, LinearMap.map_add₂, h₁, h₂,
    add_zero, zero_add, map_add]

end Index

end TopComb.FramedManifolds
