module

public import TauCeti.AlgebraicTopology.Cohomology.ProdThomPair.Isomorphism
public import TopComb.ClassifyingSpaces.Circle.CohomologyRing
public import TopComb.FramedManifolds.PairMaps

@[expose] public section

/-!
# The transfer of a framed embedding

Let `M` be a compact space, `F` a real vector space of finite dimension `r` and `e : M × F → X` an
open embedding into a Hausdorff space, so that `e(M × 0)` is a subspace with a trivialized normal
bundle. Let `u ∈ Hʳ(F, F ∖ 0; k)`. For a subset `Q` of `X` with `e(M × 0) ⊆ Q` the **transfer**

`Hᵖ(M; k) → Hᵖ⁺ʳ(M × F, M × (F ∖ 0); k) ≅ Hᵖ⁺ʳ(X, X ∖ e(M × 0); k) → Hᵖ⁺ʳ(X, X ∖ Q; k)`,

`TopComb.FramedManifolds.transfer`, is the product with `u` followed by the inverse of the excision
isomorphism and the restriction.

* `TopComb.FramedManifolds.sum_transfer_eq`: a class of `(X, X ∖ K)`, `K = ⋃ⱼ eⱼ(M × 0)`, that
  restricts to `xⱼ × u` along finitely many disjoint framed embeddings `eⱼ` restricts to the sum of
  the transfers of the `xⱼ` on `(X, X ∖ Q)`;
* `TopComb.FramedManifolds.transfer_comp_eq`: the transfer does not change if `e` is moved by a
  map that is homotopic to the identity through maps that keep the complement of `Q` away from
  the submanifold;
* `TopComb.FramedManifolds.surjective_transfer`: if `X` is a normed space of dimension at least
  two, `Q` a ball and `u` a generator, the transfer is surjective.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits Set Topology Module TauCeti

namespace TopComb.FramedManifolds

/-- The singular cohomology group `Hⁿ(X; k)` of a space `X`. -/
abbrev AbsH (k : Type) [CommRing k] (X : Type) [TopologicalSpace X] (n : ℕ) : Type :=
  CohomologyGroup k (TopCat.of X) n

/-- The homomorphism `Hⁿ(Y; k) → Hⁿ(X; k)` of a map `f : X → Y`. -/
abbrev absPull {k : Type} [CommRing k] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) : AbsH k Y n →ₗ[k] AbsH k X n :=
  cohomologyMap (TopCat.ofHom f) n

section Products

variable {k : Type} [CommRing k] {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace W] {A : Set X} {B : Set Y}

theorem absPull_absPull (f : C(X, Y)) (g : C(Y, W)) (n : ℕ) (a : AbsH k W n) :
    absPull f n (absPull g n a) = absPull (g.comp f) n a :=
  (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp (R := ModuleCat.of k k)
    (k := k) (M := ModuleCat.of k k) (TopCat.ofHom f) (TopCat.ofHom g) n) a).symm

theorem absPull_eq_of_homotopy {f g : C(X, Y)} (H : f.Homotopy g) (n : ℕ) :
    absPull (k := k) f n = absPull g n :=
  congrArg ModuleCat.Hom.hom (TopCat.Homotopy.congr_singularCohomologyMap (f := TopCat.ofHom f)
    (g := TopCat.ofHom g) H (ModuleCat.of k k) k (ModuleCat.of k k) n)

/-- The product `(u, x) ↦ g^*x ⌣ u` of a class `x ∈ Hᵖ(Y; k)`, pulled back along `g : X → Y`, and a
class `u ∈ H^q(X, A; k)`, `p + q = n`. -/
def cupPull (A : Set X) (g : C(X, Y)) {p q n : ℕ} (h : p + q = n) :
    PairH k X A q →ₗ[k] AbsH k Y p →ₗ[k] PairH k X A n :=
  TopPair.pullbackCup (ModuleCat.of k k) (TopPair.ofSubset (X := TopCat.of X) A)
    (TopCat.ofHom g) q p n h

/-- The product is natural in the pair. -/
theorem pairPull_cupPull (f : C(X, Y)) (hf : MapsTo f A B) (g : C(Y, W)) {p q n : ℕ}
    (h : p + q = n) (u : PairH k Y B q) (x : AbsH k W p) :
    pairPull f hf n (cupPull B g h u x) = cupPull A (g.comp f) h (pairPull f hf q u) x := by
  have h₁ := TopPair.pullbackCup_naturality (M := ModuleCat.of k k)
    (P := TopPair.ofSubset (X := TopCat.of X) A) (P' := TopPair.ofSubset (X := TopCat.of Y) B)
    (TopPair.ofSubsetMap (TopCat.ofHom f) hf) (Z := TopCat.of W) (Z' := TopCat.of W)
    (TopCat.ofHom (g.comp f)) (TopCat.ofHom g) (𝟙 (TopCat.of W))
    (by rw [TopPair.ofSubsetMap_fst]; rfl) h u x
  have h₂ : TopCat.singularCohomologyMap (𝟙 (TopCat.of W)) p x = x :=
    ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_id (R := ModuleCat.of k k)
      (k := k) (M := ModuleCat.of k k) (TopCat.of W) p) x
  exact h₁.symm.trans (congrArg _ h₂)

/-- The product is natural in the absolute class. -/
theorem cupPull_comp (f : C(X, Y)) (g : C(Y, W)) {p q n : ℕ} (h : p + q = n) (u : PairH k X A q)
    (x : AbsH k W p) : cupPull A (g.comp f) h u x = cupPull A f h u (absPull g p x) := by
  have h₁ := TopPair.pullbackCup_naturality (M := ModuleCat.of k k)
    (P := TopPair.ofSubset (X := TopCat.of X) A) (P' := TopPair.ofSubset (X := TopCat.of X) A)
    (𝟙 _) (Z := TopCat.of Y) (Z' := TopCat.of W)
    (TopCat.ofHom f) (TopCat.ofHom (g.comp f)) (TopCat.ofHom g) rfl h u x
  have h₂ (m : ℕ) (z : PairH k X A m) : TopPair.singularCohomologyMap (𝟙 _) m z = z :=
    ConcreteCategory.congr_hom (TopPair.singularCohomologyMap_id (R := ModuleCat.of k k)
      (k := k) (M := ModuleCat.of k k) _ m) z
  exact (h₂ _ _).symm.trans (h₁.symm.trans
    (congrArg (fun v => cupPull A f h v (absPull g p x)) (h₂ _ u)))

end Products

section Transfer

variable {k : Type} [CommRing k] {X M F : Type} [TopologicalSpace X] [TopologicalSpace M]
  [NormedAddCommGroup F] {r p n : ℕ}

/-- **The product with a class of the fibre**: `x ↦ x × u ∈ Hᵖ⁺ʳ(M × F, M × (F ∖ 0); k)` for
`u ∈ Hʳ(F, F ∖ 0; k)`. -/
def crossClass (M : Type) [TopologicalSpace M] (u : PairH k F {0}ᶜ r) (h : p + r = n) :
    AbsH k M p →ₗ[k] PairH k (M × F) {z | z.2 ≠ 0} n :=
  cupPull {z : M × F | z.2 ≠ 0} (ContinuousMap.fst : C(M × F, M)) h
    (pairPull (ContinuousMap.snd : C(M × F, F)) (fun _ hz => hz) r u)

/-- **Framed embeddings**: open embeddings `M × F → X` whose zero section `M × 0` has a closed image
in `X`. -/
structure FramedEmbedding (M F X : Type) [TopologicalSpace X] [TopologicalSpace M]
    [NormedAddCommGroup F] where
  /-- The map `M × F → X`. -/
  toMap : C(M × F, X)
  isOpenEmbedding : IsOpenEmbedding toMap
  isClosed_core : IsClosed (range fun m => toMap (m, 0))

namespace FramedEmbedding

variable (e : FramedEmbedding M F X)

/-- The image of the zero section. -/
def core : Set X := range fun m => e.toMap (m, 0)

theorem mem_core_iff (z : M × F) : e.toMap z ∈ e.core ↔ z.2 = 0 := by
  constructor
  · rintro ⟨m, hm⟩
    exact (congrArg Prod.snd (e.isOpenEmbedding.injective hm)).symm
  · intro h
    exact ⟨z.1, congrArg e.toMap (Prod.ext rfl h.symm)⟩

theorem mapsTo_compl_core : MapsTo e.toMap {z | z.2 ≠ 0} e.coreᶜ :=
  fun z hz h => hz ((e.mem_core_iff z).1 h)

theorem bijective_pairPull (n : ℕ) :
    Function.Bijective (pairPull (k := k) e.toMap e.mapsTo_compl_core n) :=
  bijective_pairPull_of_isOpenEmbedding e.isOpenEmbedding e.isClosed_core
    (range_subset_iff.2 fun m => ⟨(m, 0), rfl⟩) _ (fun z hz h => hz ((e.mem_core_iff z).2 h)) n

/-- The class on `(X, X ∖ e(M × 0))` that is `x × u` along `e`. -/
def pushClass (u : PairH k F {0}ᶜ r) (h : p + r = n) : AbsH k M p →ₗ[k] PairH k X e.coreᶜ n :=
  (LinearEquiv.ofBijective _ (e.bijective_pairPull n)).symm.toLinearMap ∘ₗ crossClass M u h

theorem pairPull_pushClass (u : PairH k F {0}ᶜ r) (h : p + r = n) (x : AbsH k M p) :
    pairPull e.toMap e.mapsTo_compl_core n (e.pushClass u h x) = crossClass M u h x :=
  (LinearEquiv.ofBijective _ (e.bijective_pairPull n)).apply_symm_apply _

/-- **The transfer** `Hᵖ(M; k) → Hᵖ⁺ʳ(X, X ∖ Q; k)` of a framed embedding `e` whose zero section
lies in `Q`. -/
def transfer (u : PairH k F {0}ᶜ r) (h : p + r = n) {Q : Set X} (hQ : e.core ⊆ Q) :
    AbsH k M p →ₗ[k] PairH k X Qᶜ n :=
  pairPull (ContinuousMap.id X) (mapsTo_id_compl hQ) n ∘ₗ e.pushClass u h

/-- The transfer of `x` is the restriction of every class that is `x × u` along `e`. -/
theorem transfer_eq_of_pairPull_eq (u : PairH k F {0}ᶜ r) (h : p + r = n) {Q : Set X}
    (hQ : e.core ⊆ Q) {x : AbsH k M p} {a : PairH k X e.coreᶜ n}
    (ha : pairPull e.toMap e.mapsTo_compl_core n a = crossClass M u h x) :
    e.transfer u h hQ x = pairPull (ContinuousMap.id X) (mapsTo_id_compl hQ) n a :=
  congrArg _ ((e.bijective_pairPull n).1 ((e.pairPull_pushClass u h x).trans ha.symm))

/-- **Moving a framed embedding**: let `T : X → X` be a map and `e' = T ∘ e`. If `T` is homotopic to
the identity by a homotopy that keeps `X ∖ Q` away from `e'(M × 0)`, then `e` and `e'` have the same
transfer to `(X, X ∖ Q)`. -/
theorem transfer_comp_eq (e' : FramedEmbedding M F X) (T : C(X, X))
    (hT : ∀ z, e'.toMap z = T (e.toMap z))
    (hT' : ∀ x, T x ∈ e'.core → x ∈ e.core) (H : (ContinuousMap.id X).Homotopy T)
    (u : PairH k F {0}ᶜ r) (h : p + r = n) {Q : Set X} (hQ : e.core ⊆ Q) (hQ' : e'.core ⊆ Q)
    (hH : ∀ t, ∀ x ∉ Q, H (t, x) ∉ e'.core) (x : AbsH k M p) :
    e'.transfer u h hQ' x = e.transfer u h hQ x := by
  have hT₁ : MapsTo T e.coreᶜ e'.coreᶜ := fun x hx hx' => hx (hT' x hx')
  have h₁ : pairPull e.toMap e.mapsTo_compl_core n (pairPull T hT₁ n (e'.pushClass u h x)) =
      crossClass M u h x := by
    rw [pairPull_pairPull, ← e'.pairPull_pushClass u h x]
    exact DFunLike.congr_fun (pairPull_congr
      (show T.comp e.toMap = e'.toMap from ContinuousMap.ext fun z => (hT z).symm) _ _ n)
      (e'.pushClass u h x)
  rw [e.transfer_eq_of_pairPull_eq u h hQ h₁, pairPull_pairPull]
  exact DFunLike.congr_fun (pairPull_eq_of_homotopy
    (mapsTo_id_compl hQ') (hT₁.comp (mapsTo_id_compl hQ)) H (fun t x hx => hH t x hx) n)
    (e'.pushClass u h x)

end FramedEmbedding

variable {ι : Type} [Fintype ι]

/-- **Additivity of the transfer**: let `e j` be finitely many framed embeddings with disjoint
images and let `K` be the union of the images of their zero sections. A class of `(X, X ∖ K)` that
is `x j × u` along `e j` for all `j` restricts to the sum of the transfers of the `x j`. -/
theorem sum_transfer_eq (e : ι → FramedEmbedding M F X)
    (hd : ∀ i j z w, (e i).toMap z = (e j).toMap w → i = j) (u : PairH k F {0}ᶜ r) (h : p + r = n)
    {Q K : Set X} (hK : K = ⋃ j, (e j).core) (hKQ : K ⊆ Q) (hQ : ∀ j, (e j).core ⊆ Q)
    (x : ι → AbsH k M p) (a : PairH k X Kᶜ n)
    (hm : ∀ j, MapsTo (e j).toMap {z | z.2 ≠ 0} Kᶜ)
    (ha : ∀ j, pairPull (e j).toMap (hm j) n a = crossClass M u h (x j)) :
    pairPull (ContinuousMap.id X) (mapsTo_id_compl hKQ) n a =
      ∑ j, (e j).transfer u h (hQ j) (x j) := by
  classical
  have hjK (j) : (e j).core ⊆ K := hK ▸ subset_iUnion (fun j => (e j).core) j
  have key : a = ∑ j, pairPull (ContinuousMap.id X) (mapsTo_id_compl (hjK j)) n
      ((e j).pushClass u h (x j)) := by
    refine pairPull_family_ext (fun j => (e j).isOpenEmbedding) hd
      (hK ▸ isClosed_iUnion_of_finite fun j => (e j).isClosed_core) ?_ hm ?_ n fun i => ?_
    · intro y hy
      rw [hK] at hy
      obtain ⟨j, m, hm⟩ := mem_iUnion.1 hy
      exact ⟨j, (m, 0), hm⟩
    · intro j z hz h0
      exact hz (hjK j (((e j).mem_core_iff z).2 h0))
    · rw [ha, map_sum, Finset.sum_eq_single i]
      · rw [pairPull_pairPull]
        exact ((e i).pairPull_pushClass u h (x i)).symm
      · intro j _ hji
        rw [pairPull_pairPull, pairPull_eq_zero, LinearMap.zero_apply]
        rintro z ⟨m, hz⟩
        exact hji (hd j i _ _ hz)
      · exact fun hi => absurd (Finset.mem_univ i) hi
  conv_lhs => rw [key]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pairPull_pairPull]
  rfl

section Surjective

variable [NormedSpace ℝ F]

/-- **The Thom isomorphism** `x ↦ x × u` for a generator `u` of `Hʳ(F, F ∖ 0; k)`, `r = dim F ≥ 2`.
-/
theorem bijective_crossClass (hF : 2 ≤ finrank ℝ F) {u : PairH k F {0}ᶜ (finrank ℝ F)}
    (hu : Submodule.span k {u} = ⊤) (h : p + finrank ℝ F = n) :
    Function.Bijective (crossClass M u h) := by
  have h₀ : prodThomPairProj M F = TopCat.ofHom (ContinuousMap.fst : C(M × F, M)) :=
    TopCat.hom_ext (ContinuousMap.ext fun z => prodThomPairProj_apply F z)
  have key := bijective_pullbackCup_prodThomPair (K := k) (B := M) (F := F) (ModuleCat.of k k) hF
    (pairPull (ContinuousMap.snd : C(M × F, F)) (fun _ hz => hz) _ u) (fun b => ?_) h
  · rw [h₀] at key
    exact key
  have h₁ : TopPair.singularCohomologyMap (prodThomPairFiberMap F b) (finrank ℝ F)
      (pairPull (ContinuousMap.snd : C(M × F, F)) (A := {z | z.2 ≠ 0}) (fun _ hz => hz) _
        u) = u := by
    have h₂ := pairPull_pairPull (A := ({0}ᶜ : Set F)) (B := {z : M × F | z.2 ≠ 0}) (C := {0}ᶜ)
      (⟨fun x => (b, x), by fun_prop⟩ : C(F, M × F)) (fun _ hx => hx)
      (ContinuousMap.snd : C(M × F, F)) (fun _ hz => hz) _ u
    have h₃ : prodThomPairFiberMap F b = TopPair.ofSubsetMap
        (TopCat.ofHom (⟨fun x => (b, x), by fun_prop⟩ : C(F, M × F))) (fun _ hx => hx) := by
      refine TopPair.hom_ext_of_fst _ (Eq.trans ?_ (TopPair.ofSubsetMap_fst _ _).symm)
      exact TopCat.hom_ext (ContinuousMap.ext fun x => prodThomPairFiberMap_fst_apply F b x)
    rw [h₃]
    exact h₂.trans (pairPull_id (fun _ hx => hx) _ u)
  rw [h₁]
  exact hu

/-- **Surjectivity of the transfer** to `(E, E ∖ Q)`, where `Q` is a bounded subset of a normed
space `E` that is star-convex with respect to a point of `e(M × 0)`. -/
theorem FramedEmbedding.surjective_transfer {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : FramedEmbedding M F E) (hF : 2 ≤ finrank ℝ F) {u : PairH k F {0}ᶜ (finrank ℝ F)}
    (hu : Submodule.span k {u} = ⊤) (h : p + finrank ℝ F = n) {Q : Set E} (hQ : e.core ⊆ Q)
    {y : E} (hy : y ∈ e.core) (hQs : StarConvex ℝ y Q) (hQb : Bornology.IsBounded Q) :
    Function.Surjective (e.transfer (p := p) u h hQ) := by
  have h₁ : Function.Surjective
      (pairPull (k := k) (ContinuousMap.id E) (mapsTo_id_compl hQ) n) := by
    intro a
    obtain ⟨b, hb⟩ := (bijective_pairPull_starConvex (k := k) hQs (hQ hy) hQb
      (mapsTo_id_compl (singleton_subset_iff.2 (hQ hy))) n).2 a
    exact ⟨pairPull (ContinuousMap.id E) (mapsTo_id_compl (singleton_subset_iff.2 hy)) n b,
      (pairPull_pairPull _ _ _ _ n b).trans hb⟩
  intro a
  obtain ⟨b, rfl⟩ := h₁ a
  obtain ⟨x, hx⟩ := (bijective_crossClass hF hu h).2 (pairPull e.toMap e.mapsTo_compl_core n b)
  exact ⟨x, e.transfer_eq_of_pairPull_eq u h hQ hx.symm⟩

end Surjective

end Transfer

end TopComb.FramedManifolds
