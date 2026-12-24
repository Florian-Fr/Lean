module

public import CombinatorialAlgebraicTopology.Chapter3.Section1
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import TauCeti.AlgebraicTopology.SimplicialComplex.InducedChainMap

/-!
# Chapter 3, Section 2: Simplicial homology groups

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 3.2, pp. 39–44: Lemma 3.5 to
Definition 3.14, and Remark 3.16. Example 3.15 is in `Chapter3.Section2Examples`.

A trisp is given by gluing data `S`. The module of `n`-chains with coefficients in a commutative
ring `k` is the free module `S.Simplex n →₀ k`, and `S.boundary k n` is the boundary map from the
`(n + 1)`-chains to the `n`-chains. There are no chains in degree `-1`, and all `0`-chains are
cycles. The field `ℤ₂` can be replaced by any commutative ring of characteristic two.

For an abstract simplicial complex the oriented simplex `[v₀, …, vₙ]` is the chain
`OrderedSimplicialChain.tupleChain`.
-/

@[expose] public section

open CategoryTheory TopComb TopComb.GluingData Module TauCeti AbstractSimplicialComplex

open scoped Simplicial

universe u v w

namespace CombinatorialAlgebraicTopology

/-! ### Homology with coefficients in the field with two elements -/

section CharTwo

variable (S : GluingData.{u}) (k : Type u) [CommRing k]

/-- **Display (3.1)** (p. 39): over a ring of characteristic two, for example the field with two
elements, the boundary of a simplex of a trisp is the sum of its faces. -/
theorem display_3_1 [CharP k 2] {n : ℕ} (σ : S.Simplex (n + 1)) :
    S.boundary k n (Finsupp.single σ 1) =
      ∑ i : Fin (n + 2), Finsupp.single (face (SimplexCategory.δ i) σ) 1 := by
  rw [boundary_single]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases neg_one_pow_eq_or ℤ i.val with h | h <;> rw [h]
  · exact one_smul _ _
  · rw [neg_one_smul, ← Finsupp.single_neg, CharTwo.neg_eq]

/-- **Display (3.2)** (p. 40): the same formula for an abstract simplicial complex whose simplices
are ordered by an order of the vertices: the summands are the simplices that are obtained by
removing one vertex. -/
theorem display_3_2 [CharP k 2] {V : Type u} [LinearOrder V] (K : AbstractSimplicialComplex V)
    {n : ℕ} (σ : (orderedGluing K).Simplex (n + 1)) :
    ∃ τ : Fin (n + 2) → (orderedGluing K).Simplex n,
      (∀ i, orderedVertices (τ i) = (orderedVertices σ).erase (orderedVertex σ i)) ∧
      (orderedGluing K).boundary k n (Finsupp.single σ 1) = ∑ i, Finsupp.single (τ i) 1 :=
  ⟨fun i => face (SimplexCategory.δ i) σ, orderedVertices_face K σ, display_3_1 _ k σ⟩

/-- **Lemma 3.5** (p. 40): the composition of two boundary maps of a trisp is zero. The proof
covers all coefficients; the statement of the book is the case of the field with two elements. -/
theorem lemma_3_5 (n : ℕ) : S.boundary k n ∘ₗ S.boundary k (n + 1) = 0 := S.boundary_comp k n

/-- **Corollary 3.6** (p. 40): every boundary is a cycle. The cycles in degree `0` are all chains,
and in positive degrees they are the kernel of the boundary map. -/
theorem corollary_3_6 :
    S.chainCycles k 0 = ⊤ ∧ (∀ n, S.chainCycles k (n + 1) = LinearMap.ker (S.boundary k n)) ∧
      (∀ n, S.chainBoundaries k n = LinearMap.range (S.boundary k n)) ∧
      ∀ n, S.chainBoundaries k n ≤ S.chainCycles k n :=
  ⟨rfl, fun _ => rfl, fun _ => rfl, S.chainBoundaries_le_chainCycles k⟩

/-- **Definition 3.7** (p. 40): the homology of a trisp with coefficients in a ring of
characteristic two, for example the field with two elements, is the quotient of the cycles by the
boundaries: every homology class is the class of a cycle, and the class of a cycle vanishes if and
only if the cycle is a boundary. -/
theorem definition_3_7 [CharP k 2] (n : ℕ) :
    Function.Surjective (S.chainClass k n) ∧
      ∀ z, S.chainClass k n z = 0 ↔ (z : S.Simplex n →₀ k) ∈ S.chainBoundaries k n :=
  ⟨S.chainClass_surjective k n, S.chainClass_eq_zero_iff k⟩

/-- **Remark 3.8** (p. 40): the homology with coefficients in a field of characteristic two is a
vector space, and the class of a cycle depends linearly on the cycle. In particular it has a basis,
and every element `x` satisfies `x + x = 0`. -/
theorem remark_3_8 (F : Type u) [Field F] [CharP F 2] (n : ℕ) :
    (∀ (a : F) (y z : S.chainCycles F n), S.chainClass F n (a • y + z) =
      a • S.chainClass F n y + S.chainClass F n z) ∧
    (∃ ι : Type u, Nonempty (Basis ι F (S.homologyModule F n))) ∧
    ∀ x : S.homologyModule F n, x + x = 0 :=
  ⟨fun a y z => by rw [map_add, map_smul], ⟨_, ⟨Basis.ofVectorSpace F _⟩⟩, fun x => by
    rw [← two_smul F x, CharTwo.two_eq_zero, zero_smul]⟩

end CharTwo

/-! ### Orientations -/

section Orientations

variable (V : Type w)

/-- Two orderings of the vertices of an `n`-simplex, given as injective maps from
`{0, …, n}` to the set of the vertices, have the same orientation if they differ by an even
permutation. -/
def orientationSetoid (n : ℕ) : Setoid (Fin (n + 1) ↪ V) where
  r v w := ∃ σ ∈ alternatingGroup (Fin (n + 1)), ⇑w = v ∘ σ
  iseqv :=
    { refl := fun _ => ⟨1, one_mem _, rfl⟩
      symm := fun {v w} ⟨σ, hσ, h⟩ => ⟨σ⁻¹, inv_mem hσ, by
        rw [h, Function.comp_assoc, ← Equiv.Perm.coe_mul, mul_inv_cancel]
        rfl⟩
      trans := fun {v w x} ⟨σ, hσ, h⟩ ⟨τ, hτ, h'⟩ => ⟨σ * τ, mul_mem hσ hτ, by
        rw [h', h]
        rfl⟩ }

/-- The oriented `n`-simplices with vertices in `V`: the classes of the orderings of the vertices
modulo even permutations. -/
abbrev OrientedSimplex (n : ℕ) := Quotient (orientationSetoid V n)

variable {V}

private theorem exists_perm_of_range_eq {n : ℕ} (v w : Fin (n + 1) ↪ V)
    (h : Set.range v = Set.range w) : ∃ σ : Equiv.Perm (Fin (n + 1)), ⇑w = v ∘ σ := by
  refine ⟨(Equiv.ofInjective w w.injective).trans ((Equiv.subtypeEquivRight fun x => by
    rw [h]).trans (Equiv.ofInjective v v.injective).symm), funext fun i => ?_⟩
  exact (congrArg Subtype.val ((Equiv.ofInjective v v.injective).apply_symm_apply
    ⟨w i, h ▸ ⟨i, rfl⟩⟩)).symm

/-- **Definition 3.9** (p. 41): the symmetric group acts transitively on the orderings of the
vertices of an `n`-simplex `s`. The orientations of `s` are the orbits of the group of even
permutations. A simplex of positive dimension has two orientations, and a vertex has one, since
every permutation of one element is even. -/
theorem definition_3_9 {n : ℕ} (s : Finset V) (hs : s.card = n + 1) :
    (∃ v : Fin (n + 1) ↪ V, Set.range v = s) ∧
    (∀ v w : Fin (n + 1) ↪ V, Set.range v = s → Set.range w = s →
      ∃ σ : Equiv.Perm (Fin (n + 1)), ⇑w = v ∘ σ) ∧
    (∀ v w : Fin (n + 1) ↪ V, (⟦v⟧ : OrientedSimplex V n) = ⟦w⟧ ↔
      ∃ σ ∈ alternatingGroup (Fin (n + 1)), ⇑w = v ∘ σ) ∧
    Nat.card {o : OrientedSimplex V n // ∃ v : Fin (n + 1) ↪ V, Set.range v = s ∧ ⟦v⟧ = o} =
      if n = 0 then 1 else 2 := by
  obtain ⟨v₀, hv₀⟩ : ∃ v : Fin (n + 1) ↪ V, Set.range v = s := by
    let e : Fin (n + 1) ≃ s := (Finset.equivFinOfCardEq hs).symm
    refine ⟨e.toEmbedding.trans (Function.Embedding.subtype _), ?_⟩
    ext x
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2, fun hx => ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  refine ⟨⟨v₀, hv₀⟩, fun v w hv hw => exists_perm_of_range_eq v w (hv.trans hw.symm),
    fun v w => Quotient.eq, ?_⟩
  split_ifs with hn
  · subst hn
    refine Nat.card_eq_one_iff_exists.2 ⟨⟨⟦v₀⟧, v₀, hv₀, rfl⟩, ?_⟩
    rintro ⟨_, v, hv, rfl⟩
    obtain ⟨σ, hσ⟩ := exists_perm_of_range_eq v₀ v (hv₀.trans hv.symm)
    rw [Subsingleton.elim (α := Equiv.Perm (Fin 1)) σ 1] at hσ
    exact Subtype.ext (congrArg (Quotient.mk _) (DFunLike.coe_injective hσ))
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    let τ : Equiv.Perm (Fin (m + 1 + 1)) := Equiv.swap 0 1
    have hτ : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap (by simp)
    let v₁ : Fin (m + 1 + 1) ↪ V := τ.toEmbedding.trans v₀
    have hv₁ : Set.range v₁ = s := by
      rw [← hv₀]
      exact τ.surjective.range_comp v₀
    refine Nat.card_eq_two_iff.2 ⟨⟨Quotient.mk _ v₀, v₀, hv₀, rfl⟩,
      ⟨Quotient.mk _ v₁, v₁, hv₁, rfl⟩, fun h => ?_, ?_⟩
    · obtain ⟨σ, hσ, h⟩ := Quotient.exact (congrArg Subtype.val h)
      have : τ = σ := Equiv.ext fun i => v₀.injective (congrFun h i)
      rw [Equiv.Perm.mem_alternatingGroup, ← this, hτ] at hσ
      exact absurd hσ (by decide)
    · refine Set.eq_univ_of_forall ?_
      rintro ⟨_, v, hv, rfl⟩
      obtain ⟨σ, hσ⟩ := exists_perm_of_range_eq v₀ v (hv₀.trans hv.symm)
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
      · exact Or.inl (Subtype.ext (Quotient.sound
        (s := orientationSetoid V (m + 1)) ((orientationSetoid V (m + 1)).symm ⟨σ, h, hσ⟩)))
      · refine Or.inr (Subtype.ext (Quotient.sound
        (s := orientationSetoid V (m + 1)) ((orientationSetoid V (m + 1)).symm ⟨τ⁻¹ * σ, ?_, ?_⟩)))
        · rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_inv, hτ, h]
          rfl
        · refine hσ.trans (funext fun i => ?_)
          change v₀ (σ i) = v₀ (τ (τ⁻¹ (σ i)))
          exact congrArg v₀ (τ.apply_symm_apply (σ i)).symm

/-- **Example 3.10** (p. 41): for three different vertices the oriented simplices `[v₀, v₁, v₂]` and
`[v₁, v₂, v₀]` are equal, and they are different from `[v₀, v₂, v₁]`. -/
theorem example_3_10 (a b c : Fin 3 ↪ V) (v₀ v₁ v₂ : V) (ha : ⇑a = ![v₀, v₁, v₂])
    (hb : ⇑b = ![v₁, v₂, v₀]) (hc : ⇑c = ![v₀, v₂, v₁]) :
    (⟦a⟧ : OrientedSimplex V 2) = ⟦b⟧ ∧ (⟦b⟧ : OrientedSimplex V 2) ≠ ⟦c⟧ := by
  constructor
  · refine Quotient.sound ⟨finRotate 3, Equiv.Perm.mem_alternatingGroup.2 (by decide), ?_⟩
    rw [ha, hb]
    funext i
    fin_cases i <;> rfl
  · intro h
    obtain ⟨σ, hσ, h⟩ := Quotient.exact h
    have h' : σ = Equiv.swap 0 2 := by
      refine Equiv.ext fun i => b.injective ((congrFun h i).symm.trans ?_)
      rw [hb, hc]
      fin_cases i <;> rfl
    rw [h', Equiv.Perm.mem_alternatingGroup] at hσ
    revert hσ
    decide

end Orientations

section TrispOrientations

variable (S : GluingData.{u}) (k : Type u) [CommRing k]

/-- An orientation of a trisp: a function with values in `ℤ₂` on the simplices of every
dimension. The value `0` stands for the orientation given by the order of the vertices. -/
abbrev TrispOrientation := ∀ n, S.Simplex n → ZMod 2

variable {S}

/-- The chain of a simplex with the orientation chosen by `ε`: the simplex, multiplied by `-1` if
the value of `ε` is `1`. -/
noncomputable def orientedChain (ε : TrispOrientation S) {n : ℕ} (σ : S.Simplex n) :
    S.Simplex n →₀ k := (-1 : ℤ) ^ (ε n σ).val • Finsupp.single σ 1

private theorem neg_one_pow_smul_smul {M : Type*} [AddCommGroup M] (a : ℕ) (x : M) :
    (-1 : ℤ) ^ a • (-1 : ℤ) ^ a • x = x := by
  rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

/-- **Definition 3.11** (p. 41), and the text on p. 42: an orientation of a trisp is a family of
functions with values in `ℤ₂` on the simplices. The simplices with the chosen orientations form a
basis of the chains, the orientation `0` gives the simplices themselves, and a change of the
orientation of a simplex changes the sign of the generator. -/
theorem definition_3_11 (ε : TrispOrientation S) (n : ℕ) :
    (∃ b : Basis (S.Simplex n) k (S.Simplex n →₀ k), ∀ σ, b σ = orientedChain k ε σ) ∧
    (∀ σ : S.Simplex n, orientedChain k (fun _ _ => 0) σ = Finsupp.single σ 1) ∧
    ∀ (ε' : TrispOrientation S) (σ : S.Simplex n), ε' n σ = ε n σ + 1 →
      orientedChain k ε' σ = -orientedChain k ε σ := by
  refine ⟨⟨Basis.isUnitSMul Finsupp.basisSingleOne (w := fun σ => (-1 : k) ^ (ε n σ).val)
    fun σ => (isUnit_one.neg).pow _, fun σ => ?_⟩, fun σ => ?_, fun ε' σ h => ?_⟩
  · rw [Basis.isUnitSMul_apply, Finsupp.coe_basisSingleOne, orientedChain,
      ← Int.cast_smul_eq_zsmul k]
    push_cast
    rfl
  · rw [orientedChain]
    exact one_smul _ _
  · have hz : ∀ a b : ZMod 2, b = a + 1 → (-1 : ℤ) ^ b.val = -(-1) ^ a.val := by decide
    rw [orientedChain, hz _ _ h, neg_smul]
    rfl

/-- **Display (3.4)** (p. 42): the boundary of a simplex of a trisp is the alternating sum of its
faces. The faces are numbered from `0`. -/
theorem display_3_4 {n : ℕ} (σ : S.Simplex (n + 1)) :
    S.boundary k n (Finsupp.single σ 1) = ∑ i : Fin (n + 2),
      (-1 : ℤ) ^ i.val • Finsupp.single (face (SimplexCategory.δ i) σ) 1 :=
  S.boundary_single k σ

/-- **Display (3.6)** (p. 42): the boundary map with respect to an orientation `ε`. The sign of a
face is the product of the sign `(-1) ^ i` of formula (3.4) and of the signs `(-1) ^ ε` of the
simplex and of the face. -/
theorem display_3_6 (ε : TrispOrientation S) {n : ℕ} (σ : S.Simplex (n + 1)) :
    S.boundary k n (orientedChain k ε σ) = ∑ i : Fin (n + 2),
      ((-1 : ℤ) ^ i.val * (-1) ^ (ε (n + 1) σ).val *
        (-1) ^ (ε n (face (SimplexCategory.δ i) σ)).val) •
          orientedChain k ε (face (SimplexCategory.δ i) σ) := by
  rw [orientedChain, map_zsmul, boundary_single, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [orientedChain, mul_smul, neg_one_pow_smul_smul, mul_comm, mul_smul]

end TrispOrientations

/-! ### Homology with integer coefficients -/

section Complexes

variable {V : Type u} [LinearOrder V] {K : AbstractSimplicialComplex V}

/-- **Display (3.5)** (p. 42): in an abstract simplicial complex the boundary of the oriented
simplex `[v₀, …, vₙ₊₁]` is the alternating sum of the oriented simplices with one vertex removed. A
permutation of the vertices multiplies an oriented simplex by its sign, and orderings with the same
orientation give the same chain. -/
theorem display_3_5 (R : Type v) [Ring R] {n : ℕ} :
    (∀ v : Fin (n + 2) → V, Finset.univ.image v ∈ K →
      OrderedSimplicialChain.boundary R n (OrderedSimplicialChain.tupleChain (K := K) R v) =
        ∑ i : Fin (n + 2),
          (-1 : R) ^ i.val • OrderedSimplicialChain.tupleChain R (v ∘ i.succAbove)) ∧
    (∀ (v : Fin (n + 1) → V) (σ : Equiv.Perm (Fin (n + 1))),
      OrderedSimplicialChain.tupleChain (K := K) R (v ∘ σ) =
        Equiv.Perm.sign σ • OrderedSimplicialChain.tupleChain R v) ∧
    ∀ v w : Fin (n + 1) ↪ V, (⟦v⟧ : OrientedSimplex V n) = ⟦w⟧ →
      OrderedSimplicialChain.tupleChain (K := K) R v = OrderedSimplicialChain.tupleChain R w :=
  ⟨fun _ hv => OrderedSimplicialChain.boundary_tupleChain hv,
    OrderedSimplicialChain.tupleChain_comp_perm, fun v w h => by
      obtain ⟨σ, hσ, h⟩ := Quotient.exact h
      rw [h, OrderedSimplicialChain.tupleChain_comp_perm,
        (Equiv.Perm.mem_alternatingGroup.1 hσ), one_smul]⟩

/-- **Example 3.12** (p. 42): `∂[v₀, v₁, v₂] = [v₁, v₂] - [v₀, v₂] + [v₀, v₁]`. -/
theorem example_3_12 (v₀ v₁ v₂ : V) (h : {v₀, v₁, v₂} ∈ K) :
    OrderedSimplicialChain.boundary ℤ 1
        (OrderedSimplicialChain.tupleChain (K := K) ℤ ![v₀, v₁, v₂]) =
      OrderedSimplicialChain.tupleChain ℤ ![v₁, v₂] -
        OrderedSimplicialChain.tupleChain ℤ ![v₀, v₂] +
          OrderedSimplicialChain.tupleChain ℤ ![v₀, v₁] := by
  have h' : Finset.univ.image ![v₀, v₁, v₂] = {v₀, v₁, v₂} := by
    ext x
    simp [Fin.exists_fin_succ, eq_comm]
  rw [OrderedSimplicialChain.boundary_tupleChain (h' ▸ h), Fin.sum_univ_three]
  have h0 : ![v₀, v₁, v₂] ∘ (0 : Fin 3).succAbove = ![v₁, v₂] := by
    funext i
    fin_cases i <;> rfl
  have h1 : ![v₀, v₁, v₂] ∘ (1 : Fin 3).succAbove = ![v₀, v₂] := by
    funext i
    fin_cases i <;> rfl
  have h2 : ![v₀, v₁, v₂] ∘ (2 : Fin 3).succAbove = ![v₀, v₁] := by
    funext i
    fin_cases i <;> rfl
  rw [h0, h1, h2]
  simp [sub_eq_add_neg]

/-- The simplicial chains of a complex with ordered vertices are the chains of its trisp: there are
bijections between the simplices that preserve the vertices and the numbered faces, so that the
formulas (3.4) and (3.5) correspond to each other. -/
theorem display_3_5_trisp (K : AbstractSimplicialComplex V) :
    ∃ φ : ∀ n, (orderedGluing K).Simplex n ≃ RealizationCell K n,
      (∀ n x, (φ n x).1.1 = orderedVertices x) ∧
      ∀ n x i, φ n (face (SimplexCategory.δ i) x) = (φ (n + 1) x).face i := by
  have hK := isOrderedComplex_of_linearOrder K
  let φ : ∀ n, (orderedGluing K).Simplex n ≃ RealizationCell K n := fun n =>
    (orderedSimplexEquiv hK n).trans
      { toFun := fun s => ⟨⟨s.1, s.2.1⟩, s.2.2⟩
        invFun := fun c => ⟨c.1.1, c.1.2, c.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hφ : ∀ n x, (φ n x).1.1 = orderedVertices x := fun n x =>
    orderedSimplexEquiv_apply_coe hK x
  refine ⟨φ, hφ, fun n x i => RealizationCell.ext ?_⟩
  have h : ⇑(φ (n + 1) x).vertexEmbedding = orderedVertex x := by
    refine strictMono_eq_of_range_eq (φ (n + 1) x).strictMono_vertexEmbedding
      (strictMono_orderedVertex x) ?_
    have h' := congrArg (fun s : Finset V => (s : Set V)) (φ (n + 1) x).image_vertexEmbedding
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ] at h'
    rw [h', hφ, coe_orderedVertices]
  rw [RealizationCell.face_val, hφ, hφ, orderedVertices_face, h]

end Complexes

section Integral

variable (S : GluingData.{0})

/-- **Lemma 3.13** (p. 42): the composition of two boundary maps with integer coefficients is
zero. -/
theorem lemma_3_13 (n : ℕ) : S.boundary ℤ n ∘ₗ S.boundary ℤ (n + 1) = 0 := S.boundary_comp ℤ n

/-- **Definition 3.14** (p. 43): the homology of a trisp with integer coefficients is the quotient
of the cycles by the boundaries: every homology class is the class of a cycle, and the class of a
cycle vanishes if and only if the cycle is a boundary. If the trisp has no `n`-simplices, for
example if `n` is larger than its dimension, then the homology in degree `n` vanishes. -/
theorem definition_3_14 (n : ℕ) :
    S.chainBoundaries ℤ n ≤ S.chainCycles ℤ n ∧
    Function.Surjective (S.chainClass ℤ n) ∧
    (∀ z, S.chainClass ℤ n z = 0 ↔ (z : S.Simplex n →₀ ℤ) ∈ S.chainBoundaries ℤ n) ∧
    (IsEmpty (S.Simplex n) → Subsingleton (S.homologyModule ℤ n)) :=
  ⟨S.chainBoundaries_le_chainCycles ℤ n, S.chainClass_surjective ℤ n, S.chainClass_eq_zero_iff ℤ,
    fun _ => S.subsingleton_homologyModule_of_isEmpty ℤ⟩

/-- **Remark 3.16** (1) (pp. 43–44): the homology groups do not depend on the triangulation: if the
spaces of two trisps are homeomorphic, then the homology groups of the trisps are isomorphic. -/
theorem remark_3_16 {S T : GluingData.{u}} (k : Type u) [CommRing k] (e : S.Space ≃ₜ T.Space)
    (n : ℕ) : Nonempty (S.homologyModule k n ≃ₗ[k] T.homologyModule k n) :=
  ⟨(S.homologyIso (ModuleCat.of k k) n ≪≫
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) n).obj
      (ModuleCat.of k k)).mapIso (TopCat.isoOfHomeo e) ≪≫
        (T.homologyIso (ModuleCat.of k k) n).symm).toLinearEquiv⟩

end Integral

end CombinatorialAlgebraicTopology
