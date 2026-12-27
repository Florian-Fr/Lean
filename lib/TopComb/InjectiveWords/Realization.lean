module

public import TopComb.Carriers.OrderHomotopy
public import TopComb.InjectiveWords.Intersections
public import TopComb.Nerve.Models
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.Sum.Order

/-!
# Suspensions of finite complexes as permutation complexes

Let `P` be a finite partially ordered set whose order is the intersection of `d` linear orders.
There are `d` permutations `σ₁, …, σ_d` of a set with `|P| + 2 d` elements such that the permutation
complex `X(σ₁, …, σ_d)` is homotopy equivalent to the `(2 d - 1)`-fold suspension of the order
complex of `P`. For the poset of the faces of a simplicial complex `Y` this is a suspension of `Y`.

* `TopComb.InjectiveWords.exists_permutationComplex_of_forall_le_iff`: the theorem for posets and
  `d ≥ 2` linear orders.
* `TopComb.InjectiveWords.orderDimension P`: the order dimension of a finite poset, the smallest
  number `d ≥ 1` of linear orders whose intersection is the order of `P`.
* `TopComb.InjectiveWords.exists_permutationComplex_orderDimension`: the theorem for a finite
  simplicial complex `Y` with at least one vertex, where `d` is the order dimension of its face
  poset.
* `TopComb.InjectiveWords.exists_linearOrder_face`: the order of the face poset of a complex with at
  most `d` vertices is the intersection of `d` linear orders.
* `TopComb.InjectiveWords.exists_permutationComplex`: some suspension of every finite simplicial
  complex is homotopy equivalent to a permutation complex.

The permutation `σ_k` is the concatenation of the `k`-th linear order and the permutation of the
`2 d` additional elements that exchanges the two elements of the `k`-th pair. The intersection of
all complexes `X(σ_k)` is the join of `Δ(P)` and the boundary of the `d`-dimensional
cross-polytope, and the intersections of fewer of them are cones.

## References

* W. Chachólski, R. Levi, R. Meshulam, *On the topology of complexes of injective words*,
  arXiv:1908.03394, Theorems 1.5 and 2.5.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open TauCeti.SetLike (Face)
open TopComb.Nerve
open scoped ContinuousMap

namespace TopComb.InjectiveWords

/-- The join with the boundary of the `d`-dimensional cross-polytope is the `d`-fold suspension. -/
theorem nonempty_homotopyEquiv_join_crossBoundary {α : Type*} (P : PreAbstractSimplicialComplex α)
    (d : ℕ) : Nonempty (Poly (P.join (crossBoundary d)) ≃ₕ Poly (iterSuspension P d)) := by
  classical
  induction d with
  | zero =>
    rw [crossBoundary_zero]
    exact ⟨(joinBotHomeomorph P).symm.toHomotopyEquiv⟩
  | succ d ih =>
    obtain ⟨e⟩ := ih
    obtain ⟨e'⟩ := nonempty_homotopyEquiv_suspension_of_homotopyEquiv e
    refine ⟨ContinuousMap.HomotopyEquiv.trans ?_ e'⟩
    have h₁ := map_join_assoc P (crossBoundary d) sphereZero
    have h₂ := PreAbstractSimplicialComplex.map_join (K := P)
      (L := (crossBoundary d).join sphereZero) id (crossEquiv d).symm
    rw [map_id, crossBoundary_succ, ← h₁] at h₂
    let f : α ⊕ ((Fin d × Bool) ⊕ Bool) ↪ α ⊕ (Fin (d + 1) × Bool) :=
      (Function.Embedding.refl α).sumMap (crossEquiv d).symm.toEmbedding
    exact ((relabelHomeomorph _ (Equiv.sumAssoc _ _ _).toEmbedding).trans
      ((relabelHomeomorph _ f).trans (congrHomeomorph h₂))).symm.toHomotopyEquiv

/-! ### The linear orders -/

section Positions

variable {P γ : Type*} {d : ℕ}

/-- The positions of the elements of `P` and of `d` pairs of further elements in the `k`-th linear
order: first the elements of `P`, in the order of `f k`, then the pairs, where the two elements of
the `k`-th pair are exchanged. -/
def pairPosition (f : Fin d → P → γ) (k : Fin d) :
    P ⊕ (Fin d × Bool) → γ ⊕ₗ (Fin d ×ₗ Bool)
  | .inl x => Sum.inlₗ (f k x)
  | .inr (j, b) => Sum.inrₗ (toLex (j, if j = k then !b else b))

variable {f : Fin d → P → γ}

theorem pairPosition_injective {k : Fin d} (hf : Function.Injective (f k)) :
    Function.Injective (pairPosition f k) := by
  rintro (x | ⟨i, a⟩) (y | ⟨j, b⟩) h
  · exact congrArg Sum.inl (hf (Sum.inl_injective (toLex.injective h)))
  · exact (Sum.inl_ne_inr (toLex.injective h)).elim
  · exact (Sum.inr_ne_inl (toLex.injective h)).elim
  · have h' := Prod.ext_iff.1 (toLex.injective (Sum.inr_injective (toLex.injective h)))
    obtain ⟨hij, hab⟩ := h'
    dsimp only at hij hab
    subst hij
    refine congrArg Sum.inr (Prod.ext rfl ?_)
    split_ifs at hab
    · exact Bool.not_inj hab
    · exact hab

variable [LinearOrder γ]

theorem pairPosition_inl_lt_inl {k : Fin d} {x y : P} :
    pairPosition f k (.inl x) < pairPosition f k (.inl y) ↔ f k x < f k y :=
  Sum.Lex.inl_lt_inl_iff

theorem pairPosition_inl_lt_inr {k : Fin d} {x : P} {j : Fin d × Bool} :
    pairPosition f k (.inl x) < pairPosition f k (.inr j) := Sum.Lex.inl_lt_inr _ _

theorem not_pairPosition_inr_lt_inl {k : Fin d} {x : P} {j : Fin d × Bool} :
    ¬ pairPosition f k (.inr j) < pairPosition f k (.inl x) := Sum.Lex.not_inr_lt_inl

theorem pairPosition_inr_lt_inr {k : Fin d} {i j : Fin d} {a b : Bool} :
    pairPosition f k (.inr (i, a)) < pairPosition f k (.inr (j, b)) ↔
      i < j ∨ i = j ∧ if i = k then b < a else a < b := by
  refine Sum.Lex.inr_lt_inr_iff.trans (Prod.Lex.toLex_lt_toLex.trans (or_congr_right ?_))
  refine and_congr_right fun hij => ?_
  dsimp only at hij ⊢
  subst hij
  split_ifs <;> revert a b <;> decide

/-- For a proper subset of the linear orders, the elements of the pairs that are not exchanged are
comparable to all elements. -/
theorem contractibleSpace_commonOrder_pairPosition (I : Finset (Fin d)) [Nonempty I]
    (hI : I ≠ Finset.univ) : ContractibleSpace (Poly
      (orderComplex
        (CommonOrder fun k : I => pairPosition f k)).toPreAbstractSimplicialComplex) := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, j ∉ I := by
    by_contra h
    push Not at h
    exact hI (Finset.eq_univ_iff_forall.2 h)
  have := Carriers.contractibleSpace_poly_fullSub_of_comparable
    (P := CommonOrder fun k : I => pairPosition f k) (S := Set.univ)
    (c := (Sum.inr (j, false) : P ⊕ (Fin d × Bool))) (Set.mem_univ _) fun t _ => by
      change P ⊕ (Fin d × Bool) at t
      rcases t with x | ⟨i, a⟩
      · exact Or.inl (Or.inr fun k => pairPosition_inl_lt_inr)
      · rcases lt_trichotomy i j with h | rfl | h
        · exact Or.inl (Or.inr fun k => pairPosition_inr_lt_inr.2 (Or.inl h))
        · cases a with
          | false => exact Or.inl (Or.inl rfl)
          | true =>
            refine Or.inr (Or.inr fun k => pairPosition_inr_lt_inr.2 (Or.inr ⟨rfl, ?_⟩))
            rw [ite_eq_right fun h => hj (by rw [h]; exact k.2)]
            decide
        · exact Or.inr (Or.inr fun k => pairPosition_inr_lt_inr.2 (Or.inl h))
  rwa [fullSub_univ] at this

variable [PartialOrder P]

/-- The order complex of the common order of all linear orders is the join of the order complex of
`P` and the boundary of the cross-polytope. -/
theorem orderComplex_commonOrder_pairPosition [Nonempty (Fin d)] (hd : 2 ≤ d)
    (hf : ∀ x y, x < y ↔ ∀ k, f k x < f k y) :
    (orderComplex (CommonOrder (pairPosition f))).toPreAbstractSimplicialComplex =
      (orderComplex P).toPreAbstractSimplicialComplex.join (crossBoundary d) := by
  have hll (x y : P) : @LE.le (CommonOrder (pairPosition f)) _ (.inl x) (.inl y) ↔ x ≤ y := by
    rw [le_iff_eq_or_lt, hf]
    exact or_congr Sum.inl_injective.eq_iff (forall_congr' fun k => pairPosition_inl_lt_inl)
  have hrr (i j : Fin d) (a b : Bool) :
      (@LE.le (CommonOrder (pairPosition f)) _ (.inr (i, a)) (.inr (j, b)) ∨
        @LE.le (CommonOrder (pairPosition f)) _ (.inr (j, b)) (.inr (i, a))) ↔
          (i = j → a = b) := by
    constructor
    · rintro h rfl
      have key : ∀ a b : Bool,
          @LE.le (CommonOrder (pairPosition f)) _ (.inr (i, a)) (.inr (i, b)) → a = b := by
        intro a b h
        rcases h with h | h
        · exact (Prod.ext_iff.1 (Sum.inr_injective h)).2
        · have h₁ := pairPosition_inr_lt_inr.1 (h i)
          obtain ⟨k, hk⟩ : ∃ k, i ≠ k := by
            have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.2 hd
            obtain ⟨k, hk⟩ := exists_ne i
            exact ⟨k, hk.symm⟩
          have h₂ := pairPosition_inr_lt_inr.1 (h k)
          simp only [lt_irrefl, true_and, false_or, ite_true, ite_eq_right hk] at h₁ h₂
          exact (h₁.asymm h₂).elim
      exact h.elim (key a b) fun h => (key b a h).symm
    · intro h
      rcases lt_trichotomy i j with hij | rfl | hij
      · exact Or.inl (Or.inr fun k => pairPosition_inr_lt_inr.2 (Or.inl hij))
      · obtain rfl := h rfl
        exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inr fun k => pairPosition_inr_lt_inr.2 (Or.inl hij))
  refine SetLike.ext fun s => ?_
  change Finset (P ⊕ (Fin d × Bool)) at s
  refine (mem_orderComplex_iff' (P := CommonOrder (pairPosition f))).trans ?_
  refine Iff.trans ?_ PreAbstractSimplicialComplex.mem_join_iff.symm
  refine and_congr_right fun _ => Iff.trans ?_ (and_congr_right'
    eq_empty_or_mem_crossBoundary).symm
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ => ?_⟩
  · refine s.toLeft.eq_empty_or_nonempty.imp_right fun hne => mem_orderComplex_iff'.2 ⟨hne, ?_⟩
    intro x hx y hy
    exact (h _ (Finset.mem_toLeft.1 hx) _ (Finset.mem_toLeft.1 hy)).imp (hll x y).1 (hll y x).1
  · intro i hi
    exact Bool.false_ne_true ((hrr i i false true).1
      (h _ (Finset.mem_toRight.1 hi.1) _ (Finset.mem_toRight.1 hi.2)) rfl)
  · rintro (x | ⟨i, a⟩) hx (y | ⟨j, b⟩) hy
    · have hx' := Finset.mem_toLeft.2 hx
      have hy' := Finset.mem_toLeft.2 hy
      have h₁ := h₁.resolve_left (Finset.ne_empty_of_mem hx')
      exact ((mem_orderComplex_iff'.1 h₁).2 x hx' y hy').imp (hll x y).2 (hll y x).2
    · exact Or.inl (Or.inr fun k => pairPosition_inl_lt_inr)
    · exact Or.inr (Or.inr fun k => pairPosition_inl_lt_inr)
    · refine (hrr i j a b).2 ?_
      rintro rfl
      have hx' := Finset.mem_toRight.2 hx
      have hy' := Finset.mem_toRight.2 hy
      cases a <;> cases b
      exacts [rfl, (h₂ i ⟨hx', hy'⟩).elim, (h₂ i ⟨hy', hx'⟩).elim, rfl]

/-- The complex generated by the linear orders `pairPosition f k` is a suspension of the order
complex of `P`. -/
theorem nonempty_homotopyEquiv_pairPosition (hd : 2 ≤ d)
    (hf : ∀ x y, x < y ↔ ∀ k, f k x < f k y) :
    Nonempty (Poly (wordComplex (⋃ k, increasingWords (pairPosition f k))) ≃ₕ
      Poly (iterSuspension (orderComplex P).toPreAbstractSimplicialComplex (2 * d - 1))) := by
  obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  obtain ⟨e₁⟩ := nonempty_homotopyEquiv_iUnion_increasingWords (pairPosition f) fun I _ hI =>
    contractibleSpace_commonOrder_pairPosition I hI
  obtain ⟨e₂⟩ := nonempty_homotopyEquiv_join_crossBoundary
    (orderComplex P).toPreAbstractSimplicialComplex (d + 1)
  rw [← orderComplex_commonOrder_pairPosition hd hf] at e₂
  obtain ⟨e₃⟩ := nonempty_homotopyEquiv_iterSuspension e₂ d
  obtain ⟨e₄⟩ := nonempty_homotopyEquiv_iterSuspension_add
    (orderComplex P).toPreAbstractSimplicialComplex (d + 1) d
  rw [show 2 * (d + 1) - 1 = d + 1 + d by omega]
  exact ⟨e₁.trans (e₃.trans e₄)⟩

end Positions

/-! ### Permutation complexes -/

section Main

/-- A linear order on a finite set is given by the positions of the elements. -/
theorem exists_position {P : Type*} [Finite P] (L : LinearOrder P) :
    ∃ f : P → ℕ, Function.Injective f ∧ ∀ x y, L.le x y ↔ f x ≤ f y := by
  have := Fintype.ofFinite P
  let r := (Fintype.orderIsoFinOfCardEq P rfl).symm
  exact ⟨fun x => r x, fun x y h => r.injective (Fin.ext h), fun x y => r.le_iff_le.symm⟩

variable {P : Type*} [PartialOrder P] [Finite P] {d : ℕ}

/-- **Suspensions of posets as permutation complexes.** Let the order of the finite poset `P` be the
intersection of `d ≥ 2` linear orders. Then there are `d` permutations of a set with `|P| + 2 d`
elements such that the permutation complex `X(σ₁, …, σ_d)` is homotopy equivalent to the
`(2 d - 1)`-fold suspension of the order complex of `P`. -/
theorem exists_permutationComplex_of_forall_le_iff (hd : 2 ≤ d) (L : Fin d → LinearOrder P)
    (hL : ∀ x y : P, x ≤ y ↔ ∀ k, (L k).le x y) :
    ∃ σ : Fin d → Equiv.Perm (Fin (Nat.card P + 2 * d)), Nonempty (Poly (permutationComplex σ) ≃ₕ
      Poly (iterSuspension (orderComplex P).toPreAbstractSimplicialComplex (2 * d - 1))) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  choose f hf hle using fun k => exists_position (L k)
  have h (x y : P) : x < y ↔ ∀ k, f k x < f k y := by
    rw [lt_iff_le_and_ne, hL]
    simp only [hle]
    refine ⟨fun h k => (h.1 k).lt_of_ne fun h' => h.2 (hf k h'), fun h => ⟨fun k => (h k).le, ?_⟩⟩
    rintro rfl
    exact (h (Classical.arbitrary _)).false
  obtain ⟨σ, ⟨e⟩⟩ := exists_perm_nonempty_homeomorph (n := Nat.card P + 2 * d) (pairPosition f)
    (fun k => pairPosition_injective (hf k)) (by
      rw [Nat.card_sum, Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card (α := Bool),
        Fintype.card_bool, mul_comm])
  obtain ⟨e'⟩ := nonempty_homotopyEquiv_pairPosition hd h
  exact ⟨σ, ⟨e.symm.toHomotopyEquiv.trans e'⟩⟩

omit [Finite P] in
/-- The order complex of a nonempty linearly ordered set is contractible. -/
theorem contractibleSpace_orderComplex_of_total [Nonempty P] (h : ∀ x y : P, x ≤ y ∨ y ≤ x) :
    ContractibleSpace (Poly (orderComplex P).toPreAbstractSimplicialComplex) := by
  have := Carriers.contractibleSpace_poly_fullSub_of_comparable (S := (Set.univ : Set P))
    (Set.mem_univ (Classical.arbitrary P)) fun t _ => h t _
  rwa [fullSub_univ] at this

/-- The complex of one permutation of a nonempty set is contractible. -/
theorem contractibleSpace_permutationComplex {ι : Type*} [Unique ι] {n : ℕ} (hn : 0 < n)
    (σ : ι → Equiv.Perm (Fin n)) : ContractibleSpace (Poly (permutationComplex σ)) := by
  let w : InjWord (Fin n) := ⟨List.ofFn (σ default), List.nodup_ofFn.2 (σ default).injective,
    fun h => hn.ne' (by simpa using congrArg List.length h)⟩
  refine Carriers.contractibleSpace_poly_fullSub_of_comparable
    (S := generatedWords fun k => List.ofFn (σ k)) (c := w) ⟨default, List.Sublist.refl _⟩ ?_
  rintro t ⟨k, hk⟩
  obtain rfl := Unique.eq_default k
  exact Or.inl hk

/-- The order dimension of a poset: the smallest number `d ≥ 1` such that the order is the
intersection of `d` linear orders. -/
def orderDimension (P : Type*) [PartialOrder P] : ℕ :=
  sInf {d | 0 < d ∧ ∃ L : Fin d → LinearOrder P, ∀ x y : P, x ≤ y ↔ ∀ k, (L k).le x y}

/-! ### Face posets -/

variable {V : Type*} {K : PreAbstractSimplicialComplex V}

/-- **Linear orders for a face poset.** If `K` has at least one and at most `d` vertices, then the
inclusion of faces is the intersection of `d` linear orders. For every vertex `v` there is a linear
order that extends the inclusion and in which the faces that do not contain `v` precede the others.
-/
theorem exists_linearOrder_face [Finite {v : V // {v} ∈ K}] [Nonempty {v : V // {v} ∈ K}]
    (hd : Nat.card {v : V // {v} ∈ K} ≤ d) :
    ∃ L : Fin d → LinearOrder (Face K), ∀ F G : Face K, F ≤ G ↔ ∀ k, (L k).le F G := by
  classical
  have := Fintype.ofFinite {v : V // {v} ∈ K}
  let p (v : V) (F : Face K) : Bool ×ₗ LinearExtension (Face K) :=
    toLex (decide (v ∈ F.1), toLinearExtension F)
  have hp (v : V) : Function.Injective (p v) := fun F G h =>
    (Prod.ext_iff.1 (toLex.injective h)).2
  obtain ⟨g, hg⟩ : ∃ g : Fin d → {v : V // {v} ∈ K}, Function.Surjective g := by
    have : Nonempty ({v : V // {v} ∈ K} ↪ Fin d) := Function.Embedding.nonempty_of_card_le (by
      rwa [Fintype.card_fin, ← Nat.card_eq_fintype_card])
    obtain ⟨i⟩ := this
    exact ⟨Function.invFun i, Function.invFun_surjective i.injective⟩
  refine ⟨fun k => LinearOrder.lift' (p (g k).1) (hp _), fun F G => ⟨fun h k => ?_, fun h => ?_⟩⟩
  · change p (g k).1 F ≤ p (g k).1 G
    refine Prod.Lex.toLex_mono (Prod.mk_le_mk.2 ⟨?_, toLinearExtension.monotone h⟩)
    exact Bool.le_iff_imp.2 fun hF => decide_eq_true (h (of_decide_eq_true hF))
  · intro v hv
    have hvK : {v} ∈ K := (K.isRelLowerSet_faces F.2).2 (Finset.singleton_subset_iff.2 hv)
      (Finset.singleton_nonempty v)
    obtain ⟨k, hk⟩ := hg ⟨v, hvK⟩
    have h' : p (g k).1 F ≤ p (g k).1 G := h k
    rw [hk] at h'
    rcases Prod.Lex.toLex_le_toLex.1 h' with h' | h'
    · exact of_decide_eq_true (Bool.le_iff_imp.1 h'.le (decide_eq_true hv))
    · have h'' : decide (v ∈ F.1) = decide (v ∈ G.1) := h'.1
      exact of_decide_eq_true (h''.symm.trans (decide_eq_true hv))

theorem finite_vertices (hK : K.faces.Finite) : Finite {v : V // {v} ∈ K} := by
  have := hK.to_subtype
  exact Finite.of_injective (fun v : {v : V // {v} ∈ K} => (⟨{v.1}, v.2⟩ : K.faces))
    fun v w h => Subtype.ext (Finset.singleton_injective (congrArg Subtype.val h))

/-- Let the order of the face poset of the finite simplicial complex `K` with at least one vertex be
the intersection of `d ≥ 1` linear orders, and let `n` be the number of nonempty faces. Then there
are `d` permutations of a set with `n + 2 d` elements such that `X(σ₁, …, σ_d)` is homotopy
equivalent to the `(2 d - 1)`-fold suspension of `K`. -/
theorem exists_permutationComplex_of_linearOrder_face (hK : K.faces.Finite) (hK' : K ≠ ⊥)
    (hd : 0 < d) (L : Fin d → LinearOrder (Face K))
    (hL : ∀ F G : Face K, F ≤ G ↔ ∀ k, (L k).le F G) :
    ∃ σ : Fin d → Equiv.Perm (Fin (Nat.card (Face K) + 2 * d)),
      Nonempty (Poly (permutationComplex σ) ≃ₕ Poly (iterSuspension K (2 * d - 1))) := by
  classical
  have := finite_face hK
  have e : Poly (orderComplex (Face K)).toPreAbstractSimplicialComplex ≃ₜ Poly K :=
    (realizationHomeomorph _).symm.trans (orderComplexFaceHomeomorph K)
  obtain hd' | rfl : 2 ≤ d ∨ d = 1 := by omega
  · obtain ⟨σ, ⟨e₁⟩⟩ := exists_permutationComplex_of_forall_le_iff hd' L hL
    obtain ⟨e₂⟩ := nonempty_homotopyEquiv_iterSuspension e.toHomotopyEquiv (2 * d - 1)
    exact ⟨σ, ⟨e₁.trans e₂⟩⟩
  · obtain ⟨v, hv⟩ := nonempty_vertices hK'
    have : Nonempty (Face K) := ⟨⟨{v}, hv⟩⟩
    have := contractibleSpace_orderComplex_of_total fun F G : Face K => by
      have h₁ := hL F G
      have h₂ := hL G F
      rw [Fin.forall_fin_one] at h₁ h₂
      rw [h₁, h₂]
      exact (L 0).le_total F G
    have := e.symm.contractibleSpace
    have := contractibleSpace_iterSuspension K (2 * 1 - 1)
    let σ (_ : Fin 1) : Equiv.Perm (Fin (Nat.card (Face K) + 2 * 1)) := 1
    have := contractibleSpace_permutationComplex (by omega) σ
    exact ⟨σ, ContractibleSpace.hequiv _ _⟩

/-- The order dimension of the face poset of a finite complex is attained. -/
theorem orderDimension_face_spec (hK : K.faces.Finite) (hK' : K ≠ ⊥) :
    0 < orderDimension (Face K) ∧ ∃ L : Fin (orderDimension (Face K)) → LinearOrder (Face K),
      ∀ F G : Face K, F ≤ G ↔ ∀ k, (L k).le F G := by
  have := finite_vertices hK
  have := nonempty_vertices hK'
  exact Nat.sInf_mem (s := {d | 0 < d ∧ ∃ L : Fin d → LinearOrder (Face K), ∀ F G : Face K,
    F ≤ G ↔ ∀ k, (L k).le F G}) ⟨_, Nat.card_pos, exists_linearOrder_face le_rfl⟩

/-- The order dimension of the face poset is at most the number of vertices. -/
theorem orderDimension_face_le (hK : K.faces.Finite) (hK' : K ≠ ⊥) :
    orderDimension (Face K) ≤ Nat.card {v : V // {v} ∈ K} := by
  have := finite_vertices hK
  have := nonempty_vertices hK'
  exact Nat.sInf_le ⟨Nat.card_pos, exists_linearOrder_face le_rfl⟩

/-- **Suspensions of simplicial complexes as permutation complexes.** Let `Y` be a finite simplicial
complex with at least one vertex, let `n` be the number of its nonempty faces, and let `d` be the
order dimension of its face poset. Then there are `d` permutations of a set with `n + 2 d` elements
such that `X(σ₁, …, σ_d)` is homotopy equivalent to the `(2 d - 1)`-fold suspension of `Y`.
Theorem 2.5 of arXiv:1908.03394. -/
theorem exists_permutationComplex_orderDimension (hK : K.faces.Finite) (hK' : K ≠ ⊥) :
    ∃ σ : Fin (orderDimension (Face K)) →
        Equiv.Perm (Fin (Nat.card (Face K) + 2 * orderDimension (Face K))),
      Nonempty (Poly (permutationComplex σ) ≃ₕ
        Poly (iterSuspension K (2 * orderDimension (Face K) - 1))) := by
  obtain ⟨hd, L, hL⟩ := orderDimension_face_spec hK hK'
  exact exists_permutationComplex_of_linearOrder_face hK hK' hd L hL

/-- For every number `d ≥ 1` that is at least the number of vertices of the finite complex `Y` there
are `d` permutations such that `X(σ₁, …, σ_d)` is homotopy equivalent to the `(2 d - 1)`-fold
suspension of `Y`. -/
theorem exists_permutationComplex_of_card_vertices_le (hK : K.faces.Finite) (hK' : K ≠ ⊥)
    (hd : Nat.card {v : V // {v} ∈ K} ≤ d) :
    ∃ σ : Fin d → Equiv.Perm (Fin (Nat.card (Face K) + 2 * d)),
      Nonempty (Poly (permutationComplex σ) ≃ₕ Poly (iterSuspension K (2 * d - 1))) := by
  have := finite_vertices hK
  have := nonempty_vertices hK'
  obtain ⟨L, hL⟩ := exists_linearOrder_face hd
  exact exists_permutationComplex_of_linearOrder_face hK hK' (Nat.card_pos.trans_le hd) L hL

/-- **Every stable homotopy type is realized by a permutation complex.** For every finite simplicial
complex `Y` there are positive numbers `r`, `n`, `m` and permutations `σ₁, …, σ_m` of a set with `n`
elements such that the `r`-fold suspension of `Y` is homotopy equivalent to `X(σ₁, …, σ_m)`.
Theorem 1.5 of arXiv:1908.03394. -/
theorem exists_permutationComplex (hK : K.faces.Finite) :
    ∃ r n m : ℕ, 0 < r ∧ 0 < n ∧ 0 < m ∧ ∃ σ : Fin m → Equiv.Perm (Fin n),
      Nonempty (Poly (iterSuspension K r) ≃ₕ Poly (permutationComplex σ)) := by
  by_cases hK' : K = ⊥
  · subst hK'
    have : IsEmpty (Face (⊥ : PreAbstractSimplicialComplex V)) := ⟨fun F => F.2⟩
    let L : LinearOrder (Face (⊥ : PreAbstractSimplicialComplex V)) :=
      LinearOrder.lift' (fun _ => (0 : ℕ)) isEmptyElim
    obtain ⟨σ, ⟨e₁⟩⟩ := exists_permutationComplex_of_forall_le_iff le_rfl (fun _ : Fin 2 => L)
      isEmptyElim
    have e : Poly (orderComplex (Face (⊥ : PreAbstractSimplicialComplex V))
        ).toPreAbstractSimplicialComplex ≃ₜ Poly (⊥ : PreAbstractSimplicialComplex V) := by
      classical
      exact (realizationHomeomorph _).symm.trans (orderComplexFaceHomeomorph _)
    obtain ⟨e₂⟩ := nonempty_homotopyEquiv_iterSuspension e.toHomotopyEquiv (2 * 2 - 1)
    exact ⟨_, _, _, by omega, by omega, by omega, σ, ⟨(e₁.trans e₂).symm⟩⟩
  · obtain ⟨hd, -⟩ := orderDimension_face_spec hK hK'
    obtain ⟨σ, ⟨e⟩⟩ := exists_permutationComplex_orderDimension hK hK'
    exact ⟨_, _, _, by omega, by omega, hd, σ, ⟨e.symm⟩⟩

end Main

end TopComb.InjectiveWords
