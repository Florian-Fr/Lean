module

public import TopComb.Simplicial.AlternatingCochains

/-!
# Cross-polytope cycles, and complexes on a vertex set with parts

* `crossCycle a b`: for two tuples `a` and `b` of vertices, the sum over all subsets `e` of the
  positions, with signs, of the chains of the tuples with the entry `b j` for `j ∈ e` and the entry
  `a j` for `j ∉ e`. It is the join of the `0`-cycles `b j - a j`, and a cycle
  (`boundary_crossCycle`).
* `SimplicialComplexCat.pow_le_finrank_range_homology_map`: if the vertices are divided into `n + 2`
  parts with at least `m + 1` vertices each and the simplices are the nonempty sets with at most one
  vertex in each part, then the rank of `H_{n+1}` is at least `m ^ (n + 2)`. The statement is for a
  simplicial map that is compatible with the parts. The dual cocycles are determinants.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti PreAbstractSimplicialComplex Finset

universe u v

namespace TopComb

section CrossCycle

variable {V W : Type u} [LinearOrder V] [LinearOrder W] {K : AbstractSimplicialComplex V}
  {L : AbstractSimplicialComplex W} {n : ℕ} {R : Type v} [CommRing R]

/-- The sign of a subset of the positions: `-1` to the number of positions outside of it. -/
def choiceSign (R : Type v) [CommRing R] (e : Fin n → Bool) : R := ∏ j, if e j then 1 else -1

/-- The tuple with the entry `b j` if `e j` is true, and `a j` otherwise. -/
def choiceTuple {V : Type u} (a b : Fin n → V) (e : Fin n → Bool) (j : Fin n) : V :=
  if e j then b j else a j

theorem choiceSign_update_not (e : Fin n → Bool) (i : Fin n) :
    choiceSign R (Function.update e i !e i) = -choiceSign R e := by
  have h (e' : Fin n → Bool) : choiceSign R e' =
      (if e' i then 1 else -1) * ∏ j ∈ univ.erase i, (if e' j then (1 : R) else -1) :=
    (mul_prod_erase _ _ (mem_univ i)).symm
  rw [h, h e, Function.update_self]
  rw [prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]]
  cases e i <;> simp

theorem choiceTuple_update_comp_succAbove {V : Type u} (a b : Fin (n + 1) → V)
    (e : Fin (n + 1) → Bool) (i : Fin (n + 1)) :
    choiceTuple a b (Function.update e i !e i) ∘ i.succAbove = choiceTuple a b e ∘ i.succAbove := by
  funext j
  simp [choiceTuple]

/-- The sum, with signs, of the chains of the tuples whose `j`-th entry is `a j` or `b j`. -/
def crossCycle (K : AbstractSimplicialComplex V) (R : Type v) [CommRing R] (a b : Fin (n + 1) → V) :
    OrderedSimplicialChain K R n :=
  ∑ e : Fin (n + 1) → Bool, choiceSign R e • OrderedSimplicialChain.tupleChain R (choiceTuple a b e)

/-- **The join of the `0`-cycles `b j - a j` is a cycle.** -/
theorem boundary_crossCycle {a b : Fin (n + 2) → V}
    (h : ∀ e, univ.image (choiceTuple a b e) ∈ K) :
    OrderedSimplicialChain.boundary R n (crossCycle K R a b) = 0 := by
  rw [crossCycle, map_sum]
  simp only [map_smul, OrderedSimplicialChain.boundary_tupleChain (h _), smul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  refine sum_involution (fun e _ => Function.update e i !e i) (fun e _ => ?_) (fun e _ _ h => ?_)
    (fun _ _ => mem_univ _) fun e _ => ?_
  · rw [choiceSign_update_not, choiceTuple_update_comp_succAbove, neg_smul, add_neg_cancel]
  · have := congrFun h i
    simp at this
  · simp

theorem map_crossCycle (f : SimplicialMap K.toPreAbstractSimplicialComplex
    L.toPreAbstractSimplicialComplex) {a b : Fin (n + 1) → V}
    (h : ∀ e, univ.image (choiceTuple a b e) ∈ K) :
    OrderedSimplicialChain.map R f n (crossCycle K R a b) = crossCycle L R (f ∘ a) (f ∘ b) := by
  rw [crossCycle, map_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [map_smul, OrderedSimplicialChain.map_tupleChain f (h e)]
  congr 2
  funext j
  exact apply_ite f _ _ _

theorem IsAlternating.cochainPairing_crossCycle {F : (Fin (n + 1) → V) → R} (hF : IsAlternating F)
    {a b : Fin (n + 1) → V} (h : ∀ e, univ.image (choiceTuple a b e) ∈ K) :
    cochainPairing F (crossCycle K R a b) = ∑ e, choiceSign R e * F (choiceTuple a b e) := by
  rw [crossCycle, map_sum]
  exact sum_congr rfl fun e _ => by rw [map_smul, hF.cochainPairing_tupleChain (h e), smul_eq_mul]

end CrossCycle

namespace SimplicialComplexCat

attribute [local instance] vertexOrder

/-- **Homology of complexes on a vertex set with parts.** Let `X` be a complex with the vertices
`v j c` for `j` in a set of `n + 2` parts and `c ∈ {0, …, m}`, such that every set with one vertex
in each part is a simplex, and let `f` be a map to a complex `Y` whose vertices are divided into
parts such that every simplex has at most one vertex in each part. If `f` is compatible with the
parts and injective on each part, then the map of `f` in `H_{n+1}` has rank at least `m ^ (n + 2)`.
-/
theorem pow_le_finrank_range_homology_map (k : Type v) [Field k] {n m : ℕ}
    {X Y : SimplicialComplexCat.{u}} [Finite X.carrier] (f : X ⟶ Y)
    (v : Fin (n + 2) → Fin (m + 1) → X.carrier) (p : Y.carrier → Fin (n + 2))
    (hX : ∀ (s : Fin (n + 2) → Fin (m + 1)) (σ : Finset X.carrier),
      (σ : Set X.carrier) = Set.range (fun j => v j (s j)) → σ ∈ X.complex)
    (hY : ∀ σ ∈ Y.complex, Set.InjOn p (σ : Set Y.carrier))
    (hp : ∀ j c, p (vertexMap f (v j c)) = j)
    (hv : ∀ j c d, vertexMap f (v j c) = vertexMap f (v j d) → c = d) :
    m ^ (n + 2) ≤ Module.finrank k (LinearMap.range ((homology k (n + 1)).map f).hom) := by
  let a : Fin (n + 2) → X.carrier := fun j => v j 0
  let b (x : Fin (n + 2) → Fin m) : Fin (n + 2) → X.carrier := fun j => v j (x j).succ
  have hab (x) (e) (j) : p (choiceTuple (vertexMap f ∘ a) (vertexMap f ∘ b x) e j) = j := by
    simp only [choiceTuple, a, b]
    split_ifs <;> exact hp _ _
  have hmem (x) (e) : univ.image (choiceTuple a (b x) e) ∈ X.complex := by
    refine hX (fun j => if e j then (x j).succ else 0) _ ?_
    rw [coe_image, coe_univ, Set.image_univ]
    congr 1
    funext j
    exact (apply_ite (v j) _ _ _).symm
  let g (x : Fin (n + 2) → Fin m) (i : Fin (n + 2)) (w : Y.carrier) : k :=
    if w = vertexMap f (v i (x i).succ) then 1 else 0
  have hcard : Fintype.card (Fin (n + 2) → Fin m) = m ^ (n + 2) := by simp
  rw [← hcard]
  refine card_le_finrank_range_homology_map (k := k) f n
    (fun x => crossCycle X.complex k a (b x)) (fun x => boundary_crossCycle (hmem x))
    (fun x w => (Matrix.of fun i j => g x i (w j)).det) (fun x => isAlternating_det (g x))
    (fun x w hw hwL => ?_) fun x y => ?_
  · have h₁ : Function.Injective fun j => p (w j) := fun i j hij =>
      hw (hY _ hwL (mem_image_of_mem _ (mem_univ i)) (mem_image_of_mem _ (mem_univ j)) hij)
    exact absurd (Fintype.card_le_of_injective _ h₁) (by simp)
  · rw [map_crossCycle (K := X.complex) (L := Y.complex) f (hmem y)]
    change cochainPairing _ (crossCycle Y.complex k (vertexMap f ∘ a) (vertexMap f ∘ b y)) = _
    rw [(isAlternating_det (g x)).cochainPairing_crossCycle fun e => ?_]
    · have h₁ (e : Fin (n + 2) → Bool) : choiceSign k e *
          (Matrix.of fun i j => g x i (choiceTuple (vertexMap f ∘ a) (vertexMap f ∘ b y) e j)).det =
            ∏ i, (if e i then 1 else -1) * if e i = true ∧ x i = y i then (1 : k) else 0 := by
        have h₂ : (Matrix.of fun i j =>
            g x i (choiceTuple (vertexMap f ∘ a) (vertexMap f ∘ b y) e j)) =
              Matrix.diagonal fun i => if e i = true ∧ x i = y i then (1 : k) else 0 := by
          ext i j
          rw [Matrix.of_apply, Matrix.diagonal_apply]
          by_cases hij : i = j
          · subst hij
            rw [ite_eq_left rfl]
            refine if_congr ?_ rfl rfl
            cases h : e i
            · simpa [choiceTuple, a, h] using fun h' => Fin.succ_ne_zero _ (hv _ _ _ h').symm
            · simpa [choiceTuple, b, h] using ⟨fun h' => (Fin.succ_injective _ (hv _ _ _ h')).symm,
                fun h' => by rw [h']⟩
          · rw [ite_eq_right hij]
            exact ite_eq_right fun h =>
              hij ((hp i _).symm.trans ((congrArg p h).symm.trans (hab y e j)))
        rw [h₂, Matrix.det_diagonal, choiceSign, ← prod_mul_distrib]
      simp only [h₁]
      rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun i (c : Bool) =>
        (if c then 1 else -1) * if c = true ∧ x i = y i then (1 : k) else 0]
      simp only [Fintype.sum_bool, true_and, ite_true, one_mul, Bool.false_eq_true, false_and,
        ite_false, mul_zero, add_zero, prod_ite_zero, mem_univ, forall_const, prod_const_one]
      exact if_congr funext_iff.symm rfl rfl
    · have h₃ := (show Map X Y from f).image_mem (hmem y e)
      convert h₃ using 1
      rw [image_image]
      congr 1
      funext j
      exact (apply_ite (vertexMap f) _ _ _).symm

end SimplicialComplexCat

end TopComb
