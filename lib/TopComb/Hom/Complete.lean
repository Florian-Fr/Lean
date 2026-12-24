module

public import TopComb.Combinatorics.HomCompleteCount
public import TopComb.Connectivity.DeletedProduct
public import TopComb.CW.SphereWedgeCount
public import TopComb.Hom.Configuration
public import TopComb.Hom.EulerCharacteristic
import TopComb.Index.HomComplexConn

/-!
# Hom complexes of complete graphs

Let `V` and `W` be finite sets with `m` and `n` elements. The cells of `Hom(K_V, K_W)` are the
families of pairwise disjoint nonempty subsets of `W` indexed by `V`, and `Hom(K_V, K_W)` is the
deleted product of the simplices with vertex set `W`.

* `deletedProductCells X`: the deleted product of a family `X` of simplicial complexes with a
  common set of vertices, a complex of products of simplices; `deletedProductCells_top`: for the
  full simplex this is `Hom(K_V, K_W)`, and `HomComplex.HomSp.completeHomeomorph` is the
  corresponding statement for the spaces.
* `HomCell.dim_add_card_le`: the cells have dimension at most `n - m`; `HomCell.card_of_card_eq`:
  for `m = n` the complex consists of `n!` vertices.
* `HomComplex.HomSp.connGE_complete`: `Hom(K_V, K_W)` is `(n - m - 1)`-connected.
* `HomCell.sum_neg_one_pow_dim_complete`, `HomComplex.HomSp.eulerChar_complete`: its Euler
  characteristic is the number `homCompleteEuler m n`.
* `HomComplex.HomSp.nonempty_homotopyEquiv_sphereBouquet_complete`: for `m ≤ n` it is homotopy
  equivalent to a wedge of `homCompleteCount m n` spheres of dimension `n - m`, and
  `HomComplex.HomSp.eq_homCompleteCount` states that this number is unique.

The wedge is `TopCat.sphereBouquet k d`, the wedge of `k` spheres of dimension `d`; it is a point
for `k = 0`. For `m = 1` the complex is a simplex, and for `m = n` a set of `n!` points.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Definition 19.9 and Theorem
  19.10, p. 331; Proposition 19.11, pp. 332–333.
-/

@[expose] public section

noncomputable section

open Finset Topology
open scoped ContinuousMap Nat

namespace TopComb

/-! ### Deleted products -/

section DeletedProductCells

variable {V W : Type*}

/-- **The deleted product** of a family of simplicial complexes with common set of vertices `W`: the
products of simplices `∏ v, σ_v` with `σ_v ∈ X v` such that `σ_u ∩ σ_v = ∅` for `u ≠ v`. -/
def deletedProductCells (X : V → PreAbstractSimplicialComplex W) : ProductComplex V W where
  carrier := {η | (∀ v, (η v).1 ∈ X v) ∧ ∀ u v, u ≠ v → Disjoint (η u).1 (η v).1}
  lower' _ θ h hη := ⟨fun v => ((X v).isRelLowerSet_faces (hη.1 v)).2 (h v) (θ v).2,
    fun u v huv => (hη.2 u v huv).mono (h u) (h v)⟩

/-- The cells of the deleted product: products of pairwise disjoint simplices. -/
@[simp] theorem mem_deletedProductCells {X : V → PreAbstractSimplicialComplex W}
    {η : V → NonemptyFinset W} : η ∈ deletedProductCells X ↔
      (∀ v, (η v).1 ∈ X v) ∧ ∀ u v, u ≠ v → Disjoint (η u).1 (η v).1 := Iff.rfl

/-- The deleted product of equal complexes is the discrete configuration space. -/
theorem deletedProductCells_const (Δ : PreAbstractSimplicialComplex W) :
    deletedProductCells (fun _ : V => Δ) = discreteConfiguration V Δ := rfl

/-- **`Hom(K_V, K_W)` is the deleted product of the full simplices with vertex set `W`**, indexed by
`V`. -/
theorem deletedProductCells_top :
    deletedProductCells (fun _ : V => (⊤ : PreAbstractSimplicialComplex W)) =
      homCells (⊤ : SimpleGraph V).Adj (⊤ : SimpleGraph W).Adj := discreteConfiguration_top

end DeletedProductCells

/-! ### The cells -/

namespace ProductComplex

/-- The dimension of a cell plus the number of its factors is the sum of the numbers of elements of
the factors. -/
theorem dim_add_card {V W : Type*} [Fintype V] (η : V → NonemptyFinset W) :
    dim η + Fintype.card V = ∑ v, #(η v).1 := by
  rw [dim, ← card_univ, card_eq_sum_ones, ← sum_add_distrib]
  exact sum_congr rfl fun v _ => Nat.sub_add_cancel (η v).2.card_pos

end ProductComplex

namespace HomCell

open ProductComplex

variable {V W : Type*} [Fintype V] [Fintype W]

omit [Fintype W] in
/-- The union of the sets of a cell of `Hom(K_V, K_W)` has `dim η + |V|` elements. -/
theorem card_biUnion_complete [DecidableEq W]
    (η : HomCell (⊤ : SimpleGraph V).Adj (⊤ : SimpleGraph W).Adj) :
    #(univ.biUnion fun v => (η.1 v).1) = dim η.1 + Fintype.card V := by
  rw [dim_add_card, card_biUnion fun u _ v _ huv => mem_homCells_complete.1 η.2 u v huv]

/-- The cells of `Hom(K_V, K_W)` have dimension at most `|W| - |V|`. -/
theorem dim_add_card_le (η : HomCell (⊤ : SimpleGraph V).Adj (⊤ : SimpleGraph W).Adj) :
    dim η.1 + Fintype.card V ≤ Fintype.card W := by
  classical
  rw [← card_biUnion_complete]
  exact card_le_univ _

/-- The cell of `Hom(K_V, K_W)` given by a map `g : W → Option V` that takes every value `some v`:
the set at `v` is the fibre of `some v`. -/
def ofCoveringMap [DecidableEq V] (g : {g : W → Option V // ∀ v, ∃ w, g w = some v}) :
    HomCell (⊤ : SimpleGraph V).Adj (⊤ : SimpleGraph W).Adj :=
  ⟨fun v => ⟨({w | g.1 w = some v} : Finset W),
      (g.2 v).imp fun _ hw => mem_filter.2 ⟨mem_univ _, hw⟩⟩,
    mem_homCells_complete.2 fun _ _ huv => disjoint_left.2 fun _ hu hv => huv <|
      Option.some_injective _ ((mem_filter.1 hu).2.symm.trans (mem_filter.1 hv).2)⟩

omit [Fintype V] in
/-- The factor at `v` of the cell of `g` is the preimage of `some v`. -/
@[simp] theorem mem_ofCoveringMap [DecidableEq V]
    {g : {g : W → Option V // ∀ v, ∃ w, g w = some v}} {v : V} {w : W} :
    w ∈ ((ofCoveringMap g).1 v).1 ↔ g.1 w = some v := by
  simp [ofCoveringMap]

omit [Fintype V] in
/-- Every cell of `Hom(K_V, K_W)` is the cell of exactly one map `g`. -/
theorem ofCoveringMap_bijective [DecidableEq V] :
    Function.Bijective (ofCoveringMap (V := V) (W := W)) := by
  classical
  constructor
  · intro g g' h
    refine Subtype.ext (funext fun w => Option.ext fun v => ?_)
    rw [← mem_ofCoveringMap, ← mem_ofCoveringMap, h]
  · intro η
    have hη := mem_homCells_complete.1 η.2
    let g (w : W) : Option V := if h : ∃ v, w ∈ (η.1 v).1 then some h.choose else none
    have hg (w : W) (v : V) : g w = some v ↔ w ∈ (η.1 v).1 := by
      by_cases h : ∃ v, w ∈ (η.1 v).1
      · have h₁ : g w = some h.choose := dite_eq_left h
        rw [h₁, Option.some_inj]
        refine ⟨fun e => e ▸ h.choose_spec, fun hv => ?_⟩
        by_contra hne
        exact disjoint_left.1 (hη _ _ hne) h.choose_spec hv
      · have h₁ : g w = none := dite_eq_right h
        rw [h₁]
        exact iff_of_false (by simp) fun hv => h ⟨v, hv⟩
    refine ⟨⟨g, fun v => (η.1 v).2.imp fun w hw => (hg w v).2 hw⟩, ?_⟩
    refine Subtype.ext (funext fun v => Subtype.ext (Finset.ext fun w => ?_))
    rw [mem_ofCoveringMap]
    exact hg w v

/-- The dimension of the cell given by `g` is `#{w | g w ≠ none} - |V|`. -/
theorem dim_ofCoveringMap [DecidableEq V] (g : {g : W → Option V // ∀ v, ∃ w, g w = some v}) :
    dim (ofCoveringMap g).1 + Fintype.card V = #{w | g.1 w ≠ none} := by
  classical
  rw [← card_biUnion_complete]
  congr 1
  ext w
  simp [Option.ne_none_iff_exists']

/-- **The alternating number of the cells of `Hom(K_V, K_W)`** is the number
`homCompleteEuler |V| |W|`. -/
theorem sum_neg_one_pow_dim_complete
    [Fintype (HomCell (⊤ : SimpleGraph V).Adj (⊤ : SimpleGraph W).Adj)] :
    ∑ η : HomCell (⊤ : SimpleGraph V).Adj (⊤ : SimpleGraph W).Adj, (-1 : ℤ) ^ dim η.1 =
      homCompleteEuler (Fintype.card V) (Fintype.card W) := by
  classical
  have h₁ : ((-1 : ℤ) ^ Fintype.card V) * (-1) ^ Fintype.card V = 1 := by
    rw [← pow_add, Even.neg_one_pow (α := ℤ) ⟨_, rfl⟩]
  have h₂ (g : {g : W → Option V // ∀ v, ∃ w, g w = some v}) :
      (-1 : ℤ) ^ #{w | g.1 w ≠ none} = (-1) ^ Fintype.card V * (-1) ^ dim (ofCoveringMap g).1 := by
    rw [← dim_ofCoveringMap, pow_add, mul_comm]
  have h₃ := sum_neg_one_pow_coveringMaps V W
  rw [← sum_subtype_eq_sum_filter, subtype_univ, sum_congr rfl fun g _ => h₂ g, ← mul_sum] at h₃
  rw [← Fintype.sum_bijective _ ofCoveringMap_bijective _ _ fun _ => rfl]
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h₁) h₃

/-- If `|V| = |W|`, then all cells of `Hom(K_V, K_W)` are vertices. -/
theorem dim_eq_zero_of_card_eq (h : Fintype.card V = Fintype.card W)
    (η : HomCell (⊤ : SimpleGraph V).Adj (⊤ : SimpleGraph W).Adj) : dim η.1 = 0 := by
  have := dim_add_card_le η
  omega

/-- If `|V| = |W| = n`, then `Hom(K_V, K_W)` consists of `n!` vertices. -/
theorem card_of_card_eq (h : Fintype.card V = Fintype.card W) :
    Nat.card (HomCell (⊤ : SimpleGraph V).Adj (⊤ : SimpleGraph W).Adj) = (Fintype.card V)! := by
  classical
  let _ := Fintype.ofFinite (HomCell (⊤ : SimpleGraph V).Adj (⊤ : SimpleGraph W).Adj)
  have h₁ := sum_neg_one_pow_dim_complete (V := V) (W := W)
  rw [sum_congr rfl fun η _ => by rw [dim_eq_zero_of_card_eq h η, pow_zero], ← h,
    homCompleteEuler_self, sum_const, nsmul_one, card_univ, ← Nat.card_eq_fintype_card] at h₁
  exact_mod_cast h₁

end HomCell

/-! ### The homotopy type -/

namespace HomComplex.HomSp

open ProductComplex DeletedProduct

variable {V W : Type} [Fintype V] [Fintype W]

variable (V W) in
omit [Fintype V] in
/-- **`Hom(K_V, K_W)` is the deleted product of the simplex on `W`**, as a space. -/
def completeHomeomorph : HomSp (⊤ : SimpleGraph V).Adj (⊤ : SimpleGraph W).Adj ≃ₜ DP W V :=
  Homeomorph.setCongr homSet_top_completeGraph

omit [Fintype V] in
/-- The homeomorphism with the deleted product does not change the probability vectors. -/
@[simp] theorem completeHomeomorph_apply_val
    (x : HomSp (⊤ : SimpleGraph V).Adj (⊤ : SimpleGraph W).Adj) :
    (completeHomeomorph V W x).1 = x.pt := rfl

/-- `Hom(K_V, K_W)` is `(|W| - |V| - 1)`-connected. -/
theorem connGE_complete (h : Fintype.card V ≤ Fintype.card W) :
    ConnGE (HomSp (⊤ : SimpleGraph V).Adj (⊤ : SimpleGraph W).Adj)
      ((Fintype.card W : ℤ) - Fintype.card V - 1) :=
  (connGE_DP h).of_homeomorph (completeHomeomorph V W)

/-- `Hom(K_V, K_W)` has no cells of dimension greater than `|W| - |V|`. -/
theorem isEmpty_cell_complete {k : ℕ} (hk : Fintype.card W - Fintype.card V < k) :
    IsEmpty (Topology.RelCWComplex.cell
      (Set.univ : Set (HomSp (⊤ : SimpleGraph V).Adj (⊤ : SimpleGraph W).Adj)) k) := by
  refine ⟨fun c => ?_⟩
  let η := (cellEquiv k).symm c
  have h := HomCell.dim_add_card_le ⟨η.1, η.2.1⟩
  have h' : dim η.1 = k := η.2.2
  change dim η.1 + _ ≤ _ at h
  omega

/-- **The Euler characteristic of `Hom(K_V, K_W)`.** -/
theorem eulerChar_complete :
    TauCeti.eulerChar (HomSp (⊤ : SimpleGraph V).Adj (⊤ : SimpleGraph W).Adj) =
      homCompleteEuler (Fintype.card V) (Fintype.card W) := by
  classical
  let _ := Fintype.ofFinite (HomCell (⊤ : SimpleGraph V).Adj (⊤ : SimpleGraph W).Adj)
  rw [eulerChar_eq_sum, HomCell.sum_neg_one_pow_dim_complete]

/-- **Hom complexes of complete graphs are wedges of spheres.** For `|V| ≤ |W|` the space of
`Hom(K_V, K_W)` is homotopy equivalent to a wedge of `homCompleteCount |V| |W|` spheres of dimension
`|W| - |V|`. -/
theorem nonempty_homotopyEquiv_sphereBouquet_complete (h : Fintype.card V ≤ Fintype.card W) :
    Nonempty (HomSp (⊤ : SimpleGraph V).Adj (⊤ : SimpleGraph W).Adj ≃ₕ
      TopCat.sphereBouquet (homCompleteCount (Fintype.card V) (Fintype.card W))
        (Fintype.card W - Fintype.card V)) := by
  refine (nonempty_homotopyEquiv_sphereBouquet_iff (fun _ => isEmpty_cell_complete) ?_).2 ?_
  · convert connGE_complete h using 1
    push_cast [h]
    ring
  · rw [← TauCeti.eulerChar_eq_cwEulerChar (Homeomorph.Set.univ _).symm.toHomotopyEquiv,
      eulerChar_complete, homCompleteEuler_eq h]

/-- **The number of spheres is `homCompleteCount |V| |W|`**: if `Hom(K_V, K_W)` is homotopy
equivalent to a wedge of `k` spheres of dimension `|W| - |V|`, then `k` is this number. -/
theorem eq_homCompleteCount (h : Fintype.card V ≤ Fintype.card W) {k : ℕ}
    (e : HomSp (⊤ : SimpleGraph V).Adj (⊤ : SimpleGraph W).Adj ≃ₕ
      TopCat.sphereBouquet k (Fintype.card W - Fintype.card V)) :
    k = homCompleteCount (Fintype.card V) (Fintype.card W) :=
  sphereBouquet_count_unique e (nonempty_homotopyEquiv_sphereBouquet_complete h).some

end HomComplex.HomSp

end TopComb
