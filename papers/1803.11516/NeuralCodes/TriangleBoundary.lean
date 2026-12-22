module

public import NeuralCodes.TriangleLabels

/-!
# Abelian identities from integral two-cycles

Every assignment to the edge generators in an abelian group evaluates a triangle
word by summing the labels around its oriented boundary. Thus any integral cycle
gives an identity, with the triangle coefficients as exponents.
-/

@[expose] public section

namespace NeuralCodes.Cells

open TopComb TopComb.SetChain Finsupp Additive

variable {V : Type} [LinearOrder V] (K : AbstractSimplicialComplex V) (v : V)

private theorem oriented_bd {a b c : V} (hab : a < b) (hbc : b < c) :
    bdFace ℤ ({a, b, c} : Finset V) =
      single {b, c} 1 + (-single {a, c} 1 + single {a, b} 1) := by
  have hac := hab.trans hbc
  have ha : a ∉ ({b, c} : Finset V) := by simp [hab.ne, hac.ne]
  have hb : b ∉ ({c} : Finset V) := by simp [hbc.ne]
  have ha₀ : pos ({a, b, c} : Finset V) a = 0 := by
    simp [pos, Finset.filter_insert, Finset.filter_singleton, not_lt.mpr hab.le, not_lt.mpr hac.le]
  have hb₁ : pos ({a, b, c} : Finset V) b = 1 := by
    simp [pos, Finset.filter_insert, Finset.filter_singleton, hab, not_lt.mpr hbc.le]
  have hc₂ : pos ({a, b, c} : Finset V) c = 2 := by
    simp [pos, Finset.filter_insert, Finset.filter_singleton, hbc, hac, hab.ne]
  rw [bdFace, Finset.sum_insert ha, Finset.sum_pair hbc.ne]
  simp only [sgn, ha₀, hb₁, hc₂, Finset.erase_insert ha,
    Finset.erase_insert_of_ne hab.ne, Finset.erase_insert_of_ne hac.ne,
    Finset.erase_insert hb, Finset.erase_insert_of_ne hbc.ne, Finset.erase_singleton]
  simp

variable {G : Type} [CommGroup G] (f : FreeGroup (EdgeGen K v) →* G)

private noncomputable def edgeValue (s : Finset V) : Additive G :=
  if h : s.Nonempty then ofMul (f (edgeLetter K v (s.min' h) (s.max' h))) else 0

private theorem edgeValue_pair {a b : V} (hab : a < b) :
    edgeValue K v f {a, b} = ofMul (f (edgeLetter K v a b)) := by
  simp [edgeValue, min_eq_left hab.le, max_eq_right hab.le]

private theorem eval_boundary (s : Tri K) :
    linearCombination ℤ (edgeValue K v f) (bdFace ℤ s.val) = ofMul (f (triWord K v s)) := by
  obtain ⟨a, b, c, hab, hbc, he⟩ := tri_sorted K s
  rw [triWord_eq K v s hab hbc he, he, oriented_bd hab hbc]
  simp only [map_add, map_neg, linearCombination_single, one_smul, edgeValue_pair K v f hab,
    edgeValue_pair K v f hbc, edgeValue_pair K v f (hab.trans hbc), map_mul, map_inv,
    ofMul_mul, ofMul_inv]
  ac_rfl

private theorem eval_chain (c : Tri K →₀ ℤ) :
    linearCombination ℤ (edgeValue K v f) (bd ℤ (c.mapDomain Subtype.val)) =
      ofMul (c.prod fun j z => f (triWord K v j) ^ z) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [mapDomain_add, map_add, map_add, hx, hy,
      prod_add_index' (fun _ => zpow_zero _) (fun _ i j => zpow_add _ i j), ofMul_mul]
  | single s z =>
    rw [mapDomain_single, bd_single, map_smul, eval_boundary,
      prod_single_index (zpow_zero _), ofMul_zpow]

/-- The product of the triangle relators of an integral cycle vanishes in every
abelian target, for arbitrary images of the edge generators. -/
theorem cycle_abelian (c : Tri K →₀ ℤ) (hc : bd ℤ (c.mapDomain Subtype.val) = 0)
    (G : Type) [CommGroup G] (f : FreeGroup (EdgeGen K v) →* G) :
    c.prod (fun j z => f (triWord K v j) ^ z) = 1 := by
  rw [← ofMul_eq_zero, ← eval_chain, hc, map_zero]

end NeuralCodes.Cells
