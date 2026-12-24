module

public import TopComb.Mackey.CoefficientSystems.ExcisiveMaps
public import TopComb.Mackey.OrdinaryTheory.DiskFamilies
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Algebra.BigOperators.Field

/-!
# Families of simplices with their faces

For a pair `S` of discrete `G`-spaces the pair `simplexPair S K` is the product of `S` with the pair
`(Δⁿ, K)`, for the trivial action on the simplex. The subsets used are the boundary
`simplexFaces univ`, the union of the faces of codimension two `simplexFaces ∅`, and the unions
`simplexFaces s` of the latter with the faces opposite to the vertices in `s`.

* `TopComb.ExcisiveMaps.of_simplexPair`: relative homeomorphisms defined on `S × (Δⁿ, ∂Δⁿ)`;
* `TopComb.ExcisiveMaps.facePairMap`: the inclusion of the `j`-th face induces an isomorphism from
  `S × (Δⁿ, ∂Δⁿ)` to `S × (F_{s ∪ j}, F_s)`, `F_s = simplexFaces s`;
* `TopComb.simplexCollapse`: the degeneracies `Δⁿ⁺¹ → Δⁿ` as maps of pairs;
* `TopComb.simplexContraction`: the contraction of `(Δⁿ⁺¹, Λ₀)` to the vertex `0`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology
open Convexity (StdSimplex)

namespace TopComb

universe u

/-! ### The simplex -/

section Simplex

variable {n m : ℕ}

/-- A point of the simplex with given barycentric coordinates. -/
def simplexOfWeights (f : Fin (n + 1) → ℝ) (h0 : ∀ i, 0 ≤ f i) (h1 : ∑ i, f i = 1) :
    StdSimplex ℝ (Fin (n + 1)) where
  weights := Finsupp.equivFunOnFinite.symm f
  nonneg := h0
  total := (Finsupp.sum_fintype _ _ fun _ => rfl).trans h1

@[simp]
theorem simplexOfWeights_apply (f : Fin (n + 1) → ℝ) (h0 h1) (i) :
    (simplexOfWeights f h0 h1).weights i = f i :=
  rfl

theorem simplex_ext {t t' : StdSimplex ℝ (Fin (n + 1))} (h : ∀ i, t.weights i = t'.weights i) :
    t = t' :=
  StdSimplex.ext (Finsupp.ext h)

theorem simplex_sum (t : StdSimplex ℝ (Fin (n + 1))) : ∑ i, t.weights i = 1 :=
  (Finsupp.sum_fintype _ _ fun _ => rfl).symm.trans t.total

theorem continuous_simplex_iff {Z : Type*} [TopologicalSpace Z]
    {f : Z → StdSimplex ℝ (Fin (n + 1))} :
    Continuous f ↔ ∀ i, Continuous fun z => (f z).weights i :=
  (StdSimplex.isEmbedding_toFun_comp_weights (R := ℝ) (M := Fin (n + 1))).continuous_iff.trans
    continuous_pi_iff

theorem continuous_simplex_weights (i : Fin (n + 1)) :
    Continuous fun t : StdSimplex ℝ (Fin (n + 1)) => t.weights i :=
  continuous_simplex_iff.1 continuous_id i

theorem weights_map_eq_zero_iff {ι κ : Type} [Fintype ι] (f : ι → κ) (t : StdSimplex ℝ ι) (k : κ) :
    (t.map f).weights k = 0 ↔ ∀ a, f a = k → t.weights a = 0 := by
  classical
  have h : (t.map f).weights k = ∑ a, if f a = k then t.weights a else 0 := by
    rw [StdSimplex.weights_map, Finsupp.mapDomain_fintype, Finsupp.finsetSum_apply]
    exact Finset.sum_congr rfl fun a _ => Finsupp.single_apply
  rw [h, Finset.sum_eq_zero_iff_of_nonneg fun a _ => by split_ifs <;> simp]
  simp

theorem weights_map_of_injective {ι κ : Type} {f : ι → κ} (hf : Function.Injective f)
    (t : StdSimplex ℝ ι) (a : ι) : (t.map f).weights (f a) = t.weights a := by
  rw [StdSimplex.weights_map]
  exact Finsupp.mapDomain_apply_of_injective hf _ a

theorem simplex_map_injective {ι κ : Type} {f : ι → κ} (hf : Function.Injective f) :
    Function.Injective (StdSimplex.map (R := ℝ) f) := fun t t' h =>
  StdSimplex.ext (Finsupp.ext fun a => by
    rw [← weights_map_of_injective hf, h, weights_map_of_injective hf])

/-- The union of the faces opposite to the vertices in `s` and of all faces of codimension two. -/
def simplexFaces (s : Set (Fin (n + 1))) : Set (StdSimplex ℝ (Fin (n + 1))) :=
  {t | (∃ i ∈ s, t.weights i = 0) ∨ ∃ i j, i ≠ j ∧ t.weights i = 0 ∧ t.weights j = 0}

theorem simplexFaces_mono {s s' : Set (Fin (n + 1))} (h : s ⊆ s') :
    simplexFaces s ⊆ simplexFaces s' :=
  fun _ ht => ht.imp_left fun ⟨i, hi, h0⟩ => ⟨i, h hi, h0⟩

/-- The boundary of the simplex. -/
def simplexBoundary (n : ℕ) : Set (StdSimplex ℝ (Fin (n + 1))) := simplexFaces univ

theorem mem_simplexBoundary {t : StdSimplex ℝ (Fin (n + 1))} :
    t ∈ simplexBoundary n ↔ ∃ i, t.weights i = 0 :=
  ⟨fun h => h.elim (fun ⟨i, _, h0⟩ => ⟨i, h0⟩) fun ⟨i, _, _, h0, _⟩ => ⟨i, h0⟩,
    fun ⟨i, h0⟩ => .inl ⟨i, trivial, h0⟩⟩

theorem simplexFaces_subset (s : Set (Fin (n + 1))) : simplexFaces s ⊆ simplexBoundary n :=
  simplexFaces_mono (subset_univ s)

theorem isClosed_simplexFaces (s : Set (Fin (n + 1))) : IsClosed (simplexFaces s) := by
  have h : simplexFaces s = (⋃ i : s, {t | t.weights i = 0}) ∪
      ⋃ p : {p : Fin (n + 1) × Fin (n + 1) // p.1 ≠ p.2},
        {t | t.weights p.1.1 = 0} ∩ {t | t.weights p.1.2 = 0} := by
    ext t
    simp only [simplexFaces, mem_ofPred_eq, mem_union, mem_iUnion, mem_inter_iff, Subtype.exists,
      Prod.exists, exists_prop]
  rw [h]
  have hc (i : Fin (n + 1)) : IsClosed {t : StdSimplex ℝ (Fin (n + 1)) | t.weights i = 0} :=
    isClosed_eq (continuous_simplex_weights i) continuous_const
  exact (isClosed_iUnion_of_finite fun i => hc _).union
    (isClosed_iUnion_of_finite fun p => (hc _).inter (hc _))

theorem isClosed_simplexBoundary : IsClosed (simplexBoundary n) :=
  isClosed_simplexFaces univ

/-- The smallest barycentric coordinate. -/
def simplexMin (t : StdSimplex ℝ (Fin (n + 1))) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty t.weights

theorem simplexMin_le (t : StdSimplex ℝ (Fin (n + 1))) (i) : simplexMin t ≤ t.weights i :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem exists_simplexMin (t : StdSimplex ℝ (Fin (n + 1))) : ∃ i, simplexMin t = t.weights i :=
  (Finset.exists_mem_eq_inf' Finset.univ_nonempty t.weights).imp fun _ h => h.2

theorem simplexMin_nonneg (t : StdSimplex ℝ (Fin (n + 1))) : 0 ≤ simplexMin t := by
  obtain ⟨i, hi⟩ := exists_simplexMin t
  rw [hi]
  exact StdSimplex.weights_nonneg i

theorem continuous_simplexMin : Continuous (simplexMin (n := n)) :=
  Continuous.finset_inf'_apply _ fun i _ => continuous_simplex_weights i

/-- The amount which is subtracted from all coordinates in `simplexPush`. -/
def simplexShift (p : StdSimplex ℝ (Fin (n + 1)) × unitInterval) : ℝ :=
  p.2 * min (simplexMin p.1) (1 / (2 * (n + 1)))

theorem simplexShift_nonneg (p : StdSimplex ℝ (Fin (n + 1)) × unitInterval) : 0 ≤ simplexShift p :=
  mul_nonneg p.2.2.1 (le_min (simplexMin_nonneg _) (by positivity))

theorem simplexShift_le (p : StdSimplex ℝ (Fin (n + 1)) × unitInterval) (i) :
    simplexShift p ≤ p.1.weights i :=
  ((mul_le_of_le_one_left (le_min (simplexMin_nonneg _) (by positivity)) p.2.2.2).trans
    (min_le_left _ _)).trans (simplexMin_le _ i)

theorem half_le_shift (p : StdSimplex ℝ (Fin (n + 1)) × unitInterval) :
    1 / 2 ≤ 1 - (n + 1) * simplexShift p := by
  have h1 : simplexShift p ≤ 1 / (2 * (n + 1)) :=
    (mul_le_of_le_one_left (le_min (simplexMin_nonneg _) (by positivity)) p.2.2.2).trans
      (min_le_right _ _)
  have h2 : (n + 1 : ℝ) * simplexShift p ≤ (n + 1) * (1 / (2 * (n + 1))) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : (n + 1 : ℝ) * (1 / (2 * (n + 1))) = 1 / 2 := by field_simp
  linarith

/-- The radial deformation of the simplex which pushes a neighbourhood of the boundary into the
boundary. -/
def simplexPush (p : StdSimplex ℝ (Fin (n + 1)) × unitInterval) : StdSimplex ℝ (Fin (n + 1)) :=
  simplexOfWeights (fun i => (p.1.weights i - simplexShift p) / (1 - (n + 1) * simplexShift p))
    (fun i => div_nonneg (sub_nonneg.2 (simplexShift_le p i))
      (le_trans (by norm_num) (half_le_shift p)))
    (by
      have h := half_le_shift p
      rw [← Finset.sum_div, Finset.sum_sub_distrib, simplex_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      exact div_self (by linarith))

theorem continuous_simplexPush : Continuous (simplexPush (n := n)) := by
  have hs : Continuous (simplexShift (n := n)) :=
    (continuous_subtype_val.comp continuous_snd).mul
      ((continuous_simplexMin.comp continuous_fst).min continuous_const)
  refine continuous_simplex_iff.2 fun i => ?_
  refine Continuous.div (((continuous_simplex_weights i).comp continuous_fst).sub hs)
    (continuous_const.sub (continuous_const.mul hs)) fun p => ?_
  have h := half_le_shift p
  linarith

theorem simplexPush_eq_self {p : StdSimplex ℝ (Fin (n + 1)) × unitInterval}
    (h : simplexShift p = 0) : simplexPush p = p.1 :=
  simplex_ext fun i => by
    change (p.1.weights i - simplexShift p) / (1 - (n + 1) * simplexShift p) = _
    rw [h, mul_zero, sub_zero, sub_zero, div_one]

theorem simplexPush_zero (t : StdSimplex ℝ (Fin (n + 1))) : simplexPush (t, 0) = t :=
  simplexPush_eq_self (zero_mul _)

theorem simplexPush_boundary {t : StdSimplex ℝ (Fin (n + 1))} (h : t ∈ simplexBoundary n) (s) :
    simplexPush (t, s) = t := by
  obtain ⟨i, hi⟩ := mem_simplexBoundary.1 h
  have h0 : simplexMin t = 0 := le_antisymm (hi ▸ simplexMin_le t i) (simplexMin_nonneg t)
  refine simplexPush_eq_self ?_
  rw [simplexShift, h0, min_eq_left (by positivity), mul_zero]

/-- A neighbourhood of the boundary. -/
def simplexCollar (n : ℕ) : Set (StdSimplex ℝ (Fin (n + 1))) :=
  {t | ∃ i, t.weights i < 1 / (2 * (n + 1))}

theorem isOpen_simplexCollar : IsOpen (simplexCollar n) := by
  rw [simplexCollar, ofPred_exists]
  exact isOpen_iUnion fun i => isOpen_lt (continuous_simplex_weights i) continuous_const

theorem simplexBoundary_subset_collar : simplexBoundary n ⊆ simplexCollar n :=
  fun _ h =>
  (mem_simplexBoundary.1 h).imp fun i (hi : _ = 0) => hi.trans_lt (by positivity)

theorem simplexPush_collar_aux {t : StdSimplex ℝ (Fin (n + 1))} (h : t ∈ simplexCollar n) :
    simplexMin t < 1 / (2 * (n + 1)) := by
  obtain ⟨i, hi⟩ := h
  exact (simplexMin_le t i).trans_lt hi

theorem simplexPush_collar {t : StdSimplex ℝ (Fin (n + 1))} (h : t ∈ simplexCollar n) (s) :
    simplexPush (t, s) ∈ simplexCollar n := by
  have hm := simplexPush_collar_aux h
  obtain ⟨i, hi⟩ := exists_simplexMin t
  refine ⟨i, ?_⟩
  have hc : simplexShift (t, s) = s * simplexMin t := by rw [simplexShift, min_eq_left hm.le]
  change (t.weights i - simplexShift (t, s)) / (1 - (n + 1) * simplexShift (t, s)) < _
  have hd := half_le_shift (t, s)
  have h0 := simplexMin_nonneg t
  rw [div_lt_iff₀ (by linarith), ← hi, hc]
  have h3 : 1 / (2 * ((n : ℝ) + 1)) * (1 - (n + 1) * (s * simplexMin t)) =
      1 / (2 * (n + 1)) - s * simplexMin t / 2 := by field_simp
  rw [h3]
  have := mul_nonneg s.2.1 h0
  linarith

theorem simplexPush_one {t : StdSimplex ℝ (Fin (n + 1))} (h : t ∈ simplexCollar n) :
    simplexPush (t, 1) ∈ simplexBoundary n := by
  have hm := simplexPush_collar_aux h
  obtain ⟨i, hi⟩ := exists_simplexMin t
  refine mem_simplexBoundary.2 ⟨i, ?_⟩
  change (t.weights i - simplexShift (t, 1)) / (1 - (n + 1) * simplexShift (t, 1)) = 0
  rw [simplexShift, min_eq_left hm.le, ← hi]
  simp

/-- The straight-line contraction of the simplex to the vertex `0`. -/
def simplexLine (p : StdSimplex ℝ (Fin (n + 1)) × unitInterval) : StdSimplex ℝ (Fin (n + 1)) :=
  simplexOfWeights (fun i => (1 - p.2) * p.1.weights i + p.2 * (if i = 0 then 1 else 0))
    (fun i => add_nonneg (mul_nonneg (sub_nonneg.2 p.2.2.2) (StdSimplex.weights_nonneg i))
      (mul_nonneg p.2.2.1 (by split_ifs <;> norm_num)))
    (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, simplex_sum]; simp)

theorem continuous_simplexLine : Continuous (simplexLine (n := n)) :=
  continuous_simplex_iff.2 fun i => by
    change Continuous fun p : StdSimplex ℝ (Fin (n + 1)) × unitInterval =>
      (1 - (p.2 : ℝ)) * p.1.weights i + p.2 * (if i = 0 then 1 else 0)
    have := (continuous_simplex_weights i).comp
      (continuous_fst : Continuous fun p : StdSimplex ℝ (Fin (n + 1)) × unitInterval => p.1)
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul this).add
      ((continuous_subtype_val.comp continuous_snd).mul continuous_const)

theorem simplexLine_zero (t : StdSimplex ℝ (Fin (n + 1))) : simplexLine (t, 0) = t :=
  simplex_ext fun i => by simp [simplexLine]

/-- The horn of the faces which contain the vertex `0`. -/
def simplexHorn (n : ℕ) : Set (StdSimplex ℝ (Fin (n + 2))) := simplexFaces {0}ᶜ

theorem simplexHorn_iff {t : StdSimplex ℝ (Fin (n + 2))} :
    t ∈ simplexHorn n ↔ ∃ i, i ≠ 0 ∧ t.weights i = 0 := by
  refine ⟨?_, fun ⟨i, hi, h⟩ => .inl ⟨i, hi, h⟩⟩
  rintro (⟨i, hi, h⟩ | ⟨i, j, hij, hi, hj⟩)
  · exact ⟨i, hi, h⟩
  · by_cases h : i = 0
    · exact ⟨j, fun hj => hij (h.trans hj.symm), hj⟩
    · exact ⟨i, h, hi⟩

theorem simplexLine_horn {t : StdSimplex ℝ (Fin (n + 2))} (h : t ∈ simplexHorn n) (s) :
    simplexLine (t, s) ∈ simplexHorn n := by
  obtain ⟨i, hi, h⟩ := simplexHorn_iff.1 h
  exact simplexHorn_iff.2 ⟨i, hi, by simp [simplexLine, h, hi]⟩

theorem simplexLine_one (t : StdSimplex ℝ (Fin (n + 2))) : simplexLine (t, 1) ∈ simplexHorn n :=
  simplexHorn_iff.2 ⟨1, one_ne_zero, by simp [simplexLine]⟩

end Simplex

variable {G : Type u} [Group G]

open GSpacePair

/-! ### Products with simplices -/

/-- **The pair `S × (Δⁿ, K)`** for a pair `S` of `G`-spaces. -/
def simplexPair (S : GSpacePair G) {n : ℕ} (K : Set (StdSimplex ℝ (Fin (n + 1)))) :
    GSpacePair G where
  carrier := TrivialProd S.carrier (StdSimplex ℝ (Fin (n + 1)))
  sub := {x | x.1 ∈ S.sub ∨ x.2 ∈ K}
  smul_mem g _ hx := hx.imp_left (S.smul_mem g)

/-- The map of products induced by a map of pairs and a map of simplices. -/
def simplexPairMap {S T : GSpacePair G} (f : S ⟶ T) {n m : ℕ}
    {K : Set (StdSimplex ℝ (Fin (n + 1)))} {L : Set (StdSimplex ℝ (Fin (m + 1)))}
    (c : C(StdSimplex ℝ (Fin (n + 1)), StdSimplex ℝ (Fin (m + 1)))) (hc : MapsTo c K L) :
    simplexPair S K ⟶ simplexPair T L :=
  ⟨⟨fun x => (f.toMap x.1, c x.2), TrivialProd.continuous_mk
      (f.toMap.continuous.comp TrivialProd.continuous_fst)
      (c.continuous.comp TrivialProd.continuous_snd)⟩,
    fun g x => Prod.ext (f.map_smul g x.1) rfl, fun {_} hx => hx.imp (fun h => f.mapsTo h) (hc ·)⟩

theorem isClosed_simplexPair_sub (S : GSpacePair G) [DiscreteTopology S.carrier] {n : ℕ}
    {K : Set (StdSimplex ℝ (Fin (n + 1)))} (hK : IsClosed K) : IsClosed (simplexPair S K).sub :=
  ((isClosed_discrete S.sub).preimage TrivialProd.continuous_fst).union
    (hK.preimage TrivialProd.continuous_snd)

theorem simplexPair_smul_mem (S : GSpacePair G) {n : ℕ} (K : Set (StdSimplex ℝ (Fin (n + 1))))
    (g : G) (x : TrivialProd S.carrier (StdSimplex ℝ (Fin (n + 1))))
    (hx : x ∈ (simplexPair S K).sub) : g • x ∈ (simplexPair S K).sub :=
  (simplexPair S K).smul_mem g hx

/-- **Relative homeomorphisms defined on `S × (Δⁿ, ∂Δⁿ)`.** -/
theorem ExcisiveMaps.of_simplexPair {𝓦 : ∀ ⦃P Q : GSpacePair G⦄, (P ⟶ Q) → Prop}
    (h𝓦 : ExcisiveMaps 𝓦) (S : GSpacePair G) [DiscreteTopology S.carrier] {n : ℕ}
    {Q : GSpacePair G} (f : simplexPair S (simplexBoundary n) ⟶ Q) (hQs : IsClosed Q.sub)
    (hQ : ∀ V : Set Q.carrier, IsClosed (V ∩ Q.sub) → IsClosed (f.toMap ⁻¹' V) → IsClosed V)
    (hsub : ∀ s t, f.toMap (s, t) ∈ Q.sub → s ∈ S.sub ∨ t ∈ simplexBoundary n)
    (hinj : ∀ s t s' t', s ∉ S.sub → t ∉ simplexBoundary n →
      f.toMap (s, t) = f.toMap (s', t') → s = s' ∧ t = t')
    (hsurj : ∀ y, y ∉ Q.sub → ∃ s t, f.toMap (s, t) = y) : 𝓦 f := by
  classical
  let χ : S.carrier → unitInterval := fun s => if s ∈ S.sub then 0 else 1
  have hχ : Continuous χ := continuous_of_discreteTopology
  have hχs : ∀ s ∈ S.sub, χ s = 0 := fun s hs => ite_eq_left hs
  let H : TrivialProd S.carrier (StdSimplex ℝ (Fin (n + 1))) × unitInterval →
      TrivialProd S.carrier (StdSimplex ℝ (Fin (n + 1))) :=
    fun p => (p.1.1, simplexPush (p.1.2, p.2 * χ p.1.1))
  have hH : Continuous H := by
    refine TrivialProd.continuous_mk (TrivialProd.continuous_fst.comp continuous_fst)
      (continuous_simplexPush.comp ?_)
    exact (TrivialProd.continuous_snd.comp continuous_fst).prodMk
      (((continuous_subtype_val.comp continuous_snd).mul (continuous_subtype_val.comp
        (hχ.comp (TrivialProd.continuous_fst.comp continuous_fst)))).subtype_mk _)
  refine h𝓦.of_relativeHomeo f (isClosed_simplexPair_sub S isClosed_simplexBoundary) hQs hQ
    (fun x => hsub x.1 x.2) (fun x y hx h => ?_) (fun y hy => ?_) H hH (fun x => ?_)
    (fun g x t => ?_) (fun x hx t => ?_) {x | x.1 ∈ S.sub ∨ x.2 ∈ simplexCollar n} ?_
    (fun g x hx => hx.imp_left (S.smul_mem g))
    (fun x hx => hx.imp_right fun h => simplexBoundary_subset_collar h)
    (fun x hx t => hx.imp_right fun h => simplexPush_collar h _) fun x hx => ?_
  · have h' := hinj x.1 x.2 y.1 y.2 (fun h => hx (.inl h)) (fun h => hx (.inr h)) h
    exact Prod.ext h'.1 h'.2
  · obtain ⟨s, t, h⟩ := hsurj y hy
    exact ⟨(s, t), h⟩
  · change (x.1, simplexPush (x.2, 0 * χ x.1)) = x
    rw [zero_mul, simplexPush_zero]
    rfl
  · change (g • x.1, simplexPush (x.2, t * χ (g • x.1))) = (g • x.1, simplexPush (x.2, t * χ x.1))
    have : χ (g • x.1) = χ x.1 := by
      by_cases h : x.1 ∈ S.sub
      · rw [hχs _ h, hχs _ (S.smul_mem g h)]
      · have h' : g • x.1 ∉ S.sub := fun h' => h (by simpa using S.smul_mem g⁻¹ h')
        exact (ite_eq_right h').trans (ite_eq_right h).symm
    rw [this]
  · change (x.1, simplexPush (x.2, t * χ x.1)) = x
    rcases hx with hx | hx
    · rw [hχs _ hx, mul_zero, simplexPush_zero]
      rfl
    · rw [simplexPush_boundary hx]
      rfl
  · exact ((isOpen_discrete S.sub).preimage TrivialProd.continuous_fst).union
      (isOpen_simplexCollar.preimage TrivialProd.continuous_snd)
  · by_cases h : x.1 ∈ S.sub
    · exact .inl h
    · refine .inr ?_
      change simplexPush (x.2, 1 * χ x.1) ∈ _
      rw [show χ x.1 = 1 from ite_eq_right h, one_mul]
      exact simplexPush_one (hx.resolve_left h)

/-! ### Faces and degeneracies -/

section Faces

variable (S : GSpacePair G) {n : ℕ}

/-- The part `(S × F_t, S × F_s)` of the boundary, `s ⊆ t`, as the inner pair of a triple. -/
abbrev facesPair (s t : Set (Fin (n + 1))) : GSpacePair G :=
  (simplexPair S (simplexFaces s)).inner (simplexPair S (simplexFaces t)).sub
    (simplexPair_smul_mem S _)

theorem facePairMap_mem {t : Set (Fin (n + 2))} {j : Fin (n + 2)} (hj : j ∈ t)
    (x : StdSimplex ℝ (Fin (n + 1))) : x.map j.succAbove ∈ simplexFaces t :=
  .inl ⟨j, hj, (weights_map_eq_zero_iff _ _ _).2 fun a h => absurd h (j.succAbove_ne a)⟩

theorem facePairMap_boundary (s : Set (Fin (n + 2))) (j : Fin (n + 2))
    {x : StdSimplex ℝ (Fin (n + 1))} (hx : x ∈ simplexBoundary n) :
    x.map j.succAbove ∈ simplexFaces s := by
  obtain ⟨i, hi⟩ := mem_simplexBoundary.1 hx
  exact .inr ⟨j, j.succAbove i, (j.succAbove_ne i).symm,
    (weights_map_eq_zero_iff _ _ _).2 fun a h => absurd h (j.succAbove_ne a),
    by rwa [weights_map_of_injective j.succAbove_right_injective]⟩

/-- The inclusion of the `j`-th face `S × (Δⁿ, ∂Δⁿ) → S × (F_t, F_s)`, for `j ∈ t`. -/
def facePairMap (s t : Set (Fin (n + 2))) (j : Fin (n + 2)) (hj : j ∈ t) :
    simplexPair S (simplexBoundary n) ⟶ facesPair S s t :=
  ⟨⟨fun x => ⟨(x.1, x.2.map j.succAbove), .inr (facePairMap_mem hj x.2)⟩,
      (TrivialProd.continuous_mk TrivialProd.continuous_fst ((StdSimplex.continuous_map ℝ _).comp
        TrivialProd.continuous_snd)).subtype_mk _⟩, fun _ _ => rfl,
    fun {_} hx => hx.imp_right (facePairMap_boundary s j)⟩

/-- **The faces in the boundary.** For `j ∉ s` the inclusion of the `j`-th face
`S × (Δⁿ, ∂Δⁿ) → S × (F_{s ∪ j}, F_s)` belongs to every class of maps as in
`TopComb.ExcisiveMaps`. -/
theorem ExcisiveMaps.facePairMap {𝓦 : ∀ ⦃P Q : GSpacePair G⦄, (P ⟶ Q) → Prop}
    (h𝓦 : ExcisiveMaps 𝓦) [DiscreteTopology S.carrier] {s : Set (Fin (n + 2))} {j : Fin (n + 2)}
    (hj : j ∉ s) {t : Set (Fin (n + 2))} (ht : t = insert j s) :
    𝓦 (facePairMap S s t j (ht ▸ mem_insert j s)) := by
  subst ht
  let c : TrivialProd S.carrier (StdSimplex ℝ (Fin (n + 1))) →
      TrivialProd S.carrier (StdSimplex ℝ (Fin (n + 2))) := fun x => (x.1, x.2.map j.succAbove)
  have : T2Space (StdSimplex ℝ (Fin (n + 2))) :=
    (StdSimplex.isEmbedding_toFun_comp_weights (R := ℝ) (M := Fin (n + 2))).t2Space
  have hc : IsClosedEmbedding c :=
    IsClosedEmbedding.prodMap (f := id) .id ((StdSimplex.continuous_map ℝ _).isClosedEmbedding
      (simplex_map_injective j.succAbove_right_injective))
  have hw (t : StdSimplex ℝ (Fin (n + 1))) (a) :
      (t.map j.succAbove).weights (j.succAbove a) = t.weights a :=
    weights_map_of_injective j.succAbove_right_injective t a
  refine h𝓦.of_simplexPair S _ ((isClosed_simplexPair_sub S (isClosed_simplexFaces s)).preimage
    continuous_subtype_val) (fun V h1 h2 => ?_) (fun a t h => ?_) (fun a t a' t' _ _ h => ?_)
    fun y hy => ?_
  · have hV : V = (V ∩ (facesPair S s (insert j s)).sub) ∪ Subtype.val ⁻¹' (c ''
        ((TopComb.facePairMap S s (insert j s) j (mem_insert j s)).toMap ⁻¹' V)) := by
      ext y
      constructor
      · intro hy
        by_cases hs : y ∈ (facesPair S s (insert j s)).sub
        · exact .inl ⟨hy, hs⟩
        · obtain ⟨⟨a, t⟩, hy'⟩ := y
          have ha : a ∉ S.sub := fun h => hs (.inl h)
          have ht : t ∉ simplexFaces s := fun h => hs (.inr h)
          obtain ⟨t, rfl⟩ : t ∈ range (StdSimplex.map j.succAbove) := by
            rw [StdSimplex.mem_range_map_iff]
            intro i hi
            obtain rfl : i = j := by
              by_contra h
              exact hi (Fin.exists_succAbove_eq h)
            rcases hy'.resolve_left ha with ⟨k, hk, h0⟩ | h
            · rcases hk with rfl | hk
              · exact h0
              · exact absurd (.inl ⟨k, hk, h0⟩) ht
            · exact absurd (.inr h) ht
          exact .inr ⟨(a, t), hy, rfl⟩
      · rintro (hy | ⟨x, hx, hxy⟩)
        · exact hy.1
        · exact (Subtype.ext hxy : (TopComb.facePairMap S s (insert j s) j
            (mem_insert j s)).toMap x = y) ▸ hx
    rw [hV]
    exact h1.union ((hc.isClosedMap _ h2).preimage continuous_subtype_val)
  · refine (h : a ∈ S.sub ∨ t.map j.succAbove ∈ simplexFaces s).imp_right ?_
    rintro (⟨i, hi, h0⟩ | ⟨i, i', hii, h0, h0'⟩)
    · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq (fun h => hj (h ▸ hi) : i ≠ j)
      exact mem_simplexBoundary.2 ⟨b, (hw t b).symm.trans h0⟩
    · by_cases h : i = j
      · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq (fun h' => hii (h.trans h'.symm) : i' ≠ j)
        exact mem_simplexBoundary.2 ⟨b, (hw t b).symm.trans h0'⟩
      · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq h
        exact mem_simplexBoundary.2 ⟨b, (hw t b).symm.trans h0⟩
  · have h' := hc.injective (congrArg Subtype.val h : c (a, t) = c (a', t'))
    exact ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩
  · obtain ⟨⟨a, t⟩, hy'⟩ := y
    have ha : a ∉ S.sub := fun h => hy (.inl h)
    have ht : t ∉ simplexFaces s := fun h => hy (.inr h)
    obtain ⟨t, rfl⟩ : t ∈ range (StdSimplex.map j.succAbove) := by
      rw [StdSimplex.mem_range_map_iff]
      intro i hi
      obtain rfl : i = j := by
        by_contra h
        exact hi (Fin.exists_succAbove_eq h)
      rcases hy'.resolve_left ha with ⟨k, hk, h0⟩ | h
      · rcases hk with rfl | hk
        · exact h0
        · exact absurd (.inl ⟨k, hk, h0⟩) ht
      · exact absurd (.inr h) ht
    exact ⟨a, t, rfl⟩

theorem simplexDegeneracy_boundary (i : Fin (n + 1)) {x : StdSimplex ℝ (Fin (n + 2))}
    (hx : x ∈ simplexFaces ∅) : x.map i.predAbove ∈ simplexBoundary n := by
  obtain ⟨a, b, hab, ha, hb⟩ := hx.resolve_left fun ⟨_, h, _⟩ => h
  have h1 (c d : Fin (n + 2)) (h : i.predAbove c = i.predAbove d) :
      c = d ∨ (c = i.castSucc ∧ d = i.succ) ∨ c = i.succ ∧ d = i.castSucc := by
    simp only [Fin.predAbove, Fin.lt_def, Fin.ext_iff] at h ⊢
    split_ifs at h <;> simp at h ⊢ <;> grind
  by_cases h : a = i.castSucc ∨ a = i.succ
  · by_cases h' : b = i.castSucc ∨ b = i.succ
    · refine mem_simplexBoundary.2 ⟨i, (weights_map_eq_zero_iff _ _ _).2 fun c hc => ?_⟩
      have := h1 c i.castSucc (hc.trans (by simp))
      grind
    · refine mem_simplexBoundary.2 ⟨i.predAbove b, (weights_map_eq_zero_iff _ _ _).2 fun c hc => ?_⟩
      have := h1 c b hc
      grind
  · refine mem_simplexBoundary.2 ⟨i.predAbove a, (weights_map_eq_zero_iff _ _ _).2 fun c hc => ?_⟩
    have := h1 c a hc
    grind

/-- **The degeneracy** `S × (∂Δⁿ⁺¹, F_∅) → S × (Δⁿ, ∂Δⁿ)` which identifies the vertices `i` and
`i + 1`. -/
def simplexCollapse (i : Fin (n + 1)) :
    facesPair S ∅ (univ : Set (Fin (n + 2))) ⟶ simplexPair S (simplexBoundary n) :=
  ⟨⟨fun x => (x.1.1, x.1.2.map i.predAbove), TrivialProd.continuous_mk
      (TrivialProd.continuous_fst.comp continuous_subtype_val) ((StdSimplex.continuous_map ℝ _).comp
        (TrivialProd.continuous_snd.comp continuous_subtype_val))⟩, fun _ _ => rfl,
    fun {_} hx => hx.imp_right (simplexDegeneracy_boundary i)⟩

theorem facePairMap_collapse_castSucc (i : Fin (n + 1)) :
    facePairMap S ∅ univ i.castSucc trivial ≫ simplexCollapse S i = 𝟙 _ :=
  hom_ext fun x => Prod.ext rfl ((StdSimplex.map_map _ _ _).trans (by
    simp only [Fin.predAbove_succAbove]
    exact StdSimplex.map_id x.2))

theorem facePairMap_collapse_succ (i : Fin (n + 1)) :
    facePairMap S ∅ univ i.succ trivial ≫ simplexCollapse S i = 𝟙 _ :=
  hom_ext fun x => Prod.ext rfl ((StdSimplex.map_map _ _ _).trans (by
    have h : (fun a => i.predAbove (i.succ.succAbove a)) = id := funext fun a => by
      simp only [Fin.predAbove, Fin.succAbove, Fin.lt_def, Fin.ext_iff, id]
      split_ifs <;> simp_all <;> grind
    rw [h]
    exact StdSimplex.map_id x.2))

theorem facePairMap_collapse_mem {i : Fin (n + 1)} {j : Fin (n + 2)} (h0 : j ≠ i.castSucc)
    (h1 : j ≠ i.succ) (x : (simplexPair S (simplexBoundary n)).carrier) :
    (facePairMap S ∅ univ j trivial ≫ simplexCollapse S i).toMap x ∈
      (simplexPair S (simplexBoundary n)).sub := by
  refine .inr (mem_simplexBoundary.2 ⟨i.predAbove j, ?_⟩)
  change ((x.2.map j.succAbove).map i.predAbove).weights _ = 0
  rw [StdSimplex.map_map, weights_map_eq_zero_iff]
  intro a ha
  refine absurd ha ?_
  have := j.succAbove_ne a
  revert this ha
  generalize j.succAbove a = c
  intro ha hc
  simp only [Fin.predAbove, Fin.lt_def, Fin.ext_iff, ne_eq, Fin.val_succ, Fin.val_castSucc]
    at ha hc h0 h1
  split_ifs at ha <;> simp at ha <;> grind

/-- A map of pairs which maps everything into the subspace factors through `(P, P)`. -/
def intoSub {P Q : GSpacePair G} (f : P ⟶ Q) (h : ∀ x, f.toMap x ∈ Q.sub) :
    P.replaceSub univ (fun _ _ _ => trivial) ⟶ Q :=
  ⟨f.toMap, f.map_smul, fun {x} _ => h x⟩

theorem toReplaceSub_intoSub {P Q : GSpacePair G} (f : P ⟶ Q) (h : ∀ x, f.toMap x ∈ Q.sub) :
    P.toReplaceSub univ (fun _ _ _ => trivial) (subset_univ _) ≫ intoSub f h = f :=
  rfl

/-- **The horn is a deformation retract**: the identity of `S × (Δⁿ⁺¹, Λ₀)` is homotopic to a map
into `S × Λ₀`. -/
theorem simplexContraction (n : ℕ) :
    ∃ f : simplexPair S (simplexHorn n) ⟶ simplexPair S (simplexHorn n),
      GHomotopic (𝟙 _) f ∧ ∀ x, f.toMap x ∈ (simplexPair S (simplexHorn n)).sub := by
  refine ⟨simplexPairMap (𝟙 S) ⟨fun t => simplexLine (t, 1), by
      exact continuous_simplexLine.comp (by fun_prop)⟩ fun t h => simplexLine_horn h 1,
    ⟨⟨⟨fun x => (x.1.1, simplexLine (x.1.2, x.2)), ?_⟩, fun _ _ => rfl, fun {x} hx =>
      hx.imp_right fun h => simplexLine_horn h _⟩, ?_, rfl⟩, fun x => .inr (simplexLine_one _)⟩
  · exact TrivialProd.continuous_mk (TrivialProd.continuous_fst.comp continuous_fst)
      (continuous_simplexLine.comp
        ((TrivialProd.continuous_snd.comp continuous_fst).prodMk continuous_snd))
  · exact hom_ext fun x => Prod.ext rfl (simplexLine_zero x.2)

end Faces

end TopComb
