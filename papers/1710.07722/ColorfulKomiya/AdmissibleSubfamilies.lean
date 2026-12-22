module

public import ColorfulKomiya.ProductSimplex

/-!
# Fractionally balanced hypergraphs and admissible subfamilies

Theorem 6.8 of arXiv:2011.01053 bounds the size of an admissible subfamily
of KKM covers of a product of simplices in terms of the matching number of
a fractionally balanced hypergraph. The factors can have different sizes.

Each cover contributes a vertex of an extra simplex. On the product with this
simplex, label the vertex `(i,v)` by the inverse image of the set indexed by `v`
in cover `i`. Applying Komiya's theorem at the center gives a common point.
The coefficients expressing the center as a convex combination of the selected
vertices give a balanced weight function on the corresponding tuples.
-/

@[expose] public section

noncomputable section

open Set Finset
open scoped Classical

namespace ColorfulKomiya.RainbowKKM

section Geometry

variable {ι : Type} {q : ι → ℕ}

/-- A tuple specifies one vertex from every factor. -/
abbrev Tuple (q : ι → ℕ) := (t : ι) → Fin (q t)

/-- The ambient Euclidean space with one coordinate for each vertex of each factor. -/
abbrev Space (q : ι → ℕ) := EuclideanSpace ℝ ((t : ι) × Fin (q t))

/-- The product of simplices with side sizes `q t`. -/
def product (q : ι → ℕ) : Set (Space q) :=
  {x | ∀ t, (∀ j, 0 ≤ x ⟨t, j⟩) ∧ ∑ j, x ⟨t, j⟩ = 1}

/-- The vertex with a unit mass at the selected entry of each row. -/
def vertex (v : Tuple q) : Space q := WithLp.toLp 2 fun p => if v p.1 = p.2 then 1 else 0

/-- The center of the product of simplices. -/
def center (q : ι → ℕ) : Space q := WithLp.toLp 2 fun p => 1 / (q p.1 : ℝ)

private theorem vertex_mem (v : Tuple q) : vertex v ∈ product q := by
  intro t
  refine ⟨fun j => ?_, ?_⟩
  · simp only [vertex, PiLp.toLp_apply]
    split_ifs <;> norm_num
  · simp [vertex]

private theorem center_mem (hq : ∀ t, 0 < q t) : center q ∈ product q := by
  intro t
  have h : (q t : ℝ) ≠ 0 := by exact_mod_cast (hq t).ne'
  refine ⟨fun j => by simp only [center, PiLp.toLp_apply]; positivity, ?_⟩
  simp [center, h]

variable [Fintype ι]

private def mass (x : Space q) (v : Tuple q) : ℝ := ∏ t, x ⟨t, v t⟩

private theorem mass_nonneg {x : Space q} (hx : x ∈ product q) (v : Tuple q) :
    0 ≤ mass x v := Finset.prod_nonneg fun t _ => (hx t).1 (v t)

variable [DecidableEq ι]

private theorem sum_mass {x : Space q} (hx : x ∈ product q) : ∑ v, mass x v = 1 := by
  have h := Finset.prod_univ_sum (fun t => (Finset.univ : Finset (Fin (q t))))
    (fun t j => x ⟨t, j⟩)
  rw [Fintype.piFinset_univ] at h
  exact h.symm.trans (Finset.prod_eq_one fun t _ => (hx t).2)

private theorem mass_marginal {x : Space q} (hx : x ∈ product q) (t : ι) (j : Fin (q t)) :
    ∑ v, mass x v * (vertex v) ⟨t, j⟩ = x ⟨t, j⟩ := by
  let f (s : ι) (a : Fin (q s)) : ℝ :=
    if s = t then (if (⟨s, a⟩ : Σ i, Fin (q i)) = ⟨t, j⟩ then x ⟨s, a⟩ else 0)
    else x ⟨s, a⟩
  have h := Finset.prod_univ_sum (fun s => (Finset.univ : Finset (Fin (q s)))) f
  rw [Fintype.piFinset_univ] at h
  have he : ∏ s, ∑ a, f s a = x ⟨t, j⟩ := by
    rw [Finset.prod_eq_single_of_mem t (Finset.mem_univ _)]
    · simp [f]
    · intro s _ hs
      simp only [f, hs, ↓reduceIte]
      exact (hx s).2
  rw [he] at h
  rw [h]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : v t = j
  · simp only [vertex, PiLp.toLp_apply, hv, ↓reduceIte, mul_one, mass]
    refine Finset.prod_congr rfl fun s _ => ?_
    by_cases hs : s = t
    · subst s
      simp [f, hv]
    · simp [f, hs]
  · simp only [vertex, PiLp.toLp_apply, hv, ↓reduceIte, mul_zero]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ t)
    simp [f, hv]

private theorem sum_mass_smul {x : Space q} (hx : x ∈ product q) :
    ∑ v, mass x v • vertex v = x := by
  refine PiLp.ext fun ⟨t, j⟩ => ?_
  change EuclideanSpace.proj (𝕜 := ℝ) ⟨t, j⟩ (∑ v, mass x v • vertex v) = x ⟨t, j⟩
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]
  exact mass_marginal hx t j

/-- The product of the simplices is a polytope, with the tuples as vertices. -/
theorem isPolytope_product (q : ι → ℕ) : Convex.IsPolytope (product q) := by
  have hc : Convex ℝ (product q) := by
    intro x hx y hy a b ha hb hab t
    refine ⟨fun j => add_nonneg (mul_nonneg ha ((hx t).1 j)) (mul_nonneg hb ((hy t).1 j)), ?_⟩
    change ∑ j, (a * x ⟨t,j⟩ + b * y ⟨t,j⟩) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, (hx t).2, (hy t).2]
    simpa using hab
  refine ⟨Finset.univ.image vertex, ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, image_univ]
  symm
  refine Set.Subset.antisymm (fun x hx => ?_) (convexHull_min ?_ hc)
  · exact mem_convexHull_of_exists_fintype _ _ (mass_nonneg hx) (sum_mass hx)
      (fun v => mem_range_self v) (sum_mass_smul hx)
  · rintro _ ⟨v, rfl⟩
    exact vertex_mem v

omit [Fintype ι] [DecidableEq ι] in
/-- The coordinates that vanish at `x` vanish on its minimal face. -/
private theorem zero_on_minimalFace {x y : Space q} (hx : x ∈ product q)
    (hy : y ∈ Convex.minimalFace (product q) x) (t : ι) (j : Fin (q t))
    (hz : x ⟨t, j⟩ = 0) : y ⟨t, j⟩ = 0 := by
  let F := {z ∈ product q | z ⟨t, j⟩ = 0}
  have hF : Convex.IsFace (product q) F := by
    intro _
    refine ⟨-EuclideanSpace.proj ⟨t, j⟩, Set.Subset.antisymm ?_ ?_⟩
    · rintro z ⟨hzP, he⟩
      refine ⟨hzP, fun w hw => ?_⟩
      change -w ⟨t, j⟩ ≤ -z ⟨t, j⟩
      rw [he]
      exact neg_le_neg ((hw t).1 j)
    · rintro z ⟨hzP, hmax⟩
      have h : -x ⟨t, j⟩ ≤ -z ⟨t, j⟩ := hmax _ hx
      exact ⟨hzP, le_antisymm ((neg_le_neg_iff.mp h).trans_eq hz) ((hzP t).1 j)⟩
  exact (Convex.minimalFace_subset hF ⟨hx, hz⟩ hy).2

private theorem vertex_mem_face {σ : Set (Space q)} (hσ : Convex.IsFace (product q) σ)
    {x : Space q} (hx : x ∈ σ) {v : Tuple q} (hv : ∀ t, 0 < x ⟨t, v t⟩) : vertex v ∈ σ := by
  have hP := hσ.subset hx
  refine mem_face_of_sum_smul hσ vertex_mem (mass_nonneg hP) (sum_mass hP)
    ((sum_mass_smul hP).symm ▸ hx) ?_
  exact Finset.prod_pos fun t _ => hv t

private theorem singleton_face (v : Tuple q) : Convex.IsFace (product q) {vertex v} := by
  have hm := Convex.isFace_minimalFace (isPolytope_product q) (vertex_mem v)
  have he : Convex.minimalFace (product q) (vertex v) = {vertex v} := by
    refine Set.Subset.antisymm (fun y hy => Set.mem_singleton_iff.mpr ?_)
      (Set.singleton_subset_iff.mpr (Convex.mem_minimalFace _ _))
    have hz (t : ι) (j : Fin (q t)) (hj : v t ≠ j) : y ⟨t, j⟩ = 0 :=
      zero_on_minimalFace (vertex_mem v) hy t j (by simp [vertex, hj])
    refine PiLp.ext fun ⟨t, j⟩ => ?_
    change y ⟨t, j⟩ = if v t = j then 1 else 0
    split_ifs with hj
    · subst j
      rw [← (hm.subset hy t).2]
      exact (Finset.sum_eq_single_of_mem (v t) (Finset.mem_univ _)
        (fun a _ ha => hz t a ha.symm)).symm
    · exact hz t j hj
  rw [he] at hm
  exact hm

/-- Definition 6.1 of arXiv:2011.01053 on a product of simplices.
The closed sets indexed by vertices in a face cover that face. -/
structure IsCover (A : Tuple q → Set (Space q)) : Prop where
  closed : ∀ v, IsClosed (A v)
  cover : ∀ σ, Convex.IsFace (product q) σ → ∀ x ∈ σ, ∃ v, vertex v ∈ σ ∧ x ∈ A v

/-- The face condition of Definition 6.1 of arXiv:2011.01053 can be tested by
choosing an active entry in every row. -/
theorem isCover_iff (A : Tuple q → Set (Space q)) :
    IsCover A ↔ (∀ v, IsClosed (A v)) ∧
      ∀ x ∈ product q, ∃ v, (∀ t, 0 < x ⟨t, v t⟩) ∧ x ∈ A v := by
  constructor
  · intro h
    refine ⟨h.closed, fun x hx => ?_⟩
    obtain ⟨v, hv, hA⟩ := h.cover _ (Convex.isFace_minimalFace (isPolytope_product q) hx)
      x (Convex.mem_minimalFace _ _)
    refine ⟨v, fun t => lt_of_le_of_ne ((hx t).1 _) ?_, hA⟩
    intro hz
    have he := zero_on_minimalFace hx hv t (v t) hz.symm
    simp [vertex] at he
  · rintro ⟨hc, h⟩
    refine ⟨hc, fun σ hσ x hx => ?_⟩
    obtain ⟨v, hv, hA⟩ := h x (hσ.subset hx)
    exact ⟨v, vertex_mem_face hσ hx hv, hA⟩

/-- Definition 1.2 of arXiv:2011.01053. The edges are tuples with one entry
in each of the given sides. We extend the weight by zero outside the edge set.
On each side the degrees are constant and the total weight is positive. -/
def FractionallyBalanced (H : Set (Tuple q)) : Prop :=
  ∃ w : Tuple q → ℝ, (∀ v, 0 ≤ w v) ∧ (∀ v, v ∉ H → w v = 0) ∧ 0 < ∑ v, w v ∧
    ∀ t (j : Fin (q t)), (∑ v with v t = j, w v) = (∑ v, w v) / q t

private theorem balanced_of_center {H : Set (Tuple q)} (w : Tuple q → ℝ)
    (hw : ∀ v, 0 ≤ w v) (hs : ∀ v, v ∉ H → w v = 0) (h1 : ∑ v, w v = 1)
    (hc : ∑ v, w v • vertex v = center q) : FractionallyBalanced H := by
  refine ⟨w, hw, hs, by rw [h1]; exact one_pos, fun t j => ?_⟩
  let L : Space q →L[ℝ] ℝ := EuclideanSpace.proj ⟨t, j⟩
  have h := congrArg L hc
  rw [map_sum] at h
  simp only [map_smul, smul_eq_mul] at h
  rw [h1, Finset.sum_filter]
  refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) h
  change (if v t = j then w v else 0) = w v * (if v t = j then 1 else 0)
  split_ifs <;> simp

/-- The complete partite hypergraph is fractionally balanced
(arXiv:2011.01053, Example 1.3(b)). -/
theorem fractionallyBalanced_univ (hq : ∀ t, 0 < q t) :
    FractionallyBalanced (Set.univ : Set (Tuple q)) := by
  have h := center_mem hq
  exact balanced_of_center _ (mass_nonneg h) (fun v hv => (hv (Set.mem_univ v)).elim)
    (sum_mass h) (sum_mass_smul h)

/-- The geometric step in Theorem 6.8 of arXiv:2011.01053. At some point of
the product, the tuples whose closed sets contain that point form a fractionally
balanced hypergraph. -/
theorem IsCover.exists_fractionallyBalanced {A : Tuple q → Set (Space q)}
    (hA : IsCover A) (hq : ∀ t, 0 < q t) :
    ∃ x ∈ product q, FractionallyBalanced {v | x ∈ A v} := by
  let P := product q
  have hP := isPolytope_product q
  let B (σ : Face P) := P ∩ ⋃ (v : Tuple q) (_ : σ.1 = {vertex v}), A v
  have hc (σ) : IsClosed (B σ) :=
    hP.isCompact.isClosed.inter (isClosed_iUnion_of_finite fun v =>
      isClosed_iUnion_of_finite fun _ => hA.closed v)
  have hcov (σ : Face P) : σ.1 ⊆ ⋃ (τ : Face P) (_ : τ.1 ⊆ σ.1), B τ := by
    intro x hx
    obtain ⟨v, hv, hvA⟩ := hA.cover _ σ.2.1 x hx
    let τ : Face P := ⟨{vertex v}, singleton_face v, Set.singleton_nonempty _⟩
    exact mem_iUnion₂.mpr ⟨τ, Set.singleton_subset_iff.mpr hv, σ.2.1.subset hx,
      mem_iUnion₂.mpr ⟨v, rfl, hvA⟩⟩
  let y (σ : Face P) := σ.2.2.some
  obtain ⟨σ, hconv, x, hx⟩ := TopComb.Polytope.colorful_komiya hP le_rfl
    (fun _ => y) (fun _ σ => σ.2.2.some_mem) (fun _ => B)
    (fun _ => hc) (fun _ => hcov) (center_mem hq)
  rw [mem_iInter] at hx
  choose v hv hA' using fun i => mem_iUnion₂.mp (hx i).2
  have hy (i) : y (σ i) = vertex (v i) := by
    have h : y (σ i) ∈ (σ i).1 := (σ i).2.2.some_mem
    rw [hv i] at h
    exact h
  simp only [hy] at hconv
  rw [convexHull_range_eq_exists_affineCombination] at hconv
  obtain ⟨s, w, hw, h1, hsum⟩ := hconv
  rw [Finset.affineCombination_eq_linear_combination _ _ _ h1] at hsum
  -- Collect the coefficients belonging to a repeated vertex.
  let W (u : Tuple q) := ∑ i ∈ s with v i = u, w i
  refine ⟨x, (hx 0).1, balanced_of_center W (fun u => ?_) (fun u hu => ?_)
    ((Finset.sum_fiberwise s v w).trans h1) ?_⟩
  · exact Finset.sum_nonneg fun i hi => hw i (Finset.mem_filter.mp hi).1
  · exact Finset.sum_eq_zero fun i hi =>
      (hu (show x ∈ A u from (Finset.mem_filter.mp hi).2 ▸ hA' i)).elim
  · refine Eq.trans ?_ ((Finset.sum_fiberwise s v (fun i => w i • vertex (v i))).trans hsum)
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold W
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]

end Geometry

section Subfamilies

variable {d n m : ℕ} {q : Fin d → ℕ}

/-- An extra side indexes the `n` covers, as in the proof of Theorem 6.8
of arXiv:2011.01053. Its index is `none`. The other indices are `some t`. -/
def sizes (n : ℕ) (q : Fin d → ℕ) : Option (Fin d) → ℕ
  | none => n
  | some t => q t

private theorem sizes_pos (hn : 0 < n) (hq : ∀ t, 0 < q t) :
    ∀ s, 0 < sizes n q s
  | none => hn
  | some t => hq t

/-- A matching of size `m` guaranteed in every fractionally balanced hypergraph
on sides of sizes `n,q₁,…,q_d`. Each column is injective, so no two selected
edges share any vertex. See Notation 1.4 of arXiv:2011.01053. -/
def MatchingBound (n : ℕ) (q : Fin d → ℕ) (m : ℕ) : Prop :=
  ∀ H : Set (Tuple (sizes n q)), FractionallyBalanced H →
    ∃ e : Fin m → Tuple (sizes n q), (∀ a, e a ∈ H) ∧
      ∀ t, Function.Injective (fun a => e a t)

/-- An admissible subfamily of size `m` in the sense of Definition 6.5
of arXiv:2011.01053. The injection selects distinct covers. The chosen
vertices are pairwise disjoint in each factor and their sets meet at `x`. -/
def HasAdmissible (A : Fin n → Tuple q → Set (Space q)) (m : ℕ) : Prop :=
  ∃ (i : Fin m ↪ Fin n) (v : Fin m → Tuple q) (x : Space q),
    x ∈ product q ∧ (∀ a, x ∈ A (i a) (v a)) ∧
      ∀ t, Function.Injective (fun a => v a t)

/-- Every family of `n` KKM covers has an admissible subfamily of size `m`
(Notation 6.6 of arXiv:2011.01053). -/
def AdmissibleBound (n : ℕ) (q : Fin d → ℕ) (m : ℕ) : Prop :=
  ∀ A : Fin n → Tuple q → Set (Space q), (∀ i, IsCover (A i)) → HasAdmissible A m

private def project (x : Space (sizes n q)) : Space q :=
  WithLp.toLp 2 fun p => x ⟨some p.1, p.2⟩

private theorem continuous_project : Continuous (project (n := n) (q := q)) := by
  unfold project
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p =>
    (continuous_apply (⟨some p.1, p.2⟩ : Σ t, Fin (sizes n q t))).comp (PiLp.continuous_ofLp 2 _))

private theorem project_mem {x : Space (sizes n q)} (hx : x ∈ product (sizes n q)) :
    project x ∈ product q := fun t => hx (some t)

/-- The threshold form of Theorem 6.8 of arXiv:2011.01053. Any matching bound
for the extra side and the original sides gives an admissible subfamily bound. -/
theorem admissibleBound_of_matchingBound (hn : 0 < n) (hq : ∀ t, 0 < q t)
    (hm : MatchingBound n q m) : AdmissibleBound n q m := by
  intro A hA
  let B (e : Tuple (sizes n q)) := project (n := n) ⁻¹' A (e none) (fun t => e (some t))
  have hB : IsCover B := by
    refine (isCover_iff _).mpr ⟨fun e => ((hA (e none)).closed _).preimage continuous_project,
      fun x hx => ?_⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      ((hx none).2.trans_ne one_ne_zero)
    obtain ⟨v, hv, hvA⟩ :=
      ((isCover_iff _).mp (hA i)).2 (project x) (project_mem hx)
    let e : Tuple (sizes n q) := fun
      | none => i
      | some t => v t
    refine ⟨e, ?_, hvA⟩
    rintro (_ | t)
    · exact lt_of_le_of_ne ((hx none).1 i) hi.symm
    · exact hv t
  obtain ⟨x, hx, hbal⟩ := hB.exists_fractionallyBalanced (sizes_pos hn hq)
  obtain ⟨e, he, hinj⟩ := hm _ hbal
  exact ⟨⟨fun a => e a none, hinj none⟩, fun a t => e a (some t),
    project x, project_mem hx, he, fun t => hinj (some t)⟩

/-- The largest guaranteed matching size from Notation 1.4 of arXiv:2011.01053. -/
def bm (n : ℕ) (q : Fin d → ℕ) : ℕ := Nat.findGreatest (MatchingBound n q) n

/-- The largest guaranteed admissible subfamily size from Notation 6.6
of arXiv:2011.01053. -/
def ad (n : ℕ) (q : Fin d → ℕ) : ℕ := Nat.findGreatest (AdmissibleBound n q) n

/-- The complete hypergraph bounds every guaranteed matching size by `n`,
so the search in `bm` gives the maximum in Notation 1.4 of arXiv:2011.01053. -/
theorem bm_isGreatest (hn : 0 < n) (hq : ∀ t, 0 < q t) :
    IsGreatest {m | MatchingBound n q m} (bm n q) := by
  have hzero : MatchingBound n q 0 := fun _ _ =>
    ⟨Fin.elim0, fun a => Fin.elim0 a, fun _ a => Fin.elim0 a⟩
  refine ⟨Nat.findGreatest_spec (Nat.zero_le _) hzero, fun m hm => ?_⟩
  obtain ⟨e, -, hinj⟩ := hm _ (fractionallyBalanced_univ (sizes_pos hn hq))
  have hle : m ≤ n := by
    have h : Function.Injective (fun a : Fin m => (e a none : Fin n)) := hinj none
    change m ≤ sizes n q none
    simpa using Fintype.card_le_of_injective _ h
  exact Nat.le_findGreatest hle (show MatchingBound n q m from hm)

/-- The bound `ad` is the maximum in Notation 6.6 of arXiv:2011.01053. -/
theorem ad_isGreatest (hn : 0 < n) (hq : ∀ t, 0 < q t) :
    IsGreatest {m | AdmissibleBound n q m} (ad n q) := by
  have hzero : AdmissibleBound n q 0 := admissibleBound_of_matchingBound hn hq
    (fun _ _ => ⟨Fin.elim0, fun a => Fin.elim0 a, fun _ a => Fin.elim0 a⟩)
  refine ⟨Nat.findGreatest_spec (Nat.zero_le _) hzero, fun m hm => ?_⟩
  have hall : IsCover (fun _ : Tuple q => (Set.univ : Set (Space q))) := by
    refine (isCover_iff _).mpr ⟨fun _ => isClosed_univ, fun x hx => ?_⟩
    have hpos (t) : ∃ j, 0 < x ⟨t, j⟩ := by
      obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        ((hx t).2.trans_ne one_ne_zero)
      exact ⟨j, lt_of_le_of_ne ((hx t).1 j) hj.symm⟩
    choose v hv using hpos
    exact ⟨v, hv, Set.mem_univ _⟩
  obtain ⟨i, -⟩ := hm (fun _ _ => Set.univ) (fun _ => hall)
  have hle : m ≤ n := by simpa using Fintype.card_le_of_injective i i.injective
  exact Nat.le_findGreatest hle (show AdmissibleBound n q m from hm)

/-- Theorem 6.8 of arXiv:2011.01053, *Fractionally balanced hypergraphs and
rainbow KKM theorems*. For arbitrary positive side sizes the guaranteed
admissible subfamily size is at least the guaranteed matching size. -/
theorem theorem_6_8 (hn : 0 < n) (hq : ∀ t, 0 < q t) : bm n q ≤ ad n q :=
  (ad_isGreatest hn hq).2
    (admissibleBound_of_matchingBound hn hq (bm_isGreatest hn hq).1)

end Subfamilies

end ColorfulKomiya.RainbowKKM
