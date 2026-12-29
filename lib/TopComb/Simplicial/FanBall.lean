module

public import TopComb.Simplicial.FanLemma

/-!
# Ky Fan's combinatorial lemma for triangulated balls

K. Fan, *A generalization of Tucker's combinatorial lemma with topological applications*, Ann. of
Math. 56 (1952), 431–437, first form of the combinatorial lemma, for every triangulation `T` of the
ball `Bⁿ` that is antipodally symmetric on the boundary (`TopComb.BallTriangulation`). Let the
vertices have nonzero integer labels such that antipodal vertices of the boundary have opposite
labels and no edge has two opposite labels. Then the number of `n`-simplices with labels
`{k₀, -k₁, k₂, …, (-1)ⁿ kₙ}` or `{-k₀, k₁, -k₂, …, -(-1)ⁿ kₙ}`, `0 < k₀ < ⋯ < kₙ`, is odd.

* `TopComb.BallTriangulation.odd_ncard_alternating`: this statement;
* `TopComb.BallTriangulation.odd_ncard_add_ncard`: the same with the two numbers added;
* `TopComb.BallTriangulation.succ_le_of_labels`: for labels among `±1, …, ±m` this gives
  `m ≥ n + 1`.

The boundary of the chain of all `n`-simplices is the chain of all `(n - 1)`-simplices of the
boundary (`TopComb.DegreeModTwo.bd_faceChain_K`). The number of positive alternating simplices in
the boundary of a chain has the parity of the number of positive or negative alternating simplices
in the chain (`TopComb.Fan.count_bd_eq_add`), and for the boundary sphere the number is odd by the
combinatorial lemma for spheres (`TopComb.SphereTriangulation.count_topChain`), applied to the
boundary as a triangulated sphere (`TopComb.BallTriangulation.boundarySphere`).
-/

@[expose] public section

noncomputable section

open Finset Function AbstractSimplicialComplex Metric TopComb.Examples TopComb.SetChain
  TopComb.SphereCycles

namespace TopComb

namespace Fan

variable {W : Type*} [LinearOrder W]

/-- The number of positive alternating simplices in the boundary of a chain has the parity of the
number of simplices in the chain that are positive or negative alternating. -/
theorem count_bd_eq_add {l : W → ℤ} {c : Finset W →₀ ZMod 2}
    (hc : ∀ s, c s ≠ 0 → ∀ v ∈ s, ∀ w ∈ s, l v + l w ≠ 0) :
    count l (bd (ZMod 2) c) = count l c + count (fun v => -l v) c := by
  classical
  have hlin : ∀ s : Finset W, (∀ v ∈ s, ∀ w ∈ s, l v + l w ≠ 0) →
      count l (bd (ZMod 2) (Finsupp.single s 1)) =
        count l (Finsupp.single s 1) + count (fun v => -l v) (Finsupp.single s 1) := by
    intro s hs
    have hcomp : (fun v => -l v) = Neg.neg ∘ l := rfl
    simp only [count, LinearMap.comp_apply]
    rw [← bd_pushTwo, hcomp, ← pushTwo_comp, pushTwo_single, one_smul]
    by_cases hinj : Set.InjOn l ↑s
    · rw [pushFace_of_injOn hinj, bd_single_one, altCount_bdFace, altCount_single, pushTwo_single,
        pushFace_of_injOn neg_injective.injOn, one_smul, altCount_single]
      simp only [Finset.forall_mem_image]
      exact fun v hv w hw => hs v hv w hw
    · rw [pushFace_of_not_injOn hinj]
      simp
  rw [← Finsupp.sum_single c]
  simp only [Finsupp.sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs => ?_
  have h1 : c s = 1 := by
    have := Finsupp.mem_support_iff.1 hs
    generalize c s = a at this
    revert a
    decide
  rw [h1]
  exact hlin s (hc s (Finsupp.mem_support_iff.1 hs))

/-- The boundary of a vertex is the empty simplex, which is alternating. -/
theorem count_bd_vertex (l : W → ℤ) (v : W) :
    count l (bd (ZMod 2) (Finsupp.single {v} 1)) = 1 := by
  rw [bd_single_one, bdFace_zmodTwo, Finset.sum_singleton, Finset.erase_singleton, count,
    LinearMap.comp_apply, pushTwo_single, pushFace_of_injOn (by simp), one_smul,
    Finset.image_empty, altCount_single, ind_empty]

omit [LinearOrder W] in
/-- The number of positive alternating faces with `j` vertices as the value of `count` on the sum of
all faces with `j` vertices. -/
theorem natCast_ncard_eq_count [Fintype W] (S : PreAbstractSimplicialComplex W) (l : W → ℤ)
    (j : ℕ) : ({σ | σ ∈ S ∧ #σ = j ∧ PosAlternating l σ}.ncard : ZMod 2) =
      count l (faceChain S j) := by
  classical
  have hset : {σ | σ ∈ S ∧ #σ = j ∧ PosAlternating l σ} =
      ↑((faceChain S j).support.filter fun s => PosAlternating l s) := by
    ext σ
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finsupp.mem_support_iff, faceChain_apply,
      ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not, and_assoc]
  rw [hset, Set.ncard_coe_finset]
  conv_rhs => rw [← Finsupp.sum_single (faceChain S j)]
  rw [Finsupp.sum, map_sum, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [DegreeModTwo.faceChain_eq_one (Finsupp.mem_support_iff.1 hs), count, LinearMap.comp_apply,
    pushTwo_single, one_smul]
  by_cases hinj : Set.InjOn l ↑s
  · rw [pushFace_of_injOn hinj, altCount_single, ind]
    simp [posAlternating_iff, hinj]
  · rw [pushFace_of_not_injOn hinj, map_zero]
    simp [posAlternating_iff, hinj]

/-- A nonempty simplex without opposite labels is not positive and negative alternating. -/
theorem not_posAlternating_neg {V : Type*} {l : V → ℤ} {σ : Finset V} (hσ : σ.Nonempty)
    (h : PosAlternating l σ) : ¬ PosAlternating (fun v => -l v) σ := by
  classical
  intro h'
  obtain ⟨-, h1⟩ := posAlternating_iff.1 h
  obtain ⟨-, h2⟩ := posAlternating_iff.1 h'
  obtain ⟨v, hv⟩ := hσ
  have h3 := h1 _ (Finset.mem_image_of_mem l hv)
  have h4 : Alt ((σ.image l).image Neg.neg) := by
    rwa [Finset.image_image]
  have h5 := alt_image_neg.1 h4 _ (Finset.mem_image_of_mem l hv)
  exact lt_asymm h3 h5

end Fan

namespace BallTriangulation

open Fan

section BoundarySphere

variable {n : ℕ} {V : Type*} [LinearOrder V] [Fintype V] (T : BallTriangulation n V)

theorem exists_vertEmb_eq_nu (i : Fin (nVerts T.boundary)) :
    ∃ j, vertEmb T.boundary j = T.ν (vertEmb T.boundary i) :=
  exists_vertEmb_eq (by
    have h := T.map_boundary _ (vertEmb_mem T.boundary i)
    exact (congrArg (· ∈ T.boundary)
      (@Finset.image_singleton _ _ (Classical.decEq V) T.ν (vertEmb T.boundary i))).mp h)

/-- The antipodal map on the numbered vertices of the boundary. -/
def boundaryNu (i : Fin (nVerts T.boundary)) : Fin (nVerts T.boundary) :=
  (T.exists_vertEmb_eq_nu i).choose

theorem vertEmb_boundaryNu (i : Fin (nVerts T.boundary)) :
    vertEmb T.boundary (T.boundaryNu i) = T.ν (vertEmb T.boundary i) :=
  (T.exists_vertEmb_eq_nu i).choose_spec

/-- The part of the realization on the boundary faces is the sphere. -/
def boundaryHomeomorph : {x : T.K.Realization // x.1.support ∈ T.boundary} ≃ₜ
    sphere (0 : EuclideanSpace ℝ (Fin n)) 1 where
  toFun x := ⟨(T.h x.1 : EuclideanSpace ℝ (Fin n)),
    mem_sphere_zero_iff_norm.2 ((T.norm_eq_one_iff x.1).2 x.2)⟩
  invFun y := ⟨T.h.symm ⟨y.1, sphere_subset_closedBall y.2⟩,
    (T.norm_eq_one_iff _).1 (by
      rw [Homeomorph.apply_symm_apply]
      exact mem_sphere_zero_iff_norm.1 y.2)⟩
  left_inv x := Subtype.ext (T.h.symm_apply_apply x.1)
  right_inv y := Subtype.ext (by simp)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The boundary of a triangulated ball as an antipodally symmetric triangulation of the sphere, on
the vertices of the boundary in increasing order. -/
def boundarySphere : SphereTriangulation n (Fin (nVerts T.boundary)) where
  K := onVerts T.boundary
  h := (onVertsHomeomorph T.boundary_le).trans T.boundaryHomeomorph
  ν := T.boundaryNu
  map_faces σ hσ := by
    rw [mem_onVerts] at hσ ⊢
    refine (congrArg (· ∈ T.boundary) ?_).mpr (T.map_boundary _ hσ)
    ext v
    simp only [Finset.mem_map, Finset.mem_image, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨_, ⟨i, hi, rfl⟩, (T.vertEmb_boundaryNu i).symm⟩
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨_, ⟨i, hi, rfl⟩, T.vertEmb_boundaryNu i⟩
  equivariant p q hpq := by
    have h1 : ∀ x, (onVertsHomeomorph T.boundary_le x).1.1 =
        Finsupp.mapDomain (vertEmb T.boundary) x.1 := fun x =>
      PreAbstractSimplicialComplex.realizationRelabelingHomeomorph_val _ _ _ rfl _ x
    have h2 : (onVertsHomeomorph T.boundary_le q).1.1 =
        Finsupp.mapDomain T.ν (onVertsHomeomorph T.boundary_le p).1.1 := by
      rw [h1, h1, hpq, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
      congr 1
      funext i
      exact T.vertEmb_boundaryNu i
    have h3 := congrArg Subtype.val
      (T.equivariant _ _ (onVertsHomeomorph T.boundary_le p).2 h2)
    exact Subtype.ext h3

end BoundarySphere

variable {n : ℕ} {V : Type*} (T : BallTriangulation n V) (l : V → ℤ)

/-- The parity of the positive alternating simplices of the boundary. -/
theorem count_boundary [LinearOrder V] [Fintype V] {m : ℕ} (T : BallTriangulation (m + 1) V)
    (hl : ∀ v, {v} ∈ T.boundary → l (T.ν v) = -l v)
    (hc : ∀ s ∈ T.boundary, ∀ v ∈ s, ∀ w ∈ s, l v + l w ≠ 0) :
    count l (faceChain T.boundary (m + 1)) = 1 := by
  classical
  have hpush : ∀ c : Finset (Fin (nVerts T.boundary)) →₀ ZMod 2,
      cmap (ZMod 2) (vertEmb T.boundary) c = pushTwo (vertEmb T.boundary) c := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | single s a =>
      rw [cmap_single, pushTwo_single, pushFace_of_injOn (vertEmb T.boundary).injective.injOn,
        Finsupp.smul_single, smul_eq_mul, mul_one, Finset.map_eq_image]
      rfl
  rw [← cmap_topChain, hpush, count, LinearMap.comp_apply, pushTwo_comp]
  change count (l ∘ vertEmb T.boundary) (topChain T.boundarySphere.K (m + 1)) = 1
  refine T.boundarySphere.count_topChain (l ∘ vertEmb T.boundary) (fun i => ?_) ?_
  · change l (vertEmb T.boundary (T.boundaryNu i)) = _
    rw [vertEmb_boundaryNu]
    exact hl _ (vertEmb_mem T.boundary i)
  · intro s hs v hv w hw
    exact hc _ (mem_onVerts.1 hs) _ (Finset.mem_map_of_mem _ hv) _ (Finset.mem_map_of_mem _ hw)

/-- **Ky Fan's combinatorial lemma for the ball** (K. Fan, *A generalization of Tucker's
combinatorial lemma with topological applications*, Ann. of Math. 56 (1952), 431–437, combinatorial
lemma for the `n`-disk), with the two kinds of simplices counted separately: let the vertices of a
triangulation of `Bⁿ`, antipodally symmetric on the boundary, have nonzero integer labels, opposite
at antipodal vertices of the boundary, such that no edge has opposite labels. The number of
`n`-simplices with labels `{k₀, -k₁, k₂, …, (-1)ⁿ kₙ}` plus the number of `n`-simplices with labels
`{-k₀, k₁, -k₂, …, -(-1)ⁿ kₙ}`, `0 < k₀ < ⋯ < kₙ`, is odd. Fan states this for barycentric
subdivisions of the octahedral triangulation. -/
theorem odd_ncard_add_ncard [DecidableEq V] (hl : ∀ v, {v} ∈ T.boundary → l (T.ν v) = -l v)
    (h0 : ∀ v, l v ≠ 0) (hc : ∀ v w, v ≠ w → {v, w} ∈ T.K → l v + l w ≠ 0) :
    Odd ({σ | σ ∈ T.K ∧ #σ = n + 1 ∧ PosAlternating l σ}.ncard +
      {σ | σ ∈ T.K ∧ #σ = n + 1 ∧ PosAlternating (fun v => -l v) σ}.ncard) := by
  classical
  have := T.finite_vertices
  let := Fintype.ofFinite V
  let : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have hc' : ∀ s ∈ T.K, ∀ v ∈ s, ∀ w ∈ s, l v + l w ≠ 0 := by
    intro s hs v hv w hw
    by_cases hvw : v = w
    · rw [← hvw]
      have := h0 v
      omega
    · refine hc v w hvw ((T.K.isRelLowerSet_faces hs).2 ?_ (Finset.insert_nonempty _ _))
      exact Finset.insert_subset hv (Finset.singleton_subset_iff.2 hw)
  refine ZMod.natCast_eq_one_iff_odd.1 ?_
  rw [Nat.cast_add]
  have h1 := natCast_ncard_eq_count T.K.toPreAbstractSimplicialComplex l (n + 1)
  have h2 := natCast_ncard_eq_count T.K.toPreAbstractSimplicialComplex (fun v => -l v) (n + 1)
  refine (congrArg₂ (· + ·) h1 h2).trans ?_
  have hcS : ∀ s, faceChain T.K.toPreAbstractSimplicialComplex (n + 1) s ≠ 0 → s ∈ T.K := by
    intro s hs
    rw [faceChain_apply] at hs
    split_ifs at hs with h
    exacts [h.1, absurd rfl hs]
  rw [← count_bd_eq_add fun s hs => hc' s (hcS s hs)]
  rcases n with _ | m
  · -- the ball is a point, and the complex has one vertex
    have : Subsingleton T.K.Realization := T.h.injective.subsingleton
    let p₀ : closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1 := ⟨0, by simp⟩
    obtain ⟨v, -⟩ := (T.K.isRelLowerSet_faces (support_mem T.K (T.h.symm p₀))).1
    have hv : ∀ w, w = v := fun w => vertex_injective T.K (Subsingleton.elim _ _)
    have h3 : faceChain T.K.toPreAbstractSimplicialComplex (0 + 1) = Finsupp.single {v} 1 := by
      ext s
      rw [faceChain_apply, Finsupp.single_apply]
      by_cases hs : #s = 1
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 hs
        rw [hv x]
        simp [show {v} ∈ T.K.toPreAbstractSimplicialComplex from T.K.singleton_mem v]
      · have h1 : ({v} : Finset V) ≠ s := by rintro rfl; simp at hs
        simp [hs, h1]
    rw [h3]
    exact count_bd_vertex l v
  · rw [DegreeModTwo.bd_faceChain_K]
    refine count_boundary l T hl ?_
    intro s hs
    have h3 : s ∈ T.K.toPreAbstractSimplicialComplex := T.boundary_le hs
    exact hc' s h3

/-- **Ky Fan's combinatorial lemma for the ball** (K. Fan, *A generalization of Tucker's
combinatorial lemma with topological applications*, Ann. of Math. 56 (1952), 431–437, combinatorial
lemma for the `n`-disk): let the vertices of a triangulation of `Bⁿ`, antipodally symmetric on the
boundary, have nonzero integer labels, opposite at antipodal vertices of the boundary, such that no
edge has opposite labels. The number of `n`-simplices whose labels are
`±{k₀, -k₁, k₂, …, (-1)ⁿ kₙ}` with `0 < k₀ < ⋯ < kₙ` is odd. -/
theorem odd_ncard_alternating [DecidableEq V] (hl : ∀ v, {v} ∈ T.boundary → l (T.ν v) = -l v)
    (h0 : ∀ v, l v ≠ 0) (hc : ∀ v w, v ≠ w → {v, w} ∈ T.K → l v + l w ≠ 0) :
    Odd {σ | σ ∈ T.K ∧ #σ = n + 1 ∧
      (PosAlternating l σ ∨ PosAlternating (fun v => -l v) σ)}.ncard := by
  have := T.finite_vertices
  have h1 := T.odd_ncard_add_ncard l hl h0 hc
  rw [← Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _)] at h1
  · convert h1 using 2
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    tauto
  · refine Set.disjoint_left.2 fun σ hσ hσ' => ?_
    exact not_posAlternating_neg (Finset.card_pos.1 (by rw [hσ.2.1]; omega)) hσ.2.2 hσ'.2.2

/-- **Ky Fan's combinatorial lemma for the ball**, the bound on the number of labels: a
triangulation of `Bⁿ`, antipodally symmetric on the boundary, with labels among `±1, …, ±m`,
opposite at antipodal vertices of the boundary and without an edge with opposite labels, has
`m ≥ n + 1`. -/
theorem succ_le_of_labels [DecidableEq V] {m : ℕ}
    (hl : ∀ v, {v} ∈ T.boundary → l (T.ν v) = -l v) (h0 : ∀ v, l v ≠ 0) (hm : ∀ v, |l v| ≤ m)
    (hc : ∀ v w, v ≠ w → {v, w} ∈ T.K → l v + l w ≠ 0) : n + 1 ≤ m := by
  have key : ∀ (l : V → ℤ), (∀ v, |l v| ≤ m) → ∀ σ : Finset V, #σ = n + 1 → PosAlternating l σ →
      n + 1 ≤ m := by
    rintro l hm σ hσ ⟨k, hk, hpos, hkσ⟩
    have hle : ∀ i, k i ∈ Finset.Icc (1 : ℤ) m := fun i => by
      have h1 : (-1) ^ (i : ℕ) * k i ∈ σ.image l := by
        rw [hkσ]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      obtain ⟨v, -, hv⟩ := Finset.mem_image.1 h1
      have h2 := hm v
      rw [hv, PosForm.abs_eq hpos] at h2
      exact Finset.mem_Icc.2 ⟨hpos i, h2⟩
    have := Finset.card_le_card_of_injOn (s := Finset.univ) k (fun i _ => hle i)
      hk.injective.injOn
    simpa [hσ] using this
  obtain ⟨σ, -, hσ, h | h⟩ := Set.nonempty_of_ncard_ne_zero
    (T.odd_ncard_alternating l hl h0 hc).pos.ne'
  · exact key l hm σ hσ h
  · exact key _ (fun v => by rw [abs_neg]; exact hm v) σ hσ h

end BallTriangulation

end TopComb
