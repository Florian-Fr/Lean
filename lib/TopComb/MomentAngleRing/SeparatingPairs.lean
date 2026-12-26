module

public import TopComb.MomentAngleRing.Skeleta

/-!
# Separating pairs of vertices and nonzero products

Let `u` and `v` be two vertices of a simplicial complex `K` that do not span an edge, and let `J` be
a set of further vertices such that the full subcomplex on `J` is not connected, whereas its two
sides are connected through `u` and also through `v`. The restriction from the join of the two
points `u`, `v` with `K_J` to the full subcomplex on `J ∪ {u, v}` is then nonzero in the cohomology
of degree `1`. By the description of the multiplication in the cohomology ring of the moment-angle
complex there are classes in the parts for `{u, v}` and for `J` with nonzero product. The boundary
of a polygon with at least four vertices is an example.

The proof uses the Mayer–Vietoris sequence of the two open sets where the barycentric coordinate of
`v`, or of `u`, is less than `1 / 2`.

## Main statements

* `TopComb.MomentAngleRing.reducedPull_ne_zero_of_separating`: the restriction in degree `1`.
* `TopComb.MomentAngleRing.cohomologyPart_mul_ne_bot_of_separating`: nonzero products for a
  separating pair of vertices, over every field.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory TauCeti TopologicalSpace TopComb.PolyhedralProducts Module

namespace TopComb.MomentAngleRing

variable {κ : Type} [Fintype κ] [DecidableEq κ] {M N : PreAbstractSimplicialComplex κ}
  {u v a b : κ} {A : Finset κ}

/-! ### The open cover -/

/-- The points of the polyhedron whose coordinate for `v` is less than `1 / 2`. -/
def coordinateBelow (N : PreAbstractSimplicialComplex κ) (v : κ) : Set (Nerve.Poly N) :=
  {x | x.1.1 v < 1 / 2}

omit [Fintype κ] [DecidableEq κ] in
theorem isOpen_coordinateBelow : IsOpen (coordinateBelow N v) :=
  isOpen_Iio.preimage (continuous_poly_apply v)

omit [Fintype κ] in
/-- Two vertices with positive coordinates at a common point span an edge. -/
theorem pair_mem_of_pos {x : Nerve.Poly N} {i j : κ} (hi : 0 < x.1.1 i) (hj : 0 < x.1.1 j) :
    {i, j} ∈ N := by
  obtain ⟨σ, hσ, h⟩ := exists_poly_support x
  have hsub : {i, j} ⊆ σ := by
    intro k hk
    by_contra hk'
    have := h k hk'
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hi.ne' this
    · rw [Finset.mem_singleton] at hk
      subst hk
      exact hj.ne' this
  exact (mem_augFaces_of_nonempty ⟨i, Finset.mem_insert_self i _⟩).mp (augFaces_down σ hσ _ hsub)

omit [Fintype κ] in
theorem univ_subset_coordinateBelow_union (huv : {u, v} ∉ N) :
    (univ : Set (Nerve.Poly N)) ⊆ coordinateBelow N v ∪ coordinateBelow N u := by
  intro x _
  by_contra h
  rw [Set.mem_union, not_or] at h
  have h₁ : 1 / 2 ≤ x.1.1 v := not_lt.mp h.1
  have h₂ : 1 / 2 ≤ x.1.1 u := not_lt.mp h.2
  exact huv (pair_mem_of_pos (by linarith) (by linarith))

/-- At a point of both open sets some coordinate for a vertex other than `u` and `v` is positive. -/
theorem exists_pos_of_mem_inter (hne : u ≠ v) {x : Nerve.Poly N}
    (hx : x ∈ coordinateBelow N v ∩ coordinateBelow N u) :
    ∃ i, i ≠ u ∧ i ≠ v ∧ 0 < x.1.1 i := by
  by_contra h
  push Not at h
  have h₁ : x.1.1 v < 1 / 2 := hx.1
  have h₂ : x.1.1 u < 1 / 2 := hx.2
  have h₃ : ∑ i, x.1.1 i ≤ x.1.1 u + x.1.1 v := by
    rw [← Finset.sum_pair hne]
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).ge
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact le_antisymm (h i hi.1 hi.2) (poly_nonneg x i)
  rw [sum_poly] at h₃
  linarith

/-- The function that distinguishes the sides `A` and its complement is constant along paths in the
intersection of the open sets. -/
theorem exists_pos_iff_of_joined (hne : u ≠ v)
    (hA : ∀ i j, {i, j} ∈ N → i ∈ A → j ∉ A → j = u ∨ j = v)
    {x y : ↥(coordinateBelow N v ∩ coordinateBelow N u)} (hxy : Joined x y) :
    (∃ i ∈ A, 0 < x.1.1.1 i) ↔ ∃ i ∈ A, 0 < y.1.1.1 i := by
  let C : Set ↥(coordinateBelow N v ∩ coordinateBelow N u) := {x | ∃ i ∈ A, 0 < x.1.1.1 i}
  have hcont (i : κ) : Continuous fun x : ↥(coordinateBelow N v ∩ coordinateBelow N u) =>
      x.1.1.1 i := (continuous_poly_apply i).comp continuous_subtype_val
  have hopen (B : Set κ) : IsOpen {x : ↥(coordinateBelow N v ∩ coordinateBelow N u) |
      ∃ i ∈ B, 0 < x.1.1.1 i} := by
    have : {x : ↥(coordinateBelow N v ∩ coordinateBelow N u) | ∃ i ∈ B, 0 < x.1.1.1 i} =
        ⋃ i ∈ B, {x | 0 < x.1.1.1 i} := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
    rw [this]
    exact isOpen_biUnion fun i _ => isOpen_Ioi.preimage (hcont i)
  have hC : Cᶜ = {x | ∃ i ∈ {i | i ∉ A ∧ i ≠ u ∧ i ≠ v}, 0 < x.1.1.1 i} := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, h₁, h₂, h₃⟩ := exists_pos_of_mem_inter hne x.2
      exact ⟨i, ⟨fun hi => hx ⟨i, hi, h₃⟩, h₁, h₂⟩, h₃⟩
    · rintro ⟨i, ⟨hi, h₁, h₂⟩, h₃⟩ ⟨j, hj, h₄⟩
      exact (hA j i (pair_mem_of_pos h₄ h₃) hj hi).elim h₁ h₂
  have hclopen : IsClopen C := ⟨⟨hC ▸ hopen _⟩, hopen (A : Set κ)⟩
  have h₁ : y ∈ connectedComponent x := pathComponent_subset_component x hxy
  exact ⟨fun h => hclopen.connectedComponent_subset h h₁, fun h =>
    hclopen.connectedComponent_subset h (connectedComponent_eq h₁ ▸ mem_connectedComponent)⟩

/-! ### Paths along edges -/

omit [DecidableEq κ] in
theorem polyMap_apply_of_sum_eq_one {T : Type} [TopologicalSpace T] (f : κ → C(T, ℝ))
    (h₁ : ∀ t, ∃ σ ∈ augFaces M, ∀ i ∉ σ, f i t ≤ 0) (h₂ : ∀ t, ∃ i, 0 < f i t) (t : T)
    (h₀ : ∀ i, 0 ≤ f i t) (h : ∑ i, f i t = 1) (i : κ) :
    (polyMap f h₁ h₂ t).1.1 i = f i t := by
  rw [polyMap_apply]
  simp only [Real.coe_toNNReal _ (h₀ _), h, div_one]

/-- The point of the polyhedron of a vertex. -/
def vertexPoint (ha : {a} ∈ M) : Nerve.Poly M :=
  polyMap (T := PUnit.{1}) (fun i => ContinuousMap.const _ (if i = a then 1 else 0))
    (fun _ => ⟨{a}, .inr ha, fun i hi => by simp [Finset.mem_singleton.not.mp hi]⟩)
      (fun _ => ⟨a, by simp⟩) PUnit.unit

theorem vertexPoint_apply (ha : {a} ∈ M) (i : κ) :
    (vertexPoint ha).1.1 i = if i = a then 1 else 0 := by
  refine polyMap_apply_of_sum_eq_one _ _ _ _ (fun i => ?_) ?_ i
  · change (0 : ℝ) ≤ if i = a then 1 else 0
    split_ifs <;> norm_num
  · exact Finset.sum_ite_eq' Finset.univ a _ |>.trans (by simp)

omit [Fintype κ] in
theorem singleton_mem_of_pair {i j : κ} (h : {i, j} ∈ M) : {i} ∈ M :=
  (M.isRelLowerSet_faces h).2 (by simp) (Finset.singleton_nonempty i)

/-- An edge that does not contain `v` is a path in the set where the coordinate for `v` is less than
`1 / 2`. -/
theorem joinedIn_edge {i j : κ} (h : {i, j} ∈ M) (hi : i ≠ v) (hj : j ≠ v) :
    JoinedIn (coordinateBelow M v) (vertexPoint (singleton_mem_of_pair h))
      (vertexPoint (singleton_mem_of_pair (Finset.pair_comm i j ▸ h))) := by
  let f (k : κ) : C(unitInterval, ℝ) := ⟨fun t => (if k = i then 1 - (t : ℝ) else 0) +
    if k = j then (t : ℝ) else 0, by split_ifs <;> fun_prop⟩
  have hf (k : κ) (t : unitInterval) : f k t = (if k = i then 1 - (t : ℝ) else 0) +
    if k = j then (t : ℝ) else 0 := rfl
  have h₁ (t : unitInterval) : ∃ k, 0 < f k t := by
    have h₀ := t.2.1
    have h₁ := t.2.2
    rcases h₁.lt_or_eq with h' | h'
    · refine ⟨i, ?_⟩
      rw [hf, ite_eq_left rfl]
      split_ifs <;> linarith
    · refine ⟨j, ?_⟩
      rw [hf, ite_eq_left rfl, h']
      split_ifs <;> norm_num
  have h₂ (t : unitInterval) : ∃ σ ∈ augFaces M, ∀ k ∉ σ, f k t ≤ 0 := by
    refine ⟨{i, j}, .inr h, fun k hk => ?_⟩
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [hf, ite_eq_right hk.1, ite_eq_right hk.2, add_zero]
  let p := polyMap f h₂ h₁
  have h₀ : p 0 = vertexPoint (singleton_mem_of_pair h) :=
    polyMap_eq f h₂ h₁ 0 _ fun k => by rw [vertexPoint_apply, hf]; simp
  have h₃ : p 1 = vertexPoint (singleton_mem_of_pair (Finset.pair_comm i j ▸ h)) :=
    polyMap_eq f h₂ h₁ 1 _ fun k => by rw [vertexPoint_apply, hf]; simp
  refine ⟨⟨p, h₀, h₃⟩, fun t => ?_⟩
  change (p t).1.1 v < 1 / 2
  rw [polyMap_apply, hf, ite_eq_right hi.symm, ite_eq_right hj.symm]
  norm_num

/-- A path along edges that avoid `v` gives a path in the set where the coordinate for `v` is less
than `1 / 2`. -/
theorem joinedIn_of_reflTransGen (ha : {a} ∈ M) (hav : a ≠ v)
    (h : Relation.ReflTransGen (fun i j => {i, j} ∈ M ∧ j ≠ v) a b) :
    b ≠ v ∧ ∃ hb : {b} ∈ M, JoinedIn (coordinateBelow M v) (vertexPoint ha) (vertexPoint hb) := by
  induction h with
  | refl =>
    refine ⟨hav, ha, JoinedIn.refl ?_⟩
    change (vertexPoint ha).1.1 v < 1 / 2
    rw [vertexPoint_apply, ite_eq_right hav.symm]
    norm_num
  | tail _ h ih =>
    obtain ⟨h₁, hb, h₂⟩ := ih
    exact ⟨h.2, _, h₂.trans (joinedIn_edge h.1 h₁ h.2)⟩

/-! ### The restriction in degree one -/

variable (R : Type) [CommRing R]

/-- **Separating pairs.** Let `M ≤ N` be complexes and let `u ≠ v` be vertices that do not span an
edge of `N`. Suppose that every edge of `N` that leaves the set `A` ends in `u` or `v`, and that the
vertices `a ∈ A` and `b ∉ A`, both different from `u` and `v`, are connected along edges of `M` that
avoid `v` and along edges of `M` that avoid `u`. Then the restriction from the polyhedron of `N` to
the polyhedron of `M` is nonzero in the cohomology of degree `1`. -/
theorem reducedPull_ne_zero_of_separating [Nontrivial R] (h : M ≤ N) (huv : {u, v} ∉ N)
    (hne : u ≠ v) (hu : u ∉ A) (hv : v ∉ A)
    (hA : ∀ i j, {i, j} ∈ N → i ∈ A → j ∉ A → j = u ∨ j = v)
    (ha : a ∈ A) (hb : b ∉ A) (haM : {a} ∈ M)
    (h₁ : Relation.ReflTransGen (fun i j => {i, j} ∈ M ∧ j ≠ v) a b)
    (h₂ : Relation.ReflTransGen (fun i j => {i, j} ∈ M ∧ j ≠ u) a b) :
    reducedPull R (polyInclusion h) 1 ≠ 0 := by
  classical
  have hau : a ≠ u := fun h => hu (h ▸ ha)
  have hav : a ≠ v := fun h => hv (h ▸ ha)
  obtain ⟨hbv, hbM, hjv⟩ := joinedIn_of_reflTransGen haM hav h₁
  obtain ⟨hbu, _, hju⟩ := joinedIn_of_reflTransGen haM hau h₂
  obtain ⟨φ, hφ⟩ := exists_zeroValue_eq R
    (fun x : ↥(coordinateBelow N v ∩ coordinateBelow N u) =>
      if ∃ i ∈ A, 0 < x.1.1.1 i then (1 : R) else 0)
    fun x y hxy => by simp only [exists_pos_iff_of_joined hne hA hxy]
  let δN := connectingMap R (isOpen_coordinateBelow (N := N) (v := v))
    (isOpen_coordinateBelow (N := N) (v := u)) (subset_univ _)
      (univ_subset_coordinateBelow_union huv) inter_subset_left inter_subset_right subset_rfl 0
  have huvM : {u, v} ∉ M := fun h' => huv (h h')
  let δM := connectingMap R (isOpen_coordinateBelow (N := M) (v := v))
    (isOpen_coordinateBelow (N := M) (v := u)) (subset_univ _)
      (univ_subset_coordinateBelow_union huvM) inter_subset_left inter_subset_right subset_rfl 0
  let f : C((univ : Set (Nerve.Poly M)), (univ : Set (Nerve.Poly N))) :=
    ⟨fun x => ⟨polyInclusion h x.1, trivial⟩, by fun_prop⟩
  let g : C(↥(coordinateBelow M v ∩ coordinateBelow M u),
      ↥(coordinateBelow N v ∩ coordinateBelow N u)) :=
    ⟨fun x => ⟨polyInclusion h x.1, x.2⟩, by fun_prop⟩
  have hnat : δM (degPull R g 0 φ) = degPull R f 1 (δN φ) :=
    connectingMap_degPull R _ _ _ _ _ _ _ _ _ _ _ _ _ _ f g (fun _ hx => hx) (fun _ hx => hx)
      (fun _ => rfl) 0 φ
  intro h₀
  let eN : C(Nerve.Poly N, (univ : Set (Nerve.Poly N))) := ⟨fun x => ⟨x, trivial⟩, by fun_prop⟩
  let eM : C(Nerve.Poly M, (univ : Set (Nerve.Poly M))) := ⟨fun x => ⟨x, trivial⟩, by fun_prop⟩
  have h₃ : degPull R (polyInclusion h) 1 (degPull R eN 1 (δN φ)) = 0 := by
    have := LinearMap.congr_fun h₀ (Submodule.Quotient.mk (degPull R eN 1 (δN φ)))
    rw [reducedPull_mk, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero, pointClasses_succ,
      Submodule.mem_bot] at this
    exact this
  have h₄ : degPull R eM 1 (δM (degPull R g 0 φ)) = 0 := by
    rw [hnat, ← degPull_comp]
    exact (degPull_comp R eN (polyInclusion h) 1 (δN φ)).trans h₃
  have h₅ : δM (degPull R g 0 φ) = 0 :=
    (degPullEquiv R
      (Homeomorph.Set.univ (Nerve.Poly M)).symm.toHomotopyEquiv 1).map_eq_zero_iff.mp h₄
  obtain ⟨p, q, hpq⟩ := (connectingMap_eq_zero_iff R _ _ _ (subset_univ _) _ _ _ _ 0 _).mp h₅
  have hval (c : κ) (hc : {c} ∈ M) (hcu : c ≠ u) (hcv : c ≠ v) :
      vertexPoint hc ∈ coordinateBelow M v ∩ coordinateBelow M u := by
    constructor
    · change (vertexPoint hc).1.1 v < 1 / 2
      rw [vertexPoint_apply, ite_eq_right hcv.symm]
      norm_num
    · change (vertexPoint hc).1.1 u < 1 / 2
      rw [vertexPoint_apply, ite_eq_right hcu.symm]
      norm_num
  have h₆ (x : ↥(coordinateBelow M v ∩ coordinateBelow M u)) :
      (if ∃ i ∈ A, 0 < x.1.1.1 i then (1 : R) else 0) =
        zeroValue R ⟨x.1, x.2.1⟩ p - zeroValue R ⟨x.1, x.2.2⟩ q := by
    have := congrArg (zeroValue R x) hpq
    rw [zeroValue_degPull, hφ, map_sub, zeroValue_degPull, zeroValue_degPull] at this
    exact this
  have h₇ := h₆ ⟨_, hval a haM hau hav⟩
  have h₈ := h₆ ⟨_, hval b hbM hbu hbv⟩
  rw [ite_eq_left ⟨a, ha, by rw [vertexPoint_apply, ite_eq_left rfl]; exact one_pos⟩] at h₇
  rw [ite_eq_right (by
    rintro ⟨i, hi, h'⟩
    have hib : i ≠ b := fun h => hb (h ▸ hi)
    rw [vertexPoint_apply, ite_eq_right hib] at h'
    exact lt_irrefl _ h')] at h₈
  have h₉ := zeroValue_eq_of_joined R hjv.joined_subtype p
  have h₁₀ := zeroValue_eq_of_joined R hju.joined_subtype q
  refine one_ne_zero (α := R) ?_
  rw [h₇, h₈]
  exact congrArg₂ (· - ·) h₉ h₁₀

/-! ### Nonzero products -/

variable {ι : Type} [DecidableEq ι] [Fintype ι] {K : PreAbstractSimplicialComplex ι}

omit [Fintype ι] in
/-- A path along edges in a set of vertices is a path in the full subcomplex. -/
theorem reflTransGen_fullSubcomplexOn {T : Finset ι} {S : Set ι} {w x y : ι}
    (hw : w ∈ T) (hS : ∀ i ∈ S, i ∈ T ∧ i ≠ w)
    (hx : x ∈ T)
    (h : Relation.ReflTransGen (fun i j => {i, j} ∈ K ∧ j ∈ S) x y) :
    ∃ hy : y ∈ T, Relation.ReflTransGen (fun i j : T => {i, j} ∈ fullSubcomplexOn K T ∧ j ≠ ⟨w, hw⟩)
      ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction h with
  | refl => exact ⟨hx, .refl⟩
  | tail _ h ih =>
    obtain ⟨hy, h'⟩ := ih
    refine ⟨(hS _ h.2).1, h'.tail ⟨?_, fun h' => (hS _ h.2).2 (congrArg Subtype.val h')⟩⟩
    change Finset.map _ {_, _} ∈ K
    rw [Finset.map_insert, Finset.map_singleton]
    exact h.1

omit [Fintype ι] in
/-- For a separating pair `u`, `v` of a set `J` of vertices the restriction from the join of the two
points `u`, `v` with `K_J` to the full subcomplex on `J ∪ {u, v}` is nonzero in the cohomology of
degree `1`. The hypotheses are those of `cohomologyPart_mul_ne_bot_of_separating`. -/
theorem reducedPull_partialJoin_ne_zero (R : Type) [CommRing R] [Nontrivial R] {u v a b : ι}
    {J A : Finset ι} (huv : {u, v} ∉ K) (hne : u ≠ v) (hu : u ∉ J) (hv : v ∉ J) (hAJ : A ⊆ J)
    (hA : ∀ i ∈ A, ∀ j ∈ J, j ∉ A → {i, j} ∉ K) (ha : a ∈ A) (hb : b ∉ A) (haK : {a} ∈ K)
    (h₁ : Relation.ReflTransGen (fun i j => {i, j} ∈ K ∧ j ∈ (insert u J : Finset ι)) a b)
    (h₂ : Relation.ReflTransGen (fun i j => {i, j} ∈ K ∧ j ∈ (insert v J : Finset ι)) a b) :
    reducedPull R (polyInclusion (fullSubcomplexOn_mono (le_partialJoin K {u, v} J)
      ({u, v} ∪ J))) 1 ≠ 0 := by
  have huT : u ∈ {u, v} ∪ J := by simp
  have hvT : v ∈ {u, v} ∪ J := by simp
  have haT : a ∈ {u, v} ∪ J := Finset.mem_union_right _ (hAJ ha)
  obtain ⟨hbT, h₁⟩ := reflTransGen_fullSubcomplexOn (K := K) (T := {u, v} ∪ J)
    (S := (insert u J : Finset ι)) (w := v) hvT (fun i hi => by
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact ⟨huT, hne⟩
      · exact ⟨Finset.mem_union_right _ hi, fun h => hv (h ▸ hi)⟩) haT h₁
  obtain ⟨_, h₂'⟩ := reflTransGen_fullSubcomplexOn (K := K) (T := {u, v} ∪ J)
    (S := (insert v J : Finset ι)) (w := u) huT (fun i hi => by
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact ⟨hvT, hne.symm⟩
      · exact ⟨Finset.mem_union_right _ hi, fun h => hu (h ▸ hi)⟩) haT h₂
  let A' : Finset ↥({u, v} ∪ J) := A.subtype (· ∈ {u, v} ∪ J)
  have hA' (i : ↥({u, v} ∪ J)) : i ∈ A' ↔ i.1 ∈ A := Finset.mem_subtype
  have c₁ : {(⟨u, huT⟩ : ↥({u, v} ∪ J)), ⟨v, hvT⟩} ∉
      fullSubcomplexOn (partialJoin K {u, v} J) ({u, v} ∪ J) := by
    intro h
    have h := (mem_fullSubcomplexOn_partialJoin_iff.mp h).2.1
    rw [Finset.map_insert, Finset.map_singleton] at h
    change {u, v} ∩ {u, v} ∈ augFaces K at h
    rw [Finset.inter_self] at h
    exact huv ((mem_augFaces_of_nonempty (Finset.insert_nonempty _ _)).mp h)
  have c₂ (i j : ↥({u, v} ∪ J)) (hij : {i, j} ∈
      fullSubcomplexOn (partialJoin K {u, v} J) ({u, v} ∪ J)) (hi : i ∈ A') (hj : j ∉ A') :
      j = ⟨u, huT⟩ ∨ j = ⟨v, hvT⟩ := by
    by_contra h'
    rw [not_or] at h'
    have hiA : i.1 ∈ A := (hA' i).mp hi
    have hjA : j.1 ∉ A := fun h => hj ((hA' j).mpr h)
    have hjJ : j.1 ∈ J := by
      rcases Finset.mem_union.mp j.2 with h | h
      · rcases Finset.mem_insert.mp h with h | h
        · exact absurd (Subtype.ext h) h'.1
        · exact absurd (Subtype.ext (Finset.mem_singleton.mp h)) h'.2
      · exact h
    have h := (mem_fullSubcomplexOn_partialJoin_iff.mp hij).2.2
    rw [Finset.map_insert, Finset.map_singleton] at h
    change {i.1, j.1} ∩ J ∈ augFaces K at h
    rw [Finset.inter_eq_left.mpr (Finset.insert_subset (hAJ hiA)
      (Finset.singleton_subset_iff.mpr hjJ))] at h
    exact hA i hiA j hjJ hjA ((mem_augFaces_of_nonempty (Finset.insert_nonempty _ _)).mp h)
  have c₃ : {(⟨a, haT⟩ : ↥({u, v} ∪ J))} ∈ fullSubcomplexOn K ({u, v} ∪ J) := by
    change Finset.map _ {_} ∈ K
    rw [Finset.map_singleton]
    exact haK
  exact reducedPull_ne_zero_of_separating R
    (fullSubcomplexOn_mono (le_partialJoin K {u, v} J) ({u, v} ∪ J)) c₁
      (fun h => hne (congrArg Subtype.val h)) (fun h => hu (hAJ ((hA' ⟨u, huT⟩).mp h)))
        (fun h => hv (hAJ ((hA' ⟨v, hvT⟩).mp h))) c₂ ((hA' ⟨a, haT⟩).mpr ha)
        (fun h => hb ((hA' ⟨b, hbT⟩).mp h)) c₃ h₁ h₂'

/-- **Nonzero products for a separating pair.** Let `u ≠ v` be vertices that do not span an edge of
`K` and let `J` be a set of other vertices with a subset `A` such that no edge of `K` joins `A` and
`J \ A`. Suppose that some vertices `a ∈ A` and `b ∉ A` are connected along edges of `K` in
`J ∪ {u}` and along edges of `K` in `J ∪ {v}`. Then, over every field, there are nonzero products of
classes of the parts for `{u, v}` and for `J` in the cohomology ring of the moment-angle complex. -/
theorem cohomologyPart_mul_ne_bot_of_separating (F : Type) [Field F] {u v a b : ι} {J A : Finset ι}
    (huv : {u, v} ∉ K) (hne : u ≠ v) (hu : u ∉ J) (hv : v ∉ J) (hAJ : A ⊆ J)
    (hA : ∀ i ∈ A, ∀ j ∈ J, j ∉ A → {i, j} ∉ K) (ha : a ∈ A) (hb : b ∉ A)
    (haK : {a} ∈ K)
    (h₁ : Relation.ReflTransGen (fun i j => {i, j} ∈ K ∧ j ∈ (insert u J : Finset ι)) a b)
    (h₂ : Relation.ReflTransGen (fun i j => {i, j} ∈ K ∧ j ∈ (insert v J : Finset ι)) a b) :
    cohomologyPart F (resetClosed_momentAngleComplex K) {u, v} *
      cohomologyPart F (resetClosed_momentAngleComplex K) J ≠ ⊥ := by
  have hIJ : Disjoint {u, v} J := by
    rw [Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
    exact ⟨hu, hv⟩
  rw [Ne, cohomologyPart_mul_eq_bot_iff F K hIJ, not_forall]
  exact ⟨2, reducedPull_partialJoin_ne_zero F huv hne hu hv hAJ hA ha hb haK h₁ h₂⟩

end TopComb.MomentAngleRing
