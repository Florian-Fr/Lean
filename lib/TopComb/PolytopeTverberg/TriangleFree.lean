module

public import TopComb.Polytope.Cube
public import TopComb.PolytopeTverberg.VertexFaces
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Real functions on polytopes whose graph has no triangle

* `exists_disjoint_faces_of_cliqueFree`: let `P` be a polytope of dimension at least `r` whose graph
  has no triangle. For every continuous function `f : P → ℝ` there are `r` pairwise disjoint faces
  of `P` whose images under `f` have a common point (Theorem 5.1 of P. Soberón, S. Zerbib, *Improved
  Tverberg theorems for certain families of polytopes*, arXiv:2404.11533).
* `cliqueFree_graph_cube`, `exists_disjoint_faces_cube`: the graph of the cube `[-1, 1]ⁿ` has no
  triangle, so the theorem holds for the cube of dimension `n ≥ r`.
* `exists_injOn_adj_of_cliqueFree`: the combinatorial part. In a graph without triangles in which
  every vertex has at least `r` neighbors, let `S` be a set of `r` vertices. Then the vertices
  of `S` have pairwise different neighbors outside `S`.

## The proof

Let `S` be a set of `r` vertices of `P` with the smallest values of `f`, and let `v` be a vertex of
`S` with the largest value in `S`. Every vertex of a polytope of dimension at least `r` has at least
`r` neighbors. So the vertices `u ≠ v` of `S` have pairwise different neighbors `φ u` outside
`S`. Since `f u ≤ f v ≤ f (φ u)`, the edge `[u, φ u]` contains a point with the value `f v`. The
faces are `{v}` and the edges `[u, φ u]`.

For the combinatorial part the neighbors are chosen one after another. Suppose that all neighbors of
`a` are in `S` or among the chosen vertices `φ u`. Since there is no triangle, `u` and `φ u` are not
both neighbors of `a`. So the map that sends `φ u` to `u` and is the identity on `S` is injective on
the neighbors of `a`, and `a` has at most `r - 1` neighbors.
-/

@[expose] public section

open Set

namespace TopComb.PolytopeTverberg

/-! ### Matchings in graphs without triangles -/

section Graph

variable {V : Type*} {G : SimpleGraph V}

/-- Let `S` be a set of `r` vertices of a graph without triangles in which every vertex of `S` has
at least `r` neighbors. The vertices of a subset `A` of `S` have pairwise different neighbors
outside `S`. -/
theorem exists_injOn_adj_of_cliqueFree [Finite V] (hG : G.CliqueFree 3) {S : Finset V}
    (hdeg : ∀ v ∈ S, S.card ≤ (G.neighborSet v).ncard) {A : Finset V} (hA : A ⊆ S) :
    ∃ φ : V → V, InjOn φ A ∧ ∀ a ∈ A, G.Adj a (φ a) ∧ φ a ∉ S := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨id, by simp, by simp⟩
  | insert a A ha ih =>
    obtain ⟨φ, hφ, hφA⟩ := ih ((Finset.subset_insert a A).trans hA)
    have haS := hA (Finset.mem_insert_self a A)
    have hAS : A ⊆ S := (Finset.subset_insert a A).trans hA
    suffices h : ∃ b, G.Adj a b ∧ b ∉ S ∧ b ∉ φ '' A by
      obtain ⟨b, hab, hbS, hbA⟩ := h
      refine ⟨Function.update φ a b, ?_, fun x hx => ?_⟩
      · rw [Finset.coe_insert, injOn_insert (by simpa using ha)]
        have he : EqOn (Function.update φ a b) φ A := fun x hx =>
          Function.update_of_ne (ne_of_mem_of_not_mem (Finset.mem_coe.mp hx) ha) _ _
        exact ⟨hφ.congr he.symm, by rwa [he.image_eq, Function.update_self]⟩
      · by_cases hxa : x = a
        · subst hxa
          rw [Function.update_self]
          exact ⟨hab, hbS⟩
        · rw [Function.update_of_ne hxa]
          exact hφA x ((Finset.mem_insert.mp hx).resolve_left hxa)
    by_contra! h
    -- The identity on `S` and the inverse of `φ` outside `S`.
    have hψ : ∀ b, ∃ c, G.Adj a b → c ∈ S.erase a ∧ (b = c ∨ c ∈ A ∧ b = φ c) := by
      intro b
      by_cases hab : G.Adj a b
      · by_cases hbS : b ∈ S
        · exact ⟨b, fun _ => ⟨Finset.mem_erase.mpr ⟨hab.ne', hbS⟩, Or.inl rfl⟩⟩
        · obtain ⟨c, hc, rfl⟩ := h b hab hbS
          exact ⟨c, fun _ => ⟨Finset.mem_erase.mpr ⟨fun h => ha (h ▸ hc), hAS hc⟩,
            Or.inr ⟨hc, rfl⟩⟩⟩
      · exact ⟨b, fun h => absurd h hab⟩
    choose ψ hψ using hψ
    have htri : ∀ c ∈ A, G.Adj a c → ¬ G.Adj a (φ c) := fun c hc h1 h2 =>
      hG {a, c, φ c} (SimpleGraph.is3Clique_triple_iff.mpr ⟨h1, h2, (hφA c hc).1⟩)
    have hinj : InjOn ψ (G.neighborSet a) := by
      intro b hb b' hb' hbb
      obtain ⟨-, h1⟩ := hψ b hb
      obtain ⟨-, h2⟩ := hψ b' hb'
      rw [← hbb] at h2
      rcases h1 with h1 | ⟨hc, h1⟩ <;> rcases h2 with h2 | ⟨hc', h2⟩
      · exact h1.trans h2.symm
      · exact absurd (h2 ▸ hb') (htri _ hc' (h1 ▸ hb))
      · exact absurd (h1 ▸ hb) (htri _ hc (h2 ▸ hb'))
      · exact h1.trans h2.symm
    have hle := ncard_le_ncard_of_injOn ψ (t := (S.erase a : Finset V))
      (fun b hb => (hψ b hb).1) hinj
    rw [ncard_coe_finset, Finset.card_erase_of_mem haS] at hle
    have := hdeg a haS
    have := Finset.card_pos.mpr ⟨a, haS⟩
    omega

/-- A finite type with at least `r` elements has a set of `r` elements with the smallest values of a
real function. -/
theorem exists_finset_card_eq_forall_le [Finite V] (g : V → ℝ) {r : ℕ} (hr : r ≤ Nat.card V) :
    ∃ S : Finset V, S.card = r ∧ ∀ u ∈ S, ∀ w ∉ S, g u ≤ g w := by
  classical
  have := Fintype.ofFinite V
  induction r with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ r ih =>
    obtain ⟨S, hS, hle⟩ := ih (by omega)
    have hne : (Finset.univ \ S).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ S), hS,
        Finset.card_univ, ← Nat.card_eq_fintype_card]
      omega
    obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image _ g hne
    have hmS : m ∉ S := (Finset.mem_sdiff.mp hm).2
    refine ⟨insert m S, by rw [Finset.card_insert_of_notMem hmS, hS], fun u hu w hw => ?_⟩
    rw [Finset.mem_insert, not_or] at hw
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact hmin w (by simp [hw.2])
    · exact hle u hu w hw.2

/-- **Disjoint edges over a common value.** Let `g` be a real function on the vertices of a finite
graph without triangles in which every vertex has at least `r ≥ 1` neighbors. There are a set `S` of
`r` vertices, a vertex `v ∈ S` and pairwise disjoint edges `{u, φ u}`, `u ∈ S`, `u ≠ v`, that do not
contain `v` and satisfy `g u ≤ g v ≤ g (φ u)`. -/
theorem exists_disjoint_edges_of_cliqueFree [Finite V] [Nonempty V] (hG : G.CliqueFree 3) {r : ℕ}
    (hr : 1 ≤ r) (hdeg : ∀ v, r ≤ (G.neighborSet v).ncard) (g : V → ℝ) :
    ∃ (S : Finset V) (v : V) (φ : V → V), S.card = r ∧ v ∈ S ∧ InjOn φ (S \ {v} : Set V) ∧
      ∀ u ∈ S, u ≠ v → G.Adj u (φ u) ∧ φ u ∉ S ∧ g u ≤ g v ∧ g v ≤ g (φ u) := by
  classical
  obtain ⟨S, hS, hle⟩ := exists_finset_card_eq_forall_le g (r := r)
    ((hdeg (Classical.arbitrary V)).trans (ncard_le_card _))
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image S g (Finset.card_pos.mp (by omega))
  obtain ⟨φ, hφ, hφS⟩ := exists_injOn_adj_of_cliqueFree hG (S := S)
    (fun v _ => hS.trans_le (hdeg v)) (Finset.erase_subset v S)
  rw [Finset.coe_erase] at hφ
  refine ⟨S, v, φ, hS, hv, hφ, fun u hu huv => ?_⟩
  obtain ⟨hadj, hout⟩ := hφS u (Finset.mem_erase.mpr ⟨huv, hu⟩)
  exact ⟨hadj, hout, hmax u hu, hle v hv _ hout⟩

end Graph

/-! ### Polytopes -/

/-- **Real functions on polytopes whose graph has no triangle** (Theorem 5.1 of arXiv:2404.11533).
Let `P` be a polytope of dimension at least `r` whose graph has no triangle. For every continuous
function `f : P → ℝ` there are `r` pairwise disjoint faces of `P` whose images under `f` have a
common point. -/
theorem exists_disjoint_faces_of_cliqueFree {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Set E} (hP : Convex.IsPolytope P) {r : ℕ}
    (hdim : r ≤ Convex.affineDim P) (hG : (Polytopes.graph P).CliqueFree 3) {f : E → ℝ}
    (hf : ContinuousOn f P) :
    ∃ F : Fin r → Set E, (∀ i, Convex.IsFace P (F i)) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧ ∃ y, ∀ i, y ∈ f '' F i := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨fun _ => ∅, fun i => i.elim0, fun i => i.elim0, 0, fun i => i.elim0⟩
  have hfin : Finite (P.extremePoints ℝ) := hP.extremePoints_finite
  have hne : Nonempty (P.extremePoints ℝ) := by
    rw [nonempty_coe_sort, nonempty_iff_ne_empty]
    intro h
    have h0 := hP.convexHull_extremePoints
    rw [h, convexHull_empty] at h0
    rw [h0, Convex.affineDim, vectorSpan_empty, finrank_bot] at hdim
    omega
  have hdeg (v : P.extremePoints ℝ) : r ≤ ((Polytopes.graph P).neighborSet v).ncard := by
    refine (hdim.trans (Polytopes.affineDim_le_card_neighbors hP v.2)).trans_eq ?_
    rw [← ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext w
    constructor
    · exact fun hw => ⟨⟨w, hw.1⟩, Polytopes.graph_adj_iff_mem_neighbors.mpr hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact Polytopes.graph_adj_iff_mem_neighbors.mp hw
  obtain ⟨S, v, φ, hS, hv, hφ, H⟩ := exists_disjoint_edges_of_cliqueFree hG hr hdeg fun v => f v
  let F : P.extremePoints ℝ → Set E := fun u => if u = v then {(v : E)} else segment ℝ (u : E) (φ u)
  have hF : ∀ u ∈ S, Convex.IsFace P (F u) := by
    intro u hu
    by_cases huv : u = v
    · simp only [F, huv, ↓reduceIte]
      exact (Polytopes.isFace_singleton_iff hP).mpr v.2
    · simp only [F, huv, ↓reduceIte]
      exact (H u hu huv).1.2
  -- The vertices of the faces.
  have hvert : ∀ (u x : P.extremePoints ℝ), (x : E) ∈ F u → x = u ∨ u ≠ v ∧ x = φ u := by
    intro u x hx
    by_cases huv : u = v
    · simp only [F, huv, ↓reduceIte, mem_singleton_iff] at hx
      exact Or.inl (Subtype.ext (hx.trans (congrArg _ huv.symm)))
    · simp only [F, huv, ↓reduceIte, ← convexHull_pair] at hx
      have := mem_of_mem_convexHull x.2 hP.convex
        (insert_subset u.2.1 (singleton_subset_iff.mpr (φ u).2.1)) hx
      rcases this with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr ⟨huv, Subtype.ext h⟩
  have hdisj : ∀ u ∈ S, ∀ w ∈ S, u ≠ w → Disjoint (F u) (F w) := by
    intro u hu w hw huw
    refine disjoint_of_isFace hP (hF u hu) (hF w hw) fun x hx hxu hxw => ?_
    rcases hvert u ⟨x, hx⟩ hxu with h1 | ⟨h1, h1'⟩ <;>
      rcases hvert w ⟨x, hx⟩ hxw with h2 | ⟨h2, h2'⟩
    · exact huw (h1.symm.trans h2)
    · exact (H w hw h2).2.1 (h2' ▸ h1 ▸ hu)
    · exact (H u hu h1).2.1 (h1' ▸ h2 ▸ hw)
    · exact huw (hφ ⟨hu, h1⟩ ⟨hw, h2⟩ (h1'.symm.trans h2'))
  have hval : ∀ u ∈ S, f v ∈ f '' F u := by
    intro u hu
    by_cases huv : u = v
    · simp only [F, huv, ↓reduceIte]
      exact ⟨v, rfl, rfl⟩
    · obtain ⟨hadj, -, h1, h2⟩ := H u hu huv
      simp only [F, huv, ↓reduceIte]
      exact (convex_segment (u : E) (φ u)).isPreconnected.intermediate_value
        (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
        (hf.mono (hP.convex.segment_subset u.2.1 (φ u).2.1)) ⟨h1, h2⟩
  let e : Fin r ≃ S := (finCongr hS.symm).trans S.equivFin.symm
  exact ⟨fun i => F (e i), fun i => hF _ (e i).2, fun i j hij => hdisj _ (e i).2 _ (e j).2
    fun h => hij (e.injective (Subtype.ext h)), f v, fun i => hval _ (e i).2⟩

/-! ### The cube -/

section Cube

open TopComb.Polytope

variable {n : ℕ}

/-- Changing a coordinate in the interior of `[-1, 1]` to `1` does not lead out of the smallest face
of the cube that contains the point. -/
theorem update_mem_toSet_ofPoint {x : Fin n → ℝ} (hx : x ∈ cube n) {j : Fin n} (hj : |x j| < 1) :
    Function.update x j 1 ∈ (CubeFace.ofPoint x).toSet := by
  have h := CubeFace.mem_toSet.mp (CubeFace.mem_toSet_ofPoint hx)
  refine CubeFace.mem_toSet.mpr ⟨mem_cube.mpr fun i => ?_, fun i hi => ?_⟩
  · rcases eq_or_ne i j with rfl | hij
    · simp
    · rw [Function.update_of_ne hij]
      exact mem_cube.mp hx i
  · rcases eq_or_ne i j with rfl | hij
    · exact absurd (CubeFace.ofPoint_eq_zero_iff.mpr hj) hi
    · rw [Function.update_of_ne hij]
      exact h.2 i hi

/-- The coordinates of the vertices of the cube are `1` and `-1`. -/
theorem abs_eq_one_of_mem_extremePoints_cube {v : Fin n → ℝ} (hv : v ∈ (cube n).extremePoints ℝ)
    (j : Fin n) : |v j| = 1 := by
  by_contra h
  have hlt : |v j| < 1 := lt_of_le_of_ne (mem_cube.mp hv.1 j) h
  have hsub := CubeFace.toSet_ofPoint_subset (isExtreme_singleton.mpr hv) (mem_singleton v)
    (update_mem_toSet_ofPoint hv.1 hlt)
  have hj := congrFun (mem_singleton_iff.mp hsub) j
  rw [Function.update_self] at hj
  exact h (by rw [← hj, abs_one])

/-- Adjacent vertices of the cube differ in exactly one coordinate. -/
theorem existsUnique_ne_of_adj_cube {u v : (cube n).extremePoints ℝ}
    (h : (Polytopes.graph (cube n)).Adj u v) : ∃! j, (u : Fin n → ℝ) j ≠ (v : Fin n → ℝ) j := by
  obtain ⟨huv, hface⟩ := h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp fun h => huv (Subtype.ext h)
  refine ⟨i, hi, fun j hj => ?_⟩
  by_contra hij
  -- Two coordinates in which the vertices differ vanish at the midpoint of the edge.
  have hneg : ∀ k, (u : Fin n → ℝ) k ≠ (v : Fin n → ℝ) k →
      (v : Fin n → ℝ) k = -(u : Fin n → ℝ) k := fun k hk => by
    have h1 := abs_eq_one_of_mem_extremePoints_cube u.2 k
    have h2 := abs_eq_one_of_mem_extremePoints_cube v.2 k
    rcases abs_eq_abs.mp (h2.trans h1.symm) with h | h
    · exact absurd h.symm hk
    · exact h
  set x := midpoint ℝ (u : Fin n → ℝ) v with hx
  have hxs : x ∈ segment ℝ (u : Fin n → ℝ) v := midpoint_mem_segment _ _
  have hx0 : ∀ k, (u : Fin n → ℝ) k ≠ (v : Fin n → ℝ) k → x k = 0 := fun k hk => by
    simp [hx, midpoint_eq_smul_add, hneg k hk]
  have hmem := CubeFace.toSet_ofPoint_subset hface.isExtreme hxs
    (update_mem_toSet_ofPoint (hface.subset hxs) (j := i) (by simp [hx0 i hi]))
  obtain ⟨a, b, -, -, hab, he⟩ := hmem
  have h1 := congrFun he i
  have h2 := congrFun he j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hneg i hi, hneg j hj,
    Function.update_self, Function.update_of_ne hij, hx0 j hj] at h1 h2
  have h3 : (a - b) * (u : Fin n → ℝ) j = 0 := by linarith
  rcases mul_eq_zero.mp h3 with h3 | h3
  · have : a = b := by linarith
    subst this
    linarith
  · have := abs_eq_one_of_mem_extremePoints_cube u.2 j
    rw [h3, abs_zero] at this
    exact zero_ne_one this

/-- The graph of the cube has no triangle. -/
theorem cliqueFree_graph_cube (n : ℕ) : (Polytopes.graph (cube n)).CliqueFree 3 := by
  intro s hs
  obtain ⟨u, v, w, huv, huw, hvw, -⟩ := SimpleGraph.is3Clique_iff.mp hs
  obtain ⟨i, hi, hi'⟩ := existsUnique_ne_of_adj_cube huv
  obtain ⟨j, hj, hj'⟩ := existsUnique_ne_of_adj_cube huw
  obtain ⟨k, hk, hk'⟩ := existsUnique_ne_of_adj_cube hvw
  by_cases hwi : (w : Fin n → ℝ) i = (u : Fin n → ℝ) i
  · -- `v` and `w` differ in `i` and in `j`.
    have hki : i = k := hk' i fun h => hi (hwi.symm.trans h.symm)
    have huvj : (u : Fin n → ℝ) j = (v : Fin n → ℝ) j := by
      by_contra h
      exact hj (hi' j h ▸ hwi.symm)
    have hkj : j = k := hk' j fun h => hj (huvj.trans h)
    exact hj (hkj.trans hki.symm ▸ hwi.symm)
  · -- `u` and `w` differ in `i` and in `k`.
    have hij : i = j := hj' i fun h => hwi h.symm
    have hvwi : (v : Fin n → ℝ) i = (w : Fin n → ℝ) i := by
      have h1 := abs_eq_one_of_mem_extremePoints_cube u.2 i
      have h2 := abs_eq_one_of_mem_extremePoints_cube v.2 i
      have h3 := abs_eq_one_of_mem_extremePoints_cube w.2 i
      rcases abs_eq_abs.mp (h2.trans h1.symm) with h | h
      · exact absurd h.symm hi
      · rcases abs_eq_abs.mp (h3.trans h1.symm) with h' | h'
        · exact absurd h' hwi
        · exact h.trans h'.symm
    have huvk : (u : Fin n → ℝ) k = (v : Fin n → ℝ) k := by
      by_contra h
      exact hk (hi' k h ▸ hvwi)
    have hkj : k = j := hj' k fun h => hk (huvk.symm.trans h)
    exact hk (hkj.trans hij.symm ▸ hvwi)

/-- The cube `[-1, 1]ⁿ` has dimension `n`. -/
theorem affineDim_cube (n : ℕ) : Convex.affineDim (cube n) = n := by
  have h := CubeFace.affineDim_toSet (⊤ : CubeFace n)
  have htop : (⊤ : CubeFace n).toSet = cube n :=
    Subset.antisymm (CubeFace.toSet_subset_cube _) fun x hx => ⟨hx, fun j hj => absurd rfl hj⟩
  rwa [CubeFace.dim_top, htop] at h

/-- **Real functions on the cube** (Theorem 5.1 of arXiv:2404.11533, the case of the cube). For
`r ≤ n` and every continuous function `f : [-1, 1]ⁿ → ℝ` there are `r` pairwise disjoint faces of
the cube whose images under `f` have a common point. -/
theorem exists_disjoint_faces_cube {n r : ℕ} (hr : r ≤ n) {f : (Fin n → ℝ) → ℝ}
    (hf : ContinuousOn f (cube n)) :
    ∃ F : Fin r → Set (Fin n → ℝ), (∀ i, Convex.IsFace (cube n) (F i)) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧ ∃ y, ∀ i, y ∈ f '' F i :=
  exists_disjoint_faces_of_cliqueFree (isPolytope_cube n) (hr.trans_eq (affineDim_cube n).symm)
    (cliqueFree_graph_cube n) hf

end Cube

end TopComb.PolytopeTverberg
