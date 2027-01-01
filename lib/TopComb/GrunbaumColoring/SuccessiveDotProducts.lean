module

public import TopComb.GrunbaumColoring.AlternatingOrders
public import TopComb.GrunbaumColoring.DotProductContractions

/-!
# Polyhedral embeddings of successive dot products

The contraction of a dot product at the remaining edges is the join of the contraction of the first
graph and of the pinched second graph. By induction this gives embeddings of successive dot products
from embeddings of the contracted graph and of the pinched graphs.

* `TopComb.GrunbaumColoring.exists_isIteratedDotProduct`: **polyhedral embeddings of successive dot
  products** (Lemma 2 of arXiv:2612.12823).

## References

* A. Ulrigg, *Grünbaum's Edge-Coloring Conjecture Fails in Every Orientable Genus at Least Three*,
  arXiv:2612.12823v1, Section 2.
-/

@[expose] public section

namespace TopComb.GrunbaumColoring

universe u

/-! ### The cyclic orders at the remaining vertices -/

namespace IsStepMap

variable {V V' : Type u} {k : ℕ} {Y : SimpleGraph V} {x y : Fin (k + 1) → V} {Y' : SimpleGraph V'}
  {π : V → V'} {S : MarkedGraph.{u}} {u₁ u₂ v₁ v₂ : V} {U U' : Type u} {D : SimpleGraph U}
  {i : S.Vertex → U} {j : V → U} {p : V' → Option S.Vertex} {q : Option S.Vertex → V'}
  {D' : SimpleGraph U'} {i' : V' → U'} {j' : Option S.Vertex → U'} {π₁ : U → U'}

/-- The dart of the join at a remaining vertex comes from an edge of the dot product at the same
vertex. -/
theorem exists_snd_dartI (h : IsStepMap Y x y Y' π S u₁ u₂ v₁ v₂ D i j p q D' i' j' π₁) {a b : V}
    (h1 : a ≠ x 0) (h2 : a ≠ y 0) (hab : Y.Adj a b) (d : Y'.Dart) (hd : d.fst = π a)
    (hd' : d.snd = π b) (hdz : d.fst ≠ π (x 0)) :
    ∃ b', D.Adj (j a) b' ∧ (h.join.dartI d hdz).snd = π₁ b' := by
  classical
  by_cases hb : π b = π (x 0)
  · obtain ⟨w, hw⟩ := h.exists_adj_ij h1 h2 hab.symm hb
    refine ⟨i w, SimpleGraph.Adj.symm hw, ?_⟩
    rw [h.map_i, ← (h.of_adj_ij h1 h2 hw).2, ← hd]
    exact ite_eq_left (hd'.trans hb)
  · obtain ⟨h3, h4⟩ := h.ne_of_image_ne hb
    refine ⟨j b, (h.dot.adj_j _ _ h1 h2 h3 h4).2 hab, ?_⟩
    rw [h.map_j b h3 h4, ← hd']
    exact ite_eq_right fun h5 => hb (hd'.symm.trans h5)

/-- The property that the edges from the two ends of a contracted edge alternate is the same in the
contraction of `Y` and in the contraction of the dot product. -/
theorem alternatesAt_iff (h : IsStepMap Y x y Y' π S u₁ u₂ v₁ v₂ D i j p q D' i' j' π₁)
    {R : RotationSystem Y'} {T : RotationSystem D'}
    (hT : ∀ d hd, T.next (h.join.dartI d hd) = h.join.dartI (R.next d) (by rwa [R.fst_next]))
    {c : V} (hc : c ≠ x 0) (hc' : c ≠ y 0) :
    T.AlternatesAt (π₁ (j c)) (π₁ '' D.neighborSet (j c)) ↔
      R.AlternatesAt (π c) (π '' Y.neighborSet c) := by
  -- a dart at the vertex leads to a neighbour of `c` in both graphs or in neither
  have key : ∀ (d : Y'.Dart) (hd : d.fst ≠ π (x 0)), d.fst = π c →
      ((h.join.dartI d hd).snd ∈ π₁ '' D.neighborSet (j c) ↔ d.snd ∈ π '' Y.neighborSet c) := by
    intro d hd hdc
    obtain ⟨-, a, b, hab, ha, hb⟩ := (h.contraction.adj_iff _ _).1 d.adj
    obtain ⟨h1, h2⟩ := h.ne_of_image_ne (ha ▸ hd)
    obtain ⟨b', hb', h3⟩ := h.exists_snd_dartI h1 h2 hab d ha.symm hb.symm hd
    have h4 : π₁ (j a) ≠ π₁ b' := by
      rw [← h3, h.map_j a h1 h2, ha]
      exact (h.join.dartI d hd).adj.ne
    rw [h3, h.isSimpleContraction.mem_image_iff hb' h4
      ((h.image_j_eq_iff h1 h2 hc hc').2 (ha.trans hdc)), ← hb,
      h.contraction.mem_image_iff hab (by rw [ha, hb]; exact d.adj.ne) (ha.trans hdc)]
    exact ⟨h.dot.inj_j _ _ h1 h2 hc hc', fun h5 => by rw [h5]⟩
  have hcz := h.image_ne hc hc'
  constructor
  · intro h1 d hd
    have hdz : d.fst ≠ π (x 0) := by rwa [hd]
    have h2 := h1 (h.join.dartI d hdz) (by
      rw [h.map_j c hc hc', ← hd]
      rfl)
    rw [hT] at h2
    rwa [key d hdz hd, key _ _ ((R.fst_next d).trans hd)] at h2
  · intro h1 d' hd'
    rw [h.map_j c hc hc'] at hd'
    rcases h.join.dart_cases d' with ⟨d, hd, rfl⟩ | ⟨e, he, rfl⟩
    · have h2 : d.fst = π c := h.join.inj_i _ _ hd hcz hd'
      rw [hT, key d hd h2, key _ _ ((R.fst_next d).trans h2)]
      exact h1 d h2
    · exact absurd hd'.symm (h.join.disjoint _ _ hcz he)

end IsStepMap

/-! ### One dot product -/

/-- The neighbours of a vertex of a cubic graph are known if three of them are known. -/
theorem IsCubic.hasNeighbors {V : Type u} {Y : SimpleGraph V} (hY : IsCubic Y) {u v u₁ u₂ : V}
    (hv : Y.Adj u v) (h₁ : Y.Adj u u₁) (h₂ : Y.Adj u u₂) (hne₁ : u₁ ≠ v) (hne₂ : u₂ ≠ v)
    (hne : u₁ ≠ u₂) : HasNeighbors Y u v u₁ u₂ where
  adj_iff w := by
    classical
    have h1 : (({v, u₁, u₂} : Finset V) : Set V) = Y.neighborSet u := by
      refine Set.eq_of_subset_of_ncard_le ?_ ?_ (hY.finite_neighborSet u)
      · intro w hw
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hw
        rcases hw with rfl | rfl | rfl
        · exact hv
        · exact h₁
        · exact h₂
      · rw [hY, Set.ncard_coe_finset, Finset.card_eq_three.2
          ⟨v, u₁, u₂, hne₁.symm, hne₂.symm, hne, rfl⟩]
    rw [← SimpleGraph.mem_neighborSet, ← h1]
    simp
  ne₁ := hne₁
  ne₂ := hne₂
  ne := hne

/-- The induction step for successive dot products: a dot product at the first edge and an embedding
of its contraction at the other edges. -/
theorem exists_isStepMap {V V' : Type u} [Finite V] {k : ℕ} {Y : SimpleGraph V} (hY : IsCubic Y)
    {x y : Fin (k + 1) → V} (hxy : IsDisjointEdgeFamily Y x y) {Y' : SimpleGraph V'} {π : V → V'}
    (hπ : IsSimpleContraction Y x y Y' π) (S : MarkedGraph.{u}) {g₀ g : ℕ} {R₀ : RotationSystem Y'}
    (h₀ : R₀.HasGenus g₀) (h₀' : R₀.FacesAreCycles) (h₀'' : R₀.FacesShareAtMostOneEdge)
    {R : RotationSystem S.pinched} (hR : R.HasGenus g) (hR' : R.FacesAreCycles)
    (hR'' : R.FacesShareAtMostOneEdge)
    (halt : R₀.AlternatesAt (π (x 0)) (π '' Y.neighborSet (x 0)) ↔
      R.AlternatesAt none {some S.a₁, some S.a₂}) (hmeet : R.FacesMeetOnlyAt none) :
    ∃ (u₁ u₂ v₁ v₂ : V) (U U' : Type u) (D : SimpleGraph U) (i : S.Vertex → U) (j : V → U)
      (p : V' → Option S.Vertex) (q : Option S.Vertex → V') (D' : SimpleGraph U') (i' : V' → U')
      (j' : Option S.Vertex → U') (π₁ : U → U')
      (h : IsStepMap Y x y Y' π S u₁ u₂ v₁ v₂ D i j p q D' i' j' π₁) (T : RotationSystem D'),
      T.HasGenus (g₀ + g) ∧ T.FacesAreCycles ∧ T.FacesShareAtMostOneEdge ∧
        ∀ d hd, T.next (h.join.dartI d hd) = h.join.dartI (R₀.next d) (by rwa [R₀.fst_next]) := by
  classical
  have : Finite V' := Finite.of_surjective π hπ.surjective
  have hxy₀ := hxy.adj 0
  have hπ₀ := hπ.eq_image_x_iff hxy 0
  have hyz : π (y 0) = π (x 0) := (hπ₀ _).2 (.inr rfl)
  obtain ⟨X, A, hX, hA, hXA⟩ := exists_cyclicOrders (hπ.ncard_neighborSet hxy₀ hπ₀ hY)
    S.ncard_neighborSet_pinched
    (by rw [hπ.inter_eq hxy₀ hπ₀, hπ.ncard_image_sdiff hxy₀ hπ₀ hY])
    S.ncard_neighborSet_pinched_inter halt
  obtain ⟨p, q, hp, hq, hpX⟩ := exists_bijection hX hA
  have hXz : ∀ m, X m ≠ π (x 0) := fun m => ((hX.adj_iff _).2 ⟨m, rfl⟩).ne'
  -- the neighbours of `x 0`
  have hu : ∀ a, (a = S.a₁ ∨ a = S.a₂) → ∃ m u, A m = some a ∧ X m = π u ∧ Y.Adj (x 0) u ∧
      u ≠ y 0 := by
    intro a ha
    obtain ⟨m, hm⟩ := (hA.adj_iff (some a)).1 (by
      rw [← SimpleGraph.mem_neighborSet, S.neighborSet_pinched]
      rcases ha with rfl | rfl <;> simp)
    obtain ⟨u, hu, hum⟩ := (hXA m).2 (by rw [hm]; rcases ha with rfl | rfl <;> simp)
    exact ⟨m, u, hm, hum.symm, hu, fun h1 => hXz m (by rw [← hum, h1, hyz])⟩
  -- the neighbours of `y 0`
  have hv : ∀ b, (b = S.b₁ ∨ b = S.b₂) → ∃ m v, A m = some b ∧ X m = π v ∧ Y.Adj (y 0) v ∧
      v ≠ x 0 := by
    intro b hb
    obtain ⟨m, hm⟩ := (hA.adj_iff (some b)).1 (by
      rw [← SimpleGraph.mem_neighborSet, S.neighborSet_pinched]
      rcases hb with rfl | rfl <;> simp)
    have h1 : X m ∉ π '' Y.neighborSet (x 0) := by
      rw [hXA m, hm]
      rcases hb with rfl | rfl
      · simp [S.edges.ne₁₁.symm, S.edges.ne₂₁.symm]
      · simp [S.edges.ne₁₂.symm, S.edges.ne₂₂.symm]
    obtain ⟨-, a, v, hav, ha, hvm⟩ := (hπ.adj_iff _ _).1 ((hX.adj_iff _).2 ⟨m, rfl⟩)
    rcases (hπ₀ a).1 ha with rfl | rfl
    · exact absurd ⟨v, hav, hvm⟩ h1
    · exact ⟨m, v, hm, hvm.symm, hav, fun h2 => hXz m (by rw [← hvm, h2])⟩
  obtain ⟨m₁, u₁, hm₁, hXu₁, hu₁, hu₁'⟩ := hu _ (.inl rfl)
  obtain ⟨m₂, u₂, hm₂, hXu₂, hu₂, hu₂'⟩ := hu _ (.inr rfl)
  obtain ⟨m₃, v₁, hm₃, hXv₁, hv₁, hv₁'⟩ := hv _ (.inl rfl)
  obtain ⟨m₄, v₂, hm₄, hXv₂, hv₂, hv₂'⟩ := hv _ (.inr rfl)
  have hne : ∀ {m m' : Fin 4} {a a' : S.Vertex} {c c' : V}, A m = some a → A m' = some a' →
      X m = π c → X m' = π c' → a ≠ a' → c ≠ c' := by
    rintro m m' a a' c c' h1 h2 h3 h4 h5 rfl
    obtain rfl := hX.injective (h3.trans h4.symm)
    exact h5 (Option.some_injective _ (h1.symm.trans h2))
  have hdot := isDotProduct_dotProduct S.edges
    (hY.hasNeighbors hxy₀ hu₁ hu₂ hu₁' hu₂' (hne hm₁ hm₂ hXu₁ hXu₂ S.edges.adj_a.ne))
    (hY.hasNeighbors hxy₀.symm hv₁ hv₂ hv₁' hv₂' (hne hm₃ hm₄ hXv₁ hXv₂ S.edges.adj_b.ne)) S.a₁
  have hjoin := isVertexJoin_vertexJoin Y' (π (x 0)) S.pinched none hp hq ⟨X 0, hXz 0⟩
    ⟨some S.a₁, Option.some_ne_none _⟩
  let π₁ : S.Vertex ⊕ {v : V // v ≠ x 0 ∧ v ≠ y 0} →
      {s // s ≠ π (x 0)} ⊕ {w : Option S.Vertex // w ≠ none} :=
    Sum.elim (fun w => .inr ⟨some w, Option.some_ne_none w⟩) fun v => .inl ⟨π v.1, fun h1 =>
      ((hπ₀ _).1 h1).elim v.2.1 v.2.2⟩
  have hstep : IsStepMap Y x y Y' π S u₁ u₂ v₁ v₂ _ _ _ p q _ _ _ π₁ :=
    { edges := hxy
      contraction := hπ
      dot := hdot
      join := hjoin
      map_u₁ := by rw [← hXu₁, hpX, hm₁]
      map_u₂ := by rw [← hXu₂, hpX, hm₂]
      map_v₁ := by rw [← hXv₁, hpX, hm₃]
      map_v₂ := by rw [← hXv₂, hpX, hm₄]
      map_i := fun w => congrArg Sum.inr (dite_eq_right (Option.some_ne_none w)).symm
      map_j := fun v h1 h2 => by
        rw [dotInr_of_ne _ ⟨h1, h2⟩]
        exact congrArg Sum.inl (dite_eq_right fun h3 => ((hπ₀ _).1 h3).elim h1 h2).symm }
  obtain ⟨T, h1, h2, h3, h4⟩ := hjoin.exists_rotationSystem_next h₀ hR h₀' h₀'' hR' hR'' hX hA hpX
    hmeet
  exact ⟨u₁, u₂, v₁, v₂, _, _, _, _, _, p, q, _, _, _, π₁, hstep, T, h1, h2, h3, h4⟩

/-! ### The main result -/

/-- **Polyhedral embeddings of successive dot products** (Lemma 2 of arXiv:2612.12823). Let `Y` be a
finite cubic graph with pairwise disjoint edges `x i y i`, and let `Y'` be obtained by contracting
each edge `x i y i` to a vertex `π (x i)`. For each `i` let `S i` be a finite cubic graph with two
marked edges `a₁a₂` and `b₁b₂` with no common end, and let `(S i).pinched` be obtained by
subdividing these two edges and identifying the two additional vertices to a vertex `none`. Suppose
that

* `Y'` is simple, and `Y'` and the graphs `(S i).pinched` have embeddings in orientable surfaces of
  genera `g₀` and `g i` in which every face is bounded by a cycle and two faces have at most one
  common edge;
* for each `i`, the edges from `x i` and the edges from `y i` alternate at `π (x i)` if and only if
  the edges to `a₁, a₂` and the edges to `b₁, b₂` alternate at `none`;
* two faces of `(S i).pinched` at `none` with no common edge at `none` have no common edge at all.

Then a graph `D` obtained from `Y` by successive dot products with the graphs `S i` has a polyhedral
embedding in the orientable surface of genus `g₀ + ∑ i, g i`. If none of the graphs `Y` and `S i`
has a Tait colouring, then `D` has no Tait colouring. -/
theorem exists_isIteratedDotProduct {k : ℕ} : ∀ {V V' : Type u} [Finite V] {Y : SimpleGraph V}
    (_ : IsCubic Y) {x y : Fin k → V} (_ : IsDisjointEdgeFamily Y x y) {Y' : SimpleGraph V'}
    {π : V → V'} (_ : IsSimpleContraction Y x y Y' π) (S : Fin k → MarkedGraph.{u}) {g₀ : ℕ}
    {R₀ : RotationSystem Y'} (_ : R₀.HasGenus g₀) (_ : R₀.FacesAreCycles)
    (_ : R₀.FacesShareAtMostOneEdge) {g : Fin k → ℕ} {R : ∀ i, RotationSystem (S i).pinched}
    (_ : ∀ i, (R i).HasGenus (g i)) (_ : ∀ i, (R i).FacesAreCycles)
    (_ : ∀ i, (R i).FacesShareAtMostOneEdge)
    (_ : ∀ i, R₀.AlternatesAt (π (x i)) (π '' Y.neighborSet (x i)) ↔
      (R i).AlternatesAt none {some (S i).a₁, some (S i).a₂})
    (_ : ∀ i, (R i).FacesMeetOnlyAt none),
    ∃ (U : Type u) (D : SimpleGraph U), IsIteratedDotProduct Y x y S D ∧ Finite U ∧ IsCubic D ∧
      HasPolyhedralEmbedding D (g₀ + ∑ i, g i) ∧
      (¬ Y.EdgeColorable 3 → (∀ i, ¬ (S i).graph.EdgeColorable 3) → ¬ D.EdgeColorable 3) := by
  induction k with
  | zero =>
    intro V V' _ Y hY x y _ Y' π hπ S g₀ R₀ h1 h2 h3 g R _ _ _ _ _
    have : Finite V' := Finite.of_surjective π hπ.surjective
    obtain ⟨e⟩ := hπ.iso_of_isEmpty
    have hY' : IsCubic Y' := hY.of_iso e.symm
    refine ⟨V, Y, .zero Y x y S, ‹_›, hY, ?_, fun h _ => h⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact HasPolyhedralEmbedding.of_iso hY'
      ⟨R₀, h1, RotationSystem.isPolyhedral_of_isCubic hY' h2 h3⟩ e
  | succ k ih =>
    intro V V' _ Y hY x y hxy Y' π hπ S g₀ R₀ h1 h2 h3 g R h4 h5 h6 h7 h8
    obtain ⟨u₁, u₂, v₁, v₂, U, U', D, i, j, p, q, D', i', j', π₁, h, T, hT1, hT2, hT3, hT4⟩ :=
      exists_isStepMap hY hxy hπ (S 0) h1 h2 h3 (h4 0) (h5 0) (h6 0) (h7 0) (h8 0)
    have := h.dot.finite
    have hD := h.dot.isCubic (S 0).isCubic hY
    obtain ⟨U₁, D₁, h9, h10, h11, h12, -⟩ := ih hD h.isDisjointEdgeFamily h.isSimpleContraction
      (fun m => S m.succ) hT1 hT2 hT3 (g := fun m => g m.succ) (R := fun m => R m.succ)
      (fun m => h4 m.succ) (fun m => h5 m.succ) (fun m => h6 m.succ) (fun m =>
        (h.alternatesAt_iff hT4 (hxy.ne_xx _ _ (Fin.succ_ne_zero m))
          (hxy.ne_xy _ _ (Fin.succ_ne_zero m))).trans (h7 m.succ)) fun m => h8 m.succ
    have h13 : IsIteratedDotProduct Y x y S D₁ := .succ h.dot h9
    refine ⟨U₁, D₁, h13, h10, h11, ?_, h13.not_edgeColorable ‹_› hY⟩
    rwa [Fin.sum_univ_succ, ← add_assoc]

end TopComb.GrunbaumColoring
