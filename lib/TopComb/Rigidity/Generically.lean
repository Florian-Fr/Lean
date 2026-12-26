module

public import TopComb.Rigidity.Dimension
public import TopComb.Rigidity.Generic

/-!
# Generic rigidity

A graph `G` with finitely many vertices is *generically `d`-rigid* over the field `K` if some
framework `V → K^d` is infinitesimally rigid. Over an infinite field this is equivalent to the
rigidity of the generic frameworks.

* `TopComb.Rigidity.IsInfinitesimallyRigid.eventually`: if one framework is infinitesimally rigid,
  the generic frameworks are infinitesimally rigid;
  `TopComb.Rigidity.genericallyRigid_iff_eventually`.
* `TopComb.Rigidity.eventually_affineIndependent`: any `d + 1` vertices of a generic framework are
  affinely independent.
* `TopComb.Rigidity.genericallyRigid_iff_rank`: for a graph with at least `d` vertices, `G` is
  generically `d`-rigid if and only if the rigidity matrix of a generic framework has the rank
  `d |V| - C(d + 1, 2)`.
* `TopComb.Rigidity.genericallyRigid_top`: complete graphs are generically `d`-rigid for every `d`.
* `TopComb.Rigidity.GenericallyRigid.union`: **the gluing lemma**. If the subgraphs induced on `S`
  and `T` are generically `d`-rigid and `S ∩ T` has at least `d` elements, the subgraph induced on
  `S ∪ T` is generically `d`-rigid.
* `TopComb.Rigidity.GenericallyRigid.insert`: a vertex may be added and joined to at least `d`
  vertices.
* `TopComb.Rigidity.GenericallyRigid.mul_card_le`: a generically `d`-rigid graph has at least
  `d |V| - C(d + 1, 2)` edges.

The notion `TopComb.Rigidity.IsRigidOn G S p` is infinitesimal rigidity of the induced subgraph on
the set `S` of vertices, for a framework of the whole vertex set.

## References

* L. Asimow and B. Roth, *The rigidity of graphs, II*, J. Math. Anal. Appl. 68 (1979), 171–190.
* G. Kalai, *Rigidity and the lower bound theorem 1*, Invent. Math. 88 (1987), 125–151.
-/

@[expose] public section

open Filter Matrix Module MvPolynomial

namespace TopComb.Rigidity

variable {V : Type*} {d : ℕ} {K : Type*} [Field K]

/-! ### The generic framework -/

section Trivial

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The matrix whose columns span the space of trivial motions: a pair `(k, l)` stands for the
alternating matrix `E_kl - E_lk`, and an index `k` for the translation in the direction `k`. -/
def trivialMatrix (p : V → Fin d → R) : Matrix (V × Fin d) ((Fin d × Fin d) ⊕ Fin d) R :=
  Matrix.of fun x => Sum.elim
    (fun y => (if x.2 = y.1 then p x.1 y.2 else 0) - if x.2 = y.2 then p x.1 y.1 else 0)
    fun k => if x.2 = k then 1 else 0

theorem trivialMatrix_map (φ : R →+* S) (p : V → Fin d → R) :
    (trivialMatrix p).map φ = trivialMatrix fun v i => φ (p v i) := by
  ext x (y | k)
  · change φ ((if x.2 = y.1 then p x.1 y.2 else 0) - if x.2 = y.2 then p x.1 y.1 else 0) =
      (if x.2 = y.1 then φ (p x.1 y.2) else 0) - if x.2 = y.2 then φ (p x.1 y.1) else 0
    rw [map_sub, apply_ite φ, apply_ite φ, map_zero]
  · change φ (if x.2 = k then 1 else 0) = if x.2 = k then 1 else 0
    rw [apply_ite φ, map_zero, map_one]

theorem trivialMatrix_mulVec (p : V → Fin d → R) (c : (Fin d × Fin d) ⊕ Fin d → R) (v : V)
    (i : Fin d) : (trivialMatrix p *ᵥ c) (v, i) =
      ((Matrix.of (fun k l => c (.inl (k, l))) - (Matrix.of fun k l => c (.inl (k, l)))ᵀ) *ᵥ p v +
        fun k => c (.inr k)) i := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Pi.add_apply, Matrix.sub_mulVec,
    Pi.sub_apply,
    Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  congr 1
  · simp only [trivialMatrix, Matrix.of_apply, Sum.elim_inl, sub_mul, ite_mul, zero_mul,
      Finset.sum_sub_distrib, Fintype.sum_prod_type, Matrix.transpose_apply]
    congr 1
    · rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk.symm]) (by simp)]
      exact Finset.sum_congr rfl fun l _ => by rw [ite_eq_left rfl, mul_comm]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single i (fun l _ hl => by simp [hl.symm]) (by simp), ite_eq_left rfl,
        mul_comm]
  · simp [trivialMatrix]

theorem finrank_trivialMotions_eq_rank (p : V → Fin d → K) :
    finrank K (trivialMotions p) = (trivialMatrix p).rank := by
  have h : (LinearMap.range (trivialMatrix p).mulVecLin).map
      (LinearEquiv.curry K K V (Fin d)).toLinearMap = trivialMotions p := by
    ext m
    constructor
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      exact ⟨_, sub_transpose_mem _, _, fun v => funext fun i => trivialMatrix_mulVec p c v i⟩
    · rintro ⟨A, hA, b, h⟩
      obtain ⟨B, rfl⟩ := exists_eq_sub_transpose hA
      refine ⟨_, ⟨Sum.elim (fun y => B y.1 y.2) b, rfl⟩, funext fun v => funext fun i => ?_⟩
      exact (trivialMatrix_mulVec p _ v i).trans (congrFun (h v) i).symm
  rw [← h, LinearEquiv.finrank_map_eq, Matrix.rank]

end Trivial

/-- A framework whose space of motions is not larger than for `p₀` and whose space of trivial
motions is not smaller than for an infinitesimally rigid framework `p₀` is infinitesimally rigid. -/
theorem IsInfinitesimallyRigid.of_rank_le [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    {p₀ p : V → Fin d → K} (h₀ : IsInfinitesimallyRigid H p₀)
    (h₁ : (rigidityMatrix H p₀).rank ≤ (rigidityMatrix G p).rank)
    (h₂ : (trivialMatrix p₀).rank ≤ (trivialMatrix p).rank) : IsInfinitesimallyRigid G p := by
  rw [isInfinitesimallyRigid_iff_finrank_le, finrank_trivialMotions_eq_rank] at h₀ ⊢
  have h₃ := finrank_motions_add_rank H p₀
  have h₄ := finrank_motions_add_rank G p
  omega

/-- **Infinitesimal rigidity is a generic property**: if one framework is infinitesimally rigid, the
generic frameworks are. -/
theorem IsInfinitesimallyRigid.eventually [Finite V] {G : SimpleGraph V} {p₀ : V → Fin d → K}
    (h : IsInfinitesimallyRigid G p₀) :
    ∀ᶠ p in genericFrameworks V d K, IsInfinitesimallyRigid G p := by
  classical
  have := Fintype.ofFinite V
  let P : V → Fin d → MvPolynomial (V × Fin d) K := fun v i => X (v, i)
  have hP : ∀ p : V → Fin d → K, (fun v i => evalAt p (P v i)) = p := fun p =>
    funext fun v => funext fun i => evalAt_X p v i
  filter_upwards [eventually_rank_map_eval_le (rigidityMatrix G P) p₀,
    eventually_rank_map_eval_le (trivialMatrix P) p₀] with p h₁ h₂
  rw [rigidityMatrix_map, rigidityMatrix_map, hP, hP] at h₁
  rw [trivialMatrix_map, trivialMatrix_map, hP, hP] at h₂
  exact h.of_rank_le h₁ h₂

/-- Any `d + 1` vertices of a generic framework in `K^d` are affinely independent. -/
theorem eventually_affineIndependent [Finite V] : ∀ᶠ p in genericFrameworks V d K,
    ∀ s : Finset V, s.card ≤ d + 1 → AffineIndependent K fun x : s => p x := by
  classical
  refine eventually_all.mpr fun s => ?_
  by_cases hs : s.card ≤ d + 1
  swap
  · exact Eventually.of_forall fun p h => absurd h hs
  rcases s.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · exact Eventually.of_forall fun p _ => affineIndependent_of_subsingleton K _
  let I := {x : s // x ≠ ⟨v, hv⟩}
  have hI : Fintype.card I + 1 = s.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_coe]
    have := Finset.card_pos.mpr ⟨v, hv⟩
    omega
  obtain ⟨e⟩ : Nonempty (I ↪ Fin d) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin]; omega)
  let M : Matrix I (Fin d) (MvPolynomial (V × Fin d) K) :=
    Matrix.of fun x i => X (x.1.1, i) - X (v, i)
  have hM : ∀ p : V → Fin d → K, M.map (evalAt p) = Matrix.of fun x : I => p x.1.1 - p v :=
    fun p => by
    ext x i
    simp [M]
  let p₀ : V → Fin d → K := fun u =>
    if h : ∃ x : I, x.1.1 = u then Pi.single (e h.choose) 1 else 0
  have hp₀ : ∀ x : I, p₀ x.1.1 = Pi.single (e x) 1 := fun x => by
    have h : ∃ y : I, y.1.1 = x.1.1 := ⟨x, rfl⟩
    have h' : h.choose = x := Subtype.ext (Subtype.ext h.choose_spec)
    simp only [p₀, dite_eq_left h, h']
  have hv₀ : p₀ v = 0 := dite_eq_right fun ⟨x, hx⟩ => x.2 (Subtype.ext hx)
  have hrank : (M.map (evalAt p₀)).rank = Fintype.card I := by
    refine LinearIndependent.rank_matrix ?_
    have : (M.map (evalAt p₀)).row = (fun i => Pi.single i 1) ∘ e := by
      rw [hM]
      funext x
      change p₀ x.1.1 - p₀ v = _
      rw [hp₀, hv₀, sub_zero]
      rfl
    rw [this]
    exact (Pi.linearIndependent_single_one (Fin d) K).comp e e.injective
  filter_upwards [eventually_rank_map_eval_le M p₀] with p hp _
  rw [hrank, hM, Matrix.rank_eq_finrank_span_row] at hp
  rw [affineIndependent_iff_linearIndependent_vsub K _ (⟨v, hv⟩ : s)]
  exact linearIndependent_iff_card_le_finrank_span.mpr hp

/-! ### Generic rigidity -/

/-- A graph is **generically `d`-rigid** over the field `K` if it has an infinitesimally rigid
framework in `K^d`. For a finite graph and an infinite field, the generic frameworks are then
infinitesimally rigid. -/
def GenericallyRigid {V : Type*} (K : Type*) [Field K] (d : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ p : V → Fin d → K, IsInfinitesimallyRigid G p

/-- A finite graph is generically `d`-rigid if and only if its generic frameworks in `K^d` are
infinitesimally rigid. -/
theorem genericallyRigid_iff_eventually [Finite V] [Infinite K] {G : SimpleGraph V} :
    GenericallyRigid K d G ↔ ∀ᶠ p in genericFrameworks V d K, IsInfinitesimallyRigid G p :=
  ⟨fun ⟨_, h⟩ => h.eventually, fun h => h.exists⟩

theorem GenericallyRigid.eventually [Finite V] {G : SimpleGraph V} (h : GenericallyRigid K d G) :
    ∀ᶠ p in genericFrameworks V d K, IsInfinitesimallyRigid G p := by
  obtain ⟨p, hp⟩ := h
  exact hp.eventually

theorem GenericallyRigid.mono {G H : SimpleGraph V} (h : G ≤ H) (hG : GenericallyRigid K d G) :
    GenericallyRigid K d H := by
  obtain ⟨p, hp⟩ := hG
  exact ⟨p, hp.mono h⟩

/-- Infinitesimal rigidity passes to a graph on another vertex set along a bijection of the vertices
that maps edges to edges. -/
theorem IsInfinitesimallyRigid.of_equiv {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : V ≃ W)
    (he : ∀ u v, G.Adj u v → H.Adj (e u) (e v)) {p : W → Fin d → K}
    (h : IsInfinitesimallyRigid G (p ∘ e)) : IsInfinitesimallyRigid H p := by
  intro m hm
  obtain ⟨A, hA, b, hb⟩ := h (show m ∘ e ∈ motions G (p ∘ e) from fun u v huv =>
    hm _ _ (he u v huv))
  refine ⟨A, hA, b, fun w => ?_⟩
  simpa using hb (e.symm w)

/-- Generic rigidity passes to a graph on another vertex set along a bijection of the vertices that
maps edges to edges. -/
theorem GenericallyRigid.of_equiv {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : V ≃ W)
    (he : ∀ u v, G.Adj u v → H.Adj (e u) (e v)) (h : GenericallyRigid K d G) :
    GenericallyRigid K d H := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p ∘ e.symm, IsInfinitesimallyRigid.of_equiv e he ?_⟩
  rwa [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

/-- **Generic rigidity and the rank.** Over an infinite field a finite graph with at least `d`
vertices is generically `d`-rigid if and only if the rank of the rigidity matrix is
`d |V| - C(d + 1, 2)` for the generic frameworks.
-/
theorem genericallyRigid_iff_rank [Fintype V] [DecidableEq V] [Infinite K] {G : SimpleGraph V}
    (hd : d ≤ Fintype.card V) :
    GenericallyRigid K d G ↔ ∀ᶠ p in genericFrameworks V d K,
      (rigidityMatrix G p).rank + (d + 1).choose 2 = d * Fintype.card V := by
  rw [genericallyRigid_iff_eventually]
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) hd
  refine eventually_congr ?_
  filter_upwards [eventually_affineIndependent (V := V) (d := d) (K := K)] with p hp
  exact isInfinitesimallyRigid_iff_rank_add (v := fun x : s => x.1) (hp s (by omega))
    (by rw [Fintype.card_coe, hs])

/-- **A generically `d`-rigid graph has at least `d |V| - C(d + 1, 2)` edges.** -/
theorem GenericallyRigid.mul_card_le [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (h : GenericallyRigid K d G) :
    d * Fintype.card V ≤ Fintype.card G.edgeSet + (d + 1).choose 2 := by
  classical
  obtain ⟨p, hp⟩ := h
  exact hp.mul_card_le

/-! ### Rigidity on a set of vertices -/

/-- The framework `p` is infinitesimally rigid on the set `S` of vertices: a map that is an
infinitesimal motion for the edges of `G` with both ends in `S` agrees on `S` with a trivial motion.
-/
def IsRigidOn (G : SimpleGraph V) (S : Set V) (p : V → Fin d → K) : Prop :=
  ∀ m : V → Fin d → K, (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → (p u - p v) ⬝ᵥ (m u - m v) = 0) →
    ∃ A ∈ alternatingMatrices d K, ∃ b, ∀ v ∈ S, m v = A *ᵥ p v + b

/-- Rigidity on a set `S` is infinitesimal rigidity of the induced subgraph on `S`. -/
theorem isRigidOn_iff {G : SimpleGraph V} {S : Set V} {p : V → Fin d → K} :
    IsRigidOn G S p ↔ IsInfinitesimallyRigid (G.induce S) (p ∘ ((↑) : S → V)) := by
  classical
  constructor
  · intro h m hm
    obtain ⟨A, hA, b, hb⟩ := h (fun v => if hv : v ∈ S then m ⟨v, hv⟩ else 0) fun u hu v hv
      huv => by
      rw [dite_eq_left hu, dite_eq_left hv]
      exact hm ⟨u, hu⟩ ⟨v, hv⟩ huv
    exact ⟨A, hA, b, fun v => by simpa using hb v v.2⟩
  · intro h m hm
    obtain ⟨A, hA, b, hb⟩ := h (show m ∘ ((↑) : S → V) ∈ motions _ _ from
      fun u v huv => hm u u.2 v v.2 huv)
    exact ⟨A, hA, b, fun v hv => hb ⟨v, hv⟩⟩

/-- **The gluing lemma**, for a given framework: if the framework is infinitesimally rigid on `S`
and on `T`, and `S ∩ T` contains `d` affinely independent points, it is infinitesimally rigid on
`S ∪ T`. -/
theorem IsRigidOn.union {G : SimpleGraph V} {S T : Set V} {p : V → Fin d → K} (hS : IsRigidOn G S p)
    (hT : IsRigidOn G T p) {ι : Type*} [Fintype ι] {v : ι → V} (hv : AffineIndependent K (p ∘ v))
    (hι : d ≤ Fintype.card ι) (hvS : ∀ i, v i ∈ S) (hvT : ∀ i, v i ∈ T) :
    IsRigidOn G (S ∪ T) p := by
  intro m hm
  obtain ⟨A, hA, b, hb⟩ := hS m fun u hu v hv => hm u (.inl hu) v (.inl hv)
  obtain ⟨A', hA', b', hb'⟩ := hT m fun u hu v hv => hm u (.inr hu) v (.inr hv)
  obtain ⟨h1, h2⟩ := eq_zero_of_affineIndependent hv hι (sub_mem hA hA') (b := b - b') fun i => by
    have h : A *ᵥ p (v i) + b = A' *ᵥ p (v i) + b' := (hb _ (hvS i)).symm.trans (hb' _ (hvT i))
    rw [Function.comp_apply, Matrix.sub_mulVec, sub_add_sub_comm, h, sub_self]
  obtain rfl := sub_eq_zero.mp h1
  obtain rfl := sub_eq_zero.mp h2
  exact ⟨A, hA, b, fun v hv => hv.elim (hb v) (hb' v)⟩

/-- Rigidity on `S` passes to the set with one further vertex `v` if the vectors from `v` to its
neighbours in `S` span `K^d`: only the zero vector is orthogonal to all of them. -/
theorem IsRigidOn.insert {G : SimpleGraph V} {S : Set V} {p : V → Fin d → K} (hS : IsRigidOn G S p)
    {v : V} {C : Set V} (hC : C ⊆ S) (hadj : ∀ c ∈ C, G.Adj c v)
    (hspan : ∀ y, (∀ c ∈ C, (p c - p v) ⬝ᵥ y = 0) → y = 0) : IsRigidOn G (insert v S) p := by
  intro m hm
  obtain ⟨A, hA, b, hb⟩ := hS m fun u hu w hw => hm u (.inr hu) w (.inr hw)
  refine ⟨A, hA, b, fun w hw => ?_⟩
  rcases hw with rfl | hw
  swap
  · exact hb w hw
  refine sub_eq_zero.mp (hspan _ fun c hc => ?_)
  have h := hm c (.inr (hC hc)) w (.inl rfl) (hadj c hc)
  have h' : m w - (A *ᵥ p w + b) = A *ᵥ (p c - p w) - (m c - m w) := by
    rw [hb c (hC hc), Matrix.mulVec_sub]
    abel
  rw [h', dotProduct_sub, h, dotProduct_mulVec_self hA, sub_zero]

/-- The complete graph is infinitesimally rigid at points any `d + 1` of which are affinely
independent. -/
theorem isInfinitesimallyRigid_top_of_generalPosition [Finite V] {p : V → Fin d → K}
    (hp : ∀ s : Finset V, s.card ≤ d + 1 → AffineIndependent K fun x : s => p x) :
    IsInfinitesimallyRigid ⊤ p := by
  classical
  have := Fintype.ofFinite V
  have key : ∀ s : Finset V, s.card ≤ d + 1 → IsRigidOn ⊤ (s : Set V) p := fun s hs => by
    refine isRigidOn_iff.mpr ?_
    have : (⊤ : SimpleGraph V).induce (s : Set V) = ⊤ :=
      SimpleGraph.comap_top Subtype.val_injective
    rw [this]
    exact isInfinitesimallyRigid_top (hp s hs)
  by_cases hd : Fintype.card V ≤ d
  · intro m hm
    obtain ⟨A, hA, b, hb⟩ := key Finset.univ (by rw [Finset.card_univ]; omega) m
      fun u _ v _ => hm u v
    exact ⟨A, hA, b, fun v => hb v (Finset.mem_univ v)⟩
  intro m hm
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) (n := d)
    (by rw [Finset.card_univ]; omega)
  obtain ⟨A, hA, b, hb⟩ := key s (by omega) m fun u _ v _ => hm u v
  refine ⟨A, hA, b, fun v => ?_⟩
  obtain ⟨A', hA', b', hb'⟩ := key (insert v s) ((Finset.card_insert_le _ _).trans (by omega)) m
    fun u _ v _ => hm u v
  obtain ⟨h1, h2⟩ := eq_zero_of_affineIndependent (hp s (by omega))
    (by rw [Fintype.card_coe, hs]) (sub_mem hA hA') (b := b - b') fun i => by
      have h : A *ᵥ p i + b = A' *ᵥ p i + b' := (hb _ i.2).symm.trans
        (hb' _ (Finset.mem_insert_of_mem i.2))
      rw [Matrix.sub_mulVec, sub_add_sub_comm, h, sub_self]
  rw [sub_eq_zero.mp h1, sub_eq_zero.mp h2]
  exact hb' v (Finset.mem_insert_self v s)

/-- **Finite complete graphs are generically `d`-rigid** over an infinite field, for every `d`. -/
theorem genericallyRigid_top [Finite V] [Infinite K] :
    GenericallyRigid K d (⊤ : SimpleGraph V) := by
  obtain ⟨p, hp⟩ := (eventually_affineIndependent (V := V) (d := d) (K := K)).exists
  exact ⟨p, isInfinitesimallyRigid_top_of_generalPosition hp⟩

/-- A generic framework of the whole vertex set is infinitesimally rigid on `S` if the induced
subgraph is generically rigid. -/
theorem GenericallyRigid.eventually_isRigidOn [Finite V] {G : SimpleGraph V} {S : Set V}
    (h : GenericallyRigid K d (G.induce S)) :
    ∀ᶠ p in genericFrameworks V d K, IsRigidOn G S p := by
  filter_upwards [(tendsto_restrict (Subtype.val_injective (p := (· ∈ S)))).eventually h.eventually]
    with p hp
  exact isRigidOn_iff.mpr hp

/-- If some framework is rigid on `S`, the induced subgraph on `S` is generically rigid. -/
theorem IsRigidOn.genericallyRigid {G : SimpleGraph V} {S : Set V} {p : V → Fin d → K}
    (h : IsRigidOn G S p) : GenericallyRigid K d (G.induce S) :=
  ⟨_, isRigidOn_iff.mp h⟩

/-- **The gluing lemma** for finite graphs over an infinite field. If the induced subgraphs of `G`
on `S` and on `T` are generically `d`-rigid, and `S ∩ T` has at least `d` elements, the induced
subgraph on `S ∪ T` is generically `d`-rigid. -/
theorem GenericallyRigid.union [Finite V] [Infinite K] {G : SimpleGraph V} {S T : Set V}
    (hS : GenericallyRigid K d (G.induce S)) (hT : GenericallyRigid K d (G.induce T))
    (h : d ≤ (S ∩ T).ncard) : GenericallyRigid K d (G.induce (S ∪ T)) := by
  classical
  obtain ⟨p, h1, h2, h3⟩ := (hS.eventually_isRigidOn.and (hT.eventually_isRigidOn.and
    eventually_affineIndependent)).exists
  obtain ⟨s, hs, hsd⟩ := Finset.exists_subset_card_eq (s := (Set.toFinite (S ∩ T)).toFinset)
    (n := d)
    (by rwa [← Set.ncard_eq_toFinset_card])
  have hs' : ∀ i : s, i.1 ∈ S ∩ T := fun i => by simpa using hs i.2
  exact (h1.union h2 (v := fun x : s => x.1) (h3 s (by omega)) (by rw [Fintype.card_coe, hsd])
    (fun i => (hs' i).1) fun i => (hs' i).2).genericallyRigid

/-- If the induced subgraph on `S` is generically `d`-rigid, and `v` has at least `d` neighbours in
`S`, the induced subgraph on `S ∪ {v}` is generically `d`-rigid. -/
theorem GenericallyRigid.insert [Finite V] [Infinite K] {G : SimpleGraph V} {S : Set V}
    (hS : GenericallyRigid K d (G.induce S)) {v : V} (h : d ≤ {u | u ∈ S ∧ G.Adj u v}.ncard) :
    GenericallyRigid K d (G.induce (insert v S)) := by
  classical
  obtain ⟨p, h1, h2⟩ := (hS.eventually_isRigidOn.and eventually_affineIndependent).exists
  obtain ⟨s, hs, hsd⟩ := Finset.exists_subset_card_eq
    (s := (Set.toFinite {u | u ∈ S ∧ G.Adj u v}).toFinset) (n := d)
    (by rwa [← Set.ncard_eq_toFinset_card])
  have hs' : ∀ i ∈ s, i ∈ S ∧ G.Adj i v := fun i hi => by simpa using hs hi
  have hv : v ∉ s := fun hv => (hs' v hv).2.ne rfl
  have hli := (affineIndependent_iff_linearIndependent_vsub K _
    (⟨v, Finset.mem_insert_self v s⟩ : (Insert.insert v s : Finset V))).mp
      (h2 (Insert.insert v s) (by rw [Finset.card_insert_of_notMem hv, hsd]))
  refine (h1.insert (v := v) (C := (s : Set V)) (fun i hi => (hs' i hi).1)
    (fun i hi => (hs' i hi).2) fun y hy => ?_).genericallyRigid
  have horth : ∀ i : {x : (Insert.insert v s : Finset V) // x ≠ ⟨v, Finset.mem_insert_self v s⟩},
      (p i.1 -ᵥ p v) ⬝ᵥ y = 0 := fun i => hy _ (Finset.mem_of_mem_insert_of_ne i.1.2
        fun h => i.2 (Subtype.ext h))
  have hcard : Fintype.card {x : (Insert.insert v s : Finset V) //
      x ≠ ⟨v, Finset.mem_insert_self v s⟩} = d := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_coe,
      Finset.card_insert_of_notMem hv, hsd, Nat.add_sub_cancel]
  have htop := hli.span_eq_top_of_card_eq_finrank' (by rw [hcard, finrank_fin_fun])
  refine dotProduct_eq_zero y fun x => ?_
  have hle : Submodule.span K (Set.range fun i : {x : (Insert.insert v s : Finset V) //
      x ≠ ⟨v, Finset.mem_insert_self v s⟩} => (p i.1 -ᵥ p v : Fin d → K)) ≤
        LinearMap.ker (dotProductEquiv K (Fin d) y) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact (dotProduct_comm _ _).trans (horth i)
  exact hle (htop.symm ▸ Submodule.mem_top (x := x))

end TopComb.Rigidity
