module

public import TopComb.Index.BoxCone
public import TopComb.Rigidity.Generically

/-!
# The cone lemma

The cone of a graph `G` has one further vertex, the apex, that is joined to all vertices of `G`
(`TopComb.coneGraph G`, on the vertex type `Option V`).

* `TopComb.Rigidity.isInfinitesimallyRigid_coneGraph_iff`: let `q` be a framework of `G` in `K^d`.
  The framework of the cone in `K^(d+1)` with the apex at the origin and the vertices of `G` at the
  points `(1, q v)` is infinitesimally rigid if and only if `q` is.
* `TopComb.Rigidity.isInfinitesimallyRigid_coneGraph_smul_iff`: the infinitesimal rigidity of a
  framework of the cone does not change if the vertices of `G` move on the lines through the apex.
* `TopComb.Rigidity.genericallyRigid_coneGraph_iff`: **the cone lemma**: `G` is generically
  `d`-rigid if and only if its cone is generically `(d + 1)`-rigid.
* `TopComb.Rigidity.GenericallyRigid.insert_apex`: if the induced subgraph on `S` is generically
  `d`-rigid and `v` is adjacent to all vertices of `S`, the induced subgraph on `S ∪ {v}` is
  generically `(d + 1)`-rigid.

## References

* W. Whiteley, *Cones, infinity and 1-story buildings*, Structural Topology 8 (1983), 53–70.
-/

@[expose] public section

open Filter Matrix Module MvPolynomial

namespace TopComb.Rigidity

variable {V : Type*} {d : ℕ} {K : Type*} [Field K]

/-- The framework of the cone with the apex at the origin. -/
def coneFramework (P : V → Fin d → K) : Option V → Fin d → K := fun a => a.elim 0 P

/-- A framework of the cone with the apex at the origin is infinitesimally rigid if and only if each
map `n` with `P v ⬝ n v = 0` for all vertices and `P u ⬝ n v + P v ⬝ n u = 0` for all edges is the
composition of `P` with an alternating matrix. -/
theorem isInfinitesimallyRigid_coneFramework_iff {G : SimpleGraph V} {P : V → Fin d → K} :
    IsInfinitesimallyRigid (coneGraph G) (coneFramework P) ↔
      ∀ n : V → Fin d → K, (∀ v, P v ⬝ᵥ n v = 0) →
        (∀ u v, G.Adj u v → P u ⬝ᵥ n v + P v ⬝ᵥ n u = 0) →
          ∃ A ∈ alternatingMatrices d K, ∀ v, n v = A *ᵥ P v := by
  have key : ∀ u v (n : V → Fin d → K), (∀ v, P v ⬝ᵥ n v = 0) →
      (P u - P v) ⬝ᵥ (n u - n v) = -(P u ⬝ᵥ n v + P v ⬝ᵥ n u) := fun u v n h => by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, h, h]
    ring
  constructor
  · intro h n h1 h2
    obtain ⟨A, hA, b, hb⟩ := h (show (fun a : Option V => a.elim 0 n) ∈ motions _ _ by
      rintro (_ | u) (_ | v) huv
      · exact huv.elim
      · change (0 - P v) ⬝ᵥ (0 - n v) = 0
        rw [zero_sub, zero_sub, neg_dotProduct_neg, h1]
      · change (P u - 0) ⬝ᵥ (n u - 0) = 0
        rw [sub_zero, sub_zero, h1]
      · change (P u - P v) ⬝ᵥ (n u - n v) = 0
        rw [key u v n h1, h2 u v huv, neg_zero])
    have hb0 : 0 = A *ᵥ (0 : Fin d → K) + b := hb none
    rw [Matrix.mulVec_zero, zero_add] at hb0
    subst hb0
    exact ⟨A, hA, fun v => (hb (some v)).trans (add_zero _)⟩
  · intro h m hm
    let n : V → Fin d → K := fun v => m (some v) - m none
    have h1 : ∀ v, P v ⬝ᵥ n v = 0 := fun v => by
      have := hm (some v) none trivial
      change (P v - 0) ⬝ᵥ n v = 0 at this
      rwa [sub_zero] at this
    obtain ⟨A, hA, hb⟩ := h n h1 fun u v huv => by
      have := hm (some u) (some v) huv
      change (P u - P v) ⬝ᵥ (m (some u) - m (some v)) = 0 at this
      rw [← sub_sub_sub_cancel_right (m (some u)) (m (some v)) (m none)] at this
      rw [← neg_eq_zero, ← key u v n h1]
      exact this
    refine ⟨A, hA, m none, ?_⟩
    rintro (_ | v)
    · change _ = A *ᵥ (0 : Fin d → K) + m none
      rw [Matrix.mulVec_zero, zero_add]
    · exact eq_add_of_sub_eq (hb v)

/-- The vertices of `G` can be moved on the lines through the apex. -/
theorem isInfinitesimallyRigid_coneGraph_smul_iff {G : SimpleGraph V} {P : V → Fin d → K}
    {c : V → K}
    (hc : ∀ v, c v ≠ 0) : IsInfinitesimallyRigid (coneGraph G) (coneFramework fun v => c v • P v) ↔
      IsInfinitesimallyRigid (coneGraph G) (coneFramework P) := by
  have key : ∀ (P : V → Fin d → K) (c : V → K), (∀ v, c v ≠ 0) →
      IsInfinitesimallyRigid (coneGraph G) (coneFramework P) →
        IsInfinitesimallyRigid (coneGraph G) (coneFramework fun v => c v • P v) := by
    intro P c hc h
    rw [isInfinitesimallyRigid_coneFramework_iff] at h ⊢
    intro n h1 h2
    obtain ⟨A, hA, hb⟩ := h (fun v => (c v)⁻¹ • n v) (fun v => by
      have := h1 v
      rw [smul_dotProduct, smul_eq_mul, mul_eq_zero] at this
      rw [dotProduct_smul, this.resolve_left (hc v), smul_zero]) fun u v huv => by
        have := h2 u v huv
        simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul] at this ⊢
        have hu := hc u
        have hv := hc v
        field_simp
        linear_combination this
    refine ⟨A, hA, fun v => ?_⟩
    rw [Matrix.mulVec_smul, ← hb v, smul_inv_smul₀ (hc v)]
  refine ⟨fun h => ?_, key P c hc⟩
  have := key _ (fun v => (c v)⁻¹) (fun v => inv_ne_zero (hc v)) h
  simpa only [inv_smul_smul₀ (hc _)] using this

/-- **The cone lemma for frameworks.** The framework `q` of `G` in `K^d` is infinitesimally rigid if
and only if the framework of the cone in `K^(d+1)` with the apex at the origin and the points
`(1, q v)` is infinitesimally rigid. -/
theorem isInfinitesimallyRigid_coneGraph_iff {G : SimpleGraph V} {q : V → Fin d → K} :
    IsInfinitesimallyRigid (coneGraph G) (coneFramework fun v => vecCons 1 (q v)) ↔
      IsInfinitesimallyRigid G q := by
  rw [isInfinitesimallyRigid_coneFramework_iff]
  constructor
  · intro h x hx
    obtain ⟨A, hA, hb⟩ := h (fun v => vecCons (-(q v ⬝ᵥ x v)) (x v)) (fun v => by simp) fun u v
      huv => by
      have := hx u v huv
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub] at this
      rw [cons_dotProduct_cons, cons_dotProduct_cons]
      linear_combination -this
    refine ⟨A.submatrix Fin.succ Fin.succ, ⟨fun i => hA.1 _, fun i j => hA.2 _ _⟩,
      fun i => A i.succ 0, fun v => funext fun i => ?_⟩
    have := congrFun (hb v) i.succ
    rw [cons_val_succ, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at this
    simp only [cons_val_zero, mul_one, cons_val_succ] at this
    rw [this, Pi.add_apply, add_comm]
    rfl
  · intro h n h1 h2
    have hn : ∀ v, n v = vecCons (-(q v ⬝ᵥ vecTail (n v))) (vecTail (n v)) := fun v => by
      have := h1 v
      rw [← cons_head_tail (n v), cons_dotProduct_cons, one_mul] at this
      conv_lhs => rw [← cons_head_tail (n v)]
      rw [eq_neg_of_add_eq_zero_left this]
    obtain ⟨A, hA, b, hb⟩ := h (show (fun v => vecTail (n v)) ∈ motions G q from fun u v huv => by
      have := h2 u v huv
      rw [hn u, hn v, cons_dotProduct_cons, cons_dotProduct_cons] at this
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub]
      linear_combination -this)
    let B : Matrix (Fin (d + 1)) (Fin (d + 1)) K :=
      Matrix.of (vecCons (vecCons 0 (-b)) fun i => vecCons (b i) (A i))
    refine ⟨B, ⟨fun i => ?_, fun i j => ?_⟩, fun v => ?_⟩
    · cases i using Fin.cases with
      | zero => rfl
      | succ i => exact hA.1 i
    · cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact neg_zero.symm
        | succ j => rfl
      | succ i =>
        cases j using Fin.cases with
        | zero => exact (neg_neg _).symm
        | succ j => exact hA.2 i j
    · rw [hn v]
      have hbv : vecTail (n v) = A *ᵥ q v + b := hb v
      rw [hbv]
      funext i
      cases i using Fin.cases with
      | zero =>
        change -(q v ⬝ᵥ (A *ᵥ q v + b)) = vecCons 0 (-b) ⬝ᵥ vecCons 1 (q v)
        rw [cons_dotProduct_cons, dotProduct_add, dotProduct_mulVec_self hA, neg_dotProduct,
          dotProduct_comm b]
        ring
      | succ i =>
        change (A *ᵥ q v + b) i = vecCons (b i) (A i) ⬝ᵥ vecCons 1 (q v)
        rw [cons_dotProduct_cons, mul_one, Pi.add_apply, add_comm]
        rfl

/-- **The cone lemma** (W. Whiteley, *Cones, infinity and 1-story buildings* (1983)): over an
infinite field a finite graph is generically `d`-rigid if and only if its cone is generically
`(d + 1)`-rigid. -/
theorem genericallyRigid_coneGraph_iff [Finite V] [Infinite K] {G : SimpleGraph V} :
    GenericallyRigid K (d + 1) (coneGraph G) ↔ GenericallyRigid K d G := by
  constructor
  · intro h
    have hne : ∀ᶠ p in genericFrameworks (Option V) (d + 1) K, ∀ v,
        p (some v) 0 - p none 0 ≠ 0 := by
      refine eventually_all.mpr fun v => ?_
      have hX : (MvPolynomial.X (some v, 0) - MvPolynomial.X (none, 0) :
          MvPolynomial (Option V × Fin (d + 1)) K) ≠ 0 :=
        sub_ne_zero.mpr fun h => by simpa using MvPolynomial.X_injective h
      filter_upwards [eventually_evalAt_ne_zero hX] with p hp
      simpa using hp
    obtain ⟨p, hp, hp0⟩ := (h.eventually.and hne).exists
    refine ⟨fun v => (p (some v) 0 - p none 0)⁻¹ • vecTail (p (some v) - p none), ?_⟩
    rw [← isInfinitesimallyRigid_coneGraph_iff, ← isInfinitesimallyRigid_coneGraph_smul_iff hp0,
      ← isInfinitesimallyRigid_add_const (p none)]
    refine (iff_of_eq (congrArg _ (_root_.funext fun a => ?_))).mpr hp
    rcases a with _ | v
    · exact zero_add _
    · change (p (some v) 0 - p none 0) • vecCons 1
        ((p (some v) 0 - p none 0)⁻¹ • vecTail (p (some v) - p none)) + p none = p (some v)
      rw [smul_cons, smul_inv_smul₀ (hp0 v), smul_eq_mul, mul_one]
      exact (congrArg (· + p none) (cons_head_tail (p (some v) - p none))).trans
        (sub_add_cancel _ _)
  · rintro ⟨q, hq⟩
    exact ⟨_, isInfinitesimallyRigid_coneGraph_iff.mpr hq⟩

/-- **The cone lemma for a vertex and its neighbours.** If the induced subgraph on `S` is
generically `d`-rigid and `v ∉ S` is adjacent to all vertices of `S`, the induced subgraph on
`S ∪ {v}` is generically `(d + 1)`-rigid. -/
theorem GenericallyRigid.insert_apex {G : SimpleGraph V} {S : Set V}
    (h : GenericallyRigid K d (G.induce S)) {v : V} (hv : v ∉ S) (hadj : ∀ u ∈ S, G.Adj v u) :
    GenericallyRigid K (d + 1) (G.induce (Insert.insert v S)) := by
  classical
  obtain ⟨q, hq⟩ := h
  have hcone : GenericallyRigid K (d + 1) (coneGraph (G.induce S)) :=
    ⟨_, isInfinitesimallyRigid_coneGraph_iff.mpr hq⟩
  let f : Option S → (Insert.insert v S : Set V) := fun a => a.elim ⟨v, .inl rfl⟩ fun u =>
    ⟨u, .inr u.2⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro (_ | a) (_ | b) h
      · rfl
      · exact absurd (by rw [show v = b from congrArg Subtype.val h]; exact b.2 : v ∈ S) hv
      · exact absurd (by rw [show v = a from (congrArg Subtype.val h).symm]; exact a.2 : v ∈ S) hv
      · have h' : (f (some a)).1 = (f (some b)).1 := by rw [h]
        exact congrArg some (Subtype.ext h')
    · rintro ⟨u, rfl | hu⟩
      · exact ⟨none, rfl⟩
      · exact ⟨some ⟨u, hu⟩, rfl⟩
  refine hcone.of_equiv (Equiv.ofBijective f hf) ?_
  rintro (_ | a) (_ | b) hab
  · exact hab.elim
  · exact hadj b b.2
  · exact (hadj a a.2).symm
  · exact hab

end TopComb.Rigidity
