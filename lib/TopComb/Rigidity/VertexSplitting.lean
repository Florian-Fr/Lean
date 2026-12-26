module

public import TopComb.Rigidity.Generically
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

/-!
# Vertex splitting

* `TopComb.Rigidity.GenericallyRigid.vertexSplitting`: let `uv` be an edge of a graph `G`, such that
  `u` and `v` have at least `d - 1` common neighbours. If the graph obtained by the contraction of
  the edge is generically `d`-rigid, `G` is generically `d`-rigid.

For the proof the vertices `u` and `v` are placed at the same point `p v` of a generic framework of
the contracted graph, and the row of the edge `uv` in the rigidity matrix is replaced by the row for
a direction `z`, which is not spanned by the vectors from `v` to `d - 1` common neighbours. The
kernel of this matrix consists of trivial motions. It is the limit for `t → 0` of the rigidity
matrices with `u` at `p v + t z`, whose rows for the edge `uv` are divided by `t`. Hence for almost
all `t` these frameworks are infinitesimally rigid.

## References

* W. Whiteley, *Vertex splitting in isostatic frameworks*, Structural Topology 16 (1990), 23–30.
-/

@[expose] public section

open Filter Matrix Module

namespace TopComb.Rigidity

variable {V : Type*} {d : ℕ} {K : Type*} [Field K]

/-- The rank of a matrix grows if the kernel gets smaller. -/
theorem rank_le_rank_of_ker_le {m m' n : Type*} [Fintype n] {M : Matrix m n K} {M' : Matrix m' n K}
    (h : ∀ x, M' *ᵥ x = 0 → M *ᵥ x = 0) : M.rank ≤ M'.rank := by
  have h1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker M'.mulVecLin
  have h3 : finrank K (LinearMap.ker M'.mulVecLin) ≤ finrank K (LinearMap.ker M.mulVecLin) :=
    Submodule.finrank_mono fun x hx => h x hx
  rw [Matrix.rank, Matrix.rank]
  omega

/-- Rigidity on `S` depends only on the points of the vertices in `S`. -/
theorem IsRigidOn.congr {G : SimpleGraph V} {S : Set V} {p q : V → Fin d → K} (h : IsRigidOn G S p)
    (hpq : ∀ v ∈ S, p v = q v) : IsRigidOn G S q := by
  intro m hm
  obtain ⟨A, hA, b, hb⟩ := h m fun u hu v hv huv => by
    rw [hpq u hu, hpq v hv]
    exact hm u hu v hv huv
  exact ⟨A, hA, b, fun v hv => by rw [hb v hv, hpq v hv]⟩

/-- **Vertex splitting** (W. Whiteley, *Vertex splitting in isostatic frameworks* (1990)). Let `uv`
be an edge of `G` such that `u` and `v` have at least `d - 1` common neighbours, and let `H` be a
graph on the vertices other than `u` whose edges come from edges of `G` by the contraction of `u` to
`v`. If `H` is generically `d`-rigid, `G` is generically `d`-rigid. The graphs are finite and the
field is infinite. -/
theorem GenericallyRigid.vertexSplitting [Finite V] [Infinite K] {G H : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) {C : Finset V} (hCd : d ≤ C.card + 1) (hC : ∀ c ∈ C, G.Adj c u ∧ G.Adj c v)
    (hH : GenericallyRigid K d (H.induce {u}ᶜ))
    (h : ∀ a b, a ≠ u → b ≠ u → H.Adj a b →
      G.Adj a b ∨ (a = v ∧ G.Adj u b) ∨ (b = v ∧ G.Adj a u)) :
    GenericallyRigid K d G := by
  classical
  have := Fintype.ofFinite V
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨fun _ => 0, fun m _ => ⟨0, zero_mem _, 0, fun v => Subsingleton.elim _ _⟩⟩
  -- `C` has `d - 1` elements
  wlog hCd' : C.card + 1 = d generalizing C
  · obtain ⟨C', hC', hc⟩ := Finset.exists_subset_card_eq (s := C) (n := d - 1) (by omega)
    exact this (C := C') (by omega) (fun c hc' => hC c (hC' hc')) (by omega)
  obtain ⟨p, hp, hpos⟩ := (hH.eventually_isRigidOn.and eventually_affineIndependent).exists
  have hvu : v ≠ u := huv.ne.symm
  have hvC : v ∉ C := fun hv => (hC v hv).2.ne rfl
  have huC : ∀ c ∈ C, c ≠ u := fun c hc => (hC c hc).1.ne
  -- the direction `z`
  have hli : LinearIndependent K fun c : C => p c - p v := by
    have h1 := (affineIndependent_iff_linearIndependent_vsub K _
      (⟨v, Finset.mem_insert_self v C⟩ : (Insert.insert v C : Finset V))).mp
        (hpos (Insert.insert v C) (by rw [Finset.card_insert_of_notMem hvC]; omega))
    exact h1.comp (fun c : C => ⟨⟨c, Finset.mem_insert_of_mem c.2⟩, fun h =>
      hvC (by rw [← show c.1 = v from congrArg Subtype.val h]; exact c.2)⟩) fun a b hab =>
        Subtype.ext (by
        simpa using congrArg (fun x => x.1.1) hab)
  obtain ⟨z, hz⟩ := exists_forall_dotProduct_eq_zero hli (by rw [Fintype.card_coe]; omega)
  -- the frameworks with `u` at `p v + t z`
  let P : V → Fin d → Polynomial K := fun a i =>
    if a = u then .C (p v i) + .X * .C (z i) else .C (p a i)
  let q : K → V → Fin d → K := fun t a => if a = u then p v + t • z else p a
  have hP : ∀ t, (fun a i => Polynomial.evalRingHom t (P a i)) = q t := fun t => by
    funext a i
    by_cases ha : a = u
    · simp [P, q, ha]
      ring
    · simp [P, q, ha]
  have hqu : ∀ t, q t u = p v + t • z := fun t => ite_eq_left rfl
  have hqa : ∀ t a, a ≠ u → q t a = p a := fun t a ha => ite_eq_right ha
  let D : V → Fin d → Polynomial K := fun a i => if a = u then .C (z i) else 0
  let M : Matrix G.edgeSet (V × Fin d) (Polynomial K) := Matrix.of fun e =>
    if e.1 = s(u, v) then rigidityRow D e else rigidityRow P e
  have hrowD : ∀ t : K, (∀ i, (M.map (Polynomial.evalRingHom t))
      ⟨s(u, v), huv⟩ i = rigidityRow (fun a i => if a = u then z i else 0) s(u, v) i) := by
    intro t i
    change Polynomial.evalRingHom t ((if s(u, v) = s(u, v) then _ else _ : _ → _) i) = _
    rw [ite_eq_left rfl]
    refine (rigidityRow_map _ _ _ _).trans (congrFun (congrArg₂ _ ?_ rfl) _)
    funext a i
    by_cases ha : a = u <;> simp [D, ha]
  have hrowuv : ∀ (t : K) (m : V → Fin d → K), (M.map (Polynomial.evalRingHom t) *ᵥ
      fun x => m x.1 x.2) ⟨s(u, v), huv⟩ = z ⬝ᵥ (m u - m v) := by
    intro t m
    have h1 := rigidityRow_dotProduct (fun a i => if a = u then z i else 0) m u v
    simp only [ite_true, hvu, ite_false] at h1
    rw [show (fun i => z i) - (fun _ : Fin d => (0 : K)) = z from sub_zero z] at h1
    rw [← h1, Matrix.mulVec]
    exact congrArg (· ⬝ᵥ _) (funext (hrowD t))
  have hrow : ∀ (t : K) (m : V → Fin d → K) a b (hab : G.Adj a b), s(a, b) ≠ s(u, v) →
      (M.map (Polynomial.evalRingHom t) *ᵥ fun x => m x.1 x.2) ⟨s(a, b), hab⟩ =
        (q t a - q t b) ⬝ᵥ (m a - m b) := by
    intro t m a b hab hne
    rw [← rigidityRow_dotProduct, Matrix.mulVec, ← hP]
    refine congrArg (· ⬝ᵥ _) (funext fun x => ?_)
    change Polynomial.evalRingHom t ((if s(a, b) = s(u, v) then _ else _ : _ → _) x) = _
    rw [ite_eq_right hne]
    exact rigidityRow_map _ _ _ _
  -- the kernel for `t = 0` consists of trivial motions
  have hker0 : ∀ m : V → Fin d → K,
      M.map (Polynomial.evalRingHom 0) *ᵥ (fun x => m x.1 x.2) = 0 → m ∈ trivialMotions (q 0) := by
    intro m hm
    have hq0u : q 0 u = p v := by rw [hqu, zero_smul, add_zero]
    have hq0v : q 0 v = p v := hqa 0 v hvu
    have hedge : ∀ a b, G.Adj a b → s(a, b) ≠ s(u, v) → (q 0 a - q 0 b) ⬝ᵥ (m a - m b) = 0 :=
      fun a b hab hne => by rw [← hrow 0 m a b hab hne, hm]; rfl
    have hmuv : m u = m v := by
      refine sub_eq_zero.mp (hz _ (fun c => ?_) ?_)
      · obtain ⟨hcu, hcv⟩ := hC c c.2
        have hcv' : c.1 ≠ v := hcv.ne
        have h1 := hedge c u hcu fun h => by
          rcases Sym2.eq_iff.mp h with h | h
          · exact hcu.ne h.1
          · exact hcv' h.1
        have h2 := hedge c v hcv fun h => by
          rcases Sym2.eq_iff.mp h with h | h
          · exact hcu.ne h.1
          · exact hcv' h.1
        rw [hq0u, hqa 0 c hcu.ne] at h1
        rw [hq0v, hqa 0 c hcu.ne] at h2
        rw [← sub_sub_sub_cancel_left (m v) (m u) (m c), dotProduct_sub, h1, h2, sub_zero]
      · rw [← hrowuv 0 m, hm]
        rfl
    obtain ⟨A, hA, b, hb⟩ := hp.congr (fun a ha => (hqa 0 a ha).symm) m fun a ha b hb hab => by
      rcases h a b ha hb hab with h1 | ⟨rfl, h1⟩ | ⟨rfl, h1⟩
      · exact hedge a b h1 fun h => by
          rcases Sym2.eq_iff.mp h with h | h
          · exact ha h.1
          · exact hb h.2
      · have := hedge u b h1 fun h => by
          rcases Sym2.eq_iff.mp h with h | h
          · exact hab.ne h.2.symm
          · exact hb h.2
        rwa [hq0u, ← hq0v, hmuv] at this
      · have := hedge a u h1 fun h => by
          rcases Sym2.eq_iff.mp h with h | h
          · exact ha h.1
          · exact hab.ne h.1
        rwa [hq0u, ← hq0v, hmuv] at this
    refine ⟨A, hA, b, fun a => ?_⟩
    by_cases ha : a = u
    · rw [ha, hmuv, hb v hvu, hq0u, hq0v]
    · exact hb a ha
  -- a value of `t` for which the ranks do not decrease
  obtain ⟨f, hf0, hf⟩ := exists_forall_rank_map_le (L := K) M (Polynomial.evalRingHom 0)
  obtain ⟨g, hg0, hg⟩ := exists_forall_rank_map_le (L := K) (trivialMatrix P)
    (Polynomial.evalRingHom 0)
  have hne : f * g * Polynomial.X ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) Polynomial.X_ne_zero
    · rintro rfl
      exact hf0 (map_zero _)
    · rintro rfl
      exact hg0 (map_zero _)
  obtain ⟨t, ht⟩ : ∃ t, Polynomial.eval t (f * g * Polynomial.X) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hne (Polynomial.funext fun t => by rw [hcon t, Polynomial.eval_zero])
  rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_X] at ht
  have ht0 : t ≠ 0 := right_ne_zero_of_mul ht
  have hrank1 := hf (Polynomial.evalRingHom t) (left_ne_zero_of_mul (left_ne_zero_of_mul ht))
  have hrank2 := hg (Polynomial.evalRingHom t) (right_ne_zero_of_mul (left_ne_zero_of_mul ht))
  rw [trivialMatrix_map, trivialMatrix_map, hP, hP] at hrank2
  have hrank3 : (M.map (Polynomial.evalRingHom t)).rank ≤ (rigidityMatrix G (q t)).rank := by
    refine rank_le_rank_of_ker_le fun x hx => ?_
    let m : V → Fin d → K := fun a i => x (a, i)
    have hm : m ∈ motions G (q t) := rigidityMatrix_mulVec_eq_zero_iff.mp hx
    funext ⟨e, he⟩
    induction e with | _ a b => ?_
    by_cases hab : s(a, b) = s(u, v)
    · have h1 := hm u v huv
      rw [hqu, hqa t v hvu, add_sub_cancel_left, smul_dotProduct, smul_eq_mul, mul_eq_zero] at h1
      have h2 := (hrowuv t m).trans (h1.resolve_left ht0)
      have h3 : (⟨s(a, b), he⟩ : G.edgeSet) = ⟨s(u, v), huv⟩ := Subtype.ext hab
      rw [h3]
      exact h2
    · exact (hrow t m a b he hab).trans (hm a b he)
  refine ⟨q t, isInfinitesimallyRigid_iff_finrank_le.mpr ?_⟩
  have h1 := finrank_motions_add_rank G (q t)
  have h2 := LinearMap.finrank_range_add_finrank_ker (M.map (Polynomial.evalRingHom 0)).mulVecLin
  rw [finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, mul_comm] at h2
  have h3 : finrank K (LinearMap.ker (M.map (Polynomial.evalRingHom 0)).mulVecLin) ≤
      finrank K (trivialMotions (q 0)) := by
    rw [← LinearEquiv.finrank_map_eq (LinearEquiv.curry K K V (Fin d))]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hker0 _ hx
  rw [finrank_trivialMotions_eq_rank] at h3 ⊢
  rw [Matrix.rank] at hrank1
  omega

end TopComb.Rigidity
