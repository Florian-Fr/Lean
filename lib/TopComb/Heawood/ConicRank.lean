module

public import TopComb.Heawood.ConicExact

/-!
# The rank inequality for links in robustly conic complexes

A finite simplicial complex is robustly `D`-conic if for every set `U` of at most `4D` vertices
there are at least `2D + 3` vertices `v ∉ U` such that `insert v s` is a face for every face
`s ⊆ U`. For a face `T` with `|T| + d ≤ D` the theorem `TopComb.Heawood.cycleForm_rank` bounds the
rank of the intersection forms on the cycles with `d` vertices of the link of `T` from below by the
numbers of faces with `d` and with `d - 1` vertices. The forms are given in coordinates, by
`TopComb.ExteriorRank.CycleForm`; the version for bilinear forms is `TopComb.Heawood.rank_conicForm`
in `TopComb.Heawood.ConicForm`.
-/

@[expose] public section

noncomputable section
open Finset Finsupp TopComb.SetChain TopComb.ExteriorRank TopComb.ExteriorRank.Ambient Matrix
    TopComb.DisjointRank
open scoped BigOperators Classical

namespace TopComb.Heawood

/-- A family of faces is robustly `D`-conic if for every set `U` of at most `4D` vertices there are
at least `2D + 3` vertices `v ∉ U` such that `insert v s` is a face for every face `s ⊆ U`. -/
def RobustlyConic {α : Type*} [DecidableEq α] (K : Set (Finset α)) (D : ℕ) : Prop :=
  ∀ U : Finset α, U.card ≤ 4 * D → ∃ A : Finset α, 2 * D + 3 ≤ A.card ∧
    ∀ v ∈ A, v ∉ U ∧ ∀ s ∈ K, s ⊆ U → insert v s ∈ K

section Exact

variable {α F : Type*} [Fintype α] [LinearOrder α] [Field F]

omit [Fintype α] in
theorem RobustlyConic.robustConic {K : Set (Finset α)} {D : ℕ} (h : RobustlyConic K D) :
    RobustConic K (4 * D) (2 * D + 3) := h

/-- Let `T` be a set with `|T| + d ≤ D` in a robustly `D`-conic complex.  After the deletion of at
most `2d + 1` vertices from the link of `T` the augmented chain complex is exact at the chains on
faces with at most `2d` vertices. -/
theorem degreeExact_deletion_link {K : Set (Finset α)} (hK : ∀ s ∈ K, ∀ t ⊆ s, t ∈ K) {D d : ℕ}
    (h : RobustlyConic K D) {T : Finset α} (hT : T.card + d ≤ D) {Q : Finset α}
    (hQ : Q.card ≤ 2 * d + 1) {p : ℕ} (hp : p ≤ 2 * d) :
    DegreeExact (F := F) (deletion (Link K T) Q) p :=
  degreeExact_of_weaklyConic p _ (deletion_down _ _ (link_down K T hK))
    (link_deletion_conic K T Q (4 * D) (2 * D + 3) (2 * p) h.robustConic
      (by omega) (by omega)).weaklyConic

omit [Fintype α] in
theorem conic_link {K : Set (Finset α)} {D d : ℕ} (h : RobustlyConic K D) (hd : 0 < d)
    {T : Finset α} (hT : T.card + d ≤ D) : Conic (Link K T) (2 * d + 2) := by
  have hc := link_deletion_conic K T ∅ (4 * D) (2 * D + 3) (2 * d + 2) h.robustConic
    (by omega) (by simp)
  have he : deletion (Link K T) ∅ = Link K T := by ext s; simp [deletion]
  rwa [he] at hc

end Exact

universe u
variable {α F : Type u} [Fintype α] [LinearOrder α] [Field F]

/-- A form on the cycles of the link that vanishes on the boundaries of disjoint faces extends to
a form on all chains for which disjoint faces are orthogonal. -/
theorem overlap_lift_link {K : Set (Finset α)} (hK : ∀ s ∈ K, ∀ t ⊆ s, t ∈ K) {D d : ℕ}
    (h : RobustlyConic K D) {T : Finset α} (hT : T.card + d ≤ D)
    (P : CycleForm (F := F) (Link K T) d) :
    ∃ L : Matrix (Face (Link K T) d) (Face (Link K T) d) F,
      (∀ A C, Disjoint A.val C.val → L A C = 0) ∧ P.T.transpose * L * P.T = P.B ∧
      L.rank ≤ P.B.rank + 2 * faceCount (Link K T) (d - 1) := by
  obtain ⟨L, hL, hrel, hr⟩ := actual_overlap_lift (link_down K T hK)
    (fun z hz hx hy => disjoint_boundary_expansion _ (link_down K T hK) d
      (fun Q _ hQ p hp => degreeExact_deletion_link hK h hT hQ hp) z hz hx hy)
    P.T P.B P.injective_T P.range_T P.R P.boundary_R P.C1
  exact ⟨L, hL, hrel, hr.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (formCodim_le P)) _)⟩

/-- **The rank inequality in coordinates.**  Let `K` be a robustly `D`-conic complex, let
`|T| + d ≤ D` with `d ≥ 1`, and let `H` be the link of `T`.  Every form on the cycles with `d`
vertices of `H` that satisfies the two intersection conditions has rank at least
`a_d f_{d-1}(H) - b_d f_{d-2}(H)`. -/
theorem cycleForm_rank {K : Set (Finset α)} (hK : ∀ s ∈ K, ∀ t ⊆ s, t ∈ K) {D : ℕ}
    (h : RobustlyConic K D) (d : ℕ) :
    0 < d → ∀ T : Finset α, T.card + d ≤ D →
    ∀ (F : Type u) [Field F] [CharP F 2], ∀ P : CycleForm (F := F) (Link K T) d,
      coeffA d * (faceCount (Link K T) d : ℝ) -
        coeffB d * (faceCount (Link K T) (d - 1) : ℝ) ≤ (P.B.rank : ℝ) := by
  induction d with
  | zero => intro hd; omega
  | succ d ih =>
    intro hd0 T hT F _ _ P
    have hH : ∀ s ∈ Link K T, ∀ t ⊆ s, t ∈ Link K T := link_down K T hK
    obtain ⟨L, hL, hrel, hr⟩ := overlap_lift_link hK h hT P
    have hcone := conic_link h hd0 hT
    cases d with
    | zero =>
      have he : L = 1 := base_overlap_identity _ hH (fun U hU => hcone U (by omega)) P L hL hrel
      rw [he, Matrix.rank_one] at hr
      have hr' : (faceCount (Link K T) 1 : ℝ) ≤
          (P.B.rank : ℝ) + 2 * (faceCount (Link K T) 0 : ℝ) := by exact_mod_cast hr
      change coeffA 1 * (faceCount (Link K T) 1 : ℝ) -
        coeffB 1 * (faceCount (Link K T) 0 : ℝ) ≤ (P.B.rank : ℝ)
      rw [coeffA, coeffB]
      linarith only [hr']
    | succ d =>
      let H := Link K T
      let E := GenericField F α
      let f : F →+* E := algebraMap F E
      have : CharP E 2 := charP_of_injective_ringHom f.injective 2
      obtain ⟨Z, hZ, hZrank⟩ := isolated_symmetrized_link_ranks L hL
      have hQ (v : Vertex H) : ∃ Q : CycleForm (F := E) (Link H {v.val}) (d + 1),
          Q.B.rank ≤ (Z v + (Z v).transpose).rank :=
        completed_link_form H hH (d + 1) (by omega)
          (fun U hU => hcone U (by omega)) P L hL hrel f v (Z v) (hZ v)
      choose Q hQ using hQ
      have hlow (v : Vertex H) :
          coeffA (d + 1) * (faceCount (Link H {v.val}) (d + 1) : ℝ) -
          coeffB (d + 1) * (faceCount (Link H {v.val}) d : ℝ) ≤ ((Q v).B.rank : ℝ) := by
        have ht : v.val ∉ T := by
          have hv := v.property
          change Disjoint T ({v.val} : Finset α) ∧ T ∪ {v.val} ∈ K at hv
          simpa using hv.1
        have he := link_link_singleton K T v
        obtain ⟨q, hq⟩ := cycleForm_transport_rank he (d + 1) (Q v)
        have hq' := ih (by omega) (insert v.val T)
          (by rw [Finset.card_insert_of_notMem ht]; omega) E q
        change coeffA (d + 1) * (faceCount (Link K (insert v.val T)) (d + 1) : ℝ) -
          coeffB (d + 1) * (faceCount (Link K (insert v.val T)) d : ℝ) ≤ (q.B.rank : ℝ) at hq'
        rw [hq, ← he] at hq'
        exact hq'
      have hsum : (∑ v : Vertex H, (Q v).B.rank) ≤
          gamma (d + 2) * (P.B.rank + 2 * faceCount H (d + 1)) :=
        (Finset.sum_le_sum fun v _ => hQ v).trans
          (hZrank.trans (Nat.mul_le_mul_left _ hr))
      exact face_rank_step_bound H hH d P.B.rank (fun v => (Q v).B.rank) hlow hsum

end TopComb.Heawood
