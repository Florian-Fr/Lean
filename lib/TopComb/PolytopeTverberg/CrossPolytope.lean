module

public import TopComb.Polytope.Skeleton
public import TopComb.PolytopeTverberg.CrossPolytopeCount
public import TopComb.PolytopeTverberg.CrossPolytopeFaces
import Mathlib.Topology.TietzeExtension

/-!
# Tverberg's theorem for cross-polytopes, with the number of sets of faces

Let `r` be an odd prime, let `P` be a cross-polytope of dimension `m ≥ 1 + (r - 1) (d + 1) / 2`, let
`x` be a vertex of `P` and let `f` be a continuous map from the boundary of `P` to `ℝ^d`. The sets
of `r` pairwise disjoint faces of `P` that do not contain `x` and whose images under `f` have a
common point are `tverbergFaces P x r f`.

* `IsCrossPolytope.div_factorial_pred_le_ncard_tverbergFaces`: there are at least
  `((r - 1) / 2) ^ (m - 1) / (r - 1)!` such sets.
* `IsCrossPolytope.div_factorial_le_ncard_tverbergFaces`: in particular, there are at least
  `((r - 1) / 2) ^ (m - 1) / r!` such sets (Theorem 2.2 of P. Soberón, S. Zerbib, *Improved Tverberg
  theorems for certain families of polytopes*, arXiv:2404.11533).
* `div_factorial_le_ncard_tverbergFaces_convexHull`: the case of the convex hull of the points
  `c ± b_k` for linearly independent vectors `b₁, …, b_m`, a polytope of dimension `m`
  (`affineDim_convexHull_crossVertices`).

The hypothesis `r ≠ 2` is used in the count, where two different elements of `ℤ/r` other than the
unit element are chosen. For `r = 2` the condition on the dimension is not sufficient: for `d = 1`
and `m = 2` the faces without `x` form a path with two edges, and `f` can be injective on it.

## The proof

The `2 m - 1` vertices other than `x` are the vertices of a simplex, which is mapped linearly to
`P`. For `k < m - 1` the vertices `2 k` and `2 k + 1` are sent to antipodal vertices of `P`. A good
labeling that separates these pairs (`le_card_good_separatesPairs`) gives `r` sets of vertices
without antipodal vertices. Their convex hulls are pairwise disjoint faces of `P`, and the images of
these faces have a common point. A set of `r` faces comes from at most `r!` labelings. The number of
labelings is at least `r ((r - 1) / 2) ^ (m - 1)`, since with each labeling its `r` translates are
counted.
-/

@[expose] public section

noncomputable section

open Set TopComb.ManyTverberg

namespace TopComb.PolytopeTverberg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}

/-- The sets of `r` pairwise disjoint faces of `P` that do not contain the point `x` and whose
images under `f` have a common point. -/
def tverbergFaces {Y : Type*} (P : Set E) (x : E) (r : ℕ) (f : E → Y) : Set (Finset (Set E)) :=
  {T | T.card = r ∧ (∀ F ∈ T, Convex.IsFace P F ∧ x ∉ F) ∧
    (T : Set (Set E)).Pairwise Disjoint ∧ (⋂ F ∈ T, f '' F).Nonempty}

theorem finite_tverbergFaces {Y : Type*} (hP : Convex.IsPolytope P) (x : E) (r : ℕ) (f : E → Y) :
    (tverbergFaces P x r f).Finite := by
  classical
  refine (hP.finite_faces.toFinset.powerset).finite_toSet.subset fun T hT => ?_
  rw [Finset.mem_coe, Finset.mem_powerset]
  exact fun F hF => hP.finite_faces.mem_toFinset.mpr (hT.2.1 F hF).1

/-! ### The vertices other than a given one -/

section Vertices

variable {M : ℕ}

/-- A numbering of the vertices `(k, ε)`, `k ≤ M`, other than `(k₀, ε₀)`: the vertices `2 j` and
`2 j + 1`, `j < M`, are antipodal, and the vertex `2 M` is `(k₀, !ε₀)`. -/
def otherVertex (q₀ : Fin (M + 1) × Bool) (v : Fin (2 * M + 1)) : Fin (M + 1) × Bool :=
  if h : (v : ℕ) < 2 * M then (q₀.1.succAbove ⟨v / 2, by omega⟩, decide ((v : ℕ) % 2 = 0))
  else (q₀.1, !q₀.2)

theorem otherVertex_injective (q₀ : Fin (M + 1) × Bool) :
    Function.Injective (otherVertex q₀) := by
  intro v w h
  unfold otherVertex at h
  split_ifs at h with h1 h2 h2
  · simp only [Prod.mk.injEq, Fin.succAbove_right_inj, Fin.mk.injEq, decide_eq_decide] at h
    exact Fin.ext (by omega)
  · exact absurd (congrArg Prod.fst h) (Fin.succAbove_ne _ _)
  · exact absurd (congrArg Prod.fst h).symm (Fin.succAbove_ne _ _)
  · exact Fin.ext (by omega)

theorem otherVertex_ne (q₀ : Fin (M + 1) × Bool) (v : Fin (2 * M + 1)) : otherVertex q₀ v ≠ q₀ := by
  unfold otherVertex
  split_ifs
  · exact fun h => Fin.succAbove_ne _ _ (congrArg Prod.fst h)
  · exact fun h => by simpa using congrArg Prod.snd h

/-- A labeling that separates pairs has no antipodal vertices with the same label. -/
theorem antipodalFree_image_otherVertex {p : ℕ} {s : Fin (2 * M + 1) → Cp p}
    (hs : SeparatesPairs s) (q₀ : Fin (M + 1) × Bool) (i : Cp p) :
    AntipodalFree (otherVertex q₀ '' {v | s v = i}) := by
  rintro k ⟨v, hv, hvk⟩ ⟨w, hw, hwk⟩
  have h1 := congrArg Prod.fst (hvk.trans rfl)
  have h2 := congrArg Prod.fst hwk
  have h3 := congrArg Prod.snd hvk
  have h4 := congrArg Prod.snd hwk
  have h12 := h1.trans h2.symm
  unfold otherVertex at h12 h3 h4
  split_ifs at h12 h3 h4 with hv' hw' hw'
  · simp only [Fin.succAbove_right_inj, Fin.mk.injEq] at h12
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h3 h4
    refine hs ⟨v / 2, by omega⟩ ?_
    have e1 : (⟨2 * ((v : ℕ) / 2), by omega⟩ : Fin (2 * M + 1)) = v := Fin.ext (by simp; omega)
    have e2 : (⟨2 * ((v : ℕ) / 2) + 1, by omega⟩ : Fin (2 * M + 1)) = w :=
      Fin.ext (by simp; omega)
    rw [e1, e2]
    exact hv.trans hw.symm
  · exact Fin.succAbove_ne _ _ h12
  · exact Fin.succAbove_ne _ _ h12.symm
  · exact Bool.noConfusion (h3.symm.trans h4)

end Vertices

/-- The point with the barycentric coordinates `x` lies in the convex hull of the points at which
`x` does not vanish. -/
theorem sum_smul_mem_convexHull_image {n : ℕ} (w : Fin (n + 1) → E) {σ : Finset (Fin (n + 1))}
    {x : Fin (n + 1) → ℝ} (hx : x ∈ face σ) : ∑ v, x v • w v ∈ convexHull ℝ (w '' σ) := by
  have h0 : ∀ v ∉ σ, x v = 0 := fun v hv => by
    by_contra h
    exact hv (hx.2 (mem_supp.mpr h))
  rw [← Finset.sum_subset (Finset.subset_univ σ) fun v _ hv => by rw [h0 v hv, zero_smul]]
  refine (convex_convexHull ℝ _).sum_mem (fun v _ => hx.1.1 v) ?_
    fun v hv => subset_convexHull ℝ _ ⟨v, hv, rfl⟩
  rw [← hx.1.2]
  exact Finset.sum_subset (Finset.subset_univ σ) fun v _ hv => h0 v hv

/-! ### Labelings and sets of faces -/

section Main

variable [FiniteDimensional ℝ E] {M d r : ℕ} {u : Fin (M + 1) × Bool → E} {f : E → Fin d → ℝ}

omit [FiniteDimensional ℝ E] in
/-- Good labelings that separate pairs give sets of faces, and each set of `r` faces comes from at
most `r!` labelings. -/
theorem IsCrossPolytope.card_le_factorial_mul_ncard [Fact r.Prime] (hP : IsCrossPolytope P u)
    (q₀ : Fin (M + 1) × Bool) (A : Finset (Fin (2 * M + 1) → Cp r))
    (hA : ∀ s ∈ A, SeparatesPairs s ∧
      ∃ y, ∀ i, y ∈ f '' convexHull ℝ (u ∘ otherVertex q₀ '' {v | s v = i})) :
    A.card ≤ r.factorial * (tverbergFaces P (u q₀) r f).ncard := by
  classical
  set w := u ∘ otherVertex q₀
  have hw : Function.Injective w := hP.injective.comp (otherVertex_injective q₀)
  have hwP : ∀ v, w v ∈ P.extremePoints ℝ := fun v => hP.range_eq ▸ mem_range_self _
  have hsub (S : Set (Fin (2 * M + 1))) : w '' S ⊆ P.extremePoints ℝ := by
    rintro _ ⟨v, -, rfl⟩
    exact hwP v
  have hmem (S : Set (Fin (2 * M + 1))) (q : Fin (M + 1) × Bool)
      (h : u q ∈ convexHull ℝ (w '' S)) : ∃ v ∈ S, otherVertex q₀ v = q := by
    obtain ⟨v, hv, he⟩ := mem_of_mem_convexHull (hP.range_eq ▸ mem_range_self q)
      hP.isPolytope.convex ((hsub S).trans extremePoints_subset) h
    exact ⟨v, hv, hP.injective he⟩
  let Φ : (Fin (2 * M + 1) → Cp r) → Cp r → Set E := fun s i => convexHull ℝ (w '' {v | s v = i})
  have hface : ∀ s ∈ A, ∀ i, Convex.IsFace P (Φ s i) := fun s hs i => by
    have h := ((hP.isFace_iff _).mpr
      (antipodalFree_image_otherVertex (hA s hs).1 q₀ i)).1
    rwa [← image_comp] at h
  have hdisj : ∀ s ∈ A, ∀ i j, i ≠ j → Disjoint (Φ s i) (Φ s j) := fun s hs i j hij =>
    disjoint_convexHull_of_isFace hP.isPolytope (hsub _) (hsub _) (hface s hs i) (hface s hs j)
      ((disjoint_image_iff hw).mpr (Set.disjoint_left.mpr fun v hi hj => hij (hi.symm.trans hj)))
  have hinj : ∀ s ∈ A, Function.Injective (Φ s) := fun s hs i j hij => by
    by_contra hne
    have h := hdisj s hs i j hne
    rw [← hij, disjoint_self, bot_eq_empty] at h
    obtain ⟨y, hy⟩ := (hA s hs).2
    obtain ⟨z, hz, -⟩ := hy i
    exact (h ▸ hz : z ∈ (∅ : Set E)).elim
  have hT : ∀ s ∈ A, Finset.univ.image (Φ s) ∈ tverbergFaces P (u q₀) r f := by
    intro s hs
    refine ⟨?_, fun F hF => ?_, fun F hF G hG hFG => ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (hinj s hs), Finset.card_univ,
        Fintype.card_multiplicative, ZMod.card]
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hF
      refine ⟨hface s hs i, fun h => ?_⟩
      obtain ⟨v, -, hv⟩ := hmem _ _ h
      exact otherVertex_ne q₀ v hv
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hF)
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hG)
      exact hdisj s hs i j fun h => hFG (by rw [h])
    · obtain ⟨y, hy⟩ := (hA s hs).2
      refine ⟨y, Set.mem_iInter₂.mpr fun F hF => ?_⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hF
      exact hy i
  have := (finite_tverbergFaces hP.isPolytope (u q₀) r f).fintype
  -- A labeling is determined by its set of faces and the order of the faces.
  let e : A → Σ T : tverbergFaces P (u q₀) r f, Cp r ↪ T.1 := fun s =>
    ⟨⟨_, hT s.1 s.2⟩, ⟨fun i => ⟨Φ s.1 i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩,
      fun i j h => hinj s.1 s.2 (congrArg Subtype.val h)⟩⟩
  have he : Function.Injective e := by
    intro s t hst
    refine Subtype.ext (funext fun v => ?_)
    have h : Φ s.1 (s.1 v) = Φ t.1 (s.1 v) := congrArg
      (fun z : Σ T : tverbergFaces P (u q₀) r f, Cp r ↪ T.1 => ((z.2 (s.1 v)).1 : Set E)) hst
    have hv : w v ∈ Φ s.1 (s.1 v) := subset_convexHull ℝ _ ⟨v, rfl, rfl⟩
    rw [h] at hv
    obtain ⟨v', hv', he⟩ := hmem _ _ hv
    exact (otherVertex_injective q₀ he ▸ hv' : t.1 v = s.1 v).symm
  have hcard (T : tverbergFaces P (u q₀) r f) : Fintype.card (Cp r ↪ T.1) = r.factorial := by
    rw [Fintype.card_embedding_eq, Fintype.card_coe, T.2.1, Fintype.card_multiplicative, ZMod.card,
      Nat.descFactorial_self]
  have h := Fintype.card_le_of_injective e he
  rwa [Fintype.card_sigma, Finset.sum_congr rfl fun T _ => hcard T, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, Fintype.card_coe, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq, mul_comm _ r.factorial] at h

/-- The count for the vertex `u q₀` and `m = M + 1`, in natural numbers. -/
theorem IsCrossPolytope.mul_choose_pow_le (hr : r.Prime) (hr2 : r ≠ 2)
    (hP : IsCrossPolytope P u) (hM : (d + 1) * (r - 1) ≤ 2 * M)
    (hf : ContinuousOn f (intrinsicFrontier ℝ P)) (q₀ : Fin (M + 1) × Bool) :
    r * (r - 1).choose 2 ^ M ≤
      r.factorial * (tverbergFaces P (u q₀) r f).ncard * (r - 2) ^ M := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  -- A continuous extension of `f` to the ambient space.
  have hcl : IsClosed (intrinsicFrontier ℝ P) :=
    isClosed_intrinsicFrontier (affineSpan ℝ P).isClosed_of_finiteDimensional
  obtain ⟨g, hg⟩ := ContinuousMap.exists_extension' hcl.isClosedEmbedding_subtypeVal
    ⟨_, hf.domRestrict⟩
  have hgf : ∀ x ∈ intrinsicFrontier ℝ P, g x = f x := fun x hx => congrFun hg ⟨x, hx⟩
  set w := u ∘ otherVertex q₀
  let F : (Fin (2 * M + 1) → ℝ) → Fin d → ℝ := fun x => g (∑ v, x v • w v)
  have hF : Continuous F := g.continuous.comp (by fun_prop)
  refine (le_card_good_separatesPairs hr2 hM F hF.continuousOn).trans
    (Nat.mul_le_mul_right _ ?_)
  refine hP.card_le_factorial_mul_ncard q₀ _ fun s hs => ?_
  obtain ⟨-, ⟨y, hy⟩, hsep⟩ := Finset.mem_filter.mp hs
  refine ⟨hsep, y, fun i => ?_⟩
  obtain ⟨x, hx, hxy⟩ := Set.mem_iInter.mp hy i
  have hmem := sum_smul_mem_convexHull_image w hx
  rw [Finset.coe_filter] at hmem
  simp only [Finset.mem_univ, true_and] at hmem
  refine ⟨_, hmem, ?_⟩
  rw [← hxy]
  refine (hgf _ ?_).symm
  have h := (hP.isFace_iff _).mpr (antipodalFree_image_otherVertex hsep q₀ i)
  rw [← image_comp] at h
  rw [Polytope.intrinsicFrontier_eq_sUnion hP.isPolytope]
  exact ⟨_, ⟨h.1, ⟨_, hmem⟩, h.2⟩, hmem⟩

end Main

/-! ### The theorem -/

variable [FiniteDimensional ℝ E] {m d r : ℕ} {u : Fin m × Bool → E} {f : E → Fin d → ℝ} {x : E}

/-- **The number of Tverberg sets of faces of a cross-polytope.** Let `r` be an odd prime, let `P`
be a cross-polytope of dimension `m ≥ 1 + (r - 1) (d + 1) / 2`, let `x` be a vertex of `P` and let
`f` be a continuous map from the boundary of `P` to `ℝ^d`. There are at least
`((r - 1) / 2) ^ (m - 1) / (r - 1)!` sets of `r` pairwise disjoint faces of `P` that do not contain
`x` and whose images under `f` have a common point. This is `r` times the number in Theorem 2.2 of
arXiv:2404.11533. -/
theorem IsCrossPolytope.div_factorial_pred_le_ncard_tverbergFaces (hr : r.Prime) (hr2 : r ≠ 2)
    (hP : IsCrossPolytope P u) (hm : 1 + (r - 1) * (d + 1) / 2 ≤ m)
    (hf : ContinuousOn f (intrinsicFrontier ℝ P)) (hx : x ∈ P.extremePoints ℝ) :
    1 / ((r - 1).factorial : ℝ) * (((r : ℝ) - 1) / 2) ^ (m - 1) ≤
      (tverbergFaces P x r f).ncard := by
  obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
  obtain ⟨q₀, rfl⟩ : x ∈ range u := hP.range_eq ▸ hx
  obtain ⟨k, hk⟩ := hr.odd_of_ne_two hr2
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hM : (d + 1) * (r - 1) ≤ 2 * M := by
    have h1 : (r - 1) * (d + 1) = 2 * (k * (d + 1)) := by rw [hk, Nat.add_sub_cancel]; ring
    rw [h1, Nat.mul_div_cancel_left _ two_pos] at hm
    rw [mul_comm, h1]
    omega
  have h := hP.mul_choose_pow_le hr hr2 hM hf q₀
  set t := (tverbergFaces P (u q₀) r f).ncard
  rw [← Nat.mul_factorial_pred (by omega : r ≠ 0), Nat.mul_assoc r, Nat.mul_assoc r] at h
  have h' := (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_mul_le_mul_left h (by omega))
  have h2 : (((r - 1).choose 2 : ℕ) : ℝ) = ((r : ℝ) - 1) / 2 * ((r - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_choose_two, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_sub (by omega : 2 ≤ r)]
    push_cast
    ring
  have hpos : (0 : ℝ) < ((r - 2 : ℕ) : ℝ) ^ M :=
    pow_pos (by exact_mod_cast (by omega : 0 < r - 2)) M
  have hfac : (0 : ℝ) < (r - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  rw [Nat.cast_pow, h2, mul_pow, Nat.cast_mul, Nat.cast_pow] at h'
  have h3 := le_of_mul_le_mul_right h' hpos
  rw [Nat.cast_mul] at h3
  rw [Nat.add_sub_cancel, div_mul_eq_mul_div, one_mul, div_le_iff₀ hfac]
  rwa [mul_comm] at h3

/-- **Theorem 2.2 of arXiv:2404.11533**, for an odd prime `r`. Let `P` be a cross-polytope of
dimension `m ≥ 1 + (r - 1) (d + 1) / 2`, let `x` be a vertex of `P` and let `f` be a continuous map
from the boundary of `P` to `ℝ^d`. There are at least `((r - 1) / 2) ^ (m - 1) / r!` sets of `r`
pairwise disjoint faces of `P` that do not contain `x` and whose images under `f` have a common
point. -/
theorem IsCrossPolytope.div_factorial_le_ncard_tverbergFaces (hr : r.Prime) (hr2 : r ≠ 2)
    (hP : IsCrossPolytope P u) (hm : 1 + (r - 1) * (d + 1) / 2 ≤ m)
    (hf : ContinuousOn f (intrinsicFrontier ℝ P)) (hx : x ∈ P.extremePoints ℝ) :
    1 / (r.factorial : ℝ) * (((r : ℝ) - 1) / 2) ^ (m - 1) ≤ (tverbergFaces P x r f).ncard := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ ?_)
    (hP.div_factorial_pred_le_ncard_tverbergFaces hr hr2 hm hf hx)
  · exact one_div_le_one_div_of_le (by exact_mod_cast Nat.factorial_pos _)
      (by exact_mod_cast Nat.factorial_le (Nat.sub_le r 1))
  · have : (1 : ℝ) ≤ r := by exact_mod_cast hr.one_le
    exact pow_nonneg (by linarith) _

/-- **The convex hull of the points `c ± b_k`** (Theorem 2.2 of arXiv:2404.11533). Let `r` be an odd
prime, let `b₁, …, b_m` be linearly independent, `m ≥ 1 + (r - 1) (d + 1) / 2`, and let `P` be the
convex hull of the points `c ± b_k`. For every vertex `x` of `P` and every continuous map `f` from
the boundary of `P` to `ℝ^d` there are at least `((r - 1) / 2) ^ (m - 1) / r!` sets of `r` pairwise
disjoint faces of `P` that do not contain `x` and whose images under `f` have a common point. -/
theorem div_factorial_le_ncard_tverbergFaces_convexHull (hr : r.Prime) (hr2 : r ≠ 2)
    {b : Fin m → E} (hb : LinearIndependent ℝ b) (c : E) (hm : 1 + (r - 1) * (d + 1) / 2 ≤ m)
    (hf : ContinuousOn f (intrinsicFrontier ℝ (convexHull ℝ (range (crossVertices c b)))))
    (hx : x ∈ range (crossVertices c b)) :
    1 / (r.factorial : ℝ) * (((r : ℝ) - 1) / 2) ^ (m - 1) ≤
      (tverbergFaces (convexHull ℝ (range (crossVertices c b))) x r f).ncard := by
  have hP := isCrossPolytope_convexHull (by omega) hb c
  exact hP.div_factorial_le_ncard_tverbergFaces hr hr2 hm hf (hP.range_eq ▸ hx)

end TopComb.PolytopeTverberg
