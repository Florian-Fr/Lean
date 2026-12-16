module

public import TopComb.Index.Conn
public import TopComb.Connectivity.GlueConnGE
public import TopComb.Homotopy.LineRetract
public import TopComb.Basic.Defs
public import PaperLib.AlgebraicTopology.SimplicialComplex.GroupComplexity

@[expose] public section

/-!
# Connectivity of deleted products of a simplex

For finite types `V` (vertices) and `C` (colors), `DP V C` is the deleted product of the simplex
on `V`: the tuples `x : C → V → ℝ` with every `x i` in the simplex and pairwise disjoint supports.
For `V = Fin (N + 1)` and `C = Fin r` this is `(Δ_N)^{×r}_Δ`. We prove that it is
`(|V| - |C| - 1)`-connected when `|C| ≤ |V|` (`connGE_DP`), i.e. `(N - r)`-connected
(Bárány, Shlosman and Szűcs, Lemma 1; Blagojević and Ziegler, Theorem 3.4).

The proof is an induction on `|V|`. Fix a vertex `v` and, for a set `T` of colors, let `DT v T` be
the tuples in which only the colors in `T` may use `v`. Then `DT v ∅` is the deleted product on
`V ∖ {v}`, and `DT v {k}` deformation retracts (move `x k` to the vertex `v`) onto a copy of the
deleted product on `V ∖ {v}` with the colors other than `k`. For `T = insert k T'`, the open sets
"no color other than `k` sits at `v`" and "`x k` does not sit at `v`" cover `DT v T`; the first
retracts onto `DT v {k}`, the second onto `DT v T'`, and their intersection onto `DT v ∅`, by
pushing colors off `v` along straight lines (`TopComb.nonempty_homotopyEquiv_of_lineRetract`).
The gluing lemma for open covers (`TopComb.connGE_of_isOpen_cover`) concludes.

## References

* I. Bárány, S. B. Shlosman, A. Szűcs, *On a topological generalization of a theorem of
  Tverberg*, J. London Math. Soc. 23 (1981), 158–164, Lemma 1.
* P. V. M. Blagojević, G. M. Ziegler, *Beyond the Borsuk–Ulam theorem: the topological Tverberg
  story*, arXiv:1605.07321, Theorem 3.4.
-/

noncomputable section

open Set TopologicalSpace
open scoped unitInterval ContinuousMap

namespace TopComb.DeletedProduct

/-! ### Generic tools -/

section Generic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The points of `A` lying in `B`, as a subspace of `A`, are the subspace `A ∩ B`. -/
def preimageValHomeomorph (A B : Set E) : ↥(Subtype.val ⁻¹' B : Set ↥A) ≃ₜ ↥(A ∩ B) where
  toFun x := ⟨x.1.1, x.1.2, x.2⟩
  invFun x := ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

end Generic

/-! ### The deleted product -/

variable {V C : Type} [Fintype V]

/-- The deleted product of the simplex on `V` with colors `C`: every `x i` is in the simplex, and
the supports of distinct colors are disjoint. -/
def DP (V C : Type) [Fintype V] : Set (C → V → ℝ) :=
  {x | (∀ i, (∀ w, 0 ≤ x i w) ∧ ∑ w, x i w = 1) ∧ ∀ i j, i ≠ j → ∀ w, x i w = 0 ∨ x j w = 0}

/-! ### Pushing colors off a vertex -/

section Push

variable [DecidableEq V] [DecidableEq C]

/-- Push the colors in `S` off the vertex `v`: set the `v`-coordinate to `0` and renormalize. -/
private def push (v : V) (S : Finset C) (x : C → V → ℝ) : C → V → ℝ := fun j w =>
  if j ∈ S then (if w = v then 0 else x j w / (1 - x j v)) else x j w

omit [Fintype V] in
private theorem push_apply_self {v : V} {S : Finset C} {x : C → V → ℝ} {j : C} (hj : j ∈ S) :
    push v S x j v = 0 := by simp [push, hj]

omit [Fintype V] in
private theorem push_apply_of_notMem {v : V} {S : Finset C} {x : C → V → ℝ} {j : C} (hj : j ∉ S)
    (w : V) : push v S x j w = x j w := by simp [push, hj]

omit [Fintype V] in
private theorem push_eq_zero {v : V} {S : Finset C} {x : C → V → ℝ} {j : C} {w : V}
    (h : x j w = 0) : push v S x j w = 0 := by
  unfold push; split_ifs <;> simp [h]

omit [Fintype V] in
private theorem push_eq_self {v : V} {S : Finset C} {x : C → V → ℝ} (h : ∀ j ∈ S, x j v = 0) :
    push v S x = x := by
  funext j w
  unfold push
  split_ifs with hj hw
  · rw [hw, h j hj]
  · rw [h j hj, sub_zero, div_one]
  · rfl

omit [Fintype V] in
private theorem continuousOn_push (v : V) (S : Finset C) :
    ContinuousOn (push v S) {x : C → V → ℝ | ∀ j ∈ S, x j v < 1} := by
  refine continuousOn_pi.mpr fun j => continuousOn_pi.mpr fun w => ?_
  unfold push
  by_cases hj : j ∈ S
  · simp only [hj, ↓reduceIte]
    by_cases hw : w = v
    · simp only [hw, ↓reduceIte]; exact continuousOn_const
    · simp only [hw, ↓reduceIte]
      refine ContinuousOn.div (by fun_prop : Continuous fun y : C → V → ℝ => y j w).continuousOn
        (by fun_prop : Continuous fun y : C → V → ℝ => 1 - y j v).continuousOn
        fun x hx => ?_
      have := hx j hj
      linarith
  · simp only [hj, ↓reduceIte]
    exact (by fun_prop : Continuous fun y : C → V → ℝ => y j w).continuousOn

omit [Fintype V] in
private theorem push_line_apply_v {v : V} {S : Finset C} {x : C → V → ℝ} {t : ℝ} (j : C) :
    ((1 - t) • x + t • push v S x) j v = if j ∈ S then (1 - t) * x j v else x j v := by
  by_cases hj : j ∈ S
  · simp [hj, push_apply_self hj]
  · simp [hj, push_apply_of_notMem hj]; ring


/-! ### Deleted products on a set of vertices with a set of colors -/

section Main

variable [Fintype C]

/-- Tuples whose colors in `S` lie in the simplex on `U`, whose other colors are zero, and whose
supports are pairwise disjoint. -/
private def DPg (U : Finset V) (S : Finset C) : Set (C → V → ℝ) :=
  {x | (∀ i ∈ S, (∀ w, 0 ≤ x i w) ∧ ∑ w, x i w = 1) ∧ (∀ i, i ∉ S → ∀ w, x i w = 0) ∧
    (∀ i w, w ∉ U → x i w = 0) ∧ ∀ i j, i ≠ j → ∀ w, x i w = 0 ∨ x j w = 0}

omit [DecidableEq V] [DecidableEq C] [Fintype C] in
private theorem nonneg_of_mem {U : Finset V} {S : Finset C} {x : C → V → ℝ} (hx : x ∈ DPg U S)
    (i : C) (w : V) : 0 ≤ x i w := by
  by_cases hi : i ∈ S
  · exact (hx.1 i hi).1 w
  · exact (hx.2.1 i hi w).ge

omit [DecidableEq V] [DecidableEq C] [Fintype C] in
/-- Straight lines between two tuples with compatible zero patterns stay in `DPg U S`. -/
private theorem line_mem_DPg {U : Finset V} {S : Finset C} {x y : C → V → ℝ} (hx : x ∈ DPg U S)
    (hy : y ∈ DPg U S)
    (hc : ∀ i j, i ≠ j → ∀ w, (x i w = 0 ∧ y i w = 0) ∨ (x j w = 0 ∧ y j w = 0)) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : (1 - t) • x + t • y ∈ DPg U S := by
  refine ⟨fun i hi => ⟨fun w => ?_, ?_⟩, fun i hi w => ?_, fun i w hw => ?_, fun i j hij w => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [(hx.1 i hi).1 w, (hy.1 i hi).1 w]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, (hx.1 i hi).2, (hy.1 i hi).2]
    ring
  · simp [hx.2.1 i hi w, hy.2.1 i hi w]
  · simp [hx.2.2.1 i w hw, hy.2.2.1 i w hw]
  · rcases hc i j hij w with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; simp [h1, h2]
    · right; simp [h1, h2]

omit [DecidableEq V] [DecidableEq C] [Fintype C] in
/-- Straight lines towards a tuple with a larger zero pattern stay in `DPg U S`. -/
private theorem line_mem_DPg_of_zero {U : Finset V} {S : Finset C} {x y : C → V → ℝ}
    (hx : x ∈ DPg U S) (hy : y ∈ DPg U S) (hz : ∀ i w, x i w = 0 → y i w = 0) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : (1 - t) • x + t • y ∈ DPg U S :=
  line_mem_DPg hx hy (fun i j hij w => by
    rcases hx.2.2.2 i j hij w with h | h
    · exact Or.inl ⟨h, hz i w h⟩
    · exact Or.inr ⟨h, hz j w h⟩) ht0 ht1

omit [Fintype C] in
private theorem push_mem_DPg {U : Finset V} {S P : Finset C} {v : V} {x : C → V → ℝ}
    (hx : x ∈ DPg U S) (hP : ∀ j ∈ P, x j v < 1) : push v P x ∈ DPg U S := by
  refine ⟨fun i hi => ?_, fun i hi w => ?_, fun i w hw => push_eq_zero (hx.2.2.1 i w hw),
    fun i j hij w => ?_⟩
  · by_cases hiP : i ∈ P
    · have hpos : 0 < 1 - x i v := by linarith [hP i hiP]
      refine ⟨fun w => ?_, ?_⟩
      · simp only [push, hiP, ↓reduceIte]
        split_ifs
        · exact le_rfl
        · exact div_nonneg ((hx.1 i hi).1 w) hpos.le
      · have hsum := (hx.1 i hi).2
        rw [Fintype.sum_eq_add_sum_subtype_ne _ v] at hsum ⊢
        simp only [push, hiP, ↓reduceIte, zero_add]
        rw [Finset.sum_congr rfl fun w _ => ite_eq_right_iff.mpr fun h => absurd h w.2,
          ← Finset.sum_div, div_eq_one_iff_eq hpos.ne']
        linarith
    · simp only [push_apply_of_notMem hiP]
      exact hx.1 i hi
  · exact push_eq_zero (hx.2.1 i hi w)
  · rcases hx.2.2.2 i j hij w with h | h
    · left; exact push_eq_zero h
    · right; exact push_eq_zero h

omit [Fintype C] in
private theorem push_line_mem_DPg {U : Finset V} {S P : Finset C} {v : V} {x : C → V → ℝ}
    (hx : x ∈ DPg U S) (hP : ∀ j ∈ P, x j v < 1) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : (1 - t) • x + t • push v P x ∈ DPg U S :=
  line_mem_DPg_of_zero hx (push_mem_DPg hx hP) (fun _ _ h => push_eq_zero h) ht0 ht1

/-- Tuples of `DPg U S` in which only the colors in `T` may use the vertex `v`. -/
private def DTg (U : Finset V) (S : Finset C) (v : V) (T : Finset C) : Set (C → V → ℝ) :=
  {x | x ∈ DPg U S ∧ ∀ j, j ∉ T → x j v = 0}

omit [DecidableEq C] [Fintype C] in
private theorem DTg_empty (U : Finset V) (S : Finset C) (v : V) :
    DTg U S v ∅ = DPg (U.erase v) S := by
  ext x
  constructor
  · rintro ⟨hx, h0⟩
    refine ⟨hx.1, hx.2.1, fun i w hw => ?_, hx.2.2.2⟩
    rcases eq_or_ne w v with rfl | hwv
    · exact h0 i (Finset.notMem_empty i)
    · exact hx.2.2.1 i w fun h => hw (Finset.mem_erase.mpr ⟨hwv, h⟩)
  · intro hx
    refine ⟨⟨hx.1, hx.2.1, fun i w hw => hx.2.2.1 i w fun h => hw (Finset.mem_of_mem_erase h),
      hx.2.2.2⟩, fun j _ => hx.2.2.1 j v (Finset.notMem_erase v U)⟩

omit [DecidableEq V] [DecidableEq C] [Fintype C] in
private theorem DTg_self (U : Finset V) (S : Finset C) (v : V) : DTg U S v S = DPg U S := by
  ext x
  exact ⟨fun h => h.1, fun h => ⟨h, fun j hj => h.2.1 j hj v⟩⟩

/-- Retracting `DTg U S v T ∩ {x | ∀ j, p j → x j v < 1}` onto `DTg U S v T₀` by pushing the
colors in `P` off `v`, for `T₀ = T \ P`. -/
private theorem nonempty_homotopyEquiv_DTg {U : Finset V} {S : Finset C} {v : V} {T T₀ P : Finset C}
    (p : C → Prop) (hT₀T : T₀ ⊆ T) (hTP : ∀ j ∈ T, j ∉ T₀ → j ∈ P)
    (hP₀ : ∀ j ∈ P, j ∉ T₀) (hPp : ∀ j ∈ P, p j) (hp₀ : ∀ j, p j → j ∉ T₀) :
    Nonempty (↥(DTg U S v T ∩ {x | ∀ j, p j → x j v < 1}) ≃ₕ ↥(DTg U S v T₀)) := by
  refine nonempty_homotopyEquiv_of_lineRetract ?_ (push v P) ?_ ?_ ?_ ?_
  · intro x hx
    exact ⟨⟨hx.1, fun j hj => hx.2 j fun h => hj (hT₀T h)⟩, fun j hj => by
      rw [hx.2 j (hp₀ j hj)]; exact one_pos⟩
  · exact (continuousOn_push v P).mono fun x hx j hj => hx.2 j (hPp j hj)
  · intro x hx
    have hP : ∀ j ∈ P, x j v < 1 := fun j hj => hx.2 j (hPp j hj)
    refine ⟨push_mem_DPg hx.1.1 hP, fun j hj => ?_⟩
    by_cases hjP : j ∈ P
    · exact push_apply_self hjP
    · rw [push_apply_of_notMem hjP]
      exact hx.1.2 j fun hjT => hjP (hTP j hjT hj)
  · intro x hx
    exact push_eq_self fun j hj => hx.2 j (hP₀ j hj)
  · intro x hx t ht0 ht1
    have hP : ∀ j ∈ P, x j v < 1 := fun j hj => hx.2 j (hPp j hj)
    refine ⟨⟨push_line_mem_DPg hx.1.1 hP ht0 ht1, fun j hj => ?_⟩, fun j hj => ?_⟩
    · rw [push_line_apply_v, hx.1.2 j hj]
      split_ifs <;> simp
    · rw [push_line_apply_v]
      have h1 := hx.2 j hj
      have h2 := nonneg_of_mem hx.1.1 j v
      split_ifs
      · nlinarith
      · exact h1

/-- The vertex `v` as a point of the simplex. -/
private def delta (v : V) : V → ℝ := fun w => if w = v then 1 else 0

/-- The tuples of `DPg U S` in which the color `k` sits at the vertex `v`. -/
private def Bk (U : Finset V) (S : Finset C) (v : V) (k : C) : Set (C → V → ℝ) :=
  {x | x ∈ DPg U S ∧ x k = delta v}

omit [Fintype C] in
/-- Putting the color `k` at the vertex `v`. The hypotheses on `x` hold both on `DPg U S` and on
`DPg (U.erase v) (S.erase k)`. -/
private theorem update_mem_DPg {U : Finset V} {S : Finset C} {v : V} {k : C} (hv : v ∈ U)
    (hk : k ∈ S) {x : C → V → ℝ} (h1 : ∀ i ∈ S, i ≠ k → (∀ w, 0 ≤ x i w) ∧ ∑ w, x i w = 1)
    (h2 : ∀ i, i ∉ S → ∀ w, x i w = 0) (h3 : ∀ i w, i ≠ k → w ∉ U → x i w = 0)
    (h4 : ∀ i j, i ≠ j → i ≠ k → j ≠ k → ∀ w, x i w = 0 ∨ x j w = 0)
    (h0 : ∀ j, j ≠ k → x j v = 0) :
    Function.update x k (delta v) ∈ DPg U S := by
  refine ⟨fun i hi => ?_, fun i hi w => ?_, fun i w hw => ?_, fun i j hij w => ?_⟩
  · rcases eq_or_ne i k with rfl | hik
    · simp only [Function.update_self, delta]
      refine ⟨fun w => by split_ifs <;> norm_num, ?_⟩
      rw [Finset.sum_ite_eq' Finset.univ v (fun _ => (1 : ℝ))]
      simp
    · rw [Function.update_of_ne hik]; exact h1 i hi hik
  · have hik : i ≠ k := fun h => hi (h ▸ hk)
    rw [Function.update_of_ne hik]; exact h2 i hi w
  · rcases eq_or_ne i k with rfl | hik
    · have hwv : w ≠ v := by rintro rfl; exact hw hv
      simp [delta, hwv]
    · rw [Function.update_of_ne hik]; exact h3 i w hik hw
  · rcases eq_or_ne i k with rfl | hik
    · rw [Function.update_of_ne hij.symm]
      by_cases hwv : w = v
      · subst hwv; exact Or.inr (h0 j hij.symm)
      · left; simp [delta, hwv]
    · rw [Function.update_of_ne hik]
      rcases eq_or_ne j k with rfl | hjk
      · by_cases hwv : w = v
        · subst hwv; exact Or.inl (h0 i hik)
        · right; simp [delta, hwv]
      · rw [Function.update_of_ne hjk]; exact h4 i j hij hik hjk w

omit [Fintype C] in
private theorem update_mem_DPg_of_mem {U : Finset V} {S : Finset C} {v : V} {k : C} (hv : v ∈ U)
    (hk : k ∈ S) {x : C → V → ℝ} (hx : x ∈ DPg U S) (h0 : ∀ j, j ≠ k → x j v = 0) :
    Function.update x k (delta v) ∈ DPg U S :=
  update_mem_DPg hv hk (fun i hi _ => hx.1 i hi) hx.2.1 (fun i w _ hw => hx.2.2.1 i w hw)
    (fun i j hij _ _ => hx.2.2.2 i j hij) h0

omit [DecidableEq C] [Fintype C] in
private theorem eq_zero_of_mem_Bk {U : Finset V} {S : Finset C} {v : V} {k : C} {x : C → V → ℝ}
    (hx : x ∈ Bk U S v k) (j : C) (hj : j ≠ k) : x j v = 0 := by
  have hkv : x k v = 1 := by rw [hx.2]; simp [delta]
  rcases hx.1.2.2.2 k j hj.symm v with h | h
  · rw [hkv] at h; exact absurd h one_ne_zero
  · exact h

omit [Fintype C] in
private theorem update_zero_mem {U : Finset V} {S : Finset C} {v : V} {k : C} {x : C → V → ℝ}
    (hx : x ∈ Bk U S v k) : Function.update x k 0 ∈ DPg (U.erase v) (S.erase k) := by
  refine ⟨fun i hi => ?_, fun i hi w => ?_, fun i w hw => ?_, fun i j hij w => ?_⟩
  · rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    exact hx.1.1 i (Finset.mem_of_mem_erase hi)
  · rcases eq_or_ne i k with rfl | hik
    · simp
    · rw [Function.update_of_ne hik]
      exact hx.1.2.1 i (fun h => hi (Finset.mem_erase.mpr ⟨hik, h⟩)) w
  · rcases eq_or_ne i k with rfl | hik
    · simp
    · rw [Function.update_of_ne hik]
      rcases eq_or_ne w v with rfl | hwv
      · exact eq_zero_of_mem_Bk hx i hik
      · exact hx.1.2.2.1 i w fun h => hw (Finset.mem_erase.mpr ⟨hwv, h⟩)
  · rcases eq_or_ne i k with rfl | hik
    · left; simp
    · rcases eq_or_ne j k with rfl | hjk
      · right; simp
      · rw [Function.update_of_ne hik, Function.update_of_ne hjk]
        exact hx.1.2.2.2 i j hij w

omit [Fintype C] in
private theorem update_delta_mem {U : Finset V} {S : Finset C} {v : V} {k : C} (hv : v ∈ U)
    (hk : k ∈ S) {y : C → V → ℝ} (hy : y ∈ DPg (U.erase v) (S.erase k)) :
    Function.update y k (delta v) ∈ Bk U S v k := by
  refine ⟨update_mem_DPg hv hk (fun i hi hik => hy.1 i (Finset.mem_erase.mpr ⟨hik, hi⟩))
    (fun i hi w => hy.2.1 i (fun h => hi (Finset.mem_of_mem_erase h)) w)
    (fun i w _ hw => hy.2.2.1 i w fun h => hw (Finset.mem_of_mem_erase h))
    (fun i j hij _ _ => hy.2.2.2 i j hij) (fun j _ => hy.2.2.1 j v (Finset.notMem_erase v U)),
    Function.update_self _ _ _⟩

private theorem nonempty_homotopyEquiv_Bk {U : Finset V} {S : Finset C} {v : V} {k : C} (hv : v ∈ U)
    (hk : k ∈ S) : Nonempty (↥(DTg U S v {k}) ≃ₕ ↥(Bk U S v k)) := by
  have hsub : ∀ x ∈ DTg U S v {k}, ∀ j, j ≠ k → x j v = 0 := fun x hx j hj =>
    hx.2 j (by simpa using hj)
  refine nonempty_homotopyEquiv_of_lineRetract ?_ (fun x => Function.update x k (delta v))
    (continuous_id.update k continuous_const).continuousOn ?_ ?_ ?_
  · intro x hx
    exact ⟨hx.1, fun j hj => eq_zero_of_mem_Bk hx j (by simpa using hj)⟩
  · intro x hx
    exact ⟨update_mem_DPg_of_mem hv hk hx.1 (hsub x hx), Function.update_self _ _ _⟩
  · intro x hx
    rw [← hx.2]; exact Function.update_eq_self _ _
  · intro x hx t ht0 ht1
    have hy := update_mem_DPg_of_mem hv hk hx.1 (hsub x hx)
    refine ⟨line_mem_DPg hx.1 hy (fun i j hij w => ?_) ht0 ht1, fun j hj => ?_⟩
    · rcases eq_or_ne i k with rfl | hik
      · rw [Function.update_of_ne hij.symm]
        by_cases hwv : w = v
        · subst hwv; exact Or.inr ⟨hsub x hx j hij.symm, hsub x hx j hij.symm⟩
        · rcases hx.1.2.2.2 i j hij w with h | h
          · left; simp [delta, hwv, h]
          · right; exact ⟨h, h⟩
      · rw [Function.update_of_ne hik]
        rcases eq_or_ne j k with rfl | hjk
        · by_cases hwv : w = v
          · subst hwv; exact Or.inl ⟨hsub x hx i hik, hsub x hx i hik⟩
          · rcases hx.1.2.2.2 i j hij w with h | h
            · left; exact ⟨h, h⟩
            · right; simp [delta, hwv, h]
        · rw [Function.update_of_ne hjk]
          rcases hx.1.2.2.2 i j hij w with h | h
          · exact Or.inl ⟨h, h⟩
          · exact Or.inr ⟨h, h⟩
    · have hj' : j ≠ k := by simpa using hj
      simp [Function.update_of_ne hj', hsub x hx j hj']

/-- Forgetting the color `k`, which sits at `v`, is a homeomorphism onto a deleted product on
`U ∖ {v}` with the colors `S ∖ {k}`. -/
private def bkHomeomorph {U : Finset V} {S : Finset C} {v : V} {k : C} (hv : v ∈ U) (hk : k ∈ S) :
    ↥(Bk U S v k) ≃ₜ ↥(DPg (U.erase v) (S.erase k)) where
  toFun x := ⟨Function.update x.1 k 0, update_zero_mem x.2⟩
  invFun y := ⟨Function.update y.1 k (delta v), update_delta_mem hv hk y.2⟩
  left_inv x := by
    obtain ⟨x, hx, hxk⟩ := x
    ext1
    simp only [Function.update_idem]
    rw [← hxk]; exact Function.update_eq_self _ _
  right_inv y := by
    obtain ⟨y, hy⟩ := y
    ext1
    simp only [Function.update_idem]
    rw [show (0 : V → ℝ) = y k from funext fun w => (hy.2.1 k (Finset.notMem_erase k S) w).symm]
    exact Function.update_eq_self _ _
  continuous_toFun := ((continuous_subtype_val.update k continuous_const)).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.update k continuous_const)).subtype_mk _

/-- The gluing step: `DTg U S v (insert k T')` is covered by the open sets where no color other
than `k` sits at `v` and where `k` does not sit at `v`. -/
private theorem connGE_DTg_insert {U : Finset V} {S : Finset C} {v : V} {k : C} {T' : Finset C}
    {c : ℕ} (hkT' : k ∉ T') (h1 : ConnGE ↥(DTg U S v {k}) c) (hT' : ConnGE ↥(DTg U S v T') c)
    (h0 : ConnGE ↥(DTg U S v ∅) ((c : ℤ) - 1)) : ConnGE ↥(DTg U S v (insert k T')) c := by
  let Ba : Set (C → V → ℝ) := {x | ∀ j, j ≠ k → x j v < 1}
  let Bb : Set (C → V → ℝ) := {x | ∀ j, j = k → x j v < 1}
  let Bab : Set (C → V → ℝ) := {x | ∀ j : C, True → x j v < 1}
  have hBa : IsOpen Ba := by
    simp only [Ba, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
      isOpen_lt (by fun_prop) continuous_const
  have hBb : IsOpen Bb := by
    simp only [Bb, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
      isOpen_lt (by fun_prop) continuous_const
  refine connGE_of_isOpen_cover (U := Subtype.val ⁻¹' Ba) (V := Subtype.val ⁻¹' Bb)
    (hBa.preimage continuous_subtype_val) (hBb.preimage continuous_subtype_val) ?_ ?_ ?_ ?_
  · refine Set.eq_univ_of_forall fun x => ?_
    by_cases hk : x.1 k v < 1
    · exact Or.inr (fun j hj => hj ▸ hk : ∀ j, j = k → x.1 j v < 1)
    · refine Or.inl (fun j hj => ?_ : ∀ j, j ≠ k → x.1 j v < 1)
      have hpos : x.1 k v ≠ 0 := fun h => hk (h ▸ one_pos)
      rcases x.2.1.2.2.2 k j hj.symm v with h | h
      · exact absurd h hpos
      · rw [h]; exact one_pos
  · obtain ⟨e⟩ := nonempty_homotopyEquiv_DTg (U := U) (S := S) (v := v) (T := insert k T')
      (T₀ := {k}) (P := T') (fun j => j ≠ k)
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
      (fun j hj hj0 => (Finset.mem_insert.mp hj).resolve_left (by simpa using hj0))
      (fun j hj h => hkT' (Finset.mem_singleton.mp h ▸ hj)) (fun j hj h => hkT' (h ▸ hj))
      (fun j hj h => hj (Finset.mem_singleton.mp h))
    exact (h1.of_homotopyEquiv e).of_homeomorph (preimageValHomeomorph _ _)
  · obtain ⟨e⟩ := nonempty_homotopyEquiv_DTg (U := U) (S := S) (v := v) (T := insert k T')
      (T₀ := T') (P := {k}) (fun j => j = k) (Finset.subset_insert _ _)
      (fun j hj hj0 => Finset.mem_singleton.mpr ((Finset.mem_insert.mp hj).resolve_right hj0))
      (fun j hj h => hkT' (Finset.mem_singleton.mp hj ▸ h)) (fun j hj => Finset.mem_singleton.mp hj)
      (fun j hj h => hkT' (hj ▸ h))
    exact (hT'.of_homotopyEquiv e).of_homeomorph (preimageValHomeomorph _ _)
  · have hset : (Subtype.val ⁻¹' Ba ∩ Subtype.val ⁻¹' Bb : Set ↥(DTg U S v (insert k T'))) =
        Subtype.val ⁻¹' Bab := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Ba, Bb, Bab, Set.mem_ofPred_eq,
        forall_const]
      constructor
      · rintro ⟨ha, hb⟩ j
        rcases eq_or_ne j k with rfl | hjk
        · exact hb j rfl
        · exact ha j hjk
      · intro h
        exact ⟨fun j _ => h j, fun j _ => h j⟩
    rw [hset]
    obtain ⟨e⟩ := nonempty_homotopyEquiv_DTg (U := U) (S := S) (v := v) (T := insert k T')
      (T₀ := ∅) (P := insert k T') (fun _ => True) (Finset.empty_subset _)
      (fun j hj _ => hj) (fun j _ => Finset.notMem_empty j) (fun _ _ => trivial)
      (fun j _ => Finset.notMem_empty j)
    exact (h0.of_homotopyEquiv e).of_homeomorph (preimageValHomeomorph _ _)

omit [DecidableEq V] [DecidableEq C] [Fintype C] in
private theorem DPg_empty (U : Finset V) : DPg U (∅ : Finset C) = {0} := by
  ext x
  rw [Set.mem_singleton_iff]
  constructor
  · intro hx
    funext i w
    exact hx.2.1 i (Finset.notMem_empty i) w
  · rintro rfl
    exact ⟨fun i hi => absurd hi (Finset.notMem_empty i), fun _ _ _ => rfl, fun _ _ _ => rfl,
      fun _ _ _ _ => Or.inl rfl⟩

omit [DecidableEq V] [DecidableEq C] [Fintype C] in
private theorem connGE_DPg_empty (U : Finset V) (k : ℤ) : ConnGE ↥(DPg U (∅ : Finset C)) k := by
  rw [DPg_empty]
  exact fun m _ => IsConnBelow.of_contractibleSpace m

omit [DecidableEq C] [Fintype C] in
private theorem nonempty_DPg {U : Finset V} {S : Finset C} (h : S.card ≤ U.card) :
    (DPg U S).Nonempty := by
  obtain ⟨e⟩ : Nonempty (S ↪ U) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  classical
  refine ⟨fun i w => if hi : i ∈ S then (if w = (e ⟨i, hi⟩ : V) then 1 else 0) else 0,
    fun i hi => ⟨fun w => ?_, ?_⟩, fun i hi w => ?_, fun i w hw => ?_, fun i j hij w => ?_⟩
  · simp only [hi, ↓reduceDIte]
    split_ifs <;> norm_num
  · simp only [hi, ↓reduceDIte]
    rw [Finset.sum_ite_eq' Finset.univ _ (fun _ => (1 : ℝ))]
    simp
  · simp [hi]
  · by_cases hi : i ∈ S
    · have hw' : w ≠ (e ⟨i, hi⟩ : V) := fun h => hw (h ▸ (e ⟨i, hi⟩).2)
      simp [hi, hw']
    · simp [hi]
  · by_contra hcon
    simp only [not_or] at hcon
    obtain ⟨h1, h2⟩ := hcon
    have hi : i ∈ S := by by_contra hi; simp [hi] at h1
    have hj : j ∈ S := by by_contra hj; simp [hj] at h2
    have hw1 : w = (e ⟨i, hi⟩ : V) := by by_contra hw; simp [hi, hw] at h1
    have hw2 : w = (e ⟨j, hj⟩ : V) := by by_contra hw; simp [hj, hw] at h2
    exact hij (congrArg Subtype.val (e.injective (Subtype.ext (hw1.symm.trans hw2))))

/-- The deleted product on `U` with colors `S` is `(|U| - |S| - 1)`-connected when
`|S| ≤ |U|`. -/
private theorem connGE_DPg_aux (n : ℕ) : ∀ (U : Finset V) (S : Finset C), U.card = n →
    S.card ≤ U.card → ConnGE ↥(DPg U S) ((U.card : ℤ) - S.card - 1) := by
  induction n with
  | zero =>
    intro U S hU hS
    have : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst this
    exact connGE_DPg_empty U _
  | succ m ih =>
    intro U S hU hS
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · exact connGE_DPg_empty U _
    rcases eq_or_lt_of_le hS with hSU | hSU
    · rw [hSU, sub_self, zero_sub]
      exact connGE_neg_one_iff.mpr (nonempty_DPg hS).to_subtype
    obtain ⟨v, hv⟩ : U.Nonempty := Finset.card_pos.mp (by omega)
    have hU' : (U.erase v).card = m := by rw [Finset.card_erase_of_mem hv]; omega
    obtain ⟨c, hc⟩ : ∃ c : ℕ, U.card = S.card + c + 1 := ⟨U.card - S.card - 1, by omega⟩
    have e : ((U.card : ℤ) - S.card - 1) = c := by rw [hc]; push_cast; ring
    rw [e]
    have h0 : ConnGE ↥(DTg U S v ∅) ((c : ℤ) - 1) := by
      rw [DTg_empty]
      exact (ih _ _ hU' (by omega)).mono (by rw [hU']; omega)
    have h1 : ∀ k ∈ S, ConnGE ↥(DTg U S v {k}) c := fun k hk => by
      obtain ⟨e⟩ := nonempty_homotopyEquiv_Bk (U := U) hv hk
      refine ConnGE.of_homotopyEquiv e (ConnGE.of_homeomorph (bkHomeomorph hv hk) ?_)
      have hk' : (S.erase k).card = S.card - 1 := Finset.card_erase_of_mem hk
      have hS1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨k, hk⟩
      exact (ih _ _ hU' (by omega)).mono (by rw [hU', hk']; push_cast [hS1]; omega)
    have key : ∀ T : Finset C, T ⊆ S → T.Nonempty → ConnGE ↥(DTg U S v T) c := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _ h; exact absurd h Finset.not_nonempty_empty
      | insert k T' hkT' ihT =>
        intro hTS _
        have hk : k ∈ S := hTS (Finset.mem_insert_self k T')
        rcases T'.eq_empty_or_nonempty with rfl | hT'ne
        · exact h1 k hk
        exact connGE_DTg_insert hkT' (h1 k hk)
          (ihT ((Finset.subset_insert k T').trans hTS) hT'ne) h0
    rw [← DTg_self U S v]
    exact key S subset_rfl hSne

omit [DecidableEq V] [DecidableEq C] in
private theorem DP_eq_DPg : DP V C = DPg Finset.univ Finset.univ := by
  ext x
  constructor
  · intro hx
    exact ⟨fun i _ => hx.1 i, fun i hi => absurd (Finset.mem_univ i) hi,
      fun _ w hw => absurd (Finset.mem_univ w) hw, hx.2⟩
  · intro hx
    exact ⟨fun i => hx.1 i (Finset.mem_univ i), hx.2.2.2⟩

private theorem connGE_DP_dec (h : Fintype.card C ≤ Fintype.card V) :
    ConnGE ↥(DP V C) ((Fintype.card V : ℤ) - Fintype.card C - 1) := by
  rw [DP_eq_DPg]
  simpa using connGE_DPg_aux _ (Finset.univ : Finset V) (Finset.univ : Finset C) rfl
    (by simpa using h)

end Main

end Push

/-- **Connectivity of the deleted product of a simplex.** With `|C| ≤ |V|`, the deleted product
`DP V C` is `(|V| - |C| - 1)`-connected. -/
theorem connGE_DP [Fintype C] (h : Fintype.card C ≤ Fintype.card V) :
    ConnGE ↥(DP V C) ((Fintype.card V : ℤ) - Fintype.card C - 1) := by
  classical
  exact connGE_DP_dec h

/-- The deleted product `(Δ_N)^{×r}_Δ` of the lib (`TopComb.X r N N`) is `DP (Fin (N + 1)) (Fin r)`.
-/
theorem X_eq_DP (r N : ℕ) : TopComb.X r N N = DP (Fin (N + 1)) (Fin r) := by
  ext x
  simp only [TopComb.X, DP, Simplex, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => (h1 i).1, fun i j hij w => ?_⟩
    by_contra hc
    simp only [not_or] at hc
    exact Finset.disjoint_left.mp (h2 i j hij) (show w ∈ supp (x i) by simp [supp, hc.1])
      (by simp [supp, hc.2])
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ⟨h1 i, (Finset.card_le_univ _).trans (by simp)⟩, fun i j hij => ?_⟩
    rw [Finset.disjoint_left]
    intro w hwi hwj
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hwi hwj
    rcases h2 i j hij w with h | h
    · exact hwi h
    · exact hwj h

/-- **Bárány–Shlosman–Szűcs.** For `r ≤ N + 1`, the deleted product `(Δ_N)^{×r}_Δ` is
`(N - r)`-connected. -/
theorem connGE_X (r N : ℕ) (h : r ≤ N + 1) : ConnGE ↥(TopComb.X r N N) ((N : ℤ) - r) := by
  rw [X_eq_DP]
  have := connGE_DP (V := Fin (N + 1)) (C := Fin r) (by simpa using h)
  simp only [Fintype.card_fin] at this
  convert this using 1
  push_cast
  ring

end TopComb.DeletedProduct
