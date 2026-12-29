module

public import Mathlib.Analysis.Convex.Topology
public import TopComb.Basic.Defs

/-!
# Simplices, faces and Tverberg partitions with tolerance

* `TopComb.TolerantTverberg.simplex V`: the simplex `Δ(V)` with vertex set `V`, as a subset of
  `V → ℝ`. For `V = Fin (N + 1)` it is `TopComb.Simplex N` by definition (`simplex_fin`).
* `TopComb.TolerantTverberg.face A`: the face `Δ(A)` spanned by a set `A` of vertices; `Δ(∅) = ∅`.
* `TopComb.TolerantTverberg.IsTolerant f c t`: the partition of `V` into the fibres of
  `c : V → Fin r` is a Tverberg partition with tolerance `t` for `f`, condition (1.1).

Partitions are labelings, so empty parts are allowed; condition (1.1) excludes them: every part has
at least `t + 1` vertices (`IsTolerant.add_one_le_card`), hence `r (t + 1) ≤ |V|`
(`IsTolerant.mul_le_card`). Further results: parts can be merged (`IsTolerant.merge`), and a
partition can be transported along an embedding of vertex sets (`isTolerant_comp_extend`,
`IsTolerant.of_comp_extend`, `isTolerant_comp_equiv`).

Maps are defined on all of `V → ℝ`, and only their values on the simplex matter.
-/

@[expose] public section

open Finset

namespace TopComb.TolerantTverberg

variable {V W E F : Type*} [Fintype V] [Fintype W]

/-! ### Simplices and faces -/

/-- The simplex `Δ(V)` with vertex set `V`: the nonnegative vectors with coordinate sum `1`. For
`V = Fin (N + 1)` this is `TopComb.Simplex N`. -/
def simplex (V : Type*) [Fintype V] : Set (V → ℝ) := {x | (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1}

/-- The face `Δ(A)` of the simplex spanned by `A`; empty for `A = ∅`. -/
def face (A : Set V) : Set (V → ℝ) := {x ∈ simplex V | ∀ v ∉ A, x v = 0}

/-- The simplex on `Fin (N + 1)` is `TopComb.Simplex N`. -/
theorem simplex_fin (N : ℕ) : simplex (Fin (N + 1)) = TopComb.Simplex N := rfl

variable {A B : Set V} {x : V → ℝ}

theorem mem_face : x ∈ face A ↔ x ∈ simplex V ∧ ∀ v ∉ A, x v = 0 := Iff.rfl

theorem face_subset_simplex (A : Set V) : face A ⊆ simplex V := fun _ hx => hx.1

theorem face_mono (h : A ⊆ B) : face A ⊆ face B :=
  fun _ hx => ⟨hx.1, fun v hv => hx.2 v (mt (@h v) hv)⟩

@[simp]
theorem face_univ : face (Set.univ : Set V) = simplex V := by
  ext x; simp [mem_face]

@[simp]
theorem face_empty : face (∅ : Set V) = ∅ := by
  ext x
  simp only [mem_face, Set.mem_empty_iff_false, not_false_eq_true, forall_const, iff_false, not_and]
  intro hx h
  simpa [h] using hx.2

theorem face_inter (A B : Set V) : face (A ∩ B) = face A ∩ face B := by
  ext x
  simp only [mem_face, Set.mem_inter_iff]
  constructor
  · exact fun h => ⟨⟨h.1, fun v hv => h.2 v fun h' => hv h'.1⟩,
      ⟨h.1, fun v hv => h.2 v fun h' => hv h'.2⟩⟩
  · rintro ⟨⟨h, h1⟩, -, h2⟩
    refine ⟨h, fun v hv => ?_⟩
    by_cases hA : v ∈ A
    · exact h2 v fun hB => hv ⟨hA, hB⟩
    · exact h1 v hA

/-- A vertex of the simplex lies in the face spanned by `A` if it is in `A`. -/
theorem single_mem_face [DecidableEq V] {v : V} (hv : v ∈ A) : Pi.single v (1 : ℝ) ∈ face A := by
  refine ⟨⟨fun w => ?_, by simp⟩, fun w hw => ?_⟩
  · by_cases h : w = v
    · subst h; simp
    · simp [h]
  · rw [Pi.single_eq_of_ne]
    rintro rfl
    exact hw hv

/-- A face is nonempty exactly if it is spanned by a nonempty set. -/
theorem face_nonempty_iff : (face A).Nonempty ↔ A.Nonempty := by
  classical
  refine ⟨fun h => ?_, fun ⟨v, hv⟩ => ⟨_, single_mem_face hv⟩⟩
  by_contra hA
  rw [Set.not_nonempty_iff_eq_empty] at hA
  simp [hA] at h

theorem isCompact_simplex : IsCompact (simplex V) := by
  refine (isCompact_univ_pi fun _ : V => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    ?_ fun x hx v _ => ⟨hx.1 v, ?_⟩
  · have h : simplex V = (⋂ v, {x | 0 ≤ x v}) ∩ {x | ∑ v, x v = 1} := by
      ext x; simp [simplex]
    rw [h]
    exact (isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  · rw [← hx.2]
    exact single_le_sum (fun w _ => hx.1 w) (mem_univ v)

theorem convex_simplex : Convex ℝ (simplex V) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun v => ?_, ?_⟩
  · have := hx.1 v
    have := hy.1 v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hx.2, hy.2]
    linarith

theorem isClosed_face (A : Set V) : IsClosed (face A) := by
  have h : face A = simplex V ∩ ⋂ v ∈ Aᶜ, {x | x v = 0} := by
    ext x; simp [mem_face]
  rw [h]
  exact isCompact_simplex.isClosed.inter
    (isClosed_biInter fun v _ => isClosed_eq (continuous_apply v) continuous_const)

theorem isCompact_face (A : Set V) : IsCompact (face A) :=
  isCompact_simplex.of_isClosed_subset (isClosed_face A) (face_subset_simplex A)

theorem convex_face (A : Set V) : Convex ℝ (face A) := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_simplex hx.1 hy.1 ha hb hab, fun v hv => ?_⟩
  simp [hx.2 v hv, hy.2 v hv]

/-! ### Embeddings of vertex sets -/

section Extend

variable (e : V ↪ W)

omit [Fintype V] [Fintype W] in
theorem extend_zero_of_notMem {w : W} (x : V → ℝ) (hw : w ∉ Set.range e) :
    Function.extend e x 0 w = 0 :=
  Function.extend_apply' _ _ _ hw

omit [Fintype V] [Fintype W] in
/-- For a bijection, extension by zero is composition with the inverse. -/
theorem extend_equiv (e : V ≃ W) (x : V → ℝ) :
    Function.extend e.toEmbedding x 0 = x ∘ e.symm := by
  funext w
  obtain ⟨v, rfl⟩ := e.surjective w
  simp [e.injective.extend_apply]

omit [Fintype V] [Fintype W] in
theorem continuous_extend_zero : Continuous fun x : V → ℝ => Function.extend e x 0 := by
  refine continuous_pi fun w => ?_
  by_cases h : ∃ v, e v = w
  · obtain ⟨v, rfl⟩ := h
    simpa only [e.injective.extend_apply] using continuous_apply v
  · simpa only [extend_zero_of_notMem e _ h] using continuous_const

/-- An embedding `e` of vertex sets maps `Δ(A)` onto `Δ(e(A))`; a point is extended by zero. -/
theorem image_extend_face (A : Set V) :
    (fun x : V → ℝ => Function.extend e x 0) '' face A = face (e '' A) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨fun w => ?_, ?_⟩, fun w hw => ?_⟩
    · by_cases h : ∃ v, e v = w
      · obtain ⟨v, rfl⟩ := h
        simpa only [e.injective.extend_apply] using hx.1.1 v
      · simp [extend_zero_of_notMem e x h]
    · rw [← hx.1.2]
      exact (Fintype.sum_of_injective e e.injective x (Function.extend e x 0)
        (fun w hw => extend_zero_of_notMem e x hw)
        fun v => (e.injective.extend_apply x 0 v).symm).symm
    · by_cases h : ∃ v, e v = w
      · obtain ⟨v, rfl⟩ := h
        simpa only [e.injective.extend_apply] using hx.2 v fun hv => hw ⟨v, hv, rfl⟩
      · simp [extend_zero_of_notMem e x h]
  · intro hy
    have h0 : ∀ w ∉ Set.range e, y w = 0 := fun w hw =>
      hy.2 w fun ⟨v, _, hv⟩ => hw ⟨v, hv⟩
    refine ⟨y ∘ e, ⟨⟨fun v => hy.1.1 _, ?_⟩, fun v hv => hy.2 _ ?_⟩, ?_⟩
    · rw [← hy.1.2]
      exact Fintype.sum_of_injective e e.injective _ _ h0 fun v => rfl
    · rwa [e.injective.mem_set_image]
    · funext w
      by_cases h : ∃ v, e v = w
      · obtain ⟨v, rfl⟩ := h
        exact e.injective.extend_apply _ _ _
      · exact (extend_zero_of_notMem e _ h).trans (h0 w h).symm

theorem extend_mem_simplex (hx : x ∈ simplex V) : Function.extend e x 0 ∈ simplex W := by
  have h : Function.extend e x 0 ∈ face (e '' Set.univ) := by
    rw [← image_extend_face]
    exact ⟨x, by simpa using hx, rfl⟩
  exact h.1

/-- The image of the face spanned by `e(A)`, for a map restricted along an embedding `e`. -/
theorem image_comp_extend_face (f : (W → ℝ) → E) (A : Set V) :
    (fun x : V → ℝ => f (Function.extend e x 0)) '' face A = f '' face (e '' A) := by
  rw [← image_extend_face, Set.image_image]

theorem ContinuousOn.comp_extend [TopologicalSpace E] {f : (W → ℝ) → E}
    (hf : ContinuousOn f (simplex W)) :
    ContinuousOn (fun x : V → ℝ => f (Function.extend e x 0)) (simplex V) :=
  hf.comp (continuous_extend_zero e).continuousOn fun _ hx => extend_mem_simplex e hx

end Extend

/-! ### Partitions with tolerance -/

section Tolerant

variable {r q s t : ℕ} {f : (V → ℝ) → E} {c : V → Fin r}

/-- The partition of `V` into the sets `A_i = {v | c v = i}` is a **Tverberg `r`-partition with
tolerance `t`** for `f`, condition (1.1): for every set `Y` of at most `t` vertices the images of
the faces spanned by the sets `A_i \ Y` have a common point. -/
def IsTolerant {r : ℕ} (f : (V → ℝ) → E) (c : V → Fin r) (t : ℕ) : Prop :=
  ∀ Y : Finset V, #Y ≤ t → (⋂ i, f '' face {v | c v = i ∧ v ∉ Y}).Nonempty

/-- Tolerance `0` is the condition of a Tverberg partition. -/
theorem isTolerant_zero_iff : IsTolerant f c 0 ↔ (⋂ i, f '' face {v | c v = i}).Nonempty := by
  constructor
  · intro h
    simpa using h ∅ le_rfl
  · intro h Y hY
    obtain rfl : Y = ∅ := by simpa using hY
    simpa using h

theorem IsTolerant.anti (h : IsTolerant f c t) (hst : s ≤ t) : IsTolerant f c s :=
  fun Y hY => h Y (hY.trans hst)

/-- Only the values of `f` on the simplex matter. -/
theorem IsTolerant.congr {g : (V → ℝ) → E} (h : IsTolerant f c t) (hfg : Set.EqOn f g (simplex V)) :
    IsTolerant g c t := by
  intro Y hY
  have key : ∀ A : Set V, g '' face A = f '' face A := fun A =>
    (Set.EqOn.image_eq fun x hx => hfg (face_subset_simplex A hx)).symm
  simpa only [key] using h Y hY

/-- The images of a tolerant partition under a further map. -/
theorem IsTolerant.comp_left (h : IsTolerant f c t) (g : E → F) :
    IsTolerant (fun x => g (f x)) c t := by
  intro Y hY
  obtain ⟨y, hy⟩ := h Y hY
  rw [Set.mem_iInter] at hy
  refine ⟨g y, Set.mem_iInter.2 fun i => ?_⟩
  obtain ⟨x, hx, rfl⟩ := hy i
  exact ⟨x, hx, rfl⟩

/-- For an injective map `g` the maps `f` and `g ∘ f` have the same tolerant partitions, so the
model of `ℝ^d` does not matter. -/
theorem isTolerant_comp_left_iff {g : E → F} (hg : g.Injective) :
    IsTolerant (fun x => g (f x)) c t ↔ IsTolerant f c t := by
  refine ⟨fun h => ?_, fun h => h.comp_left g⟩
  rcases isEmpty_or_nonempty E with hE | hE
  · intro Y hY
    have hV : IsEmpty (V → ℝ) := ⟨fun x => hE.elim (f x)⟩
    exact (hV.false 0).elim
  · simpa only [Function.leftInverse_invFun hg _] using h.comp_left (Function.invFun g)

/-- **Every part of a partition with tolerance `t` has at least `t + 1` vertices.** -/
theorem IsTolerant.add_one_le_card (h : IsTolerant f c t) (i : Fin r) : t + 1 ≤ #{v | c v = i} := by
  by_contra hcon
  obtain ⟨y, hy⟩ := h ({v | c v = i} : Finset V) (by omega)
  obtain ⟨x, hx, -⟩ := Set.mem_iInter.1 hy i
  obtain ⟨v, hv, hv'⟩ := face_nonempty_iff.1 ⟨x, hx⟩
  exact hv' (by simpa using hv)

/-- A partition into `r` parts with tolerance `t` needs at least `r (t + 1)` vertices. -/
theorem IsTolerant.mul_le_card (h : IsTolerant f c t) : r * (t + 1) ≤ Fintype.card V := by
  calc r * (t + 1) = ∑ _i : Fin r, (t + 1) := by simp
    _ ≤ ∑ i : Fin r, #{v | c v = i} := sum_le_sum fun i _ => h.add_one_le_card i
    _ = Fintype.card V := (card_eq_sum_card_fiberwise (by simp)).symm

/-- **Merging parts:** if the labels of a tolerant `q`-partition are mapped onto `r` labels, the
result is a tolerant `r`-partition. -/
theorem IsTolerant.merge {c : V → Fin q} (h : IsTolerant f c t) {π : Fin q → Fin r}
    (hπ : π.Surjective) : IsTolerant f (fun v => π (c v)) t := by
  intro Y hY
  obtain ⟨y, hy⟩ := h Y hY
  refine ⟨y, Set.mem_iInter.2 fun i => ?_⟩
  obtain ⟨j, rfl⟩ := hπ i
  refine Set.image_mono (face_mono ?_) (Set.mem_iInter.1 hy j)
  exact fun v hv => ⟨congrArg π hv.1, hv.2⟩

/-- Permuting the labels keeps the tolerance. -/
theorem isTolerant_perm_iff (σ : Equiv.Perm (Fin r)) :
    IsTolerant f (fun v => σ (c v)) t ↔ IsTolerant f c t :=
  ⟨fun h => by simpa using h.merge σ.symm.surjective, fun h => h.merge σ.surjective⟩

/-- A partition of `W` that restricts along `e : V ↪ W` to a tolerant partition of `V`, for the
restriction of `f` to the face spanned by `e(V)`, is tolerant. -/
theorem IsTolerant.of_comp_extend (e : V ↪ W) {f : (W → ℝ) → E} {c : W → Fin r}
    (h : IsTolerant (fun x : V → ℝ => f (Function.extend e x 0)) (c ∘ e) t) : IsTolerant f c t := by
  classical
  intro Y hY
  obtain ⟨y, hy⟩ := h (Y.preimage e e.injective.injOn)
    ((card_le_card_of_injOn e (by simp [Set.MapsTo]) e.injective.injOn).trans hY)
  refine ⟨y, Set.mem_iInter.2 fun i => ?_⟩
  have := Set.mem_iInter.1 hy i
  rw [image_comp_extend_face] at this
  refine Set.image_mono (face_mono ?_) this
  rintro _ ⟨v, ⟨hv, hv'⟩, rfl⟩
  exact ⟨hv, by simpa using hv'⟩

/-- **Relabelling the vertex set** along a bijection `e : V ≃ W`. -/
theorem isTolerant_comp_equiv (e : V ≃ W) {f : (W → ℝ) → E} {c : W → Fin r} :
    IsTolerant (fun x : V → ℝ => f (x ∘ e.symm)) (c ∘ e) t ↔ IsTolerant f c t := by
  constructor
  · intro h
    exact IsTolerant.of_comp_extend e.toEmbedding (by simp only [extend_equiv]; exact h)
  · intro h
    refine IsTolerant.of_comp_extend e.symm.toEmbedding ?_
    simp only [extend_equiv]
    simpa [Function.comp_def] using h

end Tolerant

end TopComb.TolerantTverberg
