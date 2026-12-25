module

public import TopComb.StageLocalization.SupportedClasses

/-!
# Tubes and the push-forward of cohomology classes

A tube of a space `B` in a space `W` is an open embedding into `W` of a space `T` with a projection
`T → B` and a zero section `B → T` that are inverse homotopy equivalences, for example a tubular
neighbourhood of a submanifold with its normal bundle. For a class `t ∈ H^r(T, T ∖ B)`, for example
the Thom class of an oriented normal bundle, the **push-forward** is the composition

`H^p(B) → H^{p+r}(T, T ∖ B) ≅ H^{p+r}(W, W ∖ B) → H^{p+r}(W)`,

`b ↦ ρ^*b ⌣ t`, excision, and restriction. The Euler class `e` of `t` is its restriction to `B`.

* `TopComb.StageLocalization.Tube`: tubes;
* `TopComb.StageLocalization.Tube.push`, `TopComb.StageLocalization.Tube.euler`;
* `TopComb.StageLocalization.Tube.pull_core_push`: `(b_!)|_B = b ⌣ e`;
* `TopComb.StageLocalization.Tube.pull_push_eq_zero`: `b_!` vanishes off `B`;
* `TopComb.StageLocalization.Tube.pull_push`: naturality for maps of tubes;
* `TopComb.StageLocalization.eq_sum_push`: if a class `α` of `W` is determined by its restrictions
  to disjoint subspaces `B_j` with tubes and `b_j ⌣ e_j = α|_{B_j}` for all `j`, then
  `α = ∑_j (b_j)_!`.

No property of the class `t` is used.
-/

@[expose] public section

noncomputable section

open Set Topology

namespace TopComb.StageLocalization

/-- **A tube** of the space `B` in the space `W`: a space `T` with a projection to `B` and a zero
section which are inverse homotopy equivalences, and an open embedding `T → W` such that the image
of the zero section is closed in `W`. -/
structure Tube (W B : Type) [TopologicalSpace W] [TopologicalSpace B] where
  /-- The total space. -/
  Total : Type
  /-- The topology of the total space. -/
  [topology : TopologicalSpace Total]
  /-- The projection. -/
  proj : C(Total, B)
  /-- The zero section. -/
  zero : C(B, Total)
  proj_zero : ∀ b, proj (zero b) = b
  homotopic : (zero.comp proj).Homotopic (ContinuousMap.id Total)
  /-- The open embedding of the total space. -/
  embed : C(Total, W)
  isOpenEmbedding : IsOpenEmbedding embed
  isClosed_range : IsClosed (range (embed.comp zero))

namespace Tube

attribute [instance] Tube.topology

variable {K : Type} [CommRing K] {W B : Type} [TopologicalSpace W] [TopologicalSpace B]
  (τ : Tube W B)

/-- The inclusion of `B` in `W`. -/
def core : C(B, W) := τ.embed.comp τ.zero

/-- The zero section as a subset of the total space. -/
def support : Set τ.Total := range τ.zero

/-- A point of the tube lies in `B` if and only if it lies in the zero section. -/
theorem embed_mem_range_core (x : τ.Total) : τ.embed x ∈ range τ.core ↔ x ∈ τ.support :=
  ⟨fun ⟨b, hb⟩ ↦ ⟨b, τ.isOpenEmbedding.injective hb⟩, fun ⟨b, hb⟩ ↦ ⟨b, congrArg τ.embed hb⟩⟩

variable (K) in
/-- The group `H^r(T, T ∖ B; K)` that contains the Thom classes. -/
abbrev ThomGroup (r : ℕ) : Type := SupportGroup K τ.support r

variable {τ} in
/-- The **Euler class** in `H^r(B; K)` of a class in `H^r(T, T ∖ B; K)`: its restriction to the zero
section. -/
def euler {r : ℕ} (t : τ.ThomGroup K r) : CohomologyGroup K (TopCat.of B) r :=
  pull τ.zero r (forget τ.support r t)

/-- A class of the total space is the pullback of its restriction to the zero section. -/
theorem pull_proj_pull_zero (n : ℕ) (a : CohomologyGroup K (TopCat.of τ.Total) n) :
    pull τ.proj n (pull τ.zero n a) = a := by
  rw [← pull_comp, pull_eq_of_homotopic τ.homotopic, pull_id]

/-- Pulling back to the total space and restricting to the zero section is the identity. -/
theorem pull_zero_pull_proj (n : ℕ) (b : CohomologyGroup K (TopCat.of B) n) :
    pull τ.zero n (pull τ.proj n b) = b := by
  rw [← pull_comp, show τ.proj.comp τ.zero = ContinuousMap.id B from ContinuousMap.ext τ.proj_zero,
    pull_id]

/-- A class of `W` that vanishes on `B` vanishes on the tube. -/
theorem pull_embed_eq_zero {n : ℕ} {a : CohomologyGroup K (TopCat.of W) n}
    (h : pull τ.core n a = 0) : pull τ.embed n a = 0 := by
  rw [← τ.pull_proj_pull_zero n (pull τ.embed n a), ← pull_comp τ.embed τ.zero]
  exact (congrArg _ h).trans (map_zero _)

/-- Excision for a tube: the restriction `H^n(W, W ∖ B) → H^n(T, T ∖ B)`. -/
theorem bijective_restrict (n : ℕ) : Function.Bijective (supportPull (K := K) τ.embed
    (A := τ.support) (B := range τ.core) (fun x ↦ (τ.embed_mem_range_core x).1) n) :=
  bijective_supportPull τ.isOpenEmbedding τ.isClosed_range τ.embed_mem_range_core
    (by rintro _ ⟨b, rfl⟩; exact ⟨τ.zero b, rfl⟩) n

/-- The isomorphism `H^n(T, T ∖ B) ≅ H^n(W, W ∖ B)` of excision. -/
def extend (n : ℕ) : τ.ThomGroup K n ≃ₗ[K] SupportGroup K (range τ.core) n :=
  (LinearEquiv.ofBijective _ (τ.bijective_restrict n)).symm

/-- The class of `W` with support in `B` restricts to the given class of the tube. -/
theorem supportPull_extend (n : ℕ) (t : τ.ThomGroup K n) :
    supportPull τ.embed (fun x ↦ (τ.embed_mem_range_core x).1) n (τ.extend n t) = t :=
  (LinearEquiv.ofBijective _ (τ.bijective_restrict n)).apply_symm_apply t

/-- A class of `W` with support in `B` is determined by its restriction to the tube. -/
theorem extend_eq {n : ℕ} {t : τ.ThomGroup K n} {s : SupportGroup K (range τ.core) n}
    (h : supportPull τ.embed (fun x ↦ (τ.embed_mem_range_core x).1) n s = t) :
    τ.extend n t = s :=
  (τ.bijective_restrict n).1 ((τ.supportPull_extend n t).trans h.symm)

variable {τ} {p r m : ℕ}

/-- **The push-forward** `H^p(B) → H^m(W)`, `m = p + r`, given by a class `t ∈ H^r(T, T ∖ B)`:
`b ↦ ρ^*b ⌣ t`, extended by zero. -/
def push (t : τ.ThomGroup K r) (h : p + r = m) :
    CohomologyGroup K (TopCat.of B) p →ₗ[K] CohomologyGroup K (TopCat.of W) m where
  toFun b := forget _ m (τ.extend m (supportCup h (pull τ.proj p b) t))
  map_add' b b' := by rw [map_add, supportCup_add, map_add, map_add]
  map_smul' c b := by rw [map_smul, supportCup_smul, map_smul, map_smul]; rfl

/-- The definition of the push-forward. -/
theorem push_apply (t : τ.ThomGroup K r) (h : p + r = m) (b : CohomologyGroup K (TopCat.of B) p) :
    push t h b = forget _ m (τ.extend m (supportCup h (pull τ.proj p b) t)) := rfl

/-- The push-forward on the tube is `ρ^*b ⌣ t`. -/
theorem pull_embed_push (t : τ.ThomGroup K r) (h : p + r = m)
    (b : CohomologyGroup K (TopCat.of B) p) :
    pull τ.embed m (push t h b) =
      cohomologyCup h (pull τ.proj p b) (forget τ.support r t) := by
  rw [push_apply, ← forget_supportPull τ.embed (fun x ↦ (τ.embed_mem_range_core x).1),
    supportPull_extend, forget_supportCup]

/-- **The push-forward restricts to the product with the Euler class**: `(b_!)|_B = b ⌣ e(t)`. -/
theorem pull_core_push (t : τ.ThomGroup K r) (h : p + r = m)
    (b : CohomologyGroup K (TopCat.of B) p) :
    pull τ.core m (push t h b) = cohomologyCup h b (euler t) := by
  rw [core, pull_comp, pull_embed_push, pull_cup, pull_zero_pull_proj, euler]

/-- **The push-forward vanishes off** `B`. -/
theorem pull_push_eq_zero {X : Type} [TopologicalSpace X] (f : C(X, W))
    (hf : ∀ x, f x ∉ range τ.core) (t : τ.ThomGroup K r) (h : p + r = m)
    (b : CohomologyGroup K (TopCat.of B) p) : pull f m (push t h b) = 0 :=
  pull_forget_eq_zero f hf m _

section Naturality

variable {W' B' : Type} [TopologicalSpace W'] [TopologicalSpace B'] {τ' : Tube W' B'}
  (f : C(W', W)) (g : C(B', B)) (F : C(τ'.Total, τ.Total))

/-- **Naturality of the push-forward.** Let `F` be a map of the total spaces of two tubes over
`g : B' → B` and `f : W' → W`, such that `f⁻¹(B) = B'` and `F` respects the zero sections. Then
`f^*(b_!) = (g^*b)_!`, the second push-forward being the one of the class `F^*t`. -/
theorem pull_push (hf : ∀ x, τ.embed (F x) = f (τ'.embed x))
    (hg : ∀ x, τ.proj (F x) = g (τ'.proj x))
    (hF : ∀ x, F x ∈ τ.support → x ∈ τ'.support) (hB : ∀ w, f w ∈ range τ.core → w ∈ range τ'.core)
    (t : τ.ThomGroup K r) (h : p + r = m) (b : CohomologyGroup K (TopCat.of B) p) :
    pull f m (push t h b) = push (τ := τ') (supportPull F hF r t) h (pull g p b) := by
  rw [push_apply, push_apply, ← forget_supportPull f hB]
  congr 1
  symm
  apply extend_eq
  have hk : ∀ x, (f.comp τ'.embed) x ∈ range τ.core → x ∈ τ'.support := fun x hx ↦
    (τ'.embed_mem_range_core x).1 (hB _ hx)
  rw [supportPull_comp f hB τ'.embed _ (f.comp τ'.embed) hk fun _ ↦ rfl,
    ← supportPull_comp τ.embed (fun x ↦ (τ.embed_mem_range_core x).1) F hF (f.comp τ'.embed) hk hf,
    supportPull_extend, supportPull_supportCup, ← pull_comp, ← pull_comp,
    show τ.proj.comp F = g.comp τ'.proj from ContinuousMap.ext hg]

/-- Naturality of the Euler class. -/
theorem euler_supportPull (hF : ∀ x, F x ∈ τ.support → x ∈ τ'.support)
    (hz : ∀ b, F (τ'.zero b) = τ.zero (g b)) (t : τ.ThomGroup K r) :
    euler (τ := τ') (supportPull F hF r t) = pull g r (euler t) := by
  rw [euler, euler, forget_supportPull, ← pull_comp, ← pull_comp,
    show F.comp τ'.zero = τ.zero.comp g from ContinuousMap.ext hz]

end Naturality

end Tube

section Formula

variable {K : Type} [CommRing K] {W : Type} [TopologicalSpace W] {J : Type} [Fintype J]
  {B : J → Type} [∀ j, TopologicalSpace (B j)] {τ : ∀ j, Tube W (B j)} {r p : J → ℕ} {m : ℕ}

open Tube

/-- The restriction to `B_l` of a sum of push-forwards from tubes of disjoint subspaces. -/
theorem pull_core_sum_push (hd : ∀ j l, j ≠ l → ∀ b, (τ l).core b ∉ range (τ j).core)
    (t : ∀ j, (τ j).ThomGroup K (r j)) (h : ∀ j, p j + r j = m)
    (b : ∀ j, CohomologyGroup K (TopCat.of (B j)) (p j)) (l : J) :
    pull (τ l).core m (∑ j, push (t j) (h j) (b j)) =
      cohomologyCup (h l) (b l) (euler (t l)) := by
  classical
  rw [map_sum, Finset.sum_eq_single l, pull_core_push]
  · exact fun j _ hj ↦ pull_push_eq_zero _ (hd j l hj) _ _ _
  · exact fun hl ↦ absurd (Finset.mem_univ l) hl

/-- **Classes determined near a union of subspaces are sums of push-forwards.** Let `B_j` be
finitely many disjoint subspaces of `W` with tubes and classes `t_j ∈ H^{r_j}(T_j, T_j ∖ B_j)`, and
suppose that every class of `H^m(W)` whose restrictions to all `B_j` vanish is zero. If
`α ∈ H^m(W)` and `b_j ∈ H^{m - r_j}(B_j)` satisfy `b_j ⌣ e(t_j) = α|_{B_j}` for all `j`, then
`α = ∑_j (b_j)_!`. -/
theorem eq_sum_push (hd : ∀ j l, j ≠ l → ∀ b, (τ l).core b ∉ range (τ j).core)
    (hinj : ∀ a : CohomologyGroup K (TopCat.of W) m, (∀ j, pull (τ j).core m a = 0) → a = 0)
    (t : ∀ j, (τ j).ThomGroup K (r j)) (h : ∀ j, p j + r j = m)
    {α : CohomologyGroup K (TopCat.of W) m} {b : ∀ j, CohomologyGroup K (TopCat.of (B j)) (p j)}
    (hb : ∀ j, cohomologyCup (h j) (b j) (euler (t j)) = pull (τ j).core m α) :
    α = ∑ j, push (t j) (h j) (b j) := by
  refine sub_eq_zero.1 (hinj _ fun l ↦ ?_)
  rw [map_sub, pull_core_sum_push hd t h b l, hb, sub_self]

end Formula

end TopComb.StageLocalization
