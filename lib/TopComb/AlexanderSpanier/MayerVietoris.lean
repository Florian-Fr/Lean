module

public import TopComb.AlexanderSpanier.Cohomology
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Mayer–Vietoris arguments and increasing unions in Alexander–Spanier cohomology

* `AlexanderSpanier.Splitting W P Q D`: a covering of a space `W` by the open sets `P = {w < 1}` and
  `Q = {w > 0}`, `w : W → ℝ` continuous, with intersection `D`. The function `w` replaces a
  normality condition on `W`.
* `AlexanderSpanier.Splitting.exists_glue`: classes of `P` and `Q` that agree on `D` come from a
  class of `W`.
* `AlexanderSpanier.Splitting.eq_zero`: a class of `H̄ⁿ⁺¹(W; M)` that vanishes on `P` and on `Q` is
  zero if `H̄ⁿ(Q; M) → H̄ⁿ(D; M)` is surjective.
* `AlexanderSpanier.Exhaustion W V`: an increasing sequence of open subspaces `V m` of `W` with
  union `W` such that the closure of `V m` is contained in `V (m + 1)`.
* `AlexanderSpanier.Exhaustion.bijective_map`: if the restrictions `H̄ⁿ(V (m + 1)) → H̄ⁿ(V m)` are
  bijective in degree `n` and surjective in degree `n - 1`, then `H̄ⁿ(W) → H̄ⁿ(V 0)` is bijective.
-/

@[expose] public section

open Topology Filter Set

namespace TopComb.AlexanderSpanier

variable {W V : Type*} [TopologicalSpace W] [TopologicalSpace V] {M : Type*}

section Extension

section

variable [Zero M]

/-- The extension by zero of a function of points of `V` along a map `e : V → W`. -/
noncomputable def extendZero {n : ℕ} (e : V → W) (φ : (Fin n → V) → M) : (Fin n → W) → M :=
  Function.extend (fun v => e ∘ v) φ 0

omit [TopologicalSpace W] [TopologicalSpace V] in
theorem pull_extendZero {n : ℕ} {e : V → W} (he : Function.Injective e) (φ : (Fin n → V) → M) :
    pull e (extendZero e φ) = φ :=
  funext fun v => Function.Injective.extend_apply (f := fun v : Fin n → V => e ∘ v)
    (fun _ _ h => funext fun i => he (congrFun h i)) φ 0 v

omit [TopologicalSpace W] [TopologicalSpace V] in
@[simp] theorem extendZero_zero {n : ℕ} (e : V → W) :
    extendZero e (0 : (Fin n → V) → M) = 0 := by
  classical
  funext v
  by_cases h : ∃ u, (fun v : Fin n → V => e ∘ v) u = v
  · rw [extendZero, Function.extend_def, dite_eq_left h]
    rfl
  · exact Function.extend_apply' _ _ _ h

end

/-- Near the points of an open subspace, properties can be tested on the subspace. -/
theorem eventually_diagonal_comp {n : ℕ} {e : V → W} (he : IsOpenEmbedding e) {x : V}
    {p : (Fin n → W) → Prop} (h : ∀ᶠ v in 𝓝 (fun _ : Fin n => x), p (e ∘ v)) :
    ∀ᶠ v in 𝓝 (fun _ : Fin n => e x), p v := by
  obtain ⟨U, hU, hx, hp⟩ := eventually_diagonal_iff.1 h
  refine eventually_diagonal_iff.2 ⟨e '' U, he.isOpenMap U hU, ⟨x, hx, rfl⟩, fun v hv => ?_⟩
  choose u hu huv using hv
  obtain rfl : e ∘ u = v := funext huv
  exact hp u hu

theorem eventuallyEq_of_pull {n : ℕ} {e : V → W} (he : IsOpenEmbedding e) {x : V}
    {φ ψ : (Fin n → W) → M} (h : pull e φ =ᶠ[𝓝 fun _ => x] pull e ψ) :
    φ =ᶠ[𝓝 fun _ => e x] ψ :=
  eventually_diagonal_comp he h

theorem eventuallyEq_pull {n : ℕ} {e : V → W} (he : Continuous e) {x : V}
    {φ ψ : (Fin n → W) → M} (h : φ =ᶠ[𝓝 fun _ => e x] ψ) :
    pull e φ =ᶠ[𝓝 fun _ => x] pull e ψ :=
  (tendsto_comp_diagonal he x).eventually h

variable [AddCommGroup M]

theorem IsCocycle.congr {n : ℕ} {φ ψ : (Fin (n + 1) → W) → M} (hφ : IsCocycle φ)
    (h : ∀ x, ψ =ᶠ[𝓝 fun _ => x] φ) : IsCocycle ψ := fun x => by
  filter_upwards [hφ x, coboundary_eventuallyEq (h x)] with v h₁ h₂ using h₂.trans h₁

/-- Cocycles can be tested on the members of an open covering. -/
theorem eventually_coboundary_of_pull {n : ℕ} {e : V → W} (he : IsOpenEmbedding e)
    {φ : (Fin (n + 1) → W) → M} (h : IsCocycle (pull e φ)) (x : V) :
    ∀ᶠ v in 𝓝 (fun _ : Fin (n + 2) => e x), coboundary φ v = 0 :=
  eventually_diagonal_comp he (h x)

end Extension

section Splitting

/-- A covering of `W` by the open subspaces `P = {w < 1}` and `Q = {w > 0}` for a continuous
function `w : W → ℝ`, with intersection `D`. -/
structure Splitting (W P Q D : Type*) [TopologicalSpace W] [TopologicalSpace P]
    [TopologicalSpace Q] [TopologicalSpace D] where
  /-- The function that separates the complements of the two open sets. -/
  weight : C(W, ℝ)
  /-- The inclusion of `P`. -/
  inl : C(P, W)
  /-- The inclusion of `Q`. -/
  inr : C(Q, W)
  /-- The inclusion of `D` into `P`. -/
  left : C(D, P)
  /-- The inclusion of `D` into `Q`. -/
  right : C(D, Q)
  comm : ∀ d, inl (left d) = inr (right d)
  isOpenEmbedding_inl : IsOpenEmbedding inl
  isOpenEmbedding_inr : IsOpenEmbedding inr
  isOpenEmbedding_left : IsOpenEmbedding left
  range_inl : ∀ x, x ∈ range inl ↔ weight x < 1
  range_inr : ∀ x, x ∈ range inr ↔ 0 < weight x
  exists_left : ∀ x, 0 < weight x → weight x < 1 → ∃ d, inl (left d) = x

/-- Two functions that agree near the points with `0 < w < 1` can be glued. -/
theorem exists_glued_cochain (w : C(W, ℝ)) {n : ℕ} (φ₀ φ₁ : (Fin (n + 1) → W) → M)
    (h : ∀ x, 0 < w x → w x < 1 → φ₀ =ᶠ[𝓝 fun _ => x] φ₁) :
    ∃ φ : (Fin (n + 1) → W) → M, (∀ x, w x < 1 → φ =ᶠ[𝓝 fun _ => x] φ₀) ∧
      ∀ x, 0 < w x → φ =ᶠ[𝓝 fun _ => x] φ₁ := by
  classical
  let φ : (Fin (n + 1) → W) → M := fun v => if w (v 0) < 1 / 2 then φ₀ v else φ₁ v
  have hlow (x : W) (hx : w x < 1 / 2) : φ =ᶠ[𝓝 fun _ => x] φ₀ := by
    filter_upwards [eventually_diagonal_forall (n := n + 1)
      (w.continuous.continuousAt.eventually (gt_mem_nhds hx))] with v hv
    exact ite_eq_left (hv 0)
  have hhigh (x : W) (hx : 1 / 2 < w x) : φ =ᶠ[𝓝 fun _ => x] φ₁ := by
    filter_upwards [eventually_diagonal_forall (n := n + 1)
      (w.continuous.continuousAt.eventually (lt_mem_nhds hx))] with v hv
    exact ite_eq_right (hv 0).not_gt
  have hmid (x : W) (h₀ : 0 < w x) (h₁ : w x < 1) :
      φ =ᶠ[𝓝 fun _ => x] φ₀ ∧ φ =ᶠ[𝓝 fun _ => x] φ₁ := by
    have h' := h x h₀ h₁
    have : φ =ᶠ[𝓝 fun _ => x] φ₁ := by
      filter_upwards [h'] with v hv
      by_cases hw : w (v 0) < 1 / 2
      · exact (ite_eq_left hw).trans hv
      · exact ite_eq_right hw
    exact ⟨this.trans h'.symm, this⟩
  refine ⟨φ, fun x hx => ?_, fun x hx => ?_⟩
  · rcases lt_or_ge (w x) (1 / 2) with h' | h'
    · exact hlow x h'
    · exact (hmid x (by linarith) hx).1
  · rcases lt_or_ge (1 / 2) (w x) with h' | h'
    · exact hhigh x h'
    · exact (hmid x hx (by linarith)).2

namespace Splitting

variable [AddCommGroup M] {P Q D : Type*} [TopologicalSpace P] [TopologicalSpace Q]
  [TopologicalSpace D]
  (S : Splitting W P Q D) (R : Type*) [CommRing R] [Module R M] {n : ℕ}

theorem isOpenEmbedding_comp : IsOpenEmbedding (S.inl.comp S.left) :=
  S.isOpenEmbedding_inl.comp S.isOpenEmbedding_left

theorem comp_eq : S.inl ∘ S.left = S.inr ∘ S.right := funext S.comm

theorem weight_inl (p : P) : S.weight (S.inl p) < 1 := (S.range_inl _).1 (mem_range_self p)

theorem weight_inr (q : Q) : 0 < S.weight (S.inr q) := (S.range_inr _).1 (mem_range_self q)

theorem cover (x : W) : x ∈ range S.inl ∨ x ∈ range S.inr := by
  rw [S.range_inl, S.range_inr]
  exact (lt_or_ge (S.weight x) 1).imp_right fun h => zero_lt_one.trans_le h

theorem isCocycle {φ : (Fin (n + 1) → W) → M} (h₀ : IsCocycle (pull S.inl φ))
    (h₁ : IsCocycle (pull S.inr φ)) : IsCocycle φ := fun x => by
  rcases S.cover x with ⟨p, rfl⟩ | ⟨q, rfl⟩
  · exact eventually_coboundary_of_pull S.isOpenEmbedding_inl h₀ p
  · exact eventually_coboundary_of_pull S.isOpenEmbedding_inr h₁ q

/-- **Gluing**: classes of `P` and `Q` that agree on `P ∩ Q` come from a class of `W`. -/
theorem exists_glue (c : Cohomology P M R n) (d : Cohomology Q M R n)
    (h : map R S.left c = map R S.right d) :
    ∃ e : Cohomology W M R n, map R S.inl e = c ∧ map R S.inr e = d := by
  obtain ⟨φ, hφ, rfl⟩ := exists_cls R c
  obtain ⟨χ, hχ, rfl⟩ := exists_cls R d
  rw [map_cls, map_cls, cls_eq_cls_iff] at h
  obtain ⟨η, hη₀, hη⟩ := h
  let η' : (Fin n → W) → M := extendZero (S.inl.comp S.left) η
  have hη' : pull (S.inl.comp S.left) η' = η := pull_extendZero S.isOpenEmbedding_comp.injective η
  let φ₀ : (Fin (n + 1) → W) → M := extendZero S.inl φ
  let φ₁ : (Fin (n + 1) → W) → M := extendZero S.inr χ + coboundary η'
  have h₀ : pull S.inl φ₀ = φ := pull_extendZero S.isOpenEmbedding_inl.injective φ
  have h₁ : pull S.inr φ₁ = χ + coboundary (pull S.inr η') := by
    rw [pull_add, pull_extendZero S.isOpenEmbedding_inr.injective, coboundary_pull]
  obtain ⟨Φ, hΦ₀, hΦ₁⟩ := exists_glued_cochain S.weight φ₀ φ₁ fun x hx₀ hx₁ => by
    obtain ⟨z, rfl⟩ := S.exists_left x hx₀ hx₁
    refine eventuallyEq_of_pull (e := S.inl.comp S.left) S.isOpenEmbedding_comp ?_
    have e₀ : pull (S.inl.comp S.left) φ₀ = pull S.left φ := by
      rw [ContinuousMap.coe_comp, ← pull_pull, h₀]
    have e₁ : pull (S.inl.comp S.left) φ₁ = pull S.right χ + coboundary η := by
      rw [← hη', coboundary_pull, pull_add, ContinuousMap.coe_comp, S.comp_eq, ← pull_pull,
        pull_extendZero S.isOpenEmbedding_inr.injective]
    rw [e₀, e₁]
    filter_upwards [hη z] with v hv
    rw [Pi.add_apply, ← hv, Pi.sub_apply]
    abel
  have hP (p : P) : pull S.inl Φ =ᶠ[𝓝 fun _ => p] φ := by
    have := eventuallyEq_pull S.inl.continuous (hΦ₀ _ (S.weight_inl p))
    rwa [h₀] at this
  have hQ (q : Q) : pull S.inr Φ =ᶠ[𝓝 fun _ => q] χ + coboundary (pull S.inr η') := by
    have := eventuallyEq_pull S.inr.continuous (hΦ₁ _ (S.weight_inr q))
    rwa [h₁] at this
  have hχ' : IsCocycle (χ + coboundary (pull S.inr η')) := fun x => by
    rw [coboundary_add, coboundary_coboundary, add_zero]
    exact hχ x
  have hc : IsCocycle Φ := S.isCocycle (hφ.congr hP) (hχ'.congr hQ)
  refine ⟨cls R Φ hc, ?_, ?_⟩
  · rw [map_cls, cls_eq_cls_iff]
    refine isCoboundary_of_eventuallyEq_zero fun p => ?_
    filter_upwards [hP p] with v hv
    rw [Pi.sub_apply, hv, sub_self]
    rfl
  · rw [map_cls, cls_eq_cls_iff]
    refine ⟨pull S.inr η', fun hn => ?_, fun q => ?_⟩
    · subst hn
      have : η' = 0 := by rw [← extendZero_zero, ← hη₀ rfl]
      rw [this]
      rfl
    · filter_upwards [hQ q] with v hv
      rw [Pi.sub_apply, hv, Pi.add_apply, add_sub_cancel_left]

/-- A class of degree `0` that vanishes on `P` and on `Q` is zero. -/
theorem eq_zero_of_degree_zero (e : Cohomology W M R 0) (h₀ : map R S.inl e = 0)
    (h₁ : map R S.inr e = 0) : e = 0 := by
  obtain ⟨φ, hφ, rfl⟩ := exists_cls R e
  rw [map_cls, cls_eq_zero_iff, isCoboundary_zero_iff] at h₀ h₁
  rw [cls_eq_zero_iff, isCoboundary_zero_iff]
  funext v
  rw [eq_const_of_one v]
  rcases S.cover (v 0) with ⟨p, hp⟩ | ⟨q, hq⟩
  · rw [← hp]
    exact congrFun h₀ fun _ => p
  · rw [← hq]
    exact congrFun h₁ fun _ => q

/-- **Vanishing**: a class of `H̄ⁿ⁺¹(W; M)` that vanishes on `P` and on `Q` is zero if
`H̄ⁿ(Q; M) → H̄ⁿ(P ∩ Q; M)` is surjective. -/
theorem eq_zero (hs : Function.Surjective (map (M := M) (n := n) R S.right))
    (e : Cohomology W M R (n + 1)) (h₀ : map R S.inl e = 0) (h₁ : map R S.inr e = 0) : e = 0 := by
  obtain ⟨φ, hφ, rfl⟩ := exists_cls R e
  rw [map_cls, cls_eq_zero_iff, isCoboundary_succ_iff] at h₀ h₁
  obtain ⟨α, hα⟩ := h₀
  obtain ⟨β, hβ⟩ := h₁
  have hαβ : pull S.left (pull S.inl φ) = pull S.right (pull S.inr φ) := by
    rw [pull_pull, pull_pull, S.comp_eq]
  have hθ : IsCocycle (pull S.left α - pull S.right β) := fun x => by
    filter_upwards [eventuallyEq_pull S.left.continuous (hα (S.left x)),
      eventuallyEq_pull S.right.continuous (hβ (S.right x))] with v h₁ h₂
    rw [coboundary_sub, Pi.sub_apply, coboundary_pull, coboundary_pull, ← h₁, ← h₂, hαβ, sub_self]
  obtain ⟨d, hd⟩ := hs (cls R _ hθ)
  obtain ⟨ζ, hζ, rfl⟩ := exists_cls R d
  rw [map_cls, cls_eq_cls_iff] at hd
  obtain ⟨η, -, hη⟩ := hd
  let η' : (Fin n → W) → M := extendZero (S.inl.comp S.left) η
  have hη' : pull (S.inl.comp S.left) η' = η := pull_extendZero S.isOpenEmbedding_comp.injective η
  let φ₀ : (Fin (n + 1) → W) → M := extendZero S.inl α
  let φ₁ : (Fin (n + 1) → W) → M := extendZero S.inr (β + ζ) - coboundary η'
  have e₀ : pull S.inl φ₀ = α := pull_extendZero S.isOpenEmbedding_inl.injective α
  have e₁ : pull S.inr φ₁ = β + ζ - coboundary (pull S.inr η') := by
    rw [pull_sub, pull_extendZero S.isOpenEmbedding_inr.injective, coboundary_pull]
  obtain ⟨Φ, hΦ₀, hΦ₁⟩ := exists_glued_cochain S.weight φ₀ φ₁ fun x hx₀ hx₁ => by
    obtain ⟨z, rfl⟩ := S.exists_left x hx₀ hx₁
    refine eventuallyEq_of_pull (e := S.inl.comp S.left) S.isOpenEmbedding_comp ?_
    have e₂ : pull (S.inl.comp S.left) φ₀ = pull S.left α := by
      rw [ContinuousMap.coe_comp, ← pull_pull, e₀]
    have e₃ : pull (S.inl.comp S.left) φ₁ = pull S.right (β + ζ) - coboundary η := by
      rw [← hη', coboundary_pull, pull_sub, ContinuousMap.coe_comp, S.comp_eq, ← pull_pull,
        pull_extendZero S.isOpenEmbedding_inr.injective]
    rw [e₂, e₃]
    filter_upwards [hη z] with v hv
    rw [Pi.sub_apply, ← hv, pull_add]
    simp only [Pi.sub_apply, Pi.add_apply]
    abel
  rw [cls_eq_zero_iff, isCoboundary_succ_iff]
  refine ⟨Φ, fun x => ?_⟩
  rcases S.cover x with ⟨p, rfl⟩ | ⟨q, rfl⟩
  · refine eventuallyEq_of_pull S.isOpenEmbedding_inl ?_
    have h := eventuallyEq_pull S.inl.continuous
      (coboundary_eventuallyEq (hΦ₀ _ (S.weight_inl p)))
    rw [← coboundary_pull S.inl φ₀, e₀] at h
    exact (hα p).trans h.symm
  · refine eventuallyEq_of_pull S.isOpenEmbedding_inr ?_
    have h := eventuallyEq_pull S.inr.continuous
      (coboundary_eventuallyEq (hΦ₁ _ (S.weight_inr q)))
    rw [← coboundary_pull S.inr φ₁, e₁, coboundary_sub, coboundary_coboundary, sub_zero,
      coboundary_add] at h
    filter_upwards [hβ q, h, hζ q] with v h₁ h₂ h₃
    rw [h₁, h₂, Pi.add_apply, h₃, add_zero]

end Splitting

end Splitting

section Exhaustion

/-- An increasing sequence of open subspaces `V m` of `W` with union `W`, such that the closure of
`V m` is contained in `V (m + 1)`. -/
structure Exhaustion (W : Type*) [TopologicalSpace W] (V : ℕ → Type*)
    [∀ m, TopologicalSpace (V m)] where
  /-- The inclusion of the `m`-th subspace. -/
  incl : ∀ m, C(V m, W)
  /-- The inclusion of the `m`-th subspace into the next one. -/
  step : ∀ m, C(V m, V (m + 1))
  comm : ∀ m x, incl (m + 1) (step m x) = incl m x
  isOpenEmbedding : ∀ m, IsOpenEmbedding (incl m)
  closure_subset : ∀ m, closure (range (incl m)) ⊆ range (incl (m + 1))
  exists_mem : ∀ x, ∃ m, x ∈ range (incl m)

namespace Exhaustion

variable {V : ℕ → Type*} [∀ m, TopologicalSpace (V m)] (S : Exhaustion W V)

theorem comp_eq (m : ℕ) : S.incl (m + 1) ∘ S.step m = S.incl m := funext (S.comm m)

theorem comp_step (m : ℕ) : (S.incl (m + 1)).comp (S.step m) = S.incl m :=
  ContinuousMap.ext (S.comm m)

theorem injective_step (m : ℕ) : Function.Injective (S.step m) := by
  refine Function.Injective.of_comp (f := S.incl (m + 1)) ?_
  rw [S.comp_eq]
  exact (S.isOpenEmbedding m).injective

theorem range_mono {m m' : ℕ} (h : m ≤ m') : range (S.incl m) ⊆ range (S.incl m') :=
  monotone_nat_of_le_succ (f := fun m => range (S.incl m))
    (fun m => subset_closure.trans (S.closure_subset m)) h

/-- A sequence of functions on `W` such that the `m`-th and the `m + 1`-st function agree near the
points of `V m` can be glued. -/
theorem exists_glued_cochain {n : ℕ} (φ : ℕ → (Fin (n + 1) → W) → M)
    (h : ∀ m (x : V m), φ (m + 1) =ᶠ[𝓝 fun _ => S.incl m x] φ m) :
    ∃ Φ : (Fin (n + 1) → W) → M, ∀ m (x : V m), Φ =ᶠ[𝓝 fun _ => S.incl m x] φ m := by
  classical
  let r (x : W) : ℕ := Nat.find (S.exists_mem x)
  have hr (x : W) : x ∈ range (S.incl (r x)) := Nat.find_spec (S.exists_mem x)
  have hr' {x : W} {m : ℕ} (hx : x ∈ range (S.incl m)) : r x ≤ m := Nat.find_min' _ hx
  have key (x : W) : (fun v : Fin (n + 1) → W => φ (r (v 0) + 1) v) =ᶠ[𝓝 fun _ => x]
      φ (r x) := by
    have h₁ : ∀ᶠ y in 𝓝 x, y ∈ range (S.incl (r x)) :=
      (S.isOpenEmbedding _).isOpen_range.mem_nhds (hr x)
    have h₂ : ∀ᶠ y in 𝓝 x, r x ≤ r y + 1 := by
      rcases Nat.lt_or_ge (r x) 2 with hx | hx
      · exact Eventually.of_forall fun y => by omega
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hx
        have hx' : x ∉ closure (range (S.incl k)) := fun hc => by
          have := hr' (S.closure_subset k hc)
          omega
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx'] with y hy
        by_contra hlt
        exact hy (subset_closure (S.range_mono (by omega) (hr y)))
    obtain ⟨z, hz⟩ := hr x
    have h₃ := h (r x) z
    rw [hz] at h₃
    filter_upwards [eventually_diagonal_forall (n := n + 1) h₁,
      eventually_diagonal_forall (n := n + 1) h₂, h₃] with v hv₁ hv₂ hv₃
    have hle := hr' (hv₁ 0)
    rcases Nat.lt_or_ge (r (v 0)) (r x) with hlt | hge
    · rw [show r (v 0) + 1 = r x by have := hv₂ 0; omega]
    · rw [show r (v 0) = r x by omega, hv₃]
  refine ⟨_, fun m x => (key _).trans ?_⟩
  have hle : r (S.incl m x) ≤ m := hr' (mem_range_self x)
  obtain ⟨z, hz⟩ := hr (S.incl m x)
  have : ∀ m', r (S.incl m x) ≤ m' → φ m' =ᶠ[𝓝 fun _ => S.incl m x] φ (r (S.incl m x)) := by
    intro m' hm'
    induction m', hm' using Nat.le_induction with
    | base => exact EventuallyEq.rfl
    | succ m' hm' ih =>
      obtain ⟨z, hz⟩ := S.range_mono hm' (hr (S.incl m x))
      have h' := h m' z
      rw [hz] at h'
      exact h'.trans ih
  exact (this m hle).symm

variable [AddCommGroup M] (R : Type*) [CommRing R] [Module R M] {n : ℕ}

/-- A cocycle of `V m` whose class is a restriction extends, near the diagonal, to a cocycle of
`V (m + 1)`. -/
theorem exists_cocycle_extension {m : ℕ}
    (hs : Function.Surjective (map (M := M) (n := n) R (S.step m)))
    {φ : (Fin (n + 1) → V m) → M} (hφ : IsCocycle φ) :
    ∃ χ : (Fin (n + 1) → V (m + 1)) → M, IsCocycle χ ∧
      ∀ x, pull (S.step m) χ =ᶠ[𝓝 fun _ => x] φ := by
  obtain ⟨d, hd⟩ := hs (cls R φ hφ)
  obtain ⟨ζ, hζ, rfl⟩ := exists_cls R d
  rw [map_cls, cls_eq_cls_iff] at hd
  obtain ⟨η, -, hη⟩ := hd
  refine ⟨ζ - coboundary (extendZero (S.step m) η), fun x => ?_, fun x => ?_⟩
  · rw [coboundary_sub, coboundary_coboundary, sub_zero]
    exact hζ x
  · rw [pull_sub, ← coboundary_pull, pull_extendZero (S.injective_step m)]
    filter_upwards [hη x] with v hv
    rw [Pi.sub_apply, ← hv, Pi.sub_apply, sub_sub_cancel]

/-- The functions of a compatible sequence on the subspaces `V m` have a common extension. -/
theorem exists_common_extension (φ : ∀ m, (Fin (n + 1) → V m) → M)
    (h : ∀ m x, pull (S.step m) (φ (m + 1)) =ᶠ[𝓝 fun _ => x] φ m) :
    ∃ Φ : (Fin (n + 1) → W) → M, ∀ m x, pull (S.incl m) Φ =ᶠ[𝓝 fun _ => x] φ m := by
  have he (m : ℕ) : pull (S.incl m) (extendZero (S.incl m) (φ m)) = φ m :=
    pull_extendZero (S.isOpenEmbedding m).injective _
  obtain ⟨Φ, hΦ⟩ := S.exists_glued_cochain (fun m => extendZero (S.incl m) (φ m)) fun m x => by
    refine eventuallyEq_of_pull (S.isOpenEmbedding m) ?_
    rw [he, ← S.comp_eq m, ← pull_pull, he]
    exact h m x
  refine ⟨Φ, fun m x => ?_⟩
  have := eventuallyEq_pull (S.incl m).continuous (hΦ m x)
  rwa [he] at this

/-- **Surjectivity for increasing unions**: if the restrictions `H̄ⁿ(V (m + 1)) → H̄ⁿ(V m)` are
surjective, then so is `H̄ⁿ(W) → H̄ⁿ(V 0)`. -/
theorem surjective_map
    (hs : ∀ m, Function.Surjective (map (M := M) (n := n) R (S.step m))) :
    Function.Surjective (map (M := M) (n := n) R (S.incl 0)) := by
  intro c
  obtain ⟨φ, hφ, rfl⟩ := exists_cls R c
  choose e he he' using fun m (φ : {φ : (Fin (n + 1) → V m) → M // IsCocycle φ}) =>
    S.exists_cocycle_extension R (hs m) φ.2
  let φs (m : ℕ) : {φ : (Fin (n + 1) → V m) → M // IsCocycle φ} :=
    Nat.rec ⟨φ, hφ⟩ (fun m φ => ⟨e m φ, he m φ⟩) m
  obtain ⟨Φ, hΦ⟩ := S.exists_common_extension (fun m => (φs m).1) fun m => he' m (φs m)
  have hc : IsCocycle Φ := fun x => by
    obtain ⟨m, z, rfl⟩ := S.exists_mem x
    exact eventually_coboundary_of_pull (S.isOpenEmbedding m) ((φs m).2.congr (hΦ m)) z
  refine ⟨cls R Φ hc, ?_⟩
  rw [map_cls, cls_eq_cls_iff]
  refine isCoboundary_of_eventuallyEq_zero fun p => ?_
  filter_upwards [hΦ 0 p] with v hv
  rw [Pi.sub_apply, hv]
  exact sub_self _

/-- A class of degree `0` that vanishes on every `V m` is zero. -/
theorem eq_zero_of_degree_zero (c : Cohomology W M R 0)
    (h : ∀ m, map R (S.incl m) c = 0) : c = 0 := by
  obtain ⟨φ, hφ, rfl⟩ := exists_cls R c
  rw [cls_eq_zero_iff, isCoboundary_zero_iff]
  funext v
  rw [eq_const_of_one v]
  obtain ⟨m, z, hz⟩ := S.exists_mem (v 0)
  have := h m
  rw [map_cls, cls_eq_zero_iff, isCoboundary_zero_iff] at this
  rw [← hz]
  exact congrFun this fun _ => z

/-- **Vanishing for increasing unions**: a class of `H̄ⁿ⁺¹(W)` that vanishes on every `V m` is zero
if the restrictions `H̄ⁿ(V (m + 1)) → H̄ⁿ(V m)` are surjective. -/
theorem eq_zero (hs : ∀ m, Function.Surjective (map (M := M) (n := n) R (S.step m)))
    (c : Cohomology W M R (n + 1)) (h : ∀ m, map R (S.incl m) c = 0) : c = 0 := by
  obtain ⟨φ, hφ, rfl⟩ := exists_cls R c
  have hb (m : ℕ) : ∃ ψ : (Fin (n + 1) → V m) → M,
      ∀ x, pull (S.incl m) φ =ᶠ[𝓝 fun _ => x] coboundary ψ := by
    have := h m
    rwa [map_cls, cls_eq_zero_iff, isCoboundary_succ_iff] at this
  have hstep (m : ℕ) (ψ : {ψ : (Fin (n + 1) → V m) → M //
      ∀ x, pull (S.incl m) φ =ᶠ[𝓝 fun _ => x] coboundary ψ}) :
      ∃ ψ' : (Fin (n + 1) → V (m + 1)) → M,
        (∀ x, pull (S.incl (m + 1)) φ =ᶠ[𝓝 fun _ => x] coboundary ψ') ∧
        ∀ x, pull (S.step m) ψ' =ᶠ[𝓝 fun _ => x] ψ.1 := by
    obtain ⟨ψ', hψ'⟩ := hb (m + 1)
    have hθ : IsCocycle (ψ.1 - pull (S.step m) ψ') := fun x => by
      filter_upwards [ψ.2 x, eventuallyEq_pull (S.step m).continuous (hψ' (S.step m x))]
        with v h₁ h₂
      rw [coboundary_sub, Pi.sub_apply, coboundary_pull, ← h₁, ← h₂, pull_pull, S.comp_eq, sub_self]
    obtain ⟨χ, hχ, hχ'⟩ := S.exists_cocycle_extension R (hs m) hθ
    refine ⟨ψ' + χ, fun x => ?_, fun x => ?_⟩
    · filter_upwards [hψ' x, hχ x] with v h₁ h₂
      rw [coboundary_add, Pi.add_apply, h₁, h₂, add_zero]
    · filter_upwards [hχ' x] with v hv
      rw [pull_add, Pi.add_apply, hv, Pi.sub_apply, add_sub_cancel]
  choose e he he' using hstep
  obtain ⟨ψ₀, hψ₀⟩ := hb 0
  let ψs (m : ℕ) : {ψ : (Fin (n + 1) → V m) → M //
      ∀ x, pull (S.incl m) φ =ᶠ[𝓝 fun _ => x] coboundary ψ} :=
    Nat.rec ⟨ψ₀, hψ₀⟩ (fun m ψ => ⟨e m ψ, he m ψ⟩) m
  obtain ⟨Ψ, hΨ⟩ := S.exists_common_extension (fun m => (ψs m).1) fun m => he' m (ψs m)
  rw [cls_eq_zero_iff, isCoboundary_succ_iff]
  refine ⟨Ψ, fun x => ?_⟩
  obtain ⟨m, z, rfl⟩ := S.exists_mem x
  refine eventuallyEq_of_pull (S.isOpenEmbedding m) (((ψs m).2 z).trans ?_)
  rw [← coboundary_pull]
  exact (coboundary_eventuallyEq (hΨ m z)).symm

/-- If the restrictions `H̄ⁿ(V (m + 1)) → H̄ⁿ(V m)` are injective, then a class of `W` that vanishes
on `V 0` vanishes on every `V m`. -/
theorem map_eq_zero (hi : ∀ m, Function.Injective (map (M := M) (n := n) R (S.step m)))
    {c : Cohomology W M R n} (h : map R (S.incl 0) c = 0) (m : ℕ) : map R (S.incl m) c = 0 := by
  induction m with
  | zero => exact h
  | succ m ih =>
    refine hi m ?_
    rw [map_zero, map_map, S.comp_step, ih]

/-- **Increasing unions**: if the restrictions `H̄ⁿ(V (m + 1)) → H̄ⁿ(V m)` are bijective, and
surjective in degree `n - 1`, then `H̄ⁿ(W) → H̄ⁿ(V 0)` is bijective. -/
theorem bijective_map (hb : ∀ m, Function.Bijective (map (M := M) (n := n) R (S.step m)))
    (hs : ∀ k, k + 1 = n → ∀ m, Function.Surjective (map (M := M) (n := k) R (S.step m))) :
    Function.Bijective (map (M := M) (n := n) R (S.incl 0)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, S.surjective_map R fun m => (hb m).2⟩
  have h := S.map_eq_zero R (fun m => (hb m).1) hc
  cases n with
  | zero => exact S.eq_zero_of_degree_zero R c h
  | succ n => exact S.eq_zero R (hs n rfl) c h

end Exhaustion

end Exhaustion

end TopComb.AlexanderSpanier
