module

public import TopComb.Expansion.OverlapChain
public import TopComb.Expansion.Averaging
public import TopComb.Expansion.Simplex
public import TopComb.Simplicial.ChainMapModTwo
public import TopComb.FairDivision.FineTriangulation

/-!
# Barycentric subdivision of chains of point sets

Chains with coefficients `ℤ/2` on the finite subsets of a normed space `E`. The barycentric
subdivision `sdFace s` of a finite set `s` is the cone from the centroid of `s` over the subdivision
of its boundary. It is a chain map (`isChainMapTwo_sdFace`); each set `t` that occurs in it has as
many elements as `s`, lies in the convex hull of `s`, and its elements have mutual distances at most
`(k - 1) / k` times those of `s`, `k = #s` (`sdFace_mesh`).

`exists_fine_chainMap` combines the iterated subdivision with a map `g` on the points: for a map
`e : α → E` on a finite vertex set, `δ > 0` and any `g : E → β` there is a chain map from the
simplices on `α` to those on `β` whose value on a simplex `s` involves only images `g(u)` of sets
`u` of points of the convex hull of `e(s)` with mutual distances at most `δ`.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.Expansion

/-! ### Composition of chain maps, vertex maps and cones -/

section Compose

variable {α β γ : Type*}

/-- The composition of maps from sets to chains. -/
def compChain (c' : Finset β → Finset γ →₀ ZMod 2) (c : Finset α → Finset β →₀ ZMod 2) :
    Finset α → Finset γ →₀ ZMod 2 := fun s => Finsupp.linearCombination (ZMod 2) c' (c s)

theorem evalTwo_linearCombination (φ : Finset γ → ZMod 2) (c' : Finset β → Finset γ →₀ ZMod 2)
    (x : Finset β →₀ ZMod 2) :
    evalTwo φ (Finsupp.linearCombination (ZMod 2) c' x) =
      evalTwo (fun t => evalTwo φ (c' t)) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single s a => simp

theorem IsChainMapTwo.comp [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {c' : Finset β → Finset γ →₀ ZMod 2} {c : Finset α → Finset β →₀ ZMod 2}
    (hc' : IsChainMapTwo c') (hc : IsChainMapTwo c) : IsChainMapTwo (compChain c' c) := by
  intro φ s
  simp only [compChain, evalTwo_linearCombination]
  rw [hc]
  congr 2
  ext t
  rw [cobdTwo_apply, hc']

theorem compChain_empty {c' : Finset β → Finset γ →₀ ZMod 2} {c : Finset α → Finset β →₀ ZMod 2}
    (hc' : c' ∅ = Finsupp.single ∅ 1) (hc : c ∅ = Finsupp.single ∅ 1) :
    compChain c' c ∅ = Finsupp.single ∅ 1 := by
  simp [compChain, hc, hc']

/-- A set that occurs in a composition occurs in `c' u` for some `u` that occurs in `c s`. -/
theorem exists_of_compChain_ne_zero {c' : Finset β → Finset γ →₀ ZMod 2}
    {c : Finset α → Finset β →₀ ZMod 2} {s : Finset α} {t : Finset γ}
    (h : compChain c' c s t ≠ 0) : ∃ u, c s u ≠ 0 ∧ c' u t ≠ 0 := by
  rw [compChain, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply] at h
  obtain ⟨u, hu, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨u, Finsupp.mem_support_iff.1 hu, fun h0 => hne (by simp [h0])⟩

/-- The chain map of a vertex map: `s` goes to `g(s)` if `g` is injective on `s`, and to `0`
otherwise. -/
def vertexChain [DecidableEq β] (g : α → β) (s : Finset α) : Finset β →₀ ZMod 2 :=
  open scoped Classical in if Set.InjOn g s then Finsupp.single (s.image g) 1 else 0

theorem vertexChain_eq_pushFace [LinearOrder β] (g : α → β) :
    vertexChain g = SetChain.pushFace g := by
  ext s
  simp [vertexChain, SetChain.pushFace]

theorem isChainMapTwo_vertexChain [i₁ : DecidableEq α] [i₂ : DecidableEq β] (g : α → β) :
    IsChainMapTwo (vertexChain g) := by
  classical
  let o₁ : LinearOrder α := linearOrderOfSTO WellOrderingRel
  let o₂ : LinearOrder β := linearOrderOfSTO WellOrderingRel
  obtain rfl : i₁ = o₁.toDecidableEq := Subsingleton.elim _ _
  obtain rfl : i₂ = o₂.toDecidableEq := Subsingleton.elim _ _
  intro φ s
  rw [vertexChain_eq_pushFace, ← evalTwo_bd, SetChain.bd_pushFace, SetChain.bdFace_zmodTwo,
    map_sum, map_sum]
  exact Finset.sum_congr rfl fun v _ => by rw [SetChain.pushTwo_single, one_smul]

theorem vertexChain_empty [DecidableEq β] (g : α → β) :
    vertexChain g ∅ = Finsupp.single ∅ 1 := by
  simp [vertexChain]

theorem of_vertexChain_ne_zero [DecidableEq β] {g : α → β} {s : Finset α} {t : Finset β}
    (h : vertexChain g s t ≠ 0) : t = s.image g ∧ #t = #s := by
  unfold vertexChain at h
  split_ifs at h with hg
  · have h1 : s.image g = t := by
      by_contra hne
      exact h (by rw [Finsupp.single_apply, ite_eq_right hne])
    subst h1
    exact ⟨rfl, Finset.card_image_of_injOn hg⟩
  · exact absurd rfl h

variable [DecidableEq α]

/-- The cone from `b` over a chain. -/
def coneChain (b : α) : (Finset α →₀ ZMod 2) →ₗ[ZMod 2] (Finset α →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun t => if b ∈ t then 0 else Finsupp.single (insert b t) 1

/-- `∂(b * x) = x + b * ∂x`, in the dual form. -/
theorem evalTwo_cobdTwo_coneChain (φ : Finset α → ZMod 2) (b : α) (x : Finset α →₀ ZMod 2) :
    evalTwo (cobdTwo φ) (coneChain b x) =
      evalTwo φ x + evalTwo (cobdTwo fun t => evalTwo φ (coneChain b (Finsupp.single t 1))) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; ring
  | single t a =>
    have h := isContraction_coneFaces (S := Set.univ) b t trivial rfl φ
    simp only [sum_coneFaces] at h
    have h2 : ∀ ψ : Finset α → ZMod 2, ∀ t, evalTwo ψ (coneChain b (Finsupp.single t 1)) =
        if b ∈ t then 0 else ψ (insert b t) := fun ψ t => by
      simp only [coneChain, Finsupp.linearCombination_single, one_smul]
      split_ifs <;> simp
    have h3 : Finsupp.single t a = a • Finsupp.single t (1 : ZMod 2) := by simp
    rw [h3, map_smul, map_smul, map_smul, map_smul, h2, ← h, evalTwo_single, evalTwo_single,
      one_mul, one_mul, cobdTwo_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_add]
    simp only [h2]

theorem of_coneChain_ne_zero {b : α} {x : Finset α →₀ ZMod 2} {t : Finset α}
    (h : coneChain b x t ≠ 0) : ∃ u, x u ≠ 0 ∧ b ∉ u ∧ t = insert b u := by
  rw [coneChain, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply] at h
  obtain ⟨u, hu, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨u, Finsupp.mem_support_iff.1 hu, ?_⟩
  by_cases hb : b ∈ u
  · simp [hb] at hne
  · refine ⟨hb, ?_⟩
    by_contra ht
    simp [hb, Ne.symm ht] at hne

end Compose

/-! ### The barycentric subdivision -/

section Subdivision

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- The barycentric subdivision of a finite set of points, as a chain with coefficients `ℤ/2`: the
cone from the centroid over the subdivision of the boundary. -/
def sdFace (s : Finset E) : Finset E →₀ ZMod 2 :=
  if s = ∅ then Finsupp.single ∅ 1
  else coneChain (s.centroid ℝ id) (∑ v ∈ s.attach, sdFace (s.erase v.1))
termination_by #s
decreasing_by exact Finset.card_erase_lt_of_mem v.2

theorem sdFace_empty : sdFace (∅ : Finset E) = Finsupp.single ∅ 1 := by
  rw [sdFace]; simp

theorem sdFace_of_nonempty {s : Finset E} (hs : s.Nonempty) :
    sdFace s = coneChain (s.centroid ℝ id) (∑ v ∈ s, sdFace (s.erase v)) := by
  rw [sdFace, ite_eq_right hs.ne_empty, Finset.sum_attach s fun v => sdFace (s.erase v)]

/-- The barycentric subdivision is a chain map. -/
theorem isChainMapTwo_sdFace : IsChainMapTwo (sdFace (E := E)) := by
  intro φ s
  induction s using Finset.strongInduction generalizing φ with
  | H s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp [sdFace_empty, cobdTwo_apply]
    · rw [sdFace_of_nonempty hs, evalTwo_cobdTwo_coneChain, map_sum, map_sum]
      set ψ : Finset E → ZMod 2 :=
        fun t => evalTwo φ (coneChain (s.centroid ℝ id) (Finsupp.single t 1))
      have h1 : ∑ v ∈ s, evalTwo (cobdTwo ψ) (sdFace (s.erase v)) =
          cobdTwo (cobdTwo fun t => evalTwo ψ (sdFace t)) s := by
        rw [cobdTwo_apply]
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [cobdTwo_apply, ih _ (Finset.erase_ssubset hv)]
      rw [h1, cobdTwo_cobdTwo, Pi.zero_apply, add_zero]

/-- **Mesh of the subdivision.** A set that occurs in the subdivision of `s` has as many elements as
`s` and lies in the convex hull of `s`, and its elements have distance at most `(k - 1) / k * δ` if
`s` has `k` elements with mutual distances at most `δ`. -/
theorem sdFace_mesh {δ : ℝ} (hδ : 0 ≤ δ) (s : Finset E) :
    (∀ x ∈ s, ∀ y ∈ s, dist x y ≤ δ) → ∀ t, sdFace s t ≠ 0 → #t = #s ∧
      (t : Set E) ⊆ convexHull ℝ (s : Set E) ∧
      ∀ x ∈ t, ∀ y ∈ t, dist x y ≤ ((#s : ℝ) - 1) / #s * δ := by
  induction s using Finset.strongInduction with
  | H s ih =>
    intro hs t ht
    rcases s.eq_empty_or_nonempty with rfl | hne
    · rw [sdFace_empty] at ht
      have : ∅ = t := by
        by_contra h
        exact ht (by rw [Finsupp.single_apply, ite_eq_right h])
      subst this
      simp
    · rw [sdFace_of_nonempty hne] at ht
      obtain ⟨u, hu, hbu, rfl⟩ := of_coneChain_ne_zero ht
      rw [Finsupp.finsetSum_apply] at hu
      obtain ⟨v, hv, huv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
      obtain ⟨h1, h2, h3⟩ := ih _ (Finset.erase_ssubset hv)
        (fun x hx y hy => hs x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)) u huv
      have hk : 0 < #s := hne.card_pos
      have hk' : (0 : ℝ) < #s := by exact_mod_cast hk
      have hcard : #(s.erase v) = #s - 1 := Finset.card_erase_of_mem hv
      have hhull : (u : Set E) ⊆ convexHull ℝ (s : Set E) :=
        h2.trans (convexHull_mono (Finset.coe_subset.2 (Finset.erase_subset _ _)))
      have hq : 0 ≤ ((#s : ℝ) - 1) / #s * δ := by
        have : (1 : ℝ) ≤ #s := by exact_mod_cast hk
        have : (0 : ℝ) ≤ #s - 1 := by linarith
        positivity
      have hb : ∀ x ∈ u, dist x (s.centroid ℝ id) ≤ ((#s : ℝ) - 1) / #s * δ := fun x hx =>
        FairDivision.dist_centroid_le hne hs (hhull hx)
      refine ⟨by rw [Finset.card_insert_of_notMem hbu, h1, hcard]; omega, ?_, ?_⟩
      · rw [Finset.coe_insert]
        refine Set.insert_subset ?_ hhull
        exact Finset.centroid_mem_convexHull s hne
      · have huu : ∀ x ∈ u, ∀ y ∈ u, dist x y ≤ ((#s : ℝ) - 1) / #s * δ := fun x hx y hy => by
          refine (h3 x hx y hy).trans (mul_le_mul_of_nonneg_right ?_ hδ)
          have h4 : 0 < #(s.erase v) := h1 ▸ Finset.card_pos.2 ⟨x, hx⟩
          have h5 : (0 : ℝ) < #(s.erase v) := by exact_mod_cast h4
          have h6 : (#(s.erase v) : ℝ) = #s - 1 := by
            rw [hcard, Nat.cast_sub hk, Nat.cast_one]
          rw [div_le_div_iff₀ h5 hk', h6]
          nlinarith
        intro x hx y hy
        rcases Finset.mem_insert.1 hx with rfl | hx <;> rcases Finset.mem_insert.1 hy with rfl | hy
        · rwa [dist_self]
        · rw [dist_comm]; exact hb y hy
        · exact hb x hx
        · exact huu x hx y hy

/-- The iterated barycentric subdivision. -/
def sdIter : ℕ → Finset E → Finset E →₀ ZMod 2
  | 0 => vertexChain id
  | m + 1 => compChain sdFace (sdIter m)

theorem isChainMapTwo_sdIter (m : ℕ) : IsChainMapTwo (sdIter (E := E) m) := by
  induction m with
  | zero => exact isChainMapTwo_vertexChain id
  | succ m ih => exact isChainMapTwo_sdFace.comp ih

theorem sdIter_empty (m : ℕ) : sdIter m (∅ : Finset E) = Finsupp.single ∅ 1 := by
  induction m with
  | zero => exact vertexChain_empty id
  | succ m ih => exact compChain_empty sdFace_empty ih

theorem sdIter_mesh {δ : ℝ} (hδ : 0 ≤ δ) {K : ℕ} (hK : 0 < K) {s : Finset E} (hsK : #s ≤ K)
    (hs : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ δ) (m : ℕ) (t : Finset E) (ht : sdIter m s t ≠ 0) :
    #t = #s ∧ (t : Set E) ⊆ convexHull ℝ (s : Set E) ∧
      ∀ x ∈ t, ∀ y ∈ t, dist x y ≤ (((K : ℝ) - 1) / K) ^ m * δ := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hK1 : (0 : ℝ) ≤ (K - 1) / K := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    exact div_nonneg (by linarith) hK0.le
  induction m generalizing t with
  | zero =>
    obtain ⟨h1, -⟩ := of_vertexChain_ne_zero ht
    rw [Finset.image_id] at h1
    subst h1
    exact ⟨rfl, subset_convexHull ℝ _, by simpa using hs⟩
  | succ m ih =>
    obtain ⟨u, hu, hut⟩ := exists_of_compChain_ne_zero ht
    obtain ⟨h1, h2, h3⟩ := ih u hu
    obtain ⟨h4, h5, h6⟩ := sdFace_mesh (by positivity) u h3 t hut
    refine ⟨h4.trans h1, h5.trans (convexHull_min h2 (convex_convexHull ℝ _)), fun x hx y hy => ?_⟩
    refine (h6 x hx y hy).trans ?_
    rw [pow_succ', mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hu0 : 0 < #u := h4 ▸ Finset.card_pos.2 ⟨x, hx⟩
    have hu1 : (0 : ℝ) < #u := by exact_mod_cast hu0
    have hu2 : (#u : ℝ) ≤ K := by exact_mod_cast h1.trans_le hsK
    rw [div_le_div_iff₀ hu1 hK0]
    nlinarith

omit [DecidableEq E] in
/-- **Fine chain maps.** Let `e : α → E` be a map on a finite vertex set, `δ > 0`, and
`g : E → β` a map. There is a chain map `c` from the sets of vertices to those of `β`, with
coefficients `ℤ/2`, such that every set `t` that occurs in `c s` has as many elements as `s` and is
the image under `g` of a set of points of the convex hull of `e(s)` with mutual distances at most
`δ`. -/
theorem exists_fine_chainMap {α β : Type*} [Finite α] [DecidableEq α] [DecidableEq β] (e : α → E)
    {δ : ℝ} (hδ : 0 < δ) (g : E → β) :
    ∃ c : Finset α → Finset β →₀ ZMod 2, IsChainMapTwo c ∧ c ∅ = Finsupp.single ∅ 1 ∧
      ∀ s t, c s t ≠ 0 → #t = #s ∧ ∃ u : Finset E, (u : Set E) ⊆ convexHull ℝ (e '' s) ∧
        (∀ x ∈ u, ∀ y ∈ u, dist x y ≤ δ) ∧ (t : Set β) = g '' u := by
  classical
  have := Fintype.ofFinite α
  obtain ⟨D, hD⟩ : ∃ D : ℝ, 0 ≤ D ∧ ∀ v w, dist (e v) (e w) ≤ D := by
    refine ⟨∑ p : α × α, dist (e p.1) (e p.2), by positivity, fun v w => ?_⟩
    exact Finset.single_le_sum (f := fun p : α × α => dist (e p.1) (e p.2))
      (fun _ _ => dist_nonneg) (Finset.mem_univ (v, w))
  set K := Fintype.card α + 1 with hK
  have hK0 : (0 : ℝ) < K := by positivity
  have hq0 : (0 : ℝ) ≤ (K - 1) / K := by
    rw [hK]; push_cast; rw [add_sub_cancel_right]; positivity
  have hq1 : ((K : ℝ) - 1) / K < 1 := by rw [div_lt_one hK0]; linarith
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (((K : ℝ) - 1) / K) ^ m * D < δ := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const D
    rw [zero_mul] at h1
    exact (h1.eventually (gt_mem_nhds hδ)).exists
  refine ⟨compChain (vertexChain g) (compChain (sdIter m) (vertexChain e)),
    (isChainMapTwo_vertexChain g).comp
      ((isChainMapTwo_sdIter m).comp (isChainMapTwo_vertexChain e)),
    compChain_empty (vertexChain_empty g) (compChain_empty (sdIter_empty m) (vertexChain_empty e)),
    fun s t ht => ?_⟩
  obtain ⟨u, hu, hut⟩ := exists_of_compChain_ne_zero ht
  obtain ⟨w, hw, hwu⟩ := exists_of_compChain_ne_zero hu
  obtain ⟨rfl, hwc⟩ := of_vertexChain_ne_zero hw
  obtain ⟨rfl, htc⟩ := of_vertexChain_ne_zero hut
  obtain ⟨h1, h2, h3⟩ := sdIter_mesh hD.1 (Nat.succ_pos _)
    (hwc.trans_le ((Finset.card_le_univ s).trans (Nat.le_succ _))) (fun x hx y hy => by
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hy
      exact hD.2 v w) m u hwu
  refine ⟨htc.trans (h1.trans hwc), u, by simpa using h2, fun x hx y hy =>
    (h3 x hx y hy).trans hm.le, by simp⟩

end Subdivision

end TopComb.Expansion
