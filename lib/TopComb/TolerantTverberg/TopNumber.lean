module

public import TopComb.TolerantTverberg.Basic
public import TopComb.Tverberg.Tverberg

/-!
# The number `N_top(r, d, t)`

* `TopComb.TolerantTverberg.Guarantees r d t n`: every continuous map from the simplex with `n`
  vertices to `ℝ^d` has a Tverberg `r`-partition with tolerance `t`.
* `TopComb.TolerantTverberg.topNumber r d t`: the number `N_top(r, d, t)`, the least such `n`.

The least number is an infimum in `ℕ`, which would be `0` for an empty set. So the following facts
belong to the definition:

* `exists_guarantees`: such an `n` exists for all `r`, `d`, `t` (as stated in Section 1);
* `guarantees_topNumber`: the minimum is attained;
* `topNumber_le_iff`: `N_top(r, d, t) ≤ n` holds exactly if `n` vertices suffice;
* `guarantees_card_iff`: the vertex set may be any finite set.

Bounds from Section 1: `mul_le_topNumber`, that is `r (t + 1) ≤ N_top(r, d, t)`, and the block bound
`topNumber_le_block`, that is `N_top(r, d, t) ≤ (t + 1) ((q - 1) (d + 1) + 1)` for every prime power
`q ≥ r`, from the topological Tverberg theorem.
-/

@[expose] public section

open Finset

namespace TopComb.TolerantTverberg

variable {V : Type*} [Fintype V] {r q d s t m n : ℕ}

/-! ### Definitions -/

/-- Every continuous map from the simplex with `n` vertices to `ℝ^d` has a Tverberg `r`-partition
with tolerance `t`. -/
def Guarantees (r d t n : ℕ) : Prop :=
  ∀ f : (Fin n → ℝ) → Fin d → ℝ, ContinuousOn f (simplex (Fin n)) →
    ∃ c : Fin n → Fin r, IsTolerant f c t

/-- The number `N_top(r, d, t)`: the least number of vertices that guarantees a Tverberg
`r`-partition with tolerance `t` for every continuous map to `ℝ^d`. -/
noncomputable def topNumber (r d t : ℕ) : ℕ := sInf {n | Guarantees r d t n}

/-! ### Other vertex sets and monotonicity -/

/-- If `n` vertices suffice, then every set `W` of at least `n` vertices of a simplex has a
partition such that condition (1.1) holds for the faces spanned by the parts, for every continuous
map on the whole simplex. The labels are given on all vertices; those outside of `W` do not
matter. -/
theorem Guarantees.exists_label_of_le_card (h : Guarantees r d t n) (hr : 0 < r) {W : Finset V}
    (hW : n ≤ #W) {f : (V → ℝ) → Fin d → ℝ} (hf : ContinuousOn f (simplex V)) :
    ∃ c : V → Fin r, ∀ Y : Finset V, #Y ≤ t →
      (⋂ i, f '' face {v | v ∈ W ∧ c v = i ∧ v ∉ Y}).Nonempty := by
  classical
  obtain ⟨e₀⟩ : Nonempty (Fin n ↪ W) := Function.Embedding.nonempty_of_card_le (by simpa using hW)
  let e : Fin n ↪ V := e₀.trans (Function.Embedding.subtype _)
  obtain ⟨c, hc⟩ := h _ (ContinuousOn.comp_extend e hf)
  refine ⟨Function.extend e c fun _ => ⟨0, hr⟩, fun Y hY => ?_⟩
  obtain ⟨y, hy⟩ := hc (univ.filter fun i => e i ∈ Y)
    ((card_le_card_of_injOn e (by simp [Set.MapsTo]) e.injective.injOn).trans hY)
  refine ⟨y, Set.mem_iInter.2 fun i => ?_⟩
  have := Set.mem_iInter.1 hy i
  rw [image_comp_extend_face] at this
  refine Set.image_mono (face_mono ?_) this
  rintro _ ⟨v, ⟨hv, hv'⟩, rfl⟩
  exact ⟨(e₀ v).2, by rwa [e.injective.extend_apply], by simpa using hv'⟩

/-- If `n` vertices suffice, then every continuous map on a simplex with at least `n` vertices has a
Tverberg `r`-partition with tolerance `t`. -/
theorem Guarantees.exists_isTolerant (h : Guarantees r d t n) (hr : 0 < r)
    (hn : n ≤ Fintype.card V) {f : (V → ℝ) → Fin d → ℝ} (hf : ContinuousOn f (simplex V)) :
    ∃ c : V → Fin r, IsTolerant f c t := by
  obtain ⟨c, hc⟩ := h.exists_label_of_le_card (W := univ) hr (by simpa using hn) hf
  exact ⟨c, by simpa [IsTolerant] using hc⟩

/-- **More vertices also suffice.** -/
theorem Guarantees.mono (h : Guarantees r d t m) (hr : 0 < r) (hmn : m ≤ n) : Guarantees r d t n :=
  fun _ hf => h.exists_isTolerant hr (by simpa using hmn) hf

/-- If every continuous map on the simplex with vertex set `V` has a Tverberg `r`-partition with
tolerance `t`, the same holds for every vertex set in bijection with `V`. -/
theorem forall_exists_isTolerant_of_equiv {W : Type*} [Fintype W] (e : V ≃ W)
    (h : ∀ f : (V → ℝ) → Fin d → ℝ, ContinuousOn f (simplex V) →
      ∃ c : V → Fin r, IsTolerant f c t)
    (f : (W → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (simplex W)) :
    ∃ c : W → Fin r, IsTolerant f c t := by
  obtain ⟨c, hc⟩ := h _ (ContinuousOn.comp_extend e.toEmbedding hf)
  refine ⟨c ∘ e.symm, IsTolerant.of_comp_extend e.toEmbedding ?_⟩
  simpa [Function.comp_def] using hc

/-- The vertex set may be any set with `n` elements. -/
theorem guarantees_card_iff : Guarantees r d t (Fintype.card V) ↔
    ∀ f : (V → ℝ) → Fin d → ℝ, ContinuousOn f (simplex V) →
      ∃ c : V → Fin r, IsTolerant f c t :=
  ⟨forall_exists_isTolerant_of_equiv (Fintype.equivFin V).symm,
    forall_exists_isTolerant_of_equiv (Fintype.equivFin V)⟩

/-- Fewer deletions are allowed. -/
theorem Guarantees.anti_tolerance (h : Guarantees r d t n) (hst : s ≤ t) : Guarantees r d s n :=
  fun f hf => (h f hf).imp fun _ hc => hc.anti hst

/-- **Fewer parts:** the parts of a `q`-partition can be merged into `r ≤ q` parts. -/
theorem Guarantees.of_le_parts (h : Guarantees q d t n) (hr : 0 < r) (hrq : r ≤ q) :
    Guarantees r d t n := by
  intro f hf
  obtain ⟨c, hc⟩ := h f hf
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  exact ⟨_, hc.merge (π := Function.invFun (Fin.castLE hrq))
    (Function.invFun_surjective (Fin.castLE_injective hrq))⟩

/-- Every `n` that guarantees a partition with tolerance `t` is at least `r (t + 1)`. -/
theorem Guarantees.mul_le (h : Guarantees r d t n) : r * (t + 1) ≤ n := by
  obtain ⟨c, hc⟩ := h (fun _ => 0) continuousOn_const
  simpa using hc.mul_le_card

/-! ### Blocks -/

/-- **The topological Tverberg theorem** for `r ≤ q` parts, where `q` is a prime power: for
`(q - 1) (d + 1) + 1` vertices there is a Tverberg `r`-partition. -/
theorem guarantees_zero_of_isPrimePow (hq : IsPrimePow q) (hr : 0 < r) (hrq : r ≤ q) (d : ℕ) :
    Guarantees r d 0 ((q - 1) * (d + 1) + 1) := by
  classical
  refine Guarantees.of_le_parts (fun f hf => ?_) hr hrq
  obtain ⟨σ, -, hσ, y, hy⟩ := TopComb.topological_tverberg' hq rfl f hf
  have hσ' : ∀ v i j, v ∈ σ i → v ∈ σ j → i = j := fun v i j hi hj => by
    by_contra hij
    exact disjoint_left.1 (hσ i j hij) hi hj
  refine ⟨fun v => if h : ∃ i, v ∈ σ i then h.choose else ⟨0, hr.trans_le hrq⟩, ?_⟩
  rw [isTolerant_zero_iff]
  refine ⟨y, Set.mem_iInter.2 fun i => ?_⟩
  obtain ⟨x, hx, rfl⟩ := hy i
  refine ⟨x, ⟨hx.1, fun v hv => ?_⟩, rfl⟩
  by_contra hxv
  have hvi : v ∈ σ i := hx.2 (by simpa [TopComb.supp] using hxv)
  have h : ∃ i, v ∈ σ i := ⟨i, hvi⟩
  exact hv (by simpa [h] using hσ' v _ i h.choose_spec hvi)

/-- **Blocks:** if `m` vertices suffice without deletions, then `t + 1` disjoint blocks of `m`
vertices suffice for tolerance `t`, since one of the blocks is not touched by the deletion. -/
theorem Guarantees.mul_of_zero (h : Guarantees r d 0 m) (t : ℕ) :
    Guarantees r d t ((t + 1) * m) := by
  classical
  suffices ∀ f : (Fin (t + 1) × Fin m → ℝ) → Fin d → ℝ, ContinuousOn f (simplex _) →
      ∃ c : Fin (t + 1) × Fin m → Fin r, IsTolerant f c t by
    simpa using guarantees_card_iff.2 this
  intro f hf
  let e : Fin (t + 1) → Fin m ↪ Fin (t + 1) × Fin m := fun b => ⟨fun v => (b, v), fun _ _ h => by
    simpa using h⟩
  choose c hc using fun b => h _ (ContinuousOn.comp_extend (e b) hf)
  refine ⟨fun x => c x.1 x.2, fun Y hY => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b, b ∉ Y.image Prod.fst := by
    by_contra! hcon
    have := card_le_card (show (univ : Finset (Fin (t + 1))) ⊆ Y.image Prod.fst from
      fun b _ => hcon b)
    have := card_image_le (s := Y) (f := Prod.fst)
    simp at *
    omega
  obtain ⟨y, hy⟩ := isTolerant_zero_iff.1 (hc b)
  refine ⟨y, Set.mem_iInter.2 fun i => ?_⟩
  have := Set.mem_iInter.1 hy i
  rw [image_comp_extend_face] at this
  refine Set.image_mono (face_mono ?_) this
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨hv, fun hY => hb (mem_image_of_mem Prod.fst hY)⟩

/-- There is a prime power `q ≥ r`. -/
theorem exists_isPrimePow_ge (r : ℕ) : ∃ q, IsPrimePow q ∧ r ≤ q := by
  obtain ⟨p, hrp, hp⟩ := Nat.exists_infinite_primes r
  exact ⟨p, hp.isPrimePow, hrp⟩

/-- **`N_top(r, d, t)` is finite:** for all `r`, `d`, `t` some number of vertices suffices. -/
theorem exists_guarantees (r d t : ℕ) : ∃ n, Guarantees r d t n := by
  rcases r.eq_zero_or_pos with rfl | hr
  · exact ⟨0, fun f _ => ⟨Fin.elim0, fun Y _ => by simp⟩⟩
  · obtain ⟨q, hq, hrq⟩ := exists_isPrimePow_ge r
    exact ⟨_, (guarantees_zero_of_isPrimePow hq hr hrq d).mul_of_zero t⟩

/-! ### The number `N_top` -/

/-- **The minimum is attained:** `N_top(r, d, t)` vertices suffice. -/
theorem guarantees_topNumber (r d t : ℕ) : Guarantees r d t (topNumber r d t) :=
  Nat.sInf_mem (s := {n | Guarantees r d t n}) (exists_guarantees r d t)

theorem Guarantees.topNumber_le (h : Guarantees r d t n) : topNumber r d t ≤ n := Nat.sInf_le h

/-- `n` vertices suffice exactly if `n` is at least `N_top(r, d, t)`. -/
theorem topNumber_le_iff (hr : 0 < r) : topNumber r d t ≤ n ↔ Guarantees r d t n :=
  ⟨(guarantees_topNumber r d t).mono hr, fun h => h.topNumber_le⟩

/-- Fewer than `N_top(r, d, t)` vertices do not suffice. -/
theorem lt_topNumber_iff (hr : 0 < r) : n < topNumber r d t ↔
    ∃ f : (Fin n → ℝ) → Fin d → ℝ, ContinuousOn f (simplex (Fin n)) ∧
      ∀ c : Fin n → Fin r, ¬ IsTolerant f c t := by
  rw [← not_le, topNumber_le_iff hr]
  simp [Guarantees]

/-- **`r (t + 1) ≤ N_top(r, d, t)`**, since every part needs at least `t + 1` vertices. -/
theorem mul_le_topNumber (r d t : ℕ) : r * (t + 1) ≤ topNumber r d t :=
  (guarantees_topNumber r d t).mul_le

/-- `N_top` is monotone in the tolerance. -/
theorem topNumber_mono_tolerance (r d : ℕ) : Monotone (topNumber r d) :=
  fun _ t hst => ((guarantees_topNumber r d t).anti_tolerance hst).topNumber_le

/-- `N_top` is monotone in the number of parts. -/
theorem topNumber_mono_parts (d t : ℕ) : Monotone fun r => topNumber r d t := by
  intro r q hrq
  rcases r.eq_zero_or_pos with rfl | hr
  · have : Guarantees 0 d t 0 := fun f _ => ⟨Fin.elim0, fun Y _ => by simp⟩
    exact this.topNumber_le.trans (Nat.zero_le _)
  · exact ((guarantees_topNumber q d t).of_le_parts hr hrq).topNumber_le

/-- **The block bound** for `r ≤ q`, where `q` is a prime power:
`N_top(r, d, t) ≤ (t + 1) ((q - 1) (d + 1) + 1)`. -/
theorem topNumber_le_block (hq : IsPrimePow q) (hrq : r ≤ q) (d t : ℕ) :
    topNumber r d t ≤ (t + 1) * ((q - 1) * (d + 1) + 1) :=
  (topNumber_mono_parts d t hrq).trans
    ((guarantees_zero_of_isPrimePow hq hq.pos le_rfl d).mul_of_zero t).topNumber_le

/-- **The topological Tverberg theorem** as a bound for `N_top(r, d, 0)`, for `r ≤ q`, where `q` is
a prime power. -/
theorem topNumber_zero_le (hq : IsPrimePow q) (hrq : r ≤ q) (d : ℕ) :
    topNumber r d 0 ≤ (q - 1) * (d + 1) + 1 := by
  simpa using topNumber_le_block hq hrq d 0

end TopComb.TolerantTverberg
