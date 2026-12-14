module

public import ColorfulWords.Stretched
public import Mathlib.Data.List.ReduceOption

@[expose] public section

/-!
# Weakly `d`-Tverberg complexes (arXiv:2205.04776)

Definitions 7 and 8, Proposition 9, Lemma 13, the direction "⇒" of Theorem 4, and Proposition 18
of F. Frick, R. A. Jeffs, *Colorful Words and $d$-Tverberg Complexes*.

Points of `ℝ^d` are `Fin d → ℝ`, point sets are finite (`Finset (Fin d → ℝ)`), and a set system
on the vertex set `α` is `Δ : Set (Finset α)`.

* `GeneralPosition d P`: every at most `d + 1` points of `P` are affinely independent.
* `PartitionInduced Δ P`: pairwise disjoint parts `P_i ⊆ P` (`i ∈ α`, possibly empty) covering
  `P` whose nerve agrees with `Δ` on nonempty sets.
* `IsTverberg d Δ` (Definition 7) and `IsWeaklyTverberg d Δ` (Definition 8).
* `proposition_9`: the multipartite Kirchberger theorem (from the library).
* `MinimalColorful.injective`: for `d ≥ 1`, such a sequence consists of distinct points.
* `lemma_13`: for a sequence whose minimal Tverberg tuples are exactly the colorful ones, `Δ` is
  partition induced on the sequence if and only if a word of the same length represents `Δ`.
* `theorem_4_forward`: weakly `d`-Tverberg complexes are `d`-colorfully representable, by the
  stretched moment curve of the library.
* `proposition_18`: for cones, `d`-Tverberg and weakly `d`-Tverberg agree.
-/

noncomputable section

open scoped List

namespace ColorfulWords

variable {α : Type*} [DecidableEq α]

/-- General position in `ℝ^d` (§2 of arXiv:2205.04776): for `k ≤ d + 1`, no `k` points of `P`
lie on a common `(k - 2)`-dimensional affine subspace, that is, every at most `d + 1` points of
`P` are affinely independent. -/
def GeneralPosition (d : ℕ) (P : Finset (Fin d → ℝ)) : Prop :=
  ∀ Q ⊆ P, Q.card ≤ d + 1 → AffineIndependent ℝ (fun x : Q => (x : Fin d → ℝ))

/-- `Δ` is partition induced on the finite point set `P` (§2 of arXiv:2205.04776): there is a
partition of `P` into parts `part i` (`i ∈ α`, possibly empty) such that a nonempty `σ` belongs
to `Δ` if and only if the convex hulls of the parts `part i`, `i ∈ σ`, share a point. -/
def PartitionInduced {d : ℕ} (Δ : Set (Finset α)) (P : Finset (Fin d → ℝ)) : Prop :=
  ∃ part : α → Finset (Fin d → ℝ), (∀ i j, i ≠ j → Disjoint (part i) (part j)) ∧
    (∀ i, part i ⊆ P) ∧ (∀ x ∈ P, ∃ i, x ∈ part i) ∧
    ∀ σ : Finset α, σ.Nonempty →
      (σ ∈ Δ ↔ (⋂ i ∈ σ, convexHull ℝ (part i : Set (Fin d → ℝ))).Nonempty)

/-- **Definition 7 of arXiv:2205.04776**: `Δ` is `d`-Tverberg. -/
def IsTverberg (d : ℕ) (Δ : Set (Finset α)) : Prop :=
  ∃ C : ℕ, ∀ P : Finset (Fin d → ℝ), GeneralPosition d P → C ≤ P.card → PartitionInduced Δ P

/-- **Definition 8 of arXiv:2205.04776**: `Δ` is weakly `d`-Tverberg. -/
def IsWeaklyTverberg (d : ℕ) (Δ : Set (Finset α)) : Prop :=
  ∃ C : ℕ, ∀ P : Finset (Fin d → ℝ), GeneralPosition d P → C ≤ P.card →
    ∃ S ⊆ P, PartitionInduced Δ S

omit [DecidableEq α] in
theorem IsTverberg.isWeaklyTverberg {d : ℕ} {Δ : Set (Finset α)} (h : IsTverberg d Δ) :
    IsWeaklyTverberg d Δ := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun P hP hc => ⟨P, subset_rfl, hC P hP hc⟩⟩

/-- Proposition 9 of arXiv:2205.04776 for finite sets (the multipartite Kirchberger theorem of
the library). -/
theorem iInter_convexHull_nonempty_iff_finset {d r : ℕ} (P : Fin r → Finset (Fin d → ℝ))
    (hP : ∀ i j, i ≠ j → Disjoint (P i) (P j)) :
    (⋂ i, convexHull ℝ (P i : Set (Fin d → ℝ))).Nonempty ↔
      ∃ P' : Fin r → Finset (Fin d → ℝ), (∀ i, P' i ⊆ P i) ∧
        (⋂ i, convexHull ℝ (P' i : Set (Fin d → ℝ))).Nonempty ∧
        (Finset.univ.biUnion P').card ≤ (d + 1) * (r - 1) + 1 := by
  constructor
  · intro h
    have hT : TopComb.IsTverbergTuple (id : (Fin d → ℝ) → Fin d → ℝ) P :=
      ⟨hP, by simpa using h⟩
    obtain ⟨P', hsub, ⟨_, hP'⟩, hcard⟩ := TopComb.exists_isTverbergTuple_card_le id hT
    refine ⟨P', hsub, by simpa using hP', ?_⟩
    rw [Module.finrank_fin_fun] at hcard
    calc (Finset.univ.biUnion P').card ≤ ∑ i, (P' i).card := Finset.card_biUnion_le
      _ ≤ (r - 1) * (d + 1) + 1 := hcard
      _ = (d + 1) * (r - 1) + 1 := by ring
  · rintro ⟨P', hsub, h, -⟩
    exact h.mono (Set.iInter_mono fun i => convexHull_mono (Finset.coe_subset.2 (hsub i)))

/-- **Proposition 9 of arXiv:2205.04776** (the multipartite Kirchberger theorem of Pór; see also
Arocha, Bárány, Bracho, Fabila and Montejano): pairwise disjoint sets `P₁, …, P_r ⊆ ℝ^d` have
intersecting convex hulls if and only if there are `P'_i ⊆ P_i` with intersecting convex hulls
and at most `(d + 1)(r - 1) + 1` points in all. -/
theorem proposition_9 {d r : ℕ} (P : Fin r → Set (Fin d → ℝ))
    (hP : ∀ i j, i ≠ j → Disjoint (P i) (P j)) :
    (⋂ i, convexHull ℝ (P i)).Nonempty ↔
      ∃ P' : Fin r → Finset (Fin d → ℝ), (∀ i, (P' i : Set (Fin d → ℝ)) ⊆ P i) ∧
        (⋂ i, convexHull ℝ (P' i : Set (Fin d → ℝ))).Nonempty ∧
        (Finset.univ.biUnion P').card ≤ (d + 1) * (r - 1) + 1 := by
  constructor
  · rintro ⟨x, hx⟩
    rw [Set.mem_iInter] at hx
    have hfin : ∀ i, ∃ t : Finset (Fin d → ℝ), (t : Set (Fin d → ℝ)) ⊆ P i ∧
        x ∈ convexHull ℝ (t : Set (Fin d → ℝ)) := fun i => by
      have := hx i
      rw [convexHull_eq_union_convexHull_finite_subsets] at this
      simpa only [Set.mem_iUnion, exists_prop] using this
    choose T hT hxT using hfin
    have hTd : ∀ i j, i ≠ j → Disjoint (T i) (T j) := fun i j hij => by
      rw [← Finset.disjoint_coe]
      exact (hP i j hij).mono (hT i) (hT j)
    obtain ⟨P', hsub, h, hc⟩ :=
      (iInter_convexHull_nonempty_iff_finset T hTd).1 ⟨x, Set.mem_iInter.2 hxT⟩
    exact ⟨P', fun i => (Finset.coe_subset.2 (hsub i)).trans (hT i), h, hc⟩
  · rintro ⟨P', hsub, h, -⟩
    exact h.mono (Set.iInter_mono fun i => convexHull_mono (hsub i))

section Lemma13

variable {d m : ℕ}

theorem MinimalColorful.comp_cast {E : Type*} [AddCommGroup E] [Module ℝ E] {p : Fin m → E}
    (hp : MinimalColorful d p) {m' : ℕ} (h : m' = m) :
    MinimalColorful d (p ∘ Fin.cast h) := by
  subst h
  exact hp

/-- For `d ≥ 1`, a sequence whose minimal Tverberg tuples are exactly the `d`-colorful ones
consists of distinct points: two equal points `p i = p j` would form a minimal Tverberg pair
`({i}, {j})` with two points, while a `d`-colorful pair has `d + 2` points. -/
theorem MinimalColorful.injective {E : Type*} [AddCommGroup E] [Module ℝ E] {p : Fin m → E}
    (hp : MinimalColorful d p) (hd : 1 ≤ d) : Function.Injective p := by
  intro i j hij
  by_contra hne
  let v : Fin 2 → Fin m := ![i, j]
  have hv : ∀ a b, a ≠ b → v a ≠ v b := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [v, eq_comm]
  have hpv : ∀ a, p (v a) = p i := by
    intro a
    fin_cases a <;> simp [v, hij]
  let S : Fin 2 → Finset (Fin m) := fun a => {v a}
  have hT : TopComb.IsTverbergTuple p S := by
    refine ⟨fun a b hab => Finset.disjoint_singleton.2 (hv a b hab), p i, ?_⟩
    rw [Set.mem_iInter]
    intro a
    simp [S, hpv a, convexHull_singleton]
  have hmin : ∀ S' : Fin 2 → Finset (Fin m), (∀ a, S' a ⊆ S a) → S' ≠ S →
      ¬ TopComb.IsTverbergTuple p S' := by
    rintro S' hsub hS' ⟨-, x, hx⟩
    refine hS' (funext fun a => ?_)
    rcases Finset.subset_singleton_iff.1 (hsub a) with h | h
    · have := Set.mem_iInter.1 hx a
      simp [h] at this
    · exact h
  obtain ⟨e, c, -, hS⟩ := (hp 2 (by norm_num) S).2 ⟨hT, hmin⟩
  have h1 : ∑ a, (S a).card = 2 := by simp [S]
  have h2 : ∑ a, (S a).card = (2 - 1) * (d + 1) + 1 := by
    simp only [hS, Finset.card_map]
    exact TopComb.StretchedTuples.sum_card_filter c
  omega

/-- The nerve of the parts `{p i | W i = a}` is the set system represented by `W`. -/
theorem represents_iff_of_parts {W : List α} {p : Fin W.length → Fin d → ℝ}
    (hp : MinimalColorful d p) (Δ : Set (Finset α)) (part : α → Finset (Fin d → ℝ))
    (hpart : ∀ a, p '' {i | W.get i = a} = (part a : Set (Fin d → ℝ))) :
    Represents d Δ W ↔ ∀ σ : Finset α, σ.Nonempty →
      (σ ∈ Δ ↔ (⋂ i ∈ σ, convexHull ℝ (part i : Set (Fin d → ℝ))).Nonempty) := by
  refine forall₂_congr fun σ hσ => ?_
  rw [hasColorful_iff_iInter_nonempty hp hσ]
  simp only [hpart]

/-- **Lemma 13 of arXiv:2205.04776**: let `d ≥ 1` and let `p₀, …, p_{m-1}` be points of `ℝ^d`
whose minimal Tverberg tuples are exactly the `d`-colorful ones. Then `Δ` is partition induced on
`{p₀, …, p_{m-1}}` if and only if `Δ` is `d`-colorfully represented by a word of length `m`. -/
theorem lemma_13 (hd : 1 ≤ d) {p : Fin m → Fin d → ℝ} (hp : MinimalColorful d p)
    (Δ : Set (Finset α)) :
    PartitionInduced Δ (Finset.univ.image p) ↔
      ∃ W : List α, W.length = m ∧ Represents d Δ W := by
  classical
  have hinj : Function.Injective p := hp.injective hd
  constructor
  · rintro ⟨part, hdisj, hsub, hcov, hnerve⟩
    have hex : ∀ k, ∃ i, p k ∈ part i := fun k => hcov _ (Finset.mem_image_of_mem _ (by simp))
    let lab : Fin m → α := fun k => (hex k).choose
    have hlab : ∀ k, p k ∈ part (lab k) := fun k => (hex k).choose_spec
    have hlab' : ∀ k a, p k ∈ part a → lab k = a := fun k a h => by
      by_contra hne
      exact Finset.disjoint_left.1 (hdisj _ _ hne) (hlab k) h
    let W := List.ofFn lab
    have hW : W.length = m := List.length_ofFn
    refine ⟨W, hW, (represents_iff_of_parts (hp.comp_cast hW) Δ part fun a => ?_).2 hnerve⟩
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Function.comp_apply, Finset.mem_coe]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have : W.get i = lab (Fin.cast hW i) := by simp [W]; rfl
      rw [this] at hi
      exact hi ▸ hlab _
    · intro hx
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (hsub a hx)
      refine ⟨Fin.cast hW.symm k, ?_, rfl⟩
      simp only [List.get_eq_getElem, W, List.getElem_ofFn]
      exact hlab' k a hx
  · rintro ⟨W, hW, hrep⟩
    let p' : Fin W.length → Fin d → ℝ := p ∘ Fin.cast hW
    have hinj' : Function.Injective p' := hinj.comp (Fin.cast_injective hW)
    let part : α → Finset (Fin d → ℝ) := fun a =>
      (Finset.univ.filter fun i : Fin W.length => W.get i = a).image p'
    have hpart : ∀ a, p' '' {i | W.get i = a} = (part a : Set (Fin d → ℝ)) := fun a => by
      simp [part]
    refine ⟨part, fun a b hab => ?_, fun a x hx => ?_, fun x hx => ?_,
      (represents_iff_of_parts (hp.comp_cast hW) Δ part hpart).1 hrep⟩
    · rw [Finset.disjoint_left]
      intro x hx hy
      simp only [part, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      obtain ⟨i, hi, rfl⟩ := hx
      obtain ⟨j, hj, hji⟩ := hy
      rw [hinj' hji] at hj
      exact hab (hi.symm.trans hj)
    · simp only [part, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨i, -, rfl⟩ := hx
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
      refine ⟨W.get (Fin.cast hW.symm k), ?_⟩
      simp only [part, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Fin.cast hW.symm k, rfl, rfl⟩

end Lemma13

section Forward

theorem reduceOption_map_some_sublist {β : Type*} (l : List (Option β)) :
    l.reduceOption.map some <+ l := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases x with
    | none => rw [List.reduceOption_cons_of_none]; exact ih.cons _
    | some a => rw [List.reduceOption_cons_of_some, List.map_cons]; exact ih.cons_cons _

theorem reduceOption_map_some_of_forall {β : Type*} (l : List (Option β))
    (h : ∀ x ∈ l, x ≠ none) : l.reduceOption.map some = l := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases x with
    | none => exact absurd rfl (h none (by simp))
    | some a =>
      rw [List.reduceOption_cons_of_some, List.map_cons,
        ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- Deleting the letters `none` from a word on `Option α` does not change its colorful
subwords on alphabets of letters `some a`. -/
theorem hasColorful_image_some_iff {d : ℕ} {σ : Finset α} {W : List (Option α)} :
    HasColorful d (σ.image some) W ↔ HasColorful d σ W.reduceOption := by
  rw [← hasColorful_map_iff (Option.some_injective α)]
  constructor
  · rintro ⟨V, hV, hc⟩
    have hV' : V.reduceOption.map some = V := reduceOption_map_some_of_forall V fun x hx => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (hc.mem hx)
      simp
    refine ⟨V, ?_, hc⟩
    rw [← hV']
    exact (hV.filterMap id).map some
  · intro h
    exact h.mono (reduceOption_map_some_sublist W)

/-- **Theorem 4 of arXiv:2205.04776, direction "⇒"**: a weakly `d`-Tverberg set system is
`d`-colorfully representable. The proof takes a long stretch of the stretched moment curve of
the library, whose minimal Tverberg tuples are exactly the colorful ones. -/
theorem theorem_4_forward {d : ℕ} (hd : 1 ≤ d) {Δ : Set (Finset α)}
    (h : IsWeaklyTverberg d Δ) : ColorfullyRepresentable d Δ := by
  classical
  obtain ⟨C, hC⟩ := h
  set p := TopComb.stretchedPts d C with hpdef
  have hinj : Function.Injective p := (minimalColorful_stretchedPts d C).injective hd
  set P := Finset.univ.image p with hP
  have hPcard : P.card = C := by rw [hP, Finset.card_image_of_injective _ hinj]; simp
  have hgp : GeneralPosition d P := by
    intro Q hQ hQcard
    set J := Finset.univ.filter fun i => p i ∈ Q with hJ
    have hJQ : J.image p = Q := by
      ext x
      simp only [hJ, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact hi
      · intro hx
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hQ hx)
        exact ⟨i, hx, rfl⟩
    have hJcard : J.card = Q.card := by
      rw [← hJQ, Finset.card_image_of_injective _ hinj]
    have hind := (TopComb.affineIndependent_stretchedPts (N := C) (hJcard ▸ hQcard)
      (J.orderEmbOfFin rfl).toEmbedding).range
    have hrange : Set.range (TopComb.stretchedPts d C ∘ (J.orderEmbOfFin rfl).toEmbedding) =
        (Q : Set (Fin d → ℝ)) := by
      rw [Set.range_comp, RelEmbedding.coe_toEmbedding, Finset.range_orderEmbOfFin, ← hJQ,
        Finset.coe_image]
    rw [hrange] at hind
    exact hind
  obtain ⟨S, hSP, part, hdisj, hsub, hcov, hnerve⟩ := hC P hgp hPcard.ge
  let lab : Fin C → Option α := fun k => if h : ∃ i, p k ∈ part i then some h.choose else none
  have hlab : ∀ k a, lab k = some a ↔ p k ∈ part a := by
    intro k a
    by_cases h : ∃ i, p k ∈ part i
    · simp only [lab, dite_eq_left h, Option.some.injEq]
      constructor
      · rintro rfl
        exact h.choose_spec
      · intro ha
        by_contra hne
        exact Finset.disjoint_left.1 (hdisj _ _ hne) h.choose_spec ha
    · simp only [lab, dite_eq_right h, reduceCtorEq, false_iff]
      exact fun ha => h ⟨a, ha⟩
  let W' := List.ofFn lab
  have hW' : W'.length = C := List.length_ofFn
  refine ⟨W'.reduceOption, fun σ hσ => ?_⟩
  rw [← hasColorful_image_some_iff, hasColorful_iff_iInter_nonempty
    ((minimalColorful_stretchedPts d C).comp_cast hW') (hσ.image some), hnerve σ hσ]
  have hset : (⋂ b ∈ σ.image some,
      convexHull ℝ ((p ∘ Fin.cast hW') '' {i | W'.get i = b})) =
      ⋂ a ∈ σ, convexHull ℝ (part a : Set (Fin d → ℝ)) := by
    have hpart : ∀ a, (p ∘ Fin.cast hW') '' {i | W'.get i = some a} =
        (part a : Set (Fin d → ℝ)) := by
      intro a
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, Function.comp_apply, Finset.mem_coe]
      constructor
      · rintro ⟨i, hi, rfl⟩
        simp only [W', List.get_eq_getElem, List.getElem_ofFn] at hi
        exact (hlab _ a).1 hi
      · intro hx
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (hSP (hsub a hx))
        refine ⟨Fin.cast hW'.symm k, ?_, rfl⟩
        simp only [W', List.get_eq_getElem, List.getElem_ofFn]
        exact (hlab k a).2 hx
    ext x
    simp only [Set.mem_iInter, Finset.mem_image]
    constructor
    · intro h a ha
      have := h (some a) ⟨a, ha, rfl⟩
      rwa [hpart] at this
    · rintro h b ⟨a, ha, rfl⟩
      rw [hpart]
      exact h a ha
  rw [hset]

end Forward

/-- A cone: some vertex `c` lies in `Δ`, and adding `c` to a set of `Δ` stays in `Δ`. For a
finite simplicial complex with at least one vertex this says that all facets contain `c`. -/
def IsCone (Δ : Set (Finset α)) : Prop :=
  ∃ c, {c} ∈ Δ ∧ ∀ σ ∈ Δ, insert c σ ∈ Δ

/-- **Proposition 18 of arXiv:2205.04776**: a cone is `d`-Tverberg if and only if it is weakly
`d`-Tverberg. -/
theorem proposition_18 {d : ℕ} {Δ : Set (Finset α)} (hcone : IsCone Δ) :
    IsTverberg d Δ ↔ IsWeaklyTverberg d Δ := by
  refine ⟨IsTverberg.isWeaklyTverberg, ?_⟩
  obtain ⟨c, hc, hins⟩ := hcone
  rintro ⟨C, hC⟩
  refine ⟨C, fun P hgp hcard => ?_⟩
  obtain ⟨S, hSP, part, hdisj, hsub, hcov, hnerve⟩ := hC P hgp hcard
  let part' : α → Finset (Fin d → ℝ) := fun i => if i = c then part c ∪ (P \ S) else part i
  have hle : ∀ i, part i ⊆ part' i := fun i => by
    by_cases h : i = c
    · subst h; simp [part']
    · simp [part', h]
  have heq : ∀ i, i ≠ c → part' i = part i := fun i h => by simp [part', h]
  have hmono : ∀ σ τ : Finset α, σ ⊆ τ → ∀ q : α → Finset (Fin d → ℝ),
      (⋂ i ∈ τ, convexHull ℝ (q i : Set (Fin d → ℝ))) ⊆
        ⋂ i ∈ σ, convexHull ℝ (q i : Set (Fin d → ℝ)) := by
    intro σ τ hστ q x hx
    simp only [Set.mem_iInter] at hx ⊢
    exact fun i hi => hx i (hστ hi)
  refine ⟨part', fun i j hij => ?_, fun i => ?_, fun x hx => ?_, fun σ hσ => ?_⟩
  · have hS : ∀ k, Disjoint (P \ S) (part k) := fun k =>
      Finset.disjoint_left.2 fun x hx hk => (Finset.mem_sdiff.1 hx).2 (hsub k hk)
    by_cases hi : i = c
    · subst hi
      rw [heq j (Ne.symm hij)]
      simp only [part', ite_eq_left rfl]
      exact Finset.disjoint_union_left.2 ⟨hdisj _ _ hij, hS j⟩
    · by_cases hj : j = c
      · subst hj
        rw [heq i hi]
        simp only [part', ite_eq_left rfl]
        exact Finset.disjoint_union_right.2 ⟨hdisj _ _ hij, (hS i).symm⟩
      · rw [heq i hi, heq j hj]
        exact hdisj _ _ hij
  · by_cases h : i = c
    · subst h
      simp only [part', ite_eq_left rfl]
      exact Finset.union_subset ((hsub i).trans hSP) Finset.sdiff_subset
    · rw [heq i h]
      exact (hsub i).trans hSP
  · by_cases hxS : x ∈ S
    · obtain ⟨i, hi⟩ := hcov x hxS
      exact ⟨i, hle i hi⟩
    · exact ⟨c, by simp [part', hx, hxS]⟩
  · have hsubset : (⋂ i ∈ σ, convexHull ℝ (part i : Set (Fin d → ℝ))) ⊆
        ⋂ i ∈ σ, convexHull ℝ (part' i : Set (Fin d → ℝ)) := by
      intro x hx
      simp only [Set.mem_iInter] at hx ⊢
      exact fun i hi => convexHull_mono (Finset.coe_subset.2 (hle i)) (hx i hi)
    refine ⟨fun h => ((hnerve σ hσ).1 h).mono hsubset, fun h => ?_⟩
    by_contra hnot
    by_cases hcσ : c ∈ σ
    · set τ := σ.erase c with hτ
      rcases τ.eq_empty_or_nonempty with he | hne
      · have : σ = {c} := by
          ext x
          constructor
          · intro hx
            by_contra hxc
            have : x ∈ τ := Finset.mem_erase.2 ⟨by simpa using hxc, hx⟩
            rw [he] at this
            simp at this
          · intro hx
            rw [Finset.mem_singleton.1 hx]
            exact hcσ
        exact hnot (this ▸ hc)
      · have hτΔ : τ ∉ Δ := fun hτ' => hnot (by
          have := hins τ hτ'
          rwa [hτ, Finset.insert_erase hcσ] at this)
        have hτ' : (⋂ i ∈ τ, convexHull ℝ (part' i : Set (Fin d → ℝ))) =
            ⋂ i ∈ τ, convexHull ℝ (part i : Set (Fin d → ℝ)) := by
          ext x
          simp only [Set.mem_iInter]
          refine forall₂_congr fun i hi => ?_
          rw [heq i (Finset.ne_of_mem_erase hi)]
        have := h.mono (hmono τ σ (Finset.erase_subset c σ) part')
        rw [hτ'] at this
        exact hτΔ ((hnerve τ hne).2 this)
    · have hσ' : (⋂ i ∈ σ, convexHull ℝ (part' i : Set (Fin d → ℝ))) =
          ⋂ i ∈ σ, convexHull ℝ (part i : Set (Fin d → ℝ)) := by
        ext x
        simp only [Set.mem_iInter]
        refine forall₂_congr fun i hi => ?_
        rw [heq i (fun h => hcσ (h ▸ hi))]
      rw [hσ'] at h
      exact hnot ((hnerve σ hσ).2 h)

end ColorfulWords
