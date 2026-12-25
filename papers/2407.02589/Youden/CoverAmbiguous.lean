module

public import Youden.Cover
public import TopComb.Combinatorics.SeparatingCapacity

@[expose] public section

/-!
# Ambiguous vectors and extreme vectors of separable dichotomies

Further counts of T. M. Cover, *Geometrical and statistical properties of systems of linear
inequalities with applications in pattern recognition* (1965), for vectors in linear general
position in a space of dimension `d`. The numbers are given by `TopComb.separableCount`.

* `card_linearSeparations`: `n` vectors have `separableCount n d` separable dichotomies; the same
  holds for the dichotomies of points `y i` separated by a surface `{u ∘ φ = 0}` if the vectors
  `φ (y i)` are in linear general position (`card_surfaceSeparations`).
* `card_ambiguous`: for `separableCount n (d - 1)` of the separable dichotomies of `n` vectors a
  further vector is ambiguous: it can be added to either class.
* `sum_card_extreme`: the separable dichotomies of `n + 1` vectors have together
  `2 (n + 1) * separableCount n (d - 1)` extreme vectors. A vector is extreme for a separable
  dichotomy if the dichotomy remains separable when the vector changes sides.
-/

noncomputable section

namespace Youden.Cover

open Finset Module TopComb
open scoped Classical

variable {n d : ℕ}

theorem LinearGeneralPosition.dual {x : Fin n → Pt d} (h : LinearGeneralPosition x) :
    GeneralPosition fun j => Dual.eval ℝ (Pt d) (x j) := by
  intro m e hm
  rw [show finrank ℝ (Dual ℝ (Pt d)) = d by simp [Subspace.dual_finrank_eq]] at hm
  exact (h e hm).map' _ (Module.eval_ker ℝ (Pt d))

theorem LinearGeneralPosition.comp {m : ℕ} {x : Fin n → Pt d} (h : LinearGeneralPosition x)
    (e : Fin m ↪ Fin n) : LinearGeneralPosition (x ∘ e) :=
  fun e' hm => h (e'.trans e) hm

theorem card_strictSeparations_eq_separableCount {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {f : Fin n → Module.Dual ℝ E} (h : GeneralPosition f) :
    (strictSeparations f).card = separableCount n (finrank ℝ E) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : strictSeparations f = {∅} := by
      ext A
      rw [mem_strictSeparations, mem_singleton]
      exact ⟨fun _ => Subsingleton.elim _ _, fun _ => ⟨0, fun i => i.elim0, fun i => i.elim0⟩⟩
    rw [this, card_singleton]
    rfl
  · rw [count_strictSeparations hn h, separableCount_of_pos hn]

/-- **The function-counting theorem** (T. M. Cover 1965): `n` vectors in linear general position in
dimension `d` have `separableCount n d` dichotomies that are separated by a hyperplane through the
origin. -/
theorem card_linearSeparations {x : Fin n → Pt d} (h : LinearGeneralPosition x) :
    (univ.filter (StrictLinearSeparation x)).card = separableCount n d := by
  have hf : GeneralPosition fun j => Dual.eval ℝ (Pt d) (x j) := h.dual
  have := card_strictSeparations_eq_separableCount (E := Dual ℝ (Pt d))
    (f := fun j => Dual.eval ℝ (Pt d) (x j)) @hf
  rw [show finrank ℝ (Dual ℝ (Pt d)) = d by simp [Subspace.dual_finrank_eq]] at this
  rw [← this]
  congr 1

/-- The function-counting theorem for separating surfaces (T. M. Cover 1965): if the images under
`φ : Y → ℝ^d` of `n` points of a set `Y` are in linear general position, `separableCount n d` of the
dichotomies of the points are separated by a surface `{y | u (φ y) = 0}` with `u` linear. -/
theorem card_surfaceSeparations {Y : Type*} (φ : Y → Pt d) {y : Fin n → Y}
    (h : LinearGeneralPosition fun i => φ (y i)) :
    (univ.filter fun A : Finset (Fin n) => ∃ u : Dual ℝ (Pt d),
      (∀ i ∈ A, 0 < u (φ (y i))) ∧ ∀ i ∉ A, u (φ (y i)) < 0).card = separableCount n d :=
  card_linearSeparations h

/-- The dichotomy of `n + 1` vectors obtained from a dichotomy of the first `n` of them by adding
the last one to the negative class (`b = false`) or to the positive class (`b = true`). -/
def extendLast (b : Bool) (A : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  univ.filter fun i => Fin.lastCases (motive := fun _ => Prop) (b = true) (fun j => j ∈ A) i

@[simp] theorem last_mem_extendLast {b : Bool} {A : Finset (Fin n)} :
    Fin.last n ∈ extendLast b A ↔ b = true := by simp [extendLast]

@[simp] theorem castSucc_mem_extendLast {b : Bool} {A : Finset (Fin n)} {j : Fin n} :
    j.castSucc ∈ extendLast b A ↔ j ∈ A := by simp [extendLast]

theorem extendLast_injective (b : Bool) : Function.Injective (extendLast (n := n) b) := by
  intro A B h
  ext j
  rw [← castSucc_mem_extendLast (b := b), h, castSucc_mem_extendLast]

theorem exists_extendLast (B : Finset (Fin (n + 1))) :
    extendLast (decide (Fin.last n ∈ B)) (univ.filter fun j => j.castSucc ∈ B) = B := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

/-- **Ambiguous vectors** (T. M. Cover 1965): let `n + 1` vectors be in linear general position in
dimension `d ≥ 1`. For `separableCount n (d - 1)` dichotomies of the first `n` vectors both
extensions to all vectors are separable. -/
theorem card_ambiguous (hd : 0 < d) {x : Fin (n + 1) → Pt d} (h : LinearGeneralPosition x) :
    (univ.filter fun A : Finset (Fin n) => StrictLinearSeparation x (extendLast true A) ∧
      StrictLinearSeparation x (extendLast false A)).card = separableCount n (d - 1) := by
  let P : Bool → Finset (Finset (Fin n)) := fun b =>
    univ.filter fun A => StrictLinearSeparation x (extendLast b A)
  have hinter : (univ.filter fun A : Finset (Fin n) =>
      StrictLinearSeparation x (extendLast true A) ∧
        StrictLinearSeparation x (extendLast false A)) = P true ∩ P false := by
    ext A
    simp [P]
  -- the number of all separable dichotomies
  have hall : (univ.filter (StrictLinearSeparation x)).card = (P true).card + (P false).card := by
    rw [← card_image_of_injective (P true) (extendLast_injective true),
      ← card_image_of_injective (P false) (extendLast_injective false), ← card_union_of_disjoint]
    · congr 1
      ext B
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_image, P]
      constructor
      · intro hB
        rw [← exists_extendLast B] at hB
        by_cases hl : Fin.last n ∈ B
        · refine Or.inl ⟨univ.filter fun j => j.castSucc ∈ B, ?_, ?_⟩
          · simpa only [hl, decide_true] using hB
          · simpa only [hl, decide_true] using exists_extendLast B
        · refine Or.inr ⟨univ.filter fun j => j.castSucc ∈ B, ?_, ?_⟩
          · simpa only [hl, decide_false] using hB
          · simpa only [hl, decide_false] using exists_extendLast B
      · rintro (⟨A, hA, rfl⟩ | ⟨A, hA, rfl⟩) <;> exact hA
    · refine disjoint_left.2 fun B h1 h2 => ?_
      obtain ⟨A, -, rfl⟩ := mem_image.1 h1
      obtain ⟨A', -, h3⟩ := mem_image.1 h2
      have h4 : Fin.last n ∈ extendLast false A' := h3 ▸ last_mem_extendLast.2 rfl
      simp at h4
  have hunion : (P true ∪ P false).card ≤ separableCount n d := by
    rw [← card_linearSeparations (h.comp Fin.castSuccEmb)]
    refine card_le_card fun A hA => ?_
    have hA : ∃ b, StrictLinearSeparation x (extendLast b A) := by
      rcases mem_union.1 hA with hA | hA
      · exact ⟨true, (mem_filter.1 hA).2⟩
      · exact ⟨false, (mem_filter.1 hA).2⟩
    obtain ⟨b, u, hu1, hu2⟩ := hA
    exact mem_filter.2 ⟨mem_univ _, u, fun j hj => hu1 _ (castSucc_mem_extendLast.2 hj),
      fun j hj => hu2 _ fun h' => hj (castSucc_mem_extendLast.1 h')⟩
  have hint : (P true ∩ P false).card ≤ separableCount n (d - 1) := by
    set f : Fin (n + 1) → Dual ℝ (Dual ℝ (Pt d)) := fun j => Dual.eval ℝ (Pt d) (x j)
    have hf : GeneralPosition f := h.dual
    have hdim : finrank ℝ (Dual ℝ (Pt d)) = d := by simp [Subspace.dual_finrank_eq]
    have hpos : 0 < finrank ℝ (Dual ℝ (Pt d)) := by rw [hdim]; exact hd
    have hk : finrank ℝ (hyperplane f) = d - 1 := by
      have := finrank_hyperplane (hf.last_ne_zero hpos)
      omega
    rw [← hk, ← card_strictSeparations_eq_separableCount (E := hyperplane f)
      (f := Youden.Cover.restrict f) (hf.restrict hpos)]
    refine card_le_card fun A hA => ?_
    obtain ⟨u, hu1, hu2⟩ := (mem_filter.1 (mem_inter.1 hA).1).2
    obtain ⟨v, hv1, hv2⟩ := (mem_filter.1 (mem_inter.1 hA).2).2
    have hu : 0 < u (x (Fin.last n)) := hu1 _ (last_mem_extendLast.2 rfl)
    have hv : v (x (Fin.last n)) < 0 := hv2 _ (by simp)
    rw [mem_strictSeparations]
    refine ⟨⟨(-v (x (Fin.last n))) • u + u (x (Fin.last n)) • v, ?_⟩, fun j hj => ?_,
      fun j hj => ?_⟩
    · change (-v (x (Fin.last n))) * u (x (Fin.last n)) +
        u (x (Fin.last n)) * v (x (Fin.last n)) = 0
      ring
    · change 0 < (-v (x (Fin.last n))) * u (x j.castSucc) + u (x (Fin.last n)) * v (x j.castSucc)
      exact add_pos (mul_pos (neg_pos.2 hv) (hu1 _ (castSucc_mem_extendLast.2 hj)))
        (mul_pos hu (hv1 _ (castSucc_mem_extendLast.2 hj)))
    · change (-v (x (Fin.last n))) * u (x j.castSucc) + u (x (Fin.last n)) * v (x j.castSucc) < 0
      exact add_neg (mul_neg_of_pos_of_neg (neg_pos.2 hv)
          (hu2 _ fun h' => hj (castSucc_mem_extendLast.1 h')))
        (mul_neg_of_pos_of_neg hu (hv2 _ fun h' => hj (castSucc_mem_extendLast.1 h')))
  have htotal := card_union_add_card_inter (P true) (P false)
  rw [← hall, card_linearSeparations h] at htotal
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  rw [separableCount_succ] at htotal
  rw [Nat.add_sub_cancel] at hint ⊢
  rw [hinter]
  omega

/-- The dichotomies of `n + 1` vectors for which the vector `i` is extreme. -/
theorem card_extreme (hd : 0 < d) {x : Fin (n + 1) → Pt d} (h : LinearGeneralPosition x)
    (i : Fin (n + 1)) :
    (univ.filter fun A : Finset (Fin (n + 1)) => StrictLinearSeparation x A ∧
      StrictLinearSeparation x (symmDiff A {i})).card = 2 * separableCount n (d - 1) := by
  -- exchange `i` and the last vector
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap i (Fin.last n)
  have hσ : ∀ A : Finset (Fin (n + 1)), StrictLinearSeparation x (A.map σ.toEmbedding) ↔
      StrictLinearSeparation (x ∘ σ) A := by
    intro A
    refine exists_congr fun u => and_congr ⟨fun H j hj => ?_, fun H j hj => ?_⟩
      ⟨fun H j hj => ?_, fun H j hj => ?_⟩
    · exact H _ (mem_map_of_mem _ hj)
    · obtain ⟨k, hk, rfl⟩ := mem_map.1 hj
      exact H k hk
    · exact H _ fun h' => hj ((mem_map' σ.toEmbedding).1 h')
    · obtain ⟨k, rfl⟩ := σ.surjective j
      exact H k fun h' => hj (mem_map_of_mem _ h')
  have hamb := card_ambiguous hd (h.comp σ.toEmbedding)
  change (univ.filter fun A : Finset (Fin n) => StrictLinearSeparation (x ∘ σ) (extendLast true A) ∧
    StrictLinearSeparation (x ∘ σ) (extendLast false A)).card = _ at hamb
  have hflip : ∀ (b : Bool) (A : Finset (Fin n)),
      symmDiff (extendLast b A) {Fin.last n} = extendLast (!b) A := by
    intro b A
    ext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · cases b <;> simp [mem_symmDiff]
    · simp [mem_symmDiff, Fin.castSucc_ne_last]
  have hmap : ∀ A : Finset (Fin (n + 1)),
      symmDiff (A.map σ.toEmbedding) {i} = (symmDiff A {Fin.last n}).map σ.toEmbedding := by
    intro A
    ext j
    obtain ⟨k, rfl⟩ := σ.surjective j
    have h1 : σ k = i ↔ k = Fin.last n := by
      rw [← σ.injective.eq_iff (a := k), show σ (Fin.last n) = i from Equiv.swap_apply_right _ _]
    have h2 : ∀ B : Finset (Fin (n + 1)), σ k ∈ B.map σ.toEmbedding ↔ k ∈ B := fun B =>
      mem_map' σ.toEmbedding
    simp only [mem_symmDiff, mem_singleton, h1, h2]
  set T := univ.filter fun A : Finset (Fin n) =>
    StrictLinearSeparation (x ∘ σ) (extendLast true A) ∧
      StrictLinearSeparation (x ∘ σ) (extendLast false A) with hT
  have himg : (univ.filter fun A : Finset (Fin (n + 1)) => StrictLinearSeparation x A ∧
      StrictLinearSeparation x (symmDiff A {i})) =
      (T.image fun A => (extendLast true A).map σ.toEmbedding) ∪
        T.image fun A => (extendLast false A).map σ.toEmbedding := by
    ext B
    obtain ⟨C, rfl⟩ : ∃ C : Finset (Fin (n + 1)), C.map σ.toEmbedding = B :=
      ⟨B.map σ.symm.toEmbedding, by
        ext j
        obtain ⟨k, rfl⟩ := σ.surjective j
        rw [show σ k ∈ _ ↔ k ∈ B.map σ.symm.toEmbedding from mem_map' σ.toEmbedding]
        rw [← mem_map' σ.symm.toEmbedding (a := σ k)]
        simp⟩
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_image, map_inj, hmap, hσ, hT]
    constructor
    · rintro ⟨h1, h2⟩
      rw [← exists_extendLast C] at h1 h2
      rw [hflip] at h2
      by_cases hl : Fin.last n ∈ C
      · simp only [hl, decide_true, Bool.not_true] at h1 h2
        exact Or.inl ⟨_, ⟨h1, h2⟩, by simpa only [hl, decide_true] using exists_extendLast C⟩
      · simp only [hl, decide_false, Bool.not_false] at h1 h2
        exact Or.inr ⟨_, ⟨h2, h1⟩, by simpa only [hl, decide_false] using exists_extendLast C⟩
    · rintro (⟨A, ⟨h1, h2⟩, rfl⟩ | ⟨A, ⟨h1, h2⟩, rfl⟩)
      · exact ⟨h1, by rw [hflip]; exact h2⟩
      · exact ⟨h2, by rw [hflip]; exact h1⟩
  have hinj : ∀ b, Function.Injective fun A : Finset (Fin n) =>
      (extendLast b A).map σ.toEmbedding := fun b =>
    (map_injective _).comp (extendLast_injective b)
  rw [himg, card_union_of_disjoint, card_image_of_injective _ (hinj true),
    card_image_of_injective _ (hinj false), hamb, two_mul]
  refine disjoint_left.2 fun B h1 h2 => ?_
  obtain ⟨A, -, rfl⟩ := mem_image.1 h1
  obtain ⟨A', -, h3⟩ := mem_image.1 h2
  have h4 : Fin.last n ∈ extendLast false A' := (map_injective _ h3) ▸ last_mem_extendLast.2 rfl
  simp at h4

/-- **Extreme vectors** (T. M. Cover 1965): the total number of extreme vectors of the separable
dichotomies of `n + 1` vectors in linear general position in dimension `d ≥ 1` is
`2 (n + 1) * separableCount n (d - 1)`. So a random separable dichotomy has on average
`2 (n + 1) * separableCount n (d - 1) / separableCount (n + 1) d` extreme vectors. -/
theorem sum_card_extreme (hd : 0 < d) {x : Fin (n + 1) → Pt d} (h : LinearGeneralPosition x) :
    ∑ A ∈ univ.filter (StrictLinearSeparation x),
      (univ.filter fun i => StrictLinearSeparation x (symmDiff A {i})).card =
        2 * (n + 1) * separableCount n (d - 1) := by
  simp only [card_filter, sum_filter]
  have : ∀ A : Finset (Fin (n + 1)), (if StrictLinearSeparation x A then
      ∑ i : Fin (n + 1), if StrictLinearSeparation x (symmDiff A {i}) then 1 else 0 else 0) =
      ∑ i : Fin (n + 1), if StrictLinearSeparation x A ∧ StrictLinearSeparation x (symmDiff A {i})
        then 1 else 0 := by
    intro A
    by_cases hA : StrictLinearSeparation x A <;> simp [hA]
  rw [sum_congr rfl fun A _ => this A, sum_comm]
  simp only [← card_filter, card_extreme hd h, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring

end Youden.Cover
