module

public import ReayThrackles.Reay
public import TopComb.Convex.HyperplaneFace
public import Mathlib.Data.Fintype.Sum

@[expose] public section

/-!
# A colored obstruction to intersecting convex hulls

Theorem 3.2 of arXiv:1608.04279. Distinct points are constructed starting in dimension one
and adding one color class, on both sides of a hyperplane, in each dimension.
-/

noncomputable section

open Finset TopComb

namespace ReayThrackles

variable {d r k : ℕ}

/-- No disjoint rainbow family has all its `k`-fold intersections nonempty. -/
def ColoredBad {ι : Type*} (col : ι → Fin (d + 1)) (p : ι → Fin d → ℝ) (r k : ℕ) : Prop :=
  ∀ X : Fin r → Finset ι,
    (Pairwise fun i j => Disjoint (X i) (X j)) → (∀ i, Set.InjOn col (X i : Set ι)) →
    ¬ ∀ K : Finset (Fin r), #K = k →
      (⋂ i ∈ K, convexHull ℝ (p '' (X i : Set ι))).Nonempty

/-- The finite colored configurations used in the proof of Theorem 3.2. -/
structure ColoredObstruction (ι : Type*) [Fintype ι] (d r k : ℕ) where
  col : ι → Fin (d + 1)
  p : ι → Fin d → ℝ
  card_total : Fintype.card ι = (d + 1) * r - 1
  card_zero : Fintype.card {i // col i = 0} = r - 1
  card_other : ∀ j ≠ 0, Fintype.card {i // col i = j} = r
  injective : Function.Injective p
  bad : ColoredBad col p r k

private theorem card_sum_filter {α β : Type*} [Fintype α] [Fintype β]
    (P : α ⊕ β → Prop) [DecidablePred P] :
    Fintype.card {x // P x} =
      Fintype.card {a // P (Sum.inl a)} + Fintype.card {b // P (Sum.inr b)} := by
  classical
  simpa using Fintype.card_congr (Equiv.subtypeSum (p := P))

private theorem empty_k_intersection_of_disjoint_pair {ι : Type*}
    (p : ι → Fin d → ℝ) (X : Fin r → Finset ι) (hk : 2 ≤ k) (hkr : k ≤ r)
    {i j : Fin r} (hij : i ≠ j)
    (hdisj : Disjoint (convexHull ℝ (p '' (X i : Set ι)))
      (convexHull ℝ (p '' (X j : Set ι)))) :
    ¬ ∀ K : Finset (Fin r), #K = k →
      (⋂ l ∈ K, convexHull ℝ (p '' (X l : Set ι))).Nonempty := by
  classical
  intro h
  obtain ⟨K, hsub, -, hK⟩ := exists_subsuperset_card_eq
    (s := {i, j}) (t := univ) (n := k) (subset_univ _)
    (by simpa [hij] using hk) (by simpa using hkr)
  obtain ⟨x, hx⟩ := h K hK
  exact Set.disjoint_left.mp hdisj
    (Set.mem_iInter₂.mp hx i (hsub (by simp)))
    (Set.mem_iInter₂.mp hx j (hsub (by simp)))

private def linePoint (r : ℕ) : Fin (r - 1) ⊕ Fin r → Fin 1 → ℝ :=
  Sum.elim (fun i _ => ((i.val : ℝ) + 1) / (r + 1))
    (fun j _ => if j.val = 0 then -1 else (j.val : ℝ) + 1)

private theorem linePoint_left_bounds (hr : 2 ≤ r) (i : Fin (r - 1)) :
    0 < linePoint r (Sum.inl i) 0 ∧ linePoint r (Sum.inl i) 0 < 1 := by
  dsimp [linePoint]
  have hden : (0 : ℝ) < r + 1 := by positivity
  constructor
  · positivity
  · apply (div_lt_one hden).2
    have hi : i.val < r := i.isLt.trans_le (Nat.sub_le _ _)
    exact_mod_cast (by omega : i.val + 1 < r + 1)

private theorem linePoint_injective (hr : 2 ≤ r) : Function.Injective (linePoint r) := by
  intro i j hij
  have h := congrFun hij 0
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      apply congrArg Sum.inl
      apply Fin.ext
      dsimp [linePoint] at h
      have hden : (r : ℝ) + 1 ≠ 0 := by positivity
      have hn := (div_left_inj₀ hden).1 h
      exact_mod_cast (show (i.val : ℝ) = j.val by linarith)
    | inr j =>
      exfalso
      have hb := linePoint_left_bounds hr i
      dsimp [linePoint] at hb
      dsimp [linePoint] at h
      split_ifs at h with hj
      · linarith [hb.1]
      · have hj0 : 1 ≤ j.val := by omega
        have hj0' : (1 : ℝ) ≤ j.val := by exact_mod_cast hj0
        linarith [hb.2]
  | inr i =>
    cases j with
    | inl j =>
      exfalso
      have hb := linePoint_left_bounds hr j
      dsimp [linePoint] at hb
      dsimp [linePoint] at h
      split_ifs at h with hi
      · linarith [hb.1]
      · have hi0 : 1 ≤ i.val := by omega
        have hi0' : (1 : ℝ) ≤ i.val := by exact_mod_cast hi0
        linarith [hb.2]
    | inr j =>
      apply congrArg Sum.inr
      apply Fin.ext
      dsimp [linePoint] at h
      split_ifs at h with hi hj
      · omega
      · have hj0 : (0 : ℝ) ≤ j.val := by positivity
        linarith
      · have hi0 : (0 : ℝ) ≤ i.val := by positivity
        linarith
      · exact_mod_cast (show (i.val : ℝ) = j.val by linarith)

private theorem line_bad (hr : 2 ≤ r) (hk : 2 ≤ k) (hkr : k ≤ r) :
    ColoredBad (Sum.elim (fun _ : Fin (r - 1) => (0 : Fin 2))
      (fun _ : Fin r => 1)) (linePoint r) r k := by
  classical
  intro X hX hcol hgood
  let B₀ : Finset (Fin (r - 1) ⊕ Fin r) := univ.map Function.Embedding.inl
  obtain ⟨i, -, hi⟩ := exists_mem_disjoint_of_card_lt X hX univ B₀ (by simp [B₀]; omega)
  obtain ⟨K, hKi, -, hK⟩ := exists_subsuperset_card_eq
    (s := {i}) (t := univ) (n := k) (subset_univ _)
    (by simp; omega) (by simpa using hkr)
  obtain ⟨x, hx⟩ := hgood K hK
  have hxi := Set.mem_iInter₂.mp hx i (hKi (by simp))
  obtain ⟨_, u, hu, _⟩ := convexHull_nonempty_iff.mp ⟨x, hxi⟩
  cases u with
  | inl u => exact disjoint_left.mp hi hu (by simp [B₀])
  | inr u =>
    have hsingle : X i = {Sum.inr u} := by
      apply eq_singleton_iff_unique_mem.mpr
      refine ⟨hu, fun v hv => ?_⟩
      cases v with
      | inl v => exact False.elim (disjoint_left.mp hi hv (by simp [B₀]))
      | inr v => exact hcol i hv hu rfl
    have hHull : convexHull ℝ (linePoint r '' (X i : Set _)) = {linePoint r (Sum.inr u)} := by
      simp [hsingle]
    by_cases hu0 : u.val = 0
    · let B : Finset (Fin (r - 1) ⊕ Fin r) := {Sum.inr ⟨0, by omega⟩}
      obtain ⟨j, -, hj⟩ := exists_mem_disjoint_of_card_lt X hX univ B (by simp [B]; omega)
      have hij : i ≠ j := by
        intro heq
        exact disjoint_left.mp hj (heq ▸ hu) (by simp [B, Fin.ext_iff, hu0])
      apply empty_k_intersection_of_disjoint_pair (linePoint r) X hk hkr hij _ hgood
      rw [hHull]
      apply Set.disjoint_singleton_left.mpr
      intro hmem
      have hnonneg : 0 ≤ linePoint r (Sum.inr u) 0 := by
        apply linearMap_nonneg_of_mem_convexHull (LinearMap.proj 0) _ hmem
        rintro _ ⟨v, hv, rfl⟩
        cases v with
        | inl v => exact (linePoint_left_bounds hr v).1.le
        | inr v =>
          have hv0 : v.val ≠ 0 := by
            intro hv0
            exact disjoint_left.mp hj hv (by simp [B, Fin.ext_iff, hv0])
          change 0 ≤ linePoint r (Sum.inr v) 0
          simp only [linePoint, Sum.elim_inr, hv0, ↓reduceIte]
          positivity
      norm_num [linePoint, hu0] at hnonneg
    · let B : Finset (Fin (r - 1) ⊕ Fin r) :=
        (univ.erase ⟨0, by omega⟩).map Function.Embedding.inr
      obtain ⟨j, -, hj⟩ := exists_mem_disjoint_of_card_lt X hX univ B (by simp [B]; omega)
      have huB : Sum.inr u ∈ B := by simp [B, Fin.ext_iff, hu0]
      have hij : i ≠ j := by
        intro heq
        exact disjoint_left.mp hj (heq ▸ hu) huB
      apply empty_k_intersection_of_disjoint_pair (linePoint r) X hk hkr hij _ hgood
      rw [hHull]
      apply Set.disjoint_singleton_left.mpr
      intro hmem
      have hle : linePoint r (Sum.inr u) 0 ≤ 1 := by
        apply convexHull_min (t := {x : Fin 1 → ℝ | x 0 ≤ 1}) _
          (convex_halfSpace_le (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).isLinear 1)
          hmem
        rintro _ ⟨v, hv, rfl⟩
        cases v with
        | inl v => exact (linePoint_left_bounds hr v).2.le
        | inr v =>
          have hv0 : v.val = 0 := by
            by_contra hv0
            exact disjoint_left.mp hj hv (by simp [B, Fin.ext_iff, hv0])
          simp [linePoint, hv0]
      simp only [linePoint, Sum.elim_inr, hu0, ↓reduceIte] at hle
      have hu1 : (1 : ℝ) ≤ u.val := by exact_mod_cast (by omega : 1 ≤ u.val)
      linarith

private def lineObstruction (hr : 2 ≤ r) (hk : 2 ≤ k) (hkr : k ≤ r) :
    ColoredObstruction (Fin (r - 1) ⊕ Fin r) 1 r k where
  col := Sum.elim (fun _ => 0) (fun _ => 1)
  p := linePoint r
  card_total := by simp; omega
  card_zero := by rw [card_sum_filter]; simp
  card_other j hj := by
    have hj1 : j = 1 := by fin_cases j <;> simp_all
    subst j
    rw [card_sum_filter]
    simp
  injective := linePoint_injective hr
  bad := line_bad hr hk hkr

private def sideHeight (r : ℕ) (j : Fin r) : ℝ :=
  if j.val < (r + 1) / 2 then (j.val : ℝ) + 1 else -((j.val : ℝ) + 1)

private theorem sideHeight_ne_zero (j : Fin r) : sideHeight r j ≠ 0 := by
  unfold sideHeight
  split_ifs <;> have hj : (0 : ℝ) ≤ j.val := by positivity
  all_goals linarith

private theorem sideHeight_injective : Function.Injective (sideHeight r) := by
  intro i j hij
  have hi : (0 : ℝ) ≤ i.val := by positivity
  have hj : (0 : ℝ) ≤ j.val := by positivity
  apply Fin.ext
  unfold sideHeight at hij
  split_ifs at hij <;> exact_mod_cast (show (i.val : ℝ) = j.val by linarith)

private def liftColor {ι : Type*} (col : ι → Fin (d + 1)) : ι ⊕ Fin r → Fin (d + 1 + 1) :=
  Sum.elim (fun i => (col i).castSucc) (fun _ => Fin.last (d + 1))

private def liftPoint {ι : Type*} (p : ι → Fin d → ℝ) : ι ⊕ Fin r → Fin (d + 1) → ℝ :=
  Sum.elim (fun i => Fin.snoc (p i) 0) (fun j => Fin.snoc 0 (sideHeight r j))

private theorem liftPoint_injective {ι : Type*} {p : ι → Fin d → ℝ}
    (hp : Function.Injective p) : Function.Injective (liftPoint (r := r) p) := by
  intro i j hij
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      apply congrArg Sum.inl
      apply hp
      simpa [liftPoint] using congrArg (initLinear d) hij
    | inr j =>
      have h := congrArg (lastLinear d) hij
      have hj := sideHeight_ne_zero j
      simp only [liftPoint, Sum.elim_inl, Sum.elim_inr, lastLinear_snoc] at h
      exact False.elim (hj h.symm)
  | inr i =>
    cases j with
    | inl j =>
      have h := congrArg (lastLinear d) hij
      have hi := sideHeight_ne_zero i
      simp only [liftPoint, Sum.elim_inl, Sum.elim_inr, lastLinear_snoc] at h
      exact False.elim (hi h)
    | inr j =>
      apply congrArg Sum.inr
      apply sideHeight_injective
      simpa [liftPoint] using congrArg (lastLinear d) hij

private theorem lift_hull_projection {ι : Type*} [DecidableEq ι]
    (col : ι → Fin (d + 1)) (p : ι → Fin d → ℝ) (S : Finset (ι ⊕ Fin r))
    (hS : Set.InjOn (liftColor (r := r) col) (S : Set (ι ⊕ Fin r)))
    {x : Fin (d + 1) → ℝ} (hx : x ∈ convexHull ℝ (liftPoint (r := r) p '' (S : Set (ι ⊕ Fin r))))
    (hx0 : lastLinear d x = 0) :
    initLinear d x ∈ convexHull ℝ (p '' (S.toLeft : Set ι)) := by
  classical
  have hsign : ∃ f : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ,
      (f = lastLinear d ∨ f = -lastLinear d) ∧
      ∀ v ∈ S, 0 ≤ f (liftPoint p v) := by
    by_cases hpos : ∀ v ∈ S, 0 ≤ lastLinear d (liftPoint p v)
    · exact ⟨lastLinear d, Or.inl rfl, hpos⟩
    push Not at hpos
    obtain ⟨v, hv, hneg⟩ := hpos
    refine ⟨-lastLinear d, Or.inr rfl, fun u hu => ?_⟩
    cases v with
    | inl v => simp [liftPoint] at hneg
    | inr v =>
      cases u with
      | inl u => simp [liftPoint]
      | inr u =>
        have heq : Sum.inr u = (Sum.inr v : ι ⊕ Fin r) := hS hu hv rfl
        rw [heq]
        simpa using hneg.le
  obtain ⟨f, hf, hnonneg⟩ := hsign
  have hfx : f x = 0 := by rcases hf with rfl | rfl <;> simp [hx0]
  have hface := mem_convexHull_zero_of_nonneg f
    (s := liftPoint (r := r) p '' (S : Set (ι ⊕ Fin r)))
    (fun _ ⟨v, hv, heq⟩ => heq ▸ hnonneg v hv) hx hfx
  have himage : initLinear d x ∈ convexHull ℝ
      (initLinear d '' {y ∈ liftPoint (r := r) p '' (S : Set (ι ⊕ Fin r)) | f y = 0}) := by
    rw [← (initLinear d).image_convexHull]
    exact ⟨x, hface, rfl⟩
  apply convexHull_mono _ himage
  rintro _ ⟨_, ⟨⟨v, hv, rfl⟩, hv0⟩, rfl⟩
  cases v with
  | inl v => exact ⟨v, by simpa using hv, by simp [liftPoint]⟩
  | inr v =>
    exfalso
    apply sideHeight_ne_zero v
    rcases hf with rfl | rfl <;> simpa [liftPoint] using hv0

private theorem lift_common_height_zero {ι : Type*} [DecidableEq ι]
    (p : ι → Fin d → ℝ) (X : Fin r → Finset (ι ⊕ Fin r))
    (hX : Pairwise fun i j => Disjoint (X i) (X j))
    (K : Finset (Fin r)) (hK : (r + 1) / 2 < #K) {x : Fin (d + 1) → ℝ}
    (hx : x ∈ ⋂ i ∈ K, convexHull ℝ (liftPoint (r := r) p '' (X i : Set (ι ⊕ Fin r)))) :
    lastLinear d x = 0 := by
  classical
  let Bpos : Finset (ι ⊕ Fin r) :=
    (univ.filter fun j : Fin r => j.val < (r + 1) / 2).map Function.Embedding.inr
  let Bneg : Finset (ι ⊕ Fin r) :=
    (univ.filter fun j : Fin r => ¬j.val < (r + 1) / 2).map Function.Embedding.inr
  have hposcard : #Bpos ≤ (r + 1) / 2 := by
    simp [Bpos, Fin.card_filter_val_lt]
  have hnegcard : #Bneg ≤ (r + 1) / 2 := by
    have hc := card_filter_add_card_filter_not (s := (univ : Finset (Fin r)))
      (fun j => j.val < (r + 1) / 2)
    simp only [Fin.card_filter_val_lt, card_univ, Fintype.card_fin] at hc
    simp only [Bneg, card_map]
    omega
  obtain ⟨i, hiK, hi⟩ := exists_mem_disjoint_of_card_lt X hX K Bpos (hposcard.trans_lt hK)
  obtain ⟨j, hjK, hj⟩ := exists_mem_disjoint_of_card_lt X hX K Bneg (hnegcard.trans_lt hK)
  apply le_antisymm
  · have hn := linearMap_nonneg_of_mem_convexHull (-lastLinear d)
      (s := liftPoint (r := r) p '' (X i : Set (ι ⊕ Fin r))) ?_ (Set.mem_iInter₂.mp hx i hiK)
    · simpa using hn
    rintro _ ⟨v, hv, rfl⟩
    cases v with
    | inl v => simp [liftPoint]
    | inr v =>
      have hvn : ¬v.val < (r + 1) / 2 := by
        intro hvp
        exact disjoint_left.mp hi hv (by simp [Bpos, hvp])
      simp only [liftPoint, Sum.elim_inr, LinearMap.neg_apply, lastLinear_snoc,
        sideHeight, hvn, ↓reduceIte, neg_neg]
      positivity
  · apply linearMap_nonneg_of_mem_convexHull (lastLinear d)
      (s := liftPoint (r := r) p '' (X j : Set (ι ⊕ Fin r))) ?_ (Set.mem_iInter₂.mp hx j hjK)
    rintro _ ⟨v, hv, rfl⟩
    cases v with
    | inl v => simp [liftPoint]
    | inr v =>
      have hvp : v.val < (r + 1) / 2 := by
        by_contra hvn
        exact disjoint_left.mp hj hv
          (mem_map.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hvn⟩, rfl⟩)
      simp only [liftPoint, Sum.elim_inr, lastLinear_snoc, sideHeight, hvp, ↓reduceIte]
      positivity

private def liftObstruction {ι : Type*} [Fintype ι] (C : ColoredObstruction ι d r k)
    (hr : 2 ≤ r) (hk : (r + 1) / 2 < k) : ColoredObstruction (ι ⊕ Fin r) (d + 1) r k := by
  classical
  refine {
    col := liftColor C.col
    p := liftPoint C.p
    card_total := ?_
    card_zero := ?_
    card_other := ?_
    injective := liftPoint_injective C.injective
    bad := ?_ }
  · simp only [Fintype.card_sum, Fintype.card_fin, C.card_total, Nat.add_mul, one_mul]
    omega
  · rw [card_sum_filter]
    simpa [liftColor] using C.card_zero
  · intro j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · intro _
      rw [card_sum_filter]
      simp [liftColor]
    · intro hj
      have hj0 : j ≠ 0 := by
        intro heq
        apply hj
        simp [heq]
      rw [card_sum_filter]
      simpa [liftColor, Ne.symm (Fin.castSucc_ne_last j)] using C.card_other j hj0
  · intro X hX hcol hgood
    apply C.bad (fun i => (X i).toLeft)
    · intro i j hij
      apply disjoint_left.mpr
      intro v hvi hvj
      exact disjoint_left.mp (hX hij) (mem_toLeft.mp hvi) (mem_toLeft.mp hvj)
    · intro i u hu v hv heq
      have h := hcol i (mem_toLeft.mp hu) (mem_toLeft.mp hv) (congrArg Fin.castSucc heq)
      exact Sum.inl.inj h
    · intro K hK
      obtain ⟨x, hx⟩ := hgood K hK
      have hx0 := lift_common_height_zero C.p X hX K (hK ▸ hk) hx
      refine ⟨initLinear d x, Set.mem_iInter₂.mpr fun i hi => ?_⟩
      exact lift_hull_projection C.col C.p (X i) (hcol i)
        (Set.mem_iInter₂.mp hx i hi) hx0

private theorem exists_coloredObstruction (hd : 1 ≤ d) (hr : 2 ≤ r)
    (hk : (r + 1) / 2 < k) (hkr : k ≤ r) :
    ∃ (ι : Type) (_ : Fintype ι), Nonempty (ColoredObstruction ι d r k) := by
  induction d, hd using Nat.le_induction with
  | base =>
    exact ⟨Fin (r - 1) ⊕ Fin r, inferInstance, ⟨lineObstruction hr (by omega) hkr⟩⟩
  | succ d _ ih =>
    obtain ⟨ι, hι, ⟨C⟩⟩ := ih
    let := hι
    exact ⟨ι ⊕ Fin r, inferInstance, ⟨liftObstruction C hr hk⟩⟩

/-- Theorem 3.2 of arXiv:1608.04279. There are distinct points in `d + 1` colors, with
`r - 1` points of color zero and `r` of each other color, for which every disjoint rainbow
family has an empty `k`-fold intersection. The range is `⌈r / 2⌉ < k ≤ r`. -/
theorem theorem_3_2 (hd : 1 ≤ d) (hr : 2 ≤ r) (hk : (r + 1) / 2 < k) (hkr : k ≤ r) :
    ∃ (col : Fin ((d + 1) * r - 1) → Fin (d + 1))
      (p : Fin ((d + 1) * r - 1) → Fin d → ℝ),
      #{i | col i = 0} = r - 1 ∧ (∀ j ≠ 0, #{i | col i = j} = r) ∧
      Function.Injective p ∧
      ∀ X : Fin r → Finset (Fin ((d + 1) * r - 1)),
        (∀ i j, i ≠ j → Disjoint (X i) (X j)) → (∀ i, Set.InjOn col (X i : Set _)) →
        ∃ K : Finset (Fin r), #K = k ∧
          (⋂ i ∈ K, convexHull ℝ (p '' (X i : Set _))) = ∅ := by
  classical
  obtain ⟨ι, hι, ⟨C⟩⟩ := exists_coloredObstruction hd hr hk hkr
  let := hι
  let e : Fin ((d + 1) * r - 1) ≃ ι := (Fintype.equivFinOfCardEq C.card_total).symm
  let col := C.col ∘ e
  let p := C.p ∘ e
  have hcard (j : Fin (d + 1)) :
      #{i | col i = j} = Fintype.card {u // C.col u = j} := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr (e.subtypeEquiv (fun _ => Iff.rfl))
  refine ⟨col, p, (hcard 0).trans C.card_zero,
    fun j hj => (hcard j).trans (C.card_other j hj), C.injective.comp e.injective, ?_⟩
  intro X hX hcol
  let Y (i : Fin r) : Finset ι := (X i).map e.toEmbedding
  have hY : Pairwise fun i j => Disjoint (Y i) (Y j) := by
    intro i j hij
    exact (Finset.disjoint_map e.toEmbedding).2 (hX i j hij)
  have hYcol (i : Fin r) : Set.InjOn C.col (Y i : Set ι) := by
    rintro u hu v hv huv
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hu
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hv
    exact congrArg e (hcol i ha hb huv)
  have hbad := C.bad Y hY hYcol
  have hex : ∃ K : Finset (Fin r), #K = k ∧
      (⋂ i ∈ K, convexHull ℝ (C.p '' (Y i : Set ι))) = ∅ := by
    simpa only [not_forall, exists_prop, Set.not_nonempty_iff_eq_empty] using hbad
  obtain ⟨K, hK, hempty⟩ := hex
  refine ⟨K, hK, ?_⟩
  simpa [Y, p, Finset.coe_map, Set.image_image, Function.comp_def] using hempty

/-- The case `k = r` of Theorem 3.2 of arXiv:1608.04279, remarked after its proof: with one
point removed from one color class, `r` pairwise disjoint rainbow sets need not have
intersecting convex hulls, so the Bárány–Larman conjecture is tight in this sense. -/
theorem theorem_3_2_tight (hd : 1 ≤ d) (hr : 2 ≤ r) :
    ∃ (col : Fin ((d + 1) * r - 1) → Fin (d + 1))
      (p : Fin ((d + 1) * r - 1) → Fin d → ℝ),
      #{i | col i = 0} = r - 1 ∧ (∀ j ≠ 0, #{i | col i = j} = r) ∧
      Function.Injective p ∧
      ∀ X : Fin r → Finset (Fin ((d + 1) * r - 1)),
        (∀ i j, i ≠ j → Disjoint (X i) (X j)) → (∀ i, Set.InjOn col (X i : Set _)) →
          (⋂ i, convexHull ℝ (p '' (X i : Set _))) = ∅ := by
  obtain ⟨col, p, h0, hj, hp, hX⟩ := theorem_3_2 (k := r) hd hr (by omega) le_rfl
  refine ⟨col, p, h0, hj, hp, fun X hdisj hinj => ?_⟩
  obtain ⟨K, hK, hempty⟩ := hX X hdisj hinj
  have hKu : K = univ := eq_univ_of_card K (by simpa using hK)
  subst hKu
  simpa using hempty

end ReayThrackles
