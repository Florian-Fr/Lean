module

public import BeyondPrimePowers.Birch.SixVertices

@[expose] public section

/-!
# Normalizing the labels around a largest triangle packing
-/

namespace BeyondPrimePowers.Birch

open Finset

variable {V : Type*} [DecidableEq V] [Fintype V] (g : EdgeLabel V)

/-- The vertices outside the given packing. -/
def unused (P : Finset (Finset V)) : Finset V := univ \ covered P

@[simp]
theorem mem_unused {P : Finset (Finset V)} {v : V} : v ∈ unused P ↔ v ∉ covered P := by
  simp [unused]

theorem IsPacking.card_le_of_local {r : ℕ} {good : Finset V → Prop}
    {P R Q : Finset (Finset V)} (hP : IsPacking r good P) (hR : R ⊆ P)
    (hQ : IsPacking r good Q) (hr : 0 < r)
    (hmax : ∀ L, IsPacking r good L → L.card ≤ P.card)
    (hloc : covered Q ⊆ covered R ∪ unused P) : Q.card ≤ R.card := by
  apply hP.card_le_of_replacement hR hQ hr hmax
  have hd := hP.covered_disjoint (show P \ R ⊆ P from sdiff_subset) hR sdiff_disjoint
  rw [Finset.disjoint_left]
  intro v hv hq
  rcases mem_union.mp (hloc hq) with h | h
  · exact Finset.disjoint_left.mp hd hv h
  · exact mem_unused.mp h (covered_mono (show P \ R ⊆ P from sdiff_subset) hv)

/-- A largest packing has no odd triple on its unused vertices. -/
theorem EdgeLabel.triple_unused_eq_zero {P : Finset (Finset V)}
    (hP : IsPacking 3 g.IsOddTriple P) (hmax : ∀ Q, IsPacking 3 g.IsOddTriple Q → Q.card ≤ P.card)
    {i j k : V} (hi : i ∈ unused P) (hj : j ∈ unused P) (hk : k ∈ unused P) :
    g.triple i j k = 0 := by
  apply bit_eq_zero_of_ne_one
  intro hone
  have ho : g.IsOddTriple {i, j, k} := ⟨i, j, k, rfl, hone⟩
  have h := hP.card_le_of_local (R := ∅) (Q := {{i, j, k}}) (empty_subset _)
    (isPacking_singleton (g.card_of_oddTriple ho) ho) (by decide) hmax (by
      intro a ha
      obtain ⟨e, he, ha⟩ := mem_covered.mp ha
      rw [mem_singleton.mp he] at ha
      apply mem_union_right
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> assumption)
  simp at h

/-- Normalize so the unused vertices are independent and every vertex has at most one of the
three chosen spare neighbors. -/
theorem EdgeLabel.exists_sparse_switch {P : Finset (Finset V)} {S : Finset V} (hSc : S.card = 3)
    (hSU : S ⊆ unused P) (hP : IsPacking 3 g.IsOddTriple P)
    (hmax : ∀ Q, IsPacking 3 g.IsOddTriple Q → Q.card ≤ P.card) :
    ∃ b : V → ZMod 2,
      (∀ i ∈ unused P, ∀ j ∈ unused P, (g.switch b).label i j = 0) ∧
      (∀ i j k, j ∈ S → k ∈ S → (g.switch b).Adj i j → (g.switch b).Adj i k → j = k) := by
  classical
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < S.card by omega)
  let a (i : V) := g.label v i
  let G := g.switch a
  have hU (i) (hi : i ∈ unused P) (j) (hj : j ∈ unused P) : G.label i j = 0 := by
    have ht := g.triple_unused_eq_zero hP hmax (hSU hv) hi hj
    change g.label i j + g.label v i + g.label v j = 0
    unfold EdgeLabel.triple at ht
    rw [g.symm j v] at ht
    simpa only [add_comm, add_left_comm, add_assoc] using ht
  let neighbours (i : V) := S.filter (G.Adj i)
  let c (i : V) : ZMod 2 := if i ∈ unused P ∨ (neighbours i).card ≤ 1 then 0 else 1
  have hc (u) (hu : u ∈ unused P) : c u = 0 := ite_eq_left (Or.inl hu)
  let b (i : V) := a i + c i
  have hG (i j) : (g.switch b).label i j = G.label i j + c i + c j := by
    change g.label i j + (a i + c i) + (a j + c j) =
      (g.label i j + a i + a j) + c i + c j
    ac_rfl
  refine ⟨b, ?_, ?_⟩
  · intro i hi j hj
    rw [hG, hU i hi j hj, hc i hi, hc j hj, add_zero, add_zero]
  · intro i j k hj hk h₁ h₂
    change (g.switch b).label i j = 1 at h₁
    change (g.switch b).label i k = 1 at h₂
    rw [hG, hc j (hSU hj), add_zero] at h₁
    rw [hG, hc k (hSU hk), add_zero] at h₂
    by_cases hi : i ∈ unused P
    · rw [hU i hi j (hSU hj), hc i hi] at h₁
      exact (zero_ne_one ((zero_add _).symm.trans h₁)).elim
    by_cases hle : (neighbours i).card ≤ 1
    · simp only [c, ite_eq_left (Or.inr hle), add_zero] at h₁ h₂
      exact card_le_one.mp hle j (mem_filter.mpr ⟨hj, h₁⟩) k (mem_filter.mpr ⟨hk, h₂⟩)
    · let nonNbr := S.filter (fun a => ¬G.Adj i a)
      have hn : nonNbr.card + (neighbours i).card = S.card := by
        rw [add_comm]
        exact card_filter_add_card_filter_not (s := S) (G.Adj i)
      have hcard : nonNbr.card ≤ 1 := by omega
      simp only [c, ite_eq_right (not_or.mpr ⟨hi, hle⟩)] at h₁ h₂
      have hzero {z : ZMod 2} (hz : z + 1 = 1) : z = 0 := add_right_cancel (hz.trans (zero_add _).symm)
      exact card_le_one.mp hcard j (mem_filter.mpr ⟨hj, fun h => zero_ne_one ((hzero h₁).symm.trans h)⟩)
        k (mem_filter.mpr ⟨hk, fun h => zero_ne_one ((hzero h₂).symm.trans h)⟩)


/-- The edge, tip, and spare vertices selected within and alongside one packed triangle. -/
structure TriangleChoice (g : EdgeLabel V) (T S : Finset V) where
  first : V
  second : V
  tip : V
  exception : V
  triple_eq : T = {first, second, tip}
  adj : g.Adj first second
  tip_zero : ∀ v ∈ S, g.label tip v = 0
  off_exception : ∀ u ∈ T, ∀ v ∈ S, v ≠ exception → g.label u v = 0
  tip_balance : g.label tip first = g.label tip second
  isolated_if_adj : g.Adj tip first → ∀ u ∈ T, ∀ v ∈ S, g.label u v = 0

omit [Fintype V] in
private theorem three_enum {T : Finset V} (hT : T.card = 3) :
    ∃ t : Fin 3 → V, Function.Injective t ∧ (univ.image t : Finset V) = T := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hT
  refine ⟨![a,b,c], ?_, ?_⟩
  · intro i j he
    fin_cases i <;> fin_cases j <;> simp_all
  · ext x
    simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i <;> simp_all
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩

omit [Fintype V] in
private theorem enum_cyclic {T : Finset V} {t : Fin 3 → V}
    (ht : univ.image t = T) (i : Fin 3) :
    T = {t (i + 1), t (i + 2), t i} := by
  have hu : (univ : Finset (Fin 3)) = {0,1,2} := by decide
  rw [← ht, hu]
  simp only [image_insert, image_singleton]
  fin_cases i
  · change ({t 0, t 1, t 2} : Finset V) = {t 1, t 2, t 0}
    ext v
    simp [or_comm, or_left_comm]
  · change ({t 0, t 1, t 2} : Finset V) = {t 2, t 0, t 1}
    ext v
    simp [or_comm, or_assoc]
  · rfl

omit [Fintype V] in
private theorem odd_of_enum {T : Finset V} {t : Fin 3 → V}
    (hT : univ.image t = T) (ho : g.IsOddTriple T) : g.triple (t 0) (t 1) (t 2) = 1 := by
  obtain ⟨a, b, c, hT', hodd⟩ := ho
  have hfind (x) (hx : x ∈ T) : ∃ i : Fin 3, x = t i := by
    rw [← hT] at hx
    obtain ⟨i, -, h⟩ := mem_image.mp hx
    exact ⟨i, h.symm⟩
  obtain ⟨i, rfl⟩ := hfind a (hT'.symm ▸ (by simp : a ∈ ({a,b,c} : Finset V)))
  obtain ⟨j, rfl⟩ := hfind b (hT'.symm ▸ (by simp : b ∈ ({t i,b,c} : Finset V)))
  obtain ⟨k, rfl⟩ := hfind c (hT'.symm ▸ (by simp : c ∈ ({t i,t j,c} : Finset V)))
  have hn : ¬(t i = t j ∨ t j = t k ∨ t i = t k) := fun h =>
    zero_ne_one ((g.triple_eq_zero_of_eq h).symm.trans hodd)
  have hi : i ≠ j := fun h => hn (Or.inl (congrArg t h))
  have hj : j ≠ k := fun h => hn (Or.inr (Or.inl (congrArg t h)))
  have hk : i ≠ k := fun h => hn (Or.inr (Or.inr (congrArg t h)))
  have hperm : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
      (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 2 ∧ k = 1) ∨
      (i = 1 ∧ j = 0 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨
      (i = 2 ∧ j = 0 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 0) := by decide
  rcases hperm i j k hi hj hk with h | h | h | h | h | h <;>
    obtain ⟨rfl,rfl,rfl⟩ := h <;>
    grind only [g.triple_rotate, g.triple_swap]

private theorem no_exchange {P : Finset (Finset V)} {T S : Finset V} (hT : T ∈ P)
    (hSU : S ⊆ unused P) (hP : IsPacking 3 g.IsOddTriple P)
    (hmax : ∀ Q, IsPacking 3 g.IsOddTriple Q → Q.card ≤ P.card)
    {t s : Fin 3 → V} (ht : Function.Injective t) (hs : Function.Injective s)
    (htT : univ.image t = T) (hsS : univ.image s = S) (i j : Fin 3) :
    ¬(g.triple (t (i + 1)) (t (i + 2)) (s j) = 1 ∧
        g.triple (t i) (s (j + 1)) (s (j + 2)) = 1) := by
  rintro ⟨h₁,h₂⟩
  let A : Finset V := {t (i+1), t (i+2), s j}
  let B : Finset V := {t i, s (j+1), s (j+2)}
  have hA : g.IsOddTriple A := ⟨_, _, _, rfl, h₁⟩
  have hB : g.IsOddTriple B := ⟨_, _, _, rfl, h₂⟩
  have htMem (k) : t k ∈ T := htT ▸ mem_image_of_mem t (mem_univ k)
  have hsMem (k) : s k ∈ S := hsS ▸ mem_image_of_mem s (mem_univ k)
  have htCovered (k) : t k ∈ covered P := mem_covered.mpr ⟨T, hT, htMem k⟩
  have hts (k l) : t k ≠ s l := fun he => mem_unused.mp (hSU (hsMem l)) (he ▸ htCovered k)
  have h₀₁ (k : Fin 3) : k + 1 ≠ k := (by decide : ∀ k : Fin 3, k + 1 ≠ k) k
  have h₀₂ (k : Fin 3) : k + 2 ≠ k := (by decide : ∀ k : Fin 3, k + 2 ≠ k) k
  have hd : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hv hw
    simp only [A, B, mem_insert, mem_singleton] at hv hw
    rcases hv with rfl | rfl | rfl <;> rcases hw with h | h | h
    · exact h₀₁ i (ht h)
    · exact hts _ _ h
    · exact hts _ _ h
    · exact h₀₂ i (ht h)
    · exact hts _ _ h
    · exact hts _ _ h
    · exact hts _ _ h.symm
    · exact h₀₁ j (hs h.symm)
    · exact h₀₂ j (hs h.symm)
  have hQ : IsPacking 3 g.IsOddTriple {A,B} :=
    (isPacking_singleton (g.card_of_oddTriple hB) hB).insert_of_disjoint
      (g.card_of_oddTriple hA) hA (by simpa [covered] using hd)
  have hab : A ≠ B := fun he => Finset.disjoint_left.mp hd
    (by simp [A] : t (i + 1) ∈ A) (he ▸ (by simp [A] : t (i+1) ∈ A))
  have h := hP.card_le_of_local (R := {T}) (Q := {A,B}) (singleton_subset_iff.mpr hT)
    hQ (by decide) hmax (by
      have hBcov : covered ({B} : Finset (Finset V)) = B := by simp [covered]
      rw [covered_insert, hBcov]
      intro v hv
      simp only [mem_union, A, B, mem_insert, mem_singleton] at hv
      have ht' (k) : t k ∈ covered ({T} : Finset (Finset V)) :=
        mem_covered.mpr ⟨T, by simp, htMem k⟩
      rcases hv with (rfl | rfl | rfl) | (rfl | rfl | rfl)
      · exact mem_union_left _ (ht' _)
      · exact mem_union_left _ (ht' _)
      · exact mem_union_right _ (hSU (hsMem _))
      · exact mem_union_left _ (ht' _)
      · exact mem_union_right _ (hSU (hsMem _))
      · exact mem_union_right _ (hSU (hsMem _)))
  rw [card_insert_of_notMem (show A ∉ ({B} : Finset (Finset V)) by simpa), card_singleton,
    card_singleton] at h
  omega

/-- The local choice applies to every triangle of a maximum packing after normalization. -/
theorem EdgeLabel.exists_choice {P : Finset (Finset V)} {T S : Finset V} (hT : T ∈ P)
    (hSc : S.card = 3) (hSU : S ⊆ unused P) (hP : IsPacking 3 g.IsOddTriple P)
    (hmax : ∀ Q, IsPacking 3 g.IsOddTriple Q → Q.card ≤ P.card)
    (hL : g.NoLinkFiveCycle)
    (hS : ∀ i ∈ S, ∀ j ∈ S, g.label i j = 0)
    (hrow : ∀ i j k, j ∈ S → k ∈ S → g.Adj i j → g.Adj i k → j = k) :
    Nonempty (TriangleChoice g T S) := by
  obtain ⟨t, ht, htT⟩ := three_enum (hP.1 T hT).1
  obtain ⟨s, hs, hsS⟩ := three_enum hSc
  have hsMem (i) : s i ∈ S := hsS ▸ mem_image_of_mem s (mem_univ i)
  have hrep (x) (hx : x ∈ S) : ∃ i, s i = x := by
    rw [← hsS] at hx
    exact (mem_image.mp hx).imp fun _ h => h.2
  have hrepT (x) (hx : x ∈ T) : ∃ i, t i = x := by
    rw [← htT] at hx
    exact (mem_image.mp hx).imp fun _ h => h.2
  have ho := odd_of_enum g htT (hP.1 T hT).2
  obtain ⟨i, r, hEdge, htip, hoff, hAll⟩ := g.choose_triangle_edge hL t s ho
    (fun i j => hS _ (hsMem i) _ (hsMem j))
    (fun _ j k hj hk => hs (hrow _ _ _ (hsMem j) (hsMem k) hj hk))
    (no_exchange g hT hSU hP hmax ht hs htT hsS)
  refine ⟨⟨t (i+1), t (i+2), t i, s r, enum_cyclic htT i, hEdge, ?_, ?_, ?_, ?_⟩⟩
  · intro v hv
    obtain ⟨j, rfl⟩ := hrep v hv
    exact htip j
  · intro u hu v hv hne
    obtain ⟨j, rfl⟩ := hrep v hv
    obtain ⟨k, rfl⟩ := hrepT u hu
    exact hoff k j (fun h => hne (congrArg s h))
  · have hr : g.triple (t i) (t (i+1)) (t (i+2)) = 1 := by
      fin_cases i
      · exact ho
      · exact (g.triple_rotate _ _ _).trans ho
      · exact (g.triple_rotate (t 2) (t 0) (t 1)).symm.trans ho
    have he : g.label (t (i+1)) (t (i+2)) = 1 := hEdge
    unfold EdgeLabel.triple at hr
    rw [he, g.symm (t (i+2)) (t i)] at hr
    exact (show ∀ x y : ZMod 2, x + 1 + y = 1 → x = y by decide) _ _ hr
  · intro h u hu v hv
    obtain ⟨j, rfl⟩ := hrep v hv
    obtain ⟨k, rfl⟩ := hrepT u hu
    exact hAll h k j

end BeyondPrimePowers.Birch
