module

public import TopComb.MixedHelly.Order
public import TopComb.MixedHelly.Slopes
public import TopComb.MixedHelly.Depth

/-! # Planar Radon numbers

Averkov and Weismantel, arXiv:1002.0948.
-/

@[expose] public section
noncomputable section
namespace TopComb.MixedHelly

open Finset AbstractConvexity

variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : X → E} {p : X} [DecidableEq X] {A : Finset X}

omit [FiniteDimensional ℝ E] in
private theorem from_pair {l g : E →ₗ[ℝ] ℝ}
    (hb : ∀ k : E →ₗ[ℝ] ℝ, ∃ a b : ℝ, a • l + b • g = k)
    (hp : ∀ a ∈ A, f p ∈ convexHull ℝ (f '' (A.erase a : Set X)))
    (hl : ∀ z ∈ A, l (f z - f p) ≠ 0) (hc : #A ≠ 5)
    {u v : X} (hne : u ≠ v)
    (he : A.filter (fun z => l (f z - f p) < 0) = {u,v})
    (hs : slope f (f p) l g u ≤ slope f (f p) l g v) :
    (geom f).HasRadonPartition 2 (A : Set X) := by
  let s := slope f (f p) l g
  let P := A.filter fun z => ¬l (f z - f p) < 0
  have pair (z) : z ∈ A ∧ l (f z - f p) < 0 ↔ z = u ∨ z = v := by
    rw [← mem_filter (p := fun z => l (f z - f p) < 0),he,mem_insert,mem_singleton]
  have hu := (pair u).mpr (Or.inl rfl)
  have hv := (pair v).mpr (Or.inr rfl)
  have hP (z) (hz : z ∈ P) : z ∈ A ∧ 0 < l (f z - f p) ∧ z ≠ u ∧ z ≠ v := by
    obtain ⟨hz,h⟩ := mem_filter.mp hz
    exact ⟨hz,lt_of_le_of_ne (not_lt.mp h) (hl z hz).symm,
      by rintro rfl; exact h hu.2,by rintro rfl; exact h hv.2⟩
  have low (a) (ha : a ∈ A) (c : ℝ) (h : ∀ z, z ≠ a → (z = u ∨ z = v) → s z ≤ c) :
      ∃ z ∈ P, z ≠ a ∧ s z ≤ c := by
    obtain ⟨z,hz,hz',hs⟩ := low_slope (g := g) (c := c) (hp a ha)
      (fun z hz => hl z (mem_erase.mp hz).2)
      (fun z hz h' => h z (mem_erase.mp hz).1 ((pair z).mp ⟨(mem_erase.mp hz).2,h'⟩))
    exact ⟨z,mem_filter.mpr ⟨(mem_erase.mp hz).2,hz'.asymm⟩,(mem_erase.mp hz).1,hs⟩
  have high (a) (ha : a ∈ A) (c : ℝ) (h : ∀ z, z ≠ a → (z = u ∨ z = v) → c ≤ s z) :
      ∃ z ∈ P, z ≠ a ∧ c ≤ s z := by
    obtain ⟨z,hz,hz',hs⟩ := high_slope (g := g) (c := c) (hp a ha)
      (fun z hz => hl z (mem_erase.mp hz).2)
      (fun z hz h' => h z (mem_erase.mp hz).1 ((pair z).mp ⟨(mem_erase.mp hz).2,h'⟩))
    exact ⟨z,mem_filter.mpr ⟨(mem_erase.mp hz).2,hz'.asymm⟩,(mem_erase.mp hz).1,hs⟩
  have hn : #P ≠ 3 := by
    have h := card_filter_add_card_filter_not (s := A) (p := fun z => l (f z - f p) < 0)
    rw [he,card_pair hne] at h
    change 2 + #P = #A at h
    omega
  obtain ⟨i,hi,_,hi'⟩ := low v hv.1 (s u) (fun z h h' => le_of_eq
    (congrArg s (h'.resolve_right h)))
  obtain ⟨j,hj,_,hj'⟩ := high u hu.1 (s v) (fun z h h' => le_of_eq
    (congrArg s (h'.resolve_left h)).symm)
  obtain ⟨a,ha,b,hb',c,hc',d,hd,h₁,h₂,hac,had,hbc,hbd⟩ :=
    bracket s hn ⟨i,hi,hi'⟩ ⟨j,hj,hj'⟩
      (fun z hz => low z (hP z hz).1 _ (by rintro _ _ (rfl|rfl); exact hs; exact le_rfl))
      (fun z hz => high z (hP z hz).1 _ (by rintro _ _ (rfl|rfl); exact le_rfl; exact hs))
  obtain ⟨ha,ha',_,hav⟩ := hP _ ha
  obtain ⟨hb'',hb',_,hbv⟩ := hP _ hb'
  obtain ⟨hc'',hc',hcu,_⟩ := hP _ hc'
  obtain ⟨hd,hd',hdu,_⟩ := hP _ hd
  apply split _ _ _ (slope_triangle hb hu.2 ha' hb' h₁) (slope_triangle hb hv.2 hc' hd' h₂)
  · exact coe_subset.mpr (insert_subset hu.1 (insert_subset ha (singleton_subset_iff.mpr hb'')))
  · exact coe_subset.mpr (insert_subset hv.1 (insert_subset hc'' (singleton_subset_iff.mpr hd)))
  · simp [Set.disjoint_left]
    grind

private theorem planar_partition (hd : Module.finrank ℝ E = 2)
    (hne : 0 < #A) (hc : #A ≠ 5)
    (hp : ∀ a ∈ A, f p ∈ convexHull ℝ (f '' (A.erase a : Set X))) :
    (geom f).HasRadonPartition 2 (A : Set X) := by
  by_cases h : ∃ a ∈ A, f a = f p
  · obtain ⟨a,ha,h⟩ := h
    exact split_erase ha h (hp a ha)
  push Not at h
  obtain ⟨a,ha⟩ := card_pos.mp hne
  obtain ⟨T,ht,hcard,hT⟩ := small_support (hp a ha)
  have hta : T ⊆ A := (show T ⊆ A.erase a from ht).trans (erase_subset _ _)
  by_cases h' : f p ∈ convexHull ℝ (f '' (↑(A \ T) : Set X))
  · exact split (coe_subset.mpr hta) (coe_subset.mpr sdiff_subset)
      (by rw [coe_sdiff]; exact Set.disjoint_sdiff_right) hT h'
  obtain ⟨l,hl,hg⟩ := generic_separator h' h
  have hz (x) (hx : x ∈ A) : l (f x - f p) ≠ 0 := by
    rw [map_sub]
    exact sub_ne_zero.mpr (hg x hx)
  let N := A.filter fun z => l (f z - f p) < 0
  have hN (z) (hz : z ∈ A) : ∃ y ∈ N, y ≠ z := by
    obtain ⟨y,hy,hy'⟩ := below (hp z hz) l
    obtain ⟨he,hy⟩ := mem_erase.mp hy
    refine ⟨y,mem_filter.mpr ⟨hy,?_⟩,he⟩
    rw [map_sub]
    exact sub_neg.mpr (lt_of_le_of_ne hy' (hg y hy))
  have h2 : #N = 2 := by
    apply le_antisymm
    · obtain ⟨z,hz,hz'⟩ := above hT l
      have hs : N ⊆ T.erase z := by
        intro y hy
        obtain ⟨hy,hy'⟩ := mem_filter.mp hy
        have hl' := sub_neg.mp ((map_sub l _ _) ▸ hy')
        refine mem_erase.mpr ⟨by rintro rfl; exact hz'.not_gt hl',?_⟩
        exact by_contra fun hn => hl'.asymm (hl y (mem_sdiff.mpr ⟨hy,hn⟩))
      have := card_le_card hs
      rw [card_erase_of_mem hz] at this
      omega
    · obtain ⟨x,hx,_⟩ := hN a ha
      obtain ⟨y,hy,he⟩ := hN x (mem_filter.mp hx).1
      rw [← card_pair he]
      exact card_le_card (insert_subset hy (singleton_subset_iff.mpr hx))
  obtain ⟨u,v,huv,he⟩ := card_eq_two.mp h2
  obtain ⟨g,hg'⟩ := coordinates hd (show l ≠ 0 by
    intro e
    apply hz a ha
    rw [e]
    rfl)
  rcases le_total (slope f (f p) l g u) (slope f (f p) l g v) with h | h
  · exact from_pair hg' hp hz hc huv he h
  · rw [pair_comm] at he
    exact from_pair hg' hp hz hc huv.symm he h

theorem radon_planar_le (hd : Module.finrank ℝ E = 2) {h n : ℕ} (hh : HellyBound (geom f) h)
    (hn : h < n) (hne : n ≠ 5) : radon f ≤ n := by
  apply ((geom f).radonNumber_le_iff_finset_eq one_le_two).mpr
  intro A hA
  obtain ⟨p,hp⟩ := depth_one hh (show h < #A by omega)
  exact planar_partition hd (by omega) (by omega) hp

/-- Theorem 1.6. Only when `h = 4` is an extra point potentially needed. -/
theorem planar (hd : Module.finrank ℝ E = 2) (f : X → E) :
    (helly f ≠ 4 → radon f = helly f + 1) ∧
    (helly f = 4 → radon f = 5 ∨ radon f = 6) := by
  have hlo : helly f + 1 ≤ radon f := hellyNumber_add_one_le _
  constructor
  · intro h
    refine le_antisymm ?_ hlo
    by_cases ht : helly f = ⊤
    · simp [ht]
    obtain ⟨k,hk⟩ := ENat.ne_top_iff_exists.mp ht
    rw [← hk,← Nat.cast_add_one]
    apply radon_planar_le hd (hellyNumber_le_iff.mp hk.ge) (by omega)
    intro he
    apply h
    rw [← hk,show k = 4 by omega]
    rfl
  · intro h
    have hi : radon f ≤ (6 : ℕ) := radon_planar_le hd
      (hellyNumber_le_iff.mp (show helly f ≤ (4 : ℕ) from h.le)) (by decide) (by decide)
    obtain ⟨k,hk⟩ := ENat.ne_top_iff_exists.mp
      (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hi)
    rw [h,← hk] at hlo
    rw [← hk] at hi ⊢
    have h₁ : 5 ≤ k := by exact_mod_cast hlo
    have h₂ : k ≤ 6 := by exact_mod_cast hi
    rcases (show k = 5 ∨ k = 6 by omega) with rfl|rfl <;> simp

end TopComb.MixedHelly
