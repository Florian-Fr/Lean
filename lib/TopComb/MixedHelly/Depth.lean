module

public import TopComb.MixedHelly.Separation

/-! # Radon partitions from Helly bounds

Averkov and Weismantel, arXiv:1002.0948.
-/

@[expose] public section
noncomputable section
namespace TopComb.MixedHelly

open Finset AbstractConvexity

variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : X → E} {p : X} [DecidableEq X] {S A : Finset X}

theorem split_erase {a : X} (ha : a ∈ A) (he : f a = f p)
    (hp : f p ∈ convexHull ℝ (f '' (A.erase a : Set X))) :
    (geom f).HasRadonPartition 2 (A : Set X) :=
  split (Set.singleton_subset_iff.mpr ha) (coe_subset.mpr (erase_subset _ _))
    (Set.disjoint_singleton_left.mpr (notMem_erase _ _))
    (subset_convexHull ℝ _ ⟨a,rfl,he⟩) hp

theorem depth {h d : ℕ} (hh : HellyBound (geom f) h)
    (hA : d * (h-1) + 2 ≤ #A) {a : X} (ha : a ∈ A) :
    ∃ p : X, f p ∈ convexHull ℝ (f '' (A.erase a : Set X)) ∧ ∀ T ⊆ A.erase a,
      #T ≤ d → f p ∈ convexHull ℝ (f '' (↑(A \ T) : Set X)) := by
  classical
  let U := ((A.erase a).powerset.filter fun T => #T ≤ d)
  let s := insert ({a} : Finset X) U
  have hu T (ht : T ∈ U) : T ⊆ A.erase a ∧ #T ≤ d := by simpa [U] using ht
  have he : ∃ p : X, ∀ T ∈ s, p ∈ f ⁻¹' convexHull ℝ (f '' (↑(A \ T) : Set X)) := by
    apply helly_use hh (fun _ _ => trace_mem (convex_convexHull ℝ _))
    intro t ht hc
    suffices ∃ x ∈ A, ∀ T ∈ t, x ∉ T by
      obtain ⟨x,hx,h⟩ := this
      exact ⟨x,fun T hT => subset_convexHull ℝ _ ⟨x,mem_sdiff.mpr ⟨hx,h T hT⟩,rfl⟩⟩
    by_cases he : {a} ∈ t
    · have hb : #((t.erase {a}).biUnion id) < #(A.erase a) := calc
        _ ≤ ∑ T ∈ t.erase {a}, #T := card_biUnion_le
        _ ≤ ∑ _ ∈ t.erase {a}, d := sum_le_sum fun T hT =>
          (hu T ((mem_insert.mp (ht (mem_erase.mp hT).2)).resolve_left (mem_erase.mp hT).1)).2
        _ < _ := by
          simp only [sum_const,smul_eq_mul,card_erase_of_mem he,card_erase_of_mem ha]
          have := Nat.mul_le_mul_left d (Nat.sub_le_sub_right hc 1)
          rw [mul_comm]
          omega
      obtain ⟨x,hx,hx'⟩ := exists_mem_notMem_of_card_lt_card hb
      refine ⟨x,(mem_erase.mp hx).2,fun T hT hxT => ?_⟩
      by_cases h : T = {a}
      · subst T
        exact (mem_erase.mp hx).1 (mem_singleton.mp hxT)
      exact hx' (mem_biUnion.mpr ⟨T,mem_erase.mpr ⟨h,hT⟩,hxT⟩)
    · exact ⟨a,ha,fun T hT haT => (notMem_erase a A)
        ((hu T ((mem_insert.mp (ht hT)).resolve_left (by rintro rfl; contradiction))).1 haT)⟩
  obtain ⟨p,hp⟩ := he
  refine ⟨p,?_,fun T ht hc => hp T (mem_insert_of_mem (mem_filter.mpr
    ⟨mem_powerset.mpr ht,hc⟩))⟩
  rw [← sdiff_singleton_eq_erase]
  exact hp _ (mem_insert_self _ _)

theorem depth_one {h : ℕ} (hh : HellyBound (geom f) h) (hA : h < #A) :
    ∃ p : X, ∀ a ∈ A, f p ∈ convexHull ℝ (f '' (A.erase a : Set X)) := by
  have hd : ∃ p : X, ∀ a ∈ A, p ∈ f ⁻¹' convexHull ℝ (f '' (A.erase a : Set X)) := by
    apply helly_use hh (fun _ _ => trace_mem (convex_convexHull ℝ _))
    intro t _ ht
    obtain ⟨x,hx,hx'⟩ := exists_mem_notMem_of_card_lt_card (ht.trans_lt hA)
    exact ⟨x,fun a ha => subset_convexHull ℝ _ ⟨x,mem_erase.mpr
      ⟨by rintro rfl; contradiction,hx⟩,rfl⟩⟩
  exact hd

/-- Radon bound in terms of the dimension and the Helly number, used in (5). -/
theorem radon_le [FiniteDimensional ℝ E] {h : ℕ} (hh : HellyBound (geom f) h) :
    radon f ≤ (Module.finrank ℝ E * (h-1) + 2 : ℕ) := by
  apply ((geom f).radonNumber_le_iff_finset (by decide : 1 ≤ 2)).mpr
  intro A hA
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < #A by omega)
  obtain ⟨p,hp,hd⟩ := depth hh hA ha
  obtain ⟨T,ht,hc,hT⟩ := small_support hp
  by_cases hz : Module.finrank ℝ E = 0
  · have := Module.finrank_zero_iff.mp hz
    exact split_erase ha (Subsingleton.elim _ _) hp
  by_cases h : ∃ x ∈ A, f x = f p
  · obtain ⟨x,hx,he⟩ := h
    by_cases hx' : x = a
    · subst x
      exact split_erase ha he hp
    apply split_erase hx he
    simpa using hd {x} (singleton_subset_iff.mpr (mem_erase.mpr ⟨hx',hx⟩)) (by simp; omega)
  push Not at h
  have hta : T ⊆ A.erase a := ht
  have htA := hta.trans (erase_subset _ _)
  suffices f p ∈ convexHull ℝ (f '' (↑(A \ T) : Set X)) from
    split (coe_subset.mpr htA) (coe_subset.mpr sdiff_subset)
      (by rw [coe_sdiff]; exact Set.disjoint_sdiff_right) hT this
  by_contra hn
  obtain ⟨l,hl,hg⟩ := generic_separator hn h
  obtain ⟨x,hx,hx'⟩ := above hT l
  obtain ⟨y,hy,hy'⟩ := below (hd (T.erase x) ((erase_subset _ _).trans hta)
    (by rw [card_erase_of_mem hx]; omega)) l
  obtain ⟨hyA,hyT⟩ := mem_sdiff.mp hy
  by_cases he : y = x
  · subst y
    exact hg x hyA (hy'.antisymm hx')
  exact hy'.not_gt (hl y (mem_sdiff.mpr ⟨hyA,fun h => hyT (mem_erase.mpr ⟨he,h⟩)⟩))

end TopComb.MixedHelly
