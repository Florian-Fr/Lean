module

public import TopComb.MixedHelly.Trace

/-! # Helly bound with real coordinates

Averkov and Weismantel, arXiv:1002.0948.
-/

@[expose] public section
noncomputable section
namespace TopComb.MixedHelly

open Finset AbstractConvexity

variable {X E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Adjoin `n` real coordinates on the left. -/
def extend (f : X → E) (n : ℕ) : R n × X → R n × E := Prod.map id f

private theorem bound_real_left {f : X → E} {h : ℕ} (hh : HellyBound (geom f) h) (n : ℕ) :
    HellyBound (geom (extend f n)) ((n+1)*h) := by
  classical
  intro F hF hi
  let B (U : Set (R n × X)) := convexHull ℝ (extend f n '' U)
  let P (s : Finset (Set (R n × X))) := {y | ∃ x : R n, ∀ U ∈ s, (x,y) ∈ B U}
  have hc (s) : Convex ℝ (P s) := by
    rintro y ⟨x,hx⟩ z ⟨w,hw⟩ a b ha hb hab
    exact ⟨a • x + b • w,fun U hu =>
      convex_convexHull ℝ _ (hx U hu) (hw U hu) ha hb hab⟩
  let J := F.powerset.filter fun s => #s ≤ n + 1
  have hy : ∃ y, ∀ s ∈ J, y ∈ f ⁻¹' P s := by
    apply helly_use hh (fun s _ => trace_mem (hc s))
    intro t ht htn
    have hs : t.biUnion id ⊆ F := biUnion_subset.mpr fun s hs =>
      mem_powerset.mp (mem_filter.mp (ht hs)).1
    have hb : #(t.biUnion id) ≤ (n+1)*h := calc
      _ ≤ ∑ s ∈ t, #s := card_biUnion_le
      _ ≤ ∑ _ ∈ t, (n+1) := sum_le_sum fun _ hs => (mem_filter.mp (ht hs)).2
      _ ≤ _ := by simpa [mul_comm] using Nat.mul_le_mul_left (n+1) htn
    obtain ⟨⟨x,y⟩,hxy⟩ := hi _ hs hb
    exact ⟨y,fun s hs => ⟨x,fun U hu => subset_convexHull ℝ _ ⟨(x,y),
      hxy U (mem_biUnion.mpr ⟨s,hs,hu⟩),rfl⟩⟩⟩
  obtain ⟨y,hy⟩ := hy
  let U (V) := {x | (x,f y) ∈ B V}
  have hu (V) : Convex ℝ (U V) := by
    intro x hx z hz a b ha hb hab
    have H := convex_convexHull ℝ _ (show (x,f y) ∈ B V from hx)
      (show (z,f y) ∈ B V from hz) ha hb hab
    change (a • x + b • z, a • f y + b • f y) ∈ B V at H
    rwa [← add_smul,hab,one_smul] at H
  obtain ⟨x,hx⟩ := (hellyBound_ofModule (R n)).biInter_nonempty (U := U) (s := F)
    (fun V _ => hu V) fun s hs hc => by
      simp [R] at hc
      obtain ⟨x,hx⟩ := hy s (mem_filter.mpr ⟨mem_powerset.mpr hs,hc⟩)
      exact ⟨x,Set.mem_iInter₂.mpr hx⟩
  exact ⟨(x,y),fun V hv => hull_closed (hF V hv) (Set.mem_iInter₂.mp hx V hv)⟩

/-- Theorem 1.1, (1). Projection to the second coordinate followed by Helly on a fiber. -/
theorem helly_real_left (f : X → E) (n : ℕ) :
    helly (extend f n) ≤ (n+1 : ℕ) * helly f := by
  by_cases h : helly f = ⊤
  · simp [h]
  obtain ⟨k,hk⟩ := ENat.ne_top_iff_exists.mp h
  rw [← hk,← Nat.cast_mul,hellyNumber_le_iff]
  exact bound_real_left (hellyNumber_le_iff.mp hk.ge) n

/-- Lower bound from the coordinate inequalities and their sum. -/
theorem helly_real_lower (n : ℕ) : (n+1 : ℕ) ≤ helly (id : R n → R n) := by
  classical
  rw [Nat.cast_add,Nat.cast_one,ENat.add_one_le_iff (ENat.natCast_ne_top _)]
  by_contra! hn
  let U : Option (Fin n) → Set (R n)
    | some i => {x | x i ≤ 0}
    | none => {x | 1 ≤ ∑ i, x i}
  have hc (i) : U i ∈ (geom (id : R n → R n)).sets := by
    cases i with
    | some i =>
      let l : R n →ₗ[ℝ] ℝ := LinearMap.proj i
      exact trace_mem (f := id) (convex_halfSpace_le l.isLinear 0)
    | none =>
      let l : R n →ₗ[ℝ] ℝ := ∑ i, LinearMap.proj i
      have h : U none = id ⁻¹' {x | 1 ≤ l x} := by
        ext x
        simp [U,l,LinearMap.sum_apply]
      rw [h]
      exact trace_mem (convex_halfSpace_ge l.isLinear 1)
  obtain ⟨x,hx⟩ := helly_use (hellyNumber_le_iff.mp hn) (s := univ)
    (fun i _ => hc i) fun t _ ht => by
      obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card
        (show #t < #(univ : Finset (Option (Fin n))) by simp; omega)
      cases i with
      | none =>
        refine ⟨0,fun j hj => ?_⟩
        cases j
        · contradiction
        simp [U]
      | some i =>
        refine ⟨Pi.single i 1,fun j hj => ?_⟩
        cases j with
        | none => simp [U,Pi.single_apply]
        | some j =>
          have h : j ≠ i := by rintro rfl; contradiction
          simp [U,Pi.single_eq_of_ne h]
  exact (show (0 : ℝ) < 1 from zero_lt_one).not_ge (le_trans (hx none (mem_univ _))
    (sum_nonpos (s := univ) (f := x) fun i _ => hx (some i) (mem_univ _)))

end TopComb.MixedHelly
