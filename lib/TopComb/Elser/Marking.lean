module

public import TopComb.Elser.Criterion
public import Mathlib.Data.Fintype.BigOperators

/-! # Expanding the Elser numbers by marked vertices -/

@[expose] public section
noncomputable section
namespace TopComb.Elser
open Finset
open scoped Classical

variable {V E : Type}

variable {G : Graph V E} {D : Finset E} {A U W : Finset V} {x y : V} {e : E}
variable {k : ℕ}

/-- Ordered marks, with repetitions. -/
def maps (k : ℕ) (W : Finset V) := Fintype.piFinset (fun _ : Fin k => W)

/-- The support of the ordered marks. -/
def marks (f : Fin k → V) := univ.image f

theorem maps_iff {f : Fin k → V} : f ∈ maps k W ↔ marks f ⊆ W := by
  simp [maps,marks,Fintype.mem_piFinset,image_subset_iff]

theorem maps_mono (hs : W ⊆ A) (k : ℕ) : maps k W ⊆ maps k A :=
  fun _ h => maps_iff.mpr ((maps_iff.mp h).trans hs)

theorem marks_ne (hk : 0 < k) (f : Fin k → V) : (marks f).Nonempty :=
  ⟨_,mem_image_of_mem f (mem_univ ⟨0,hk⟩)⟩

theorem marks_le (f : Fin k → V) : #(marks f) ≤ k :=
  card_image_le.trans (by simp)

/-- Expansion of the factor |W|^k, before grouping by image. -/
theorem els_maps (G : Graph V E) (k : ℕ) :
    G.els k = ∑ f ∈ maps k G.v, G.beta (marks f) := by
  simp only [Graph.els,Graph.beta,← mul_sum]
  rw [sum_comm (s := maps k G.v)]
  congr 1
  refine sum_congr rfl fun W hw => ?_
  have h : (maps k G.v).filter (fun f => marks f ⊆ W) = maps k W := by
    ext f
    rw [mem_filter,maps_iff,maps_iff]
    exact and_iff_right_of_imp fun h => h.trans (mem_powerset.mp hw)
  rw [← sum_filter,h,sum_const,nsmul_eq_mul]
  simp [maps,mul_comm]

theorem els_zero (G : Graph V E) : G.els 0 = G.beta ∅ := by
  simp [Graph.els,Graph.beta]

theorem els_one (hg : G.Conn) (hn : 2 ≤ #G.v) : G.els 1 = 0 := by
  rw [els_maps]
  refine sum_eq_zero fun f hf => ?_
  have h : marks f = {f 0} := by ext; simp [marks]
  rw [h]
  exact beta_single (Fintype.mem_piFinset.mp hf 0) (has_edge hg hn)

theorem beta_nonneg (hg : G.Conn) (hu : U.Nonempty) (hs : U ⊆ G.v) : 0 ≤ G.beta U := by
  by_cases h : G.Loopless
  · exact (criterion hg h hu hs).1
  unfold Graph.Loopless at h
  push Not at h
  obtain ⟨a,ha,he⟩ := h
  exact (beta_loop ha he _).symm.le

theorem els_nonneg (hg : G.Conn) (hk : 0 < k) : 0 ≤ G.els k := by
  rw [els_maps]
  exact sum_nonneg fun f hf => beta_nonneg hg (marks_ne hk f) (maps_iff.mp hf)

/-- Strictness in degree zero, Theorem 7.5. -/
theorem strict_zero (hg : G.Conn) (hl : G.Loopless) (hn : 2 ≤ #G.v) :
    G.els 0 ≤ 0 ∧ (G.els 0 < 0 ↔ G.Solid) := by
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < #G.v)
  have h := beta_insert hx ∅
  rw [empty_union,show insert x ∅ = ({x} : Finset V) from rfl,
    beta_single hx (has_edge hg hn)] at h
  rw [els_zero]
  by_cases hc : (G.drop x).Conn
  · obtain ⟨y,hy,_⟩ := (side_whole hx hn).adj hg
    obtain ⟨h₁,h₂⟩ := criterion hc (drop_loopless hl x) ⟨y,hy⟩ (nb_sub hl x)
    refine ⟨by omega,fun hneg _ hv => nb_lift (h₂.mp (by omega)) hc hv,fun hs => ?_⟩
    have := h₂.mpr (hs.hits_nb hx)
    omega
  · have hz := cut_zero hg ⟨hx,hc⟩ ∅
    rw [empty_union] at hz
    exact ⟨by omega,iff_of_false (by omega) (fun hs => hc (hs x hx))⟩

end TopComb.Elser
