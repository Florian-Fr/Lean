module

public import TopComb.ColoredTverberg.Statement
public import TopComb.ColoredTverberg.Extension
public import TopComb.ColoredTverberg.Packing

@[expose] public section

/-!
# Reduction from arbitrary colorings to the standard BMZ coloring

The standard-coloring theorem is used in a larger target dimension, with extra coordinate
mass constraints that force its coincidence points onto the original vertex set. We then
extend from the minimal Tverberg threshold to every larger simplex by a face inclusion.
-/

noncomputable section

open Finset

namespace TopComb

namespace ColoredTverberg

theorem rainbow_map_mem {M N : ℕ} {ι : Type*} (e : Fin (M + 1) ↪ Fin (N + 1))
    (col : Fin (N + 1) → ι) {σ : Finset (Fin (M + 1))}
    (hσ : σ ∈ (Cx.rainbow (col ∘ e)).faces) : σ.map e ∈ (Cx.rainbow col).faces := by
  classical
  refine ⟨hσ.1.map, ?_⟩
  intro v hv w hw hvw
  obtain ⟨v', hv', rfl⟩ := mem_map.mp hv
  obtain ⟨w', hw', rfl⟩ := mem_map.mp hw
  exact congrArg e (hσ.2 hv' hw' hvw)

theorem rainbow_pushVert_mem_space {M N : ℕ} {ι : Type*}
    (e : Fin (M + 1) ↪ Fin (N + 1)) (col : Fin (N + 1) → ι)
    {x : Fin (M + 1) → ℝ} (hx : x ∈ (Cx.rainbow (col ∘ e)).space) :
    pushVert e x ∈ (Cx.rainbow col).space := by
  have hsimplex := pushVert_mem_Simplex e ⟨hx.1, hx.2.1⟩
  refine ⟨hsimplex.1, hsimplex.2, ?_⟩
  rw [supp_pushVert]
  exact rainbow_map_mem e col hx.2.2

theorem rainbow_tverberg_minimal_of_core {r d : ℕ} {ι : Type*} [DecidableEq ι]
    (hr : 2 ≤ r) (hcore : ∀ D, 1 ≤ D → BMZCore r D)
    (col : Fin ((r - 1) * (d + 1) + 1) → ι)
    (hcol : ∀ c, (univ.filter fun v => col v = c).card ≤ r - 1)
    (f : (Fin ((r - 1) * (d + 1) + 1) → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f (Cx.rainbow col).space) :
    ∃ σ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1)),
      (∀ i, σ i ∈ (Cx.rainbow col).faces) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet f σ := by
  obtain ⟨k, hk, e, he⟩ := exists_standard_embedding (d := d) col hcol
  obtain ⟨S, hS, hcover⟩ := exists_extra_groups e
  exact rainbow_partition_of_extension (by omega) col (bmzCol r (d + k)) e he S
    (fun a => by have h := hS a; omega) hcover (hcore (d + k) (by omega)) f hf

end ColoredTverberg

/-- The optimal colored theorem for every vertex threshold follows from the standard-coloring
statement in positive target dimensions. In particular, this reduction also covers `d = 0`. -/
theorem optimal_colored_tverberg_of_core {r d N : ℕ} {ι : Type*} [DecidableEq ι]
    (hr : 2 ≤ r) (hcore : ∀ D, 1 ≤ D → BMZCore r D)
    (hN : (r - 1) * (d + 1) ≤ N) (col : Fin (N + 1) → ι)
    (hcol : ∀ c, (univ.filter fun v => col v = c).card ≤ r - 1)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (Cx.rainbow col).space) :
    ∃ σ : Fin r → Finset (Fin (N + 1)),
      (∀ i, σ i ∈ (Cx.rainbow col).faces) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet f σ := by
  classical
  let e : Fin ((r - 1) * (d + 1) + 1) ↪ Fin (N + 1) :=
    Fin.castLEEmb (Nat.succ_le_succ hN)
  have hcol' (c : ι) : (univ.filter fun v => (col ∘ e) v = c).card ≤ r - 1 := by
    apply le_trans ?_ (hcol c)
    exact card_le_card_of_injOn e
      (fun v hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩)
      (fun _ _ _ _ h => e.injective h)
  have hf' : ContinuousOn (f ∘ pushVert e) (Cx.rainbow (col ∘ e)).space :=
    hf.comp (continuous_pushVert e).continuousOn
      (fun _ hx => ColoredTverberg.rainbow_pushVert_mem_space e col hx)
  obtain ⟨σ, hσ, hdisj, hmeet⟩ := ColoredTverberg.rainbow_tverberg_minimal_of_core hr hcore
    (col ∘ e) hcol' (f ∘ pushVert e) hf'
  refine ⟨fun i => (σ i).map e,
    fun i => ColoredTverberg.rainbow_map_mem e col (hσ i), ?_, ImagesMeet.push e hmeet⟩
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro v hv hw
  obtain ⟨a, ha, rfl⟩ := mem_map.mp hv
  obtain ⟨b, hb, he⟩ := mem_map.mp hw
  exact Finset.disjoint_left.mp (hdisj i j hij) ha (e.injective he ▸ hb)

end TopComb
