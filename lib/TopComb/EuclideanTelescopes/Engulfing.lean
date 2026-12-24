module

public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Homeomorphisms as limits of open embeddings

Let `X` and `Y` be `σ`-compact spaces, `X` weakly locally compact, and let `P` be a nonempty family
of open embeddings `X → Y`. Suppose that every `f` in `P` can be changed, outside a given compact
set `K`, to a member of `P` whose image contains a given compact set `C`. Then `X` and `Y` are
homeomorphic (`TopComb.nonempty_homeomorph_of_engulfing`). The homeomorphism is the limit of a
sequence of members of `P` which is locally constant from some place on.

This is the limit argument in M. Brown, *The monotone union of open `n`-cells is an open `n`-cell*,
Proc. Amer. Math. Soc. 12 (1961).
-/

@[expose] public section

open Set Topology Filter

namespace TopComb

/-- **Homeomorphisms as limits of open embeddings.** Let `P` be a nonempty family of open embeddings
of `X` in `Y`. If for all `f ∈ P` and all compact sets `K ⊆ X`, `C ⊆ Y` there is a member of `P`
which agrees with `f` on `K` and whose image contains `C`, then `X` and `Y` are homeomorphic. -/
theorem nonempty_homeomorph_of_engulfing {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [WeaklyLocallyCompactSpace X] [SigmaCompactSpace X] [SigmaCompactSpace Y] {P : Set (X → Y)}
    (hne : P.Nonempty) (ho : ∀ f ∈ P, IsOpenEmbedding f)
    (hext : ∀ f ∈ P, ∀ K : Set X, IsCompact K → ∀ C : Set Y, IsCompact C →
      ∃ f' ∈ P, EqOn f' f K ∧ C ⊆ range f') : Nonempty (X ≃ₜ Y) := by
  classical
  let K : CompactExhaustion X := default
  let C : ℕ → Set Y := compactCovering Y
  have hstep (n : ℕ) (s : P × ℕ) : ∃ s' : P × ℕ, s.2 < s'.2 ∧ EqOn s'.1.1 s.1.1 (K s.2) ∧
      C n ⊆ s'.1.1 '' K s'.2 := by
    obtain ⟨f', hf', heq, hC⟩ := hext s.1.1 s.1.2 (K s.2) (K.isCompact _) (C n)
      (isCompact_compactCovering Y n)
    have hc : IsCompact (f' ⁻¹' C n) := by
      rw [(ho f' hf').isInducing.isCompact_iff, image_preimage_eq_of_subset hC]
      exact isCompact_compactCovering Y n
    obtain ⟨m, hm⟩ := K.exists_superset_of_isCompact hc
    refine ⟨(⟨f', hf'⟩, max m (s.2 + 1)), lt_of_lt_of_le s.2.lt_succ_self (le_max_right _ _),
      heq, fun y hy => ?_⟩
    obtain ⟨x, rfl⟩ := hC hy
    exact ⟨x, K.subset (le_max_left _ _) (hm hy), rfl⟩
  choose next hlt heq hC using hstep
  obtain ⟨f₀, hf₀⟩ := hne
  let s : ℕ → P × ℕ := fun n => Nat.rec (⟨f₀, hf₀⟩, 0) next n
  have hs (n) : s (n + 1) = next n (s n) := rfl
  let F : ℕ → X → Y := fun n => (s n).1.1
  let N : ℕ → ℕ := fun n => (s n).2
  have hN : StrictMono N := strictMono_nat_of_lt_succ fun n => hlt n (s n)
  have hF1 (n) : EqOn (F (n + 1)) (F n) (K (N n)) := heq n (s n)
  have hF (n m) (hnm : n ≤ m) : EqOn (F m) (F n) (K (N n)) := by
    induction m, hnm using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ m hnm ih => exact fun x hx => (hF1 m (K.subset (hN.monotone hnm) hx)).trans (ih hx)
  have hex (x : X) : ∃ n, x ∈ K (N n) := by
    obtain ⟨n, hn⟩ := K.exists_mem x
    exact ⟨n, K.subset (hN.id_le n) hn⟩
  let f : X → Y := fun x => F (Nat.find (hex x)) x
  have hf (n) : EqOn f (F n) (K (N n)) := fun x hx =>
    (hF _ n (Nat.find_min' (hex x) hx) (Nat.find_spec (hex x))).symm
  have hev (x : X) : ∃ n, f =ᶠ[𝓝 x] F n := by
    obtain ⟨n, hn⟩ := hex x
    refine ⟨n + 1, (hf (n + 1)).eventuallyEq_of_mem (mem_interior_iff_mem_nhds.1 ?_)⟩
    exact interior_mono (K.subset (hlt n (s n))) (K.subset_interior_succ _ hn)
  have hFo (n) : IsOpenEmbedding (F n) := ho _ (s n).1.2
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun x => by
    obtain ⟨n, hn⟩ := hev x
    exact (hFo n).continuous.continuousAt.congr hn.symm
  have hopen : IsOpenMap f := IsOpenMap.of_nhds_le fun x => by
    obtain ⟨n, hn⟩ := hev x
    rw [hn.eq_of_nhds, Filter.map_congr hn, (hFo n).map_nhds_eq]
  have hinj : Function.Injective f := fun x y hxy => by
    obtain ⟨n, hn⟩ := hex x
    obtain ⟨m, hm⟩ := hex y
    have hx := K.subset (hN.monotone (le_max_left n m)) hn
    have hy := K.subset (hN.monotone (le_max_right n m)) hm
    exact (hFo (max n m)).injective (by rw [← hf _ hx, ← hf _ hy, hxy])
  have hsurj : Function.Surjective f := fun y => by
    obtain ⟨n, hn⟩ := exists_mem_compactCovering y
    obtain ⟨x, hx, hxy⟩ := hC n (s n) hn
    exact ⟨x, (hf (n + 1) hx).trans hxy⟩
  exact ⟨(Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hcont hopen⟩

end TopComb
