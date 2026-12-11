module

public import TopComb.MW.GenPos.PushOffK.ConeEmbed
public import TopComb.MW.LML.TubeLocalPair

@[expose] public section

/-!
# Excising a ball from a transverse sphere

For correcting a marked pole track one needs an ambient ball containing its
entire projection in the interior. A small cone about a missing point cuts the
sphere into two balls with a common boundary. Choosing the cone at a previously
fixed pole protects its whole track during the next correction.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Topology TopComb TauCeti

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A decomposition of a sphere into the ball used for a track correction
and a cap containing the protected pole in its interior. -/
structure PoleCap (n : ℕ) (S K : Set E) (p : E) where
  main : Set E
  cap : Set E
  main_ball : IsPLBallE n main
  cap_ball : IsPLBallE n cap
  union_eq : main ∪ cap = S
  main_cap : main ∩ cap = plBoundary n main
  cap_boundary : plBoundary n main = plBoundary n cap
  track : K ⊆ main \ plBoundary n main
  pole : p ∈ cap \ main

/-- A cone around the pole can avoid the full closed projected track. -/
theorem nonempty_poleCap {m : ℕ} {S K : Set E} (hS : IsPLSphere (m+1) S)
    (hK : IsClosed K) (hKS : K ⊆ S) {p : E} (hpS : p ∈ S) (hpK : p ∉ K) :
    Nonempty (PoleCap (m+1) S K p) := by
  have hM := hS.isPLManifold
  obtain ⟨L,hN,_,_,hSL,-⟩ := exists_linkPair hM hM Subset.rfl hpS
  obtain ⟨δ,hδ,hδ',havoid⟩ := hN.exists_shrink_subset (hK.isOpen_compl.mem_nhds hpK)
  let L' := (fun y => δ • y + (1-δ) • p) '' L
  have hN' := hN.shrink hδ (hδ'.trans (by norm_num))
  have hL : IsPLSphere m L := hSL.mpr (by rw [hS.plManifoldBoundary_eq_empty]; exact notMem_empty p)
  have hL' : IsPLSphere m L' := hL.of_plEquiv (nonempty_plEquiv_shrink hN.1 p hδ).some
  let C := coneSet p L'
  let B := closure (S \ C)
  obtain ⟨hB,hBb,hBC⟩ := UKCollar.starComplement_of_mem hS hpS hN'
  have hC : IsPLBallE (m+1) C := hL'.isPLBall_coneSet hN'.2.2.1
  have hCb : plBoundary (m+1) C = L' := plBoundary_coneSet hL' hN'.2.2.1
  have hpC : p ∈ C := mem_of_mem_nhdsWithin hpS hN'.2.2.2.2
  have hBS : B ⊆ S := closure_minimal sdiff_subset hM.1.isCompact.isClosed
  refine ⟨⟨B,C,hB,hC,Subset.antisymm (union_subset hBS hN'.2.2.2.1) ?_,
    hBC.trans hBb.symm,hBb.trans hCb.symm,?_,hpC,?_⟩⟩
  · intro y hy
    by_cases h : y ∈ C
    · exact Or.inr h
    · exact Or.inl (subset_closure ⟨hy,h⟩)
  · intro y hy
    have hyC : y ∉ C := fun h => havoid h hy
    refine ⟨subset_closure ⟨hKS hy,hyC⟩,?_⟩
    intro h
    rw [← hBC.trans hBb.symm] at h
    exact hyC h.2
  · intro hpB
    exact hN'.2.1 (hBC ▸ (show p ∈ B ∩ C from ⟨hpB,hpC⟩))

/-- In particular a projected one-dimensional track admits a puncture on
any PL sphere of dimension at least two. -/
theorem exists_poleCap_of_dim {m : ℕ} {S K : Set E} (hS : IsPLSphere (m+1) S)
    (hK : IsClosed K) (hKS : K ⊆ S) (hd : DimLE K m) :
    ∃ p : E, Nonempty (PoleCap (m+1) S K p) := by
  obtain ⟨p,hp,hpK⟩ := PushOffK.sphere_exists_notMem hS hd
  exact ⟨p,nonempty_poleCap hS hK hKS hp hpK⟩

end TopComb.MW.LinearFrame.LML
