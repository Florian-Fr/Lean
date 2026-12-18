module

public import TopComb.Index.Products.RamosDegree.Invariant
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# A parity obstruction for a loop of diagonal maps

An equivariant map on a sphere times a circle, invariant under the antipodal map on the
circle and having a trivial character in the target, has even degree on the product of upper
hemispheres when it is nonzero on their boundary. This excludes a single
zero in the product of closed upper hemispheres if it is interior and the map is injective
near it.
-/

@[expose] public section

noncomputable section

open TopComb TopComb.Products Set Metric Topology

namespace TransversalEquipartitions

private theorem noSingleZero {N : ℕ} (n : Fin 2 → ℕ) (hN : N + 1 = ∑ i, n i)
    (χ : Fin (N + 1) → Finset (Fin 2)) (hχ : χ (Fin.last N) = ∅)
    (F : SphereProduct n → EuclideanSpace ℝ (Fin (N + 1)))
    (hc : Continuous F)
    (he : ∀ x i j, F (Function.update x i (-x i)) j = (if i ∈ χ j then -1 else 1) * F x j)
    (p : SphereProduct n) (hp : p ∈ Bset n) (hz : F p = 0)
    (hu : ∀ x ∈ closedBset n, F x = 0 → x = p) (hi : ∃ U ∈ 𝓝 p, InjOn F U) :
    False := by
  let L := degreeTargetEquiv n hN
  have hF : IsAdmissible n χ F := by
    refine ⟨hc, he, ?_⟩
    rintro x ⟨hxb, i, hi⟩ hx
    exact (hp i).ne' (hu x hxb hx ▸ hi)
  let G : SphereProduct n → EuclideanSpace ℝ (Fin (N + 1)) :=
    fun _ => EuclideanSpace.single (Fin.last N) 1
  have hGne (x) : G x ≠ 0 := by simp [G]
  have hG : IsAdmissible n χ G := by
    refine ⟨continuous_const, fun x i j => ?_, fun x _ => hGne x⟩
    by_cases hj : j = Fin.last N
    · subst j
      simp [G, hχ]
    · simp [G, hj]
  have hGempty : {x ∈ Bset n | G x = 0} = ∅ := by ext x; simp [hGne]
  have hGzero : degParity n L G = 0 := by
    rw [degParity_eq_ncard_zeros n L G hG.continuous (by rw [hGempty]; exact finite_empty)
      (fun w hw => False.elim (hGne (chartB n w) hw.2)), hGempty, ncard_empty, Nat.cast_zero]
  have hFsingle : {x ∈ Bset n | F x = 0} = {p} := by
    ext x
    exact ⟨fun h => hu x (fun i => (h.1 i).le) h.2, fun h => by
      rw [mem_singleton_iff] at h
      exact h.symm ▸ And.intro hp hz⟩
  have hloc : IsLocalHomeomorphOn (degreeMap n L F)
      {w ∈ ball (0 : DegreeSpace n) 1 | F (chartB n w) = 0} := by
    rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
    rintro w ⟨hw, hwz⟩
    obtain ⟨U, hU, hinj⟩ := hi
    have hB := (chartB_mem_Bset_iff n (mem_ball_zero_iff.mp hw).le).mpr
      (mem_ball_zero_iff.mp hw)
    have hwp := hu _ (fun i => (hB i).le) hwz
    let W := ball 0 1 ∩ chartB n ⁻¹' interior U
    have hWo : IsOpen W := isOpen_ball.inter (isOpen_interior.preimage (continuous_chartB n))
    have hwW : w ∈ W := ⟨hw, mem_interior_iff_mem_nhds.2 (hwp.symm ▸ hU)⟩
    have hW : InjOn (degreeMap n L F) W := by
      intro a ha b hb hab
      have h := hinj (interior_subset ha.2) (interior_subset hb.2) (L.injective hab)
      rw [← projectionB_chartB n (mem_ball_zero_iff.mp ha.1).le,
        ← projectionB_chartB n (mem_ball_zero_iff.mp hb.1).le, h]
    exact ⟨W, hWo.mem_nhds hwW,
      IsOpen.isOpenEmbedding_domRestrict_of_continuousOn_of_injOn (E := DegreeSpace n)
        (F := DegreeSpace n) hWo (continuous_degreeMap n L hc).continuousOn hW rfl⟩
  have hFone : degParity n L F = 1 := by
    rw [degParity_eq_ncard_zeros n L F hc (by rw [hFsingle]; exact finite_singleton _) hloc,
      hFsingle, ncard_singleton, Nat.cast_one]
  exact zero_ne_one (hGzero.symm.trans
    ((degParity_eq_of_admissible n χ L G F hN hG hF).trans hFone))

/-- A map invariant under the antipodal action on the circle, with a trivial character in
the last coordinate, cannot have a single locally injective zero in the open upper
hemispheres and none on the boundary. -/
theorem loopParity {N : ℕ} (χ : Fin (N + 1) → Finset (Fin 2)) (hχ : χ (Fin.last N) = ∅)
    (F : Examples.Sphere N → Examples.Sphere 1 → Fin (N + 1) → ℝ)
    (hc : Continuous (Function.uncurry F))
    (hx : ∀ x y j, F (-x) y j = (if 0 ∈ χ j then -1 else 1) * F x y j)
    (hy : ∀ x y, F x (-y) = F x y)
    (x₀ : Examples.Sphere N) (y₀ : Examples.Sphere 1)
    (hpx : 0 < x₀.val (Fin.last N)) (hpy : 0 < y₀.val 1) (hz : F x₀ y₀ = 0)
    (hu : ∀ (x : Examples.Sphere N) (y : Examples.Sphere 1), 0 ≤ x.val (Fin.last N) →
      0 ≤ y.val 1 → F x y = 0 → x = x₀ ∧ y = y₀)
    (hi : ∃ U ∈ 𝓝 (x₀, y₀), InjOn (Function.uncurry F) U) : False := by
  let n : Fin 2 → ℕ := ![N, 1]
  let e : SphereProduct n ≃ₜ Examples.Sphere N × Examples.Sphere 1 :=
    Homeomorph.piFinTwo fun i => Examples.Sphere (n i)
  let G : SphereProduct n → EuclideanSpace ℝ (Fin (N + 1)) :=
    fun z => WithLp.toLp 2 (Function.uncurry F (e z))
  let p := e.symm (x₀, y₀)
  have hep : e p = (x₀, y₀) := e.apply_symm_apply _
  have he0 : p 0 = x₀ := congrArg Prod.fst hep
  have he1 : p 1 = y₀ := congrArg Prod.snd hep
  refine noSingleZero n (N := N) (by simp [n, Fin.sum_univ_two])
    (fun j => (χ j).erase 1) (by simp [hχ]) G
    ((PiLp.continuous_toLp 2 _).comp (hc.comp e.continuous)) ?_ p ?_ ?_ ?_ ?_
  · intro z i j
    change F (Function.update z i (-z i) 0) (Function.update z i (-z i) 1) j =
      (if i ∈ (χ j).erase 1 then -1 else 1) * F (z 0) (z 1) j
    fin_cases i
    · simpa using! hx (z 0) (z 1) j
    · simpa using! congrFun (hy (z 0) (z 1)) j
  · intro i
    fin_cases i
    · change 0 < (p 0).val (Fin.last N)
      rw [he0]
      exact hpx
    · change 0 < (p 1).val 1
      rw [he1]
      exact hpy
  · simp [G, hep, Function.uncurry, hz]
  · intro z hb h
    obtain ⟨h0, h1⟩ := hu (z 0) (z 1) (hb 0) (hb 1) (congrArg WithLp.ofLp h)
    exact e.injective ((Prod.ext h0 h1).trans hep.symm)
  · obtain ⟨U, hU, hI⟩ := hi
    refine ⟨e ⁻¹' U, e.continuous.continuousAt.preimage_mem_nhds (hep.symm ▸ hU), ?_⟩
    exact fun a ha b hb h => e.injective (hI ha hb (congrArg WithLp.ofLp h))

end TransversalEquipartitions
