module

public import TopComb.PLMfd.ManifoldLink
public import TopComb.PLMfd.BallLink
public import TopComb.Unknot.ConeBoundary

@[expose] public section

/-!
# Links of simplices at interior points are PL spheres

`TopComb.MW.PushOffK.isPLSphere_faceLink_of_interior`: in a finite triangulation `K` of a PL
`m`-manifold `M`, the link of a simplex `σ` whose vertices are interior points of `M` is a PL
`(m - #σ)`-sphere. This is used in step 1 of the general push-off (`TopComb.MW.GenPos.PushOffAll`).

Proof by induction on `#σ`, as in `TopComb.IsPLManifold.faceLink`:
* for a vertex, the link is the base of a cone neighbourhood at an interior point
  (`TopComb.IsPLInteriorPoint.isPLSphere_of_isConeNbhd`);
* `lk (v * τ) = lk (v, lk τ)` (`TopComb.faceLink_faceLink`), and every vertex link of a PL sphere is
  a PL sphere, since a sphere has no boundary (`TopComb.IsPLSphere.plManifoldBoundary_eq_empty`).
-/

noncomputable section

open Set Geometry

namespace TopComb.MW.PushOffK

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E]

/-- **Links of simplices at interior points are PL spheres.** -/
theorem isPLSphere_faceLink_of_interior {m : ℕ} {M : Set E} (hM : IsPLManifold m M)
    {K : SimplicialComplex ℝ E} (hK : Triangulates K M) :
    ∀ (n : ℕ) {σ : Finset E}, σ ∈ K.faces → σ.card = n + 1 →
      (∀ v ∈ σ, IsPLInteriorPoint m M v) → n + 2 ≤ m →
      IsPLSphere (m - σ.card) (TopComb.faceLink K σ).space := by
  intro n
  induction n with
  | zero =>
    intro σ hσ hcard hint hm
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hcard
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hv : v ∈ K.vertices := SimplicialComplex.mem_vertices.2 hσ
    have hvM : v ∈ M := hK.2 ▸ K.vertices_subset_space hv
    have := (hint v (Finset.mem_singleton_self v)).isPLSphere_of_isConeNbhd hvM
      (hM.isConeNbhd_vertexLink hK hv)
    simpa using this
  | succ n ih =>
    intro σ hσ hcard hint hm
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hσ
    set τ := σ.erase v
    have hvτ : v ∉ τ := Finset.notMem_erase v σ
    have hστ : insert v τ = σ := Finset.insert_erase hv
    have hτcard : τ.card = n + 1 := by rw [Finset.card_erase_of_mem hv, hcard]; rfl
    have hτK : τ ∈ K.faces := K.down_closed hσ (Finset.erase_subset v σ)
      (Finset.card_pos.1 (by omega))
    have hlk := ih hτK hτcard (fun w hw => hint w (Finset.mem_of_mem_erase hw)) (by omega)
    have hq : m - τ.card = (m - σ.card) + 1 := by omega
    rw [hq] at hlk
    have hvlk : v ∈ (TopComb.faceLink K τ).vertices := by
      rw [SimplicialComplex.mem_vertices]
      refine ⟨K.down_closed hσ (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v),
        Finset.disjoint_singleton_left.2 hvτ, ?_⟩
      rwa [Finset.singleton_union, hστ]
    have hb : v ∉ plManifoldBoundary (m - σ.card) (TopComb.faceLink K τ).space := by
      rw [hlk.plManifoldBoundary_eq_empty]; exact notMem_empty v
    have := hlk.isPLManifold.isPLSphere_vertexLink_of_notMem
      ⟨TopComb.finite_faces_faceLink hK.1 τ, rfl⟩ hvlk hb
    rwa [faceLink_faceLink hvτ, hστ] at this

end TopComb.MW.PushOffK
