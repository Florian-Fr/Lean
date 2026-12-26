import TopComb.TransformationGroups.SliceTheorem

/-!
# The slice theorem for compact Lie groups

Let a compact Lie group `G` act continuously on a completely regular Hausdorff space `X`, for
example on a manifold, and let `x` be a point with isotropy group `G_x`. A slice at `x` is a set `S`
containing `x` and invariant under `G_x` such that `[g, s] ↦ g • s` is a homeomorphism from
`G ×_{G_x} S` to an open neighborhood of the orbit of `x`. By the slice theorem
(`TopComb.exists_isSlice_of_lieGroup`) there is a slice at every point.

The first argument of the theorem is the model with corners of the Lie group, `𝓡 1` for the circle.
-/

open MulAction TopComb Topology
open scoped Manifold

/-- Near a point with trivial isotropy group an action of the circle is a product: there is a set
`S` containing `x` such that `(z, s) ↦ z • s` is a homeomorphism from `S¹ × S` to an open subset
of `X`. -/
example {X : Type*} [TopologicalSpace X] [T2Space X] [CompletelyRegularSpace X] [MulAction Circle X]
    [ContinuousSMul Circle X] (x : X) (hx : stabilizer Circle x = ⊥) :
    ∃ S : Set X, x ∈ S ∧ IsOpenEmbedding fun p : Circle × S => p.1 • (p.2 : X) := by
  obtain ⟨S, hS⟩ := exists_isSlice_of_lieGroup (G := Circle) (𝓡 1) x
  refine ⟨S, hS.mem, ?_⟩
  -- the slice as a set with an action of the isotropy group, and the tube of the slice
  let T : SubMulAction (stabilizer Circle x) X := ⟨S, fun g _ hs => hS.smul_mem g.2 hs⟩
  have hT : IsOpenEmbedding (TwistedProduct.twistedSMul T) := (hS.isTube T).isOpenEmbedding
  -- as the isotropy group is trivial, the quotient map `S¹ × S → S¹ ×_{G_x} S` is injective
  have hq := TwistedProduct.isOpenQuotientMap_mk' (H := stabilizer Circle x) (A := T)
  have hmap : (fun p : Circle × S => p.1 • (p.2 : X)) =
      TwistedProduct.twistedSMul T ∘ TwistedProduct.mk' :=
    funext fun p => (TwistedProduct.twistedSMul_mk (S := T) p.1 p.2).symm
  rw [hmap]
  refine hT.comp (.of_continuous_injective_isOpenMap hq.continuous ?_ hq.isOpenMap)
  rintro ⟨g, s⟩ ⟨g', s'⟩ h
  obtain ⟨k, hg, hs⟩ := TwistedProduct.mk_eq_mk_iff.1 h
  have hk : k = 1 := Subtype.ext (Subgroup.mem_bot.1 (hx ▸ k.2))
  rw [hk] at hg hs
  exact Prod.ext (by simpa using hg.symm) (by simpa using hs)
