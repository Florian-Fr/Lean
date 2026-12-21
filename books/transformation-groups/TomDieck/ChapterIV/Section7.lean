module

public import TopComb.BurnsideRing.Idempotents

/-!
# Chapter IV, Section 7: idempotent elements (finite groups)

T. tom Dieck, *Transformation Groups*, IV §7, pp. 266–269, for finite groups `G`. For finite `G`
the space of subgroups is discrete and `C'(G) = C(G)` is the ring of all functions on conjugacy
classes; `TopComb.solvableResidual H` is `H_s`, the last term of the derived series of `H`.
-/

@[expose] public section

open MulAction TopComb TopComb.BurnsideRing

namespace TomDieck

variable {G : Type*} [Group G] [Finite G]

/-- **IV(7.1)** for finite `G`: an idempotent `e ∈ C(G)` (a function with values in `{0, 1}`) lies
in `A(G)` if and only if `e(H) = e(H_s)` for all subgroups `H`. -/
theorem proposition_IV_7_1 (e : OrbitType G → ℤ) (he : ∀ o, e o = 0 ∨ e o = 1) :
    e ∈ Set.range (ghostHom : BurnsideRing G →+* _) ↔
      ∀ H : Subgroup G, e (OrbitType.mk H) = e (OrbitType.mk (solvableResidual H)) := by
  rw [idempotent_mem_range_iff e he]
  refine ⟨fun h H => by rw [h, OrbitType.sres_mk], fun h o => ?_⟩
  induction o using OrbitType.ind with | h H => ?_
  rw [h, OrbitType.sres_mk]

open scoped Classical in
/-- **IV(7.6)**: for a finite group `G`, the indecomposable idempotents of `A(G)` correspond
bijectively to the conjugacy classes of perfect subgroups of `G`; the class `(P)` goes to the
idempotent `e_P` with `φ_H(e_P) = 1` if `(H_s) = (P)` and `0` otherwise. -/
theorem proposition_IV_7_6 :
    ∃ f : {o : OrbitType G // ⁅o.out, o.out⁆ = o.out} →
        {e : BurnsideRing G // IsIndecomposableIdempotent e},
      Function.Bijective f ∧ ∀ P H, mark H (f P).1 =
        if OrbitType.mk (solvableResidual H) = P.1 then 1 else 0 := by
  classical
  have hP : ∀ o : OrbitType G, ⁅o.out, o.out⁆ = o.out ↔ o.sres = o := by
    intro o
    constructor
    · intro h
      rw [OrbitType.sres, solvableResidual_of_perfect h, OrbitType.mk_out]
    · intro h
      have h' : OrbitType.mk (solvableResidual o.out) = OrbitType.mk o.out := by
        rw [OrbitType.mk_out]; exact h
      obtain ⟨g, hg⟩ := OrbitType.mk_eq_mk_iff.mp h'
      have hc := derivedIter_conj g (solvableResidual o.out) 1
      simp only [derivedIter_succ, derivedIter_zero] at hc
      rw [← hg, hc, commutator_solvableResidual]
  let e : {o : OrbitType G // ⁅o.out, o.out⁆ = o.out} ≃ PerfectClass G :=
    Equiv.subtypeEquivRight hP
  refine ⟨fun P => ⟨primitiveIdempotent (e P),
      isIndecomposableIdempotent_primitiveIdempotent (e P)⟩,
    bijective_primitiveIdempotent.comp e.bijective, fun P H => ?_⟩
  rw [← ghostHom_apply_mk, ghostHom_primitiveIdempotent]
  by_cases h : OrbitType.mk (solvableResidual H) = P.1
  · rw [primitiveFun_of_eq (by rw [OrbitType.sres_mk]; exact h)]
    simp [h]
  · rw [primitiveFun_of_ne (by rw [OrbitType.sres_mk]; exact h)]
    simp [h]

/-- **IV(7.7)** (A. Dress) for finite `G`: `G` is solvable if and only if `0` and `1` are the only
idempotents in `A(G)`. -/
theorem proposition_IV_7_7 :
    Group.IsSolvable G ↔ ∀ e : BurnsideRing G, IsIdempotentElem e → e = 0 ∨ e = 1 :=
  isSolvable_iff_idempotents

end TomDieck
