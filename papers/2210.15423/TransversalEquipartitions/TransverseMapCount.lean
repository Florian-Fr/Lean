module

public import TopComb.Index.Dihedral.OddOrbits
public import TopComb.Manifold.RegularFiber

@[expose] public section

/-! # Isolated zeros of the transverse join map -/

noncomputable section

open Function Set TopComb TopComb.Dihedral

namespace TransversalEquipartitions

variable {n m e : ℕ} {F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ}
  {G : Pt n → Fin 2 → Fin e → ℝ}

/-- A join map transverse to zero on the unit sphere is a local homeomorphism at each zero when
source and target dimensions agree. Its zero set is finite by compactness. -/
theorem finite_joinZeros_and_isLocalHomeomorphOn_of_transverse (h : IsD4Map F G)
    (hdim : 2 * n = 3 * m + 2 * e)
    (hsmooth : ∀ z ∈ joinZeros F G,
      ContDiffAt ℝ 1 (fun w => (jn w, joinMap F G w)) z)
    (htrans : ∀ z ∈ joinZeros F G,
      Surjective (fderiv ℝ (fun w => (jn w, joinMap F G w)) z)) :
    (joinZeros F G).Finite ∧
      IsLocalHomeomorphOn (fun z : {z : Amb n // jn z = 1} => joinMap F G z)
        {z | joinMap F G z = 0} := by
  have hloc : IsLocalHomeomorphOn (fun z : {z : Amb n // jn z = 1} => joinMap F G z)
      {z | joinMap F G z = 0} := by
    apply isLocalHomeomorphOn_restrict_of_surjective_fderiv
    · rw [finrank_amb, Module.finrank_prod, Module.finrank_self, finrank_tgt]
      omega
    · exact fun z hz => hsmooth z.1 ⟨z.2, hz⟩
    · exact fun z hz => htrans z.1 ⟨z.2, hz⟩
  refine ⟨?_, hloc⟩
  let _ : CompactSpace {z : Amb n // jn z = 1} := isCompact_iff_compactSpace.mp isCompact_join
  let Z : Set {z : Amb n // jn z = 1} := {z | joinMap F G z = 0}
  have hZ : IsCompact Z := (isClosed_singleton.preimage
    ((continuous_joinMap h.continuous_F h.continuous_G).comp continuous_subtype_val)).isCompact
  have hImage : (fun z : {z : Amb n // jn z = 1} => joinMap F G z) '' Z ⊆ {0} := by
    rintro _ ⟨z, hz, rfl⟩
    exact mem_singleton_iff.mpr hz
  have hZfin : Z.Finite := hZ.finite (hloc.isDiscrete_of_image
    ((Set.finite_singleton 0).subset hImage).isDiscrete)
  have hEq : Subtype.val '' Z = joinZeros F G := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.2, hw⟩
    · intro hz
      exact ⟨⟨z, hz.1⟩, hz.2, rfl⟩
  rw [← hEq]
  exact hZfin.image _

/-- The zero count following Proposition 6.6, from transversality and the sign condition on the
diagonal. In particular the argument applies when the number of test-map summands is two. -/
theorem odd_ncard_joinZeros_of_transverse {s c : ℕ} (hs : 1 ≤ s) (hm : m = 2 ^ s)
    (hc : c = 3 * 2 ^ (s - 1)) (hn : n = c + e) (h : IsD4Map F G) (hshield : IsShielded F)
    (hskel : ∀ z ∈ joinSkeleton n, joinMap F G z ≠ 0)
    (hsmooth : ∀ z ∈ joinZeros F G, ContDiffAt ℝ 1 (fun w => (jn w, joinMap F G w)) z)
    (htrans : ∀ z ∈ joinZeros F G, Surjective (fderiv ℝ (fun w => (jn w, joinMap F G w)) z)) :
    ∃ k, Odd k ∧ (joinZeros F G).ncard = 8 * k := by
  subst n
  have hs' : s = s - 1 + 1 := by omega
  have hdim : 2 * (c + e) = 3 * m + 2 * e := by
    rw [hm, hc, hs', pow_succ, Nat.add_sub_cancel]
    ring
  obtain ⟨hfin, hloc⟩ := finite_joinZeros_and_isLocalHomeomorphOn_of_transverse h hdim hsmooth htrans
  exact exists_odd_ncard_joinZeros_of_isShielded hs hm hc h hshield hskel hfin hloc

end TransversalEquipartitions
