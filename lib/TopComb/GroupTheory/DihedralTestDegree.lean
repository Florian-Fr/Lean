module

public import TopComb.GroupTheory.DihedralTestGroup
public import TopComb.GroupTheory.DihedralTestEigen

/-!
# Irreducible dimensions for a dihedral 2-group

For a representation nontrivial on the central involution, no reflection can
act by a scalar. Every reflection fixes a nonzero vector. That vector and
its rotate span an invariant subspace, which by simplicity is the whole
representation. Each reflection therefore fixes a line in a plane.
-/

@[expose] public section

noncomputable section

namespace TopComb.BorelSmith.Dihedral

open CategoryTheory Subgroup Module
open scoped Classical

variable {G : Type*} [Group G] [Fintype G] {a s z : G} {k : Type*} [Field k]
  (D : Frame a s z) (hG : IsPGroup 2 G) (V : FDRep k G)

include D hG in
theorem reflection_noncommute (hz : z ∉ V.ρ.ker) {g : G} (hg : g ∉ zpowers a) :
    ¬ Commute (V.ρ g) (V.ρ a) := by
  intro h
  have h1 : V.ρ a * V.ρ g = V.ρ a⁻¹ * V.ρ g := by
    rw [← h.eq, ← map_mul, ← map_mul, (D.inv g hg).2]
  have h2 := congrArg (· * V.ρ g⁻¹) h1
  rw [mul_assoc, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one, mul_one] at h2
  have ha : a ^ 2 ∈ V.ρ.ker := by
    apply MonoidHom.mem_ker.mpr
    rw [sq, map_mul]
    exact (congrArg (· * V.ρ a) h2).trans (by rw [← map_mul, inv_mul_cancel, map_one])
  exact hz ((zpowers_le.mpr ha) (D.contains_central hG (npow_mem_zpowers a 2) D.rot))

include D hG in
theorem reflection_fixed (hz : z ∉ V.ρ.ker) {g : G} (hg : g ∉ zpowers a) :
    ∃ v : V, v ≠ 0 ∧ V.ρ g v = v := by
  have he : ∃ w : V, V.ρ g w + w ≠ 0 := by
    by_contra! h
    have hn : V.ρ g = -1 := by
      ext w
      exact eq_neg_of_add_eq_zero_left (h w)
    apply reflection_noncommute D hG V hz hg
    rw [hn]
    exact (Commute.one_left _).neg_left
  obtain ⟨w, hw⟩ := he
  refine ⟨_, hw, ?_⟩
  rw [map_add, ← mul_apply_eq_comp, ← map_mul, ← sq, (D.inv g hg).1, map_one,
    one_apply_eq_self, add_comm]

omit [Fintype G] in
theorem stable_pair (a g : G) (v : V) (hv : V.ρ g v = v)
    (hg : g * a = a⁻¹ * g) (c : k) (hc : ∀ w : V, V.ρ a w + V.ρ a⁻¹ w = c • w) :
    let P := Submodule.span k ({v, V.ρ a v} : Set V)
    ∀ w ∈ P, V.ρ a w ∈ P ∧ V.ρ g w ∈ P := by
  intro P w hw
  have h1 : v ∈ P := Submodule.subset_span (by simp)
  have h2 : V.ρ a v ∈ P := Submodule.subset_span (by simp)
  have hi : V.ρ a⁻¹ v ∈ P := by
    rw [eq_sub_of_add_eq' (hc v)]
    exact P.sub_mem (P.smul_mem c h1) h2
  have ha : V.ρ a (V.ρ a v) ∈ P := by
    rw [eq_sub_of_add_eq (hc (V.ρ a v)), ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel,
      map_one, one_apply_eq_self]
    exact P.sub_mem (P.smul_mem c h2) h1
  have hs : V.ρ g (V.ρ a v) ∈ P := by
    rw [← mul_apply_eq_comp, ← map_mul, hg, map_mul, mul_apply_eq_comp, hv]
    exact hi
  obtain ⟨i, j, rfl⟩ := Submodule.mem_span_pair.mp hw
  rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, hv]
  exact ⟨P.add_mem (P.smul_mem i h2) (P.smul_mem j ha),
    P.add_mem (P.smul_mem i h1) (P.smul_mem j hs)⟩

variable [Algebra ℝ k] [Algebra k ℂ] [IsScalarTower ℝ k ℂ]

include D hG in
theorem degree_le [Simple V] (hz : z ∉ V.ρ.ker) : finrank k V ≤ 2 := by
  have hi := FDRep.isIrreducible_of_simple V
  have hcomm (g : G) : Commute g a ∨ g * a = a⁻¹ * g := by
    by_cases hg : g ∈ zpowers a
    · obtain ⟨m, rfl⟩ := mem_zpowers_iff.mp hg
      exact .inl ((Commute.refl a).zpow_left m)
    exact .inr (D.inv g hg).2
  obtain ⟨c, hc⟩ := rotation_scalar V a hcomm
  obtain ⟨v, hv, hs⟩ := reflection_fixed D hG V hz D.ref
  let P := Submodule.span k ({v, V.ρ a v} : Set V)
  have hp := stable_pair V a s v hs (D.inv s D.ref).2 c hc
  have ha (m : ℕ) (w : V) (hw : w ∈ P) : V.ρ (a ^ m) w ∈ P := by
    induction m with
    | zero => rwa [pow_zero, map_one, one_apply_eq_self]
    | succ m ih =>
      rw [pow_succ', map_mul, mul_apply_eq_comp]
      exact (hp _ ih).1
  have hstable (g : G) (w : V) (hw : w ∈ P) : V.ρ g w ∈ P := by
    by_cases hg : g ∈ zpowers a
    · obtain ⟨m, rfl⟩ := mem_powers_iff_mem_zpowers.mpr hg
      exact ha m w hw
    obtain ⟨m, hm⟩ := mem_powers_iff_mem_zpowers.mpr (D.prod g s hg D.ref)
    change a ^ m = g * s at hm
    have he : a ^ m * s = g := by rw [hm, mul_assoc, ← sq, (D.inv s D.ref).1, mul_one]
    rw [← he, map_mul, mul_apply_eq_comp]
    exact ha _ _ (hp _ hw).2
  let S : Subrepresentation V.ρ := ⟨P, hstable⟩
  have ht : S = ⊤ := (eq_bot_or_eq_top S).resolve_left fun h => by
    have hv' : v ∈ S.toSubmodule := Submodule.subset_span (by simp)
    rw [h, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hv'
    exact hv hv'
  have he : P = ⊤ := congrArg Subrepresentation.toSubmodule ht
  have hle : finrank k P ≤ ({v, V.ρ a v} : Set V).ncard :=
    finrank_span_le_ncard _ (by simp)
  rw [he, finrank_top] at hle
  exact hle.trans ((Set.ncard_insert_le _ _).trans (by simp))

variable [CharZero k]

include D hG in
/-- Each reflection fixes a line in a two-dimensional irreducible whenever
the central involution acts nontrivially. -/
theorem reflection_table [Simple V] (hz : z ∉ V.ρ.ker) {g : G} (hg : g ∉ zpowers a) :
    finrank k V = 2 ∧ table V (zpowers g) = 1 := by
  let P := Representation.invariants (V.ρ.comp (zpowers g).subtype)
  have hlt : finrank k P < finrank k V := by
    apply Submodule.finrank_lt
    intro h
    have h1 : V.ρ g = 1 := by
      ext w
      have hw : w ∈ P := by rw [h]; exact Submodule.mem_top
      exact hw ⟨g, mem_zpowers g⟩
    apply reflection_noncommute D hG V hz hg
    rw [h1]
    exact Commute.one_left _
  obtain ⟨v, hv, he⟩ := reflection_fixed D hG V hz hg
  have hv' : v ∈ P := by
    intro x
    obtain ⟨m, hm⟩ := mem_powers_iff_mem_zpowers.mpr x.property
    change g ^ m = x.val at hm
    change V.ρ x.val v = v
    rw [← hm]
    clear hm
    induction m with
    | zero => rw [pow_zero, map_one, one_apply_eq_self]
    | succ m ih => rw [pow_succ', map_mul, mul_apply_eq_comp, ih, he]
  have hne : finrank k P ≠ 0 := by
    rw [Ne, Submodule.finrank_eq_zero]
    intro h
    rw [h, Submodule.mem_bot] at hv'
    exact hv hv'
  have hle := degree_le D hG V hz
  rw [table, dim_of]
  change finrank k V = 2 ∧ (finrank k P : ℤ) = 1
  omega

end TopComb.BorelSmith.Dihedral
