module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.RepresentationTheory.PGroupInvariants

/-!
# Filtrations with trivial one-dimensional quotients for `p`-groups in characteristic `p`

A finite-dimensional representation `V` of a finite `p`-group `G` over a field `k` of
characteristic `p` has a filtration `0 = M₀ ⊆ M₁ ⊆ ⋯ ⊆ M_d = V`, `d = dim V`, by
`G`-invariant subspaces with `M_{i+1} = M_i + k v` for a vector `v ∉ M_i` that `G` fixes modulo
`M_i`: the quotients `M_{i+1}/M_i` are one-dimensional with trivial action
(`TopComb.exists_trivialFiltration_of_isPGroup`). The proof adds, one at a time, an invariant
vector of the quotient representation `V ⧸ M_i`, which exists because `G` is a `p`-group in
characteristic `p` (`Representation.invariants_ne_bot_of_forall_pow_eq_one`).

This is the lemma used by T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Lemma
III.(6.11), p. 220, for the group ring `𝔽_p[ℤ/p]`.
-/

@[expose] public section

namespace TopComb

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

/-- `M` is a **filtration of length `m` from `W` to `V` with trivial one-dimensional steps** for
the representation `ρ`: `M 0 = W`, `M m = ⊤`, every `M i` is `G`-invariant, and for `i < m`,
`M (i + 1) = M i ⊔ k v` for some `v ∉ M i` with `ρ g v - v ∈ M i` for all `g`. -/
def IsTrivialFiltration (ρ : Representation k G V) (W : Submodule k V) (m : ℕ)
    (M : ℕ → Submodule k V) : Prop :=
  M 0 = W ∧ M m = ⊤ ∧ (∀ i (g : G), M i ≤ (M i).comap (ρ g)) ∧
    ∀ i < m, ∃ v ∉ M i, M (i + 1) = M i ⊔ k ∙ v ∧ ∀ g : G, ρ g v - v ∈ M i

variable (p : ℕ) [Fact p.Prime] [CharP k p] [Finite G]

/-- The induction behind `TopComb.exists_trivialFiltration_of_isPGroup`: from every invariant
subspace `W` of codimension `m` there is a filtration of length `m` up to `V` with trivial
one-dimensional steps. -/
theorem exists_isTrivialFiltration_of_isPGroup (hG : IsPGroup p G) [FiniteDimensional k V]
    (ρ : Representation k G V) :
    ∀ m (W : Submodule k V), (∀ g : G, W ≤ W.comap (ρ g)) →
      Module.finrank k W + m = Module.finrank k V →
        ∃ M : ℕ → Submodule k V, IsTrivialFiltration ρ W m M := by
  intro m
  induction m with
  | zero =>
    intro W hW hdim
    refine ⟨fun _ => W, rfl, Submodule.eq_top_of_finrank_eq (by simpa using hdim),
      fun _ g => hW g, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ m ih =>
    intro W hW hdim
    have hne : W ≠ ⊤ := by
      rintro rfl
      rw [finrank_top] at hdim
      omega
    have : Nontrivial (V ⧸ W) := Submodule.Quotient.nontrivial_iff.mpr hne
    set ρ' := ρ.quotient W hW
    have hρ' : ∀ g : G, ∃ n : ℕ, ρ' g ^ p ^ n = 1 := fun g => by
      obtain ⟨n, hn⟩ := hG g
      exact ⟨n, by rw [← map_pow, hn, map_one]⟩
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp
      (Representation.invariants_ne_bot_of_forall_pow_eq_one p ρ' hρ')
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective W x
    have hvW : v ∉ W := fun h => hx0 ((Submodule.Quotient.mk_eq_zero W).mpr h)
    have hfix : ∀ g : G, ρ g v - v ∈ W := fun g => by
      have := hx g
      rw [← Submodule.Quotient.eq]
      simpa [ρ'] using this
    set W' := W ⊔ k ∙ v
    have hW' : ∀ g : G, W' ≤ W'.comap (ρ g) := fun g => by
      refine sup_le (le_trans (hW g) (Submodule.comap_mono le_sup_left)) ?_
      rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Submodule.mem_comap]
      have h1 : ρ g v = (ρ g v - v) + v := by abel
      rw [h1]
      exact add_mem (Submodule.mem_sup_left (hfix g))
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))
    have hv0 : v ≠ 0 := by
      rintro rfl
      exact hvW W.zero_mem
    have hdisj : W ⊓ k ∙ v = ⊥ := by
      rw [← disjoint_iff]
      exact (Submodule.disjoint_span_singleton' hv0).mpr hvW
    have hdim' : Module.finrank k W' + m = Module.finrank k V := by
      have h : Module.finrank k W' + Module.finrank k ↥(W ⊓ k ∙ v) = _ :=
        Submodule.finrank_sup_add_finrank_inf_eq W (k ∙ v)
      rw [hdisj, finrank_bot, finrank_span_singleton hv0] at h
      omega
    obtain ⟨M, hM0, hMm, hMinv, hMstep⟩ := ih W' hW' hdim'
    refine ⟨fun i => if i = 0 then W else M (i - 1), by simp, by simpa using hMm, ?_, ?_⟩
    · intro i g
      by_cases hi : i = 0
      · simpa [hi] using hW g
      · simpa [hi] using hMinv (i - 1) g
    · intro i hi
      by_cases hi0 : i = 0
      · subst hi0
        exact ⟨v, by simpa using hvW, by simp [hM0, W'], by simpa using hfix⟩
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        obtain ⟨w, hw, hstep, hwfix⟩ := hMstep j (by omega)
        exact ⟨w, by simpa using hw, by simpa using hstep, by simpa using hwfix⟩

/-- **A `p`-group in characteristic `p` has a filtration with trivial one-dimensional
quotients** (tom Dieck, *Transformation Groups*, Lemma III.(6.11), p. 220, for `𝔽_p[ℤ/p]`): a
finite-dimensional representation `V` of a finite `p`-group over a field of characteristic `p`
has `G`-invariant subspaces `0 = M₀ ⊆ ⋯ ⊆ M_d = V`, `d = dim V`, with
`M_{i+1} = M_i + k v`, `v ∉ M_i` fixed by `G` modulo `M_i`. -/
theorem exists_trivialFiltration_of_isPGroup (hG : IsPGroup p G) [FiniteDimensional k V]
    (ρ : Representation k G V) :
    ∃ M : ℕ → Submodule k V, IsTrivialFiltration ρ ⊥ (Module.finrank k V) M :=
  exists_isTrivialFiltration_of_isPGroup p hG ρ _ ⊥ (fun _ => bot_le) (by simp)

end TopComb
