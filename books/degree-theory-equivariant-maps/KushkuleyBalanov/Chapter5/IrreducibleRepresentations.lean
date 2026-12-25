module

public import KushkuleyBalanov.Chapter5.SemidirectProducts
public import Mathlib.RepresentationTheory.Induced

/-!
# Chapter 5, Example 5.5. The irreducible representations of a semidirect product

Let `G = PQ` be the semidirect product of Example 5.5 (pp. 114–115), with a normal subgroup `P` of
prime order `p` and a subgroup `Q` of prime order `q` which is equal to its normalizer. Every
irreducible complex representation of `G` on which `P` acts nontrivially is induced by a faithful
one-dimensional representation of `P`. Together with `example_5_5_induced` this describes the
representations denoted by `U` in the text. The irreducible representations on which `P` acts
trivially are those of the group `G/P` of order `q`.
-/

@[expose] public section

noncomputable section

open Module TopComb

namespace KushkuleyBalanov

/-- A nonzero finite-dimensional representation contains an irreducible subrepresentation. -/
theorem exists_isIrreducible_subrepresentation {k G V : Type*} [Field k] [Monoid G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Nontrivial V]
    (ρ : Representation k G V) :
    ∃ S : Subrepresentation ρ, S.toRepresentation.IsIrreducible := by
  classical
  have h : ∃ n, ∃ S : Subrepresentation ρ, S ≠ ⊥ ∧ finrank k S.toSubmodule = n :=
    ⟨_, ⊤, fun h => bot_ne_top (congrArg Subrepresentation.toSubmodule h).symm, rfl⟩
  obtain ⟨S, hS, hn⟩ := Nat.find_spec h
  have hb : (⊥ : Submodule k S.toSubmodule) ≠ ⊤ := fun h' => hS (by
    refine Subrepresentation.toSubmodule_injective ((Submodule.eq_bot_iff _).mpr fun v hv => ?_)
    have : (⟨v, hv⟩ : S.toSubmodule) ∈ (⊥ : Submodule k S.toSubmodule) := h' ▸ Submodule.mem_top
    exact congrArg Subtype.val ((Submodule.mem_bot k).mp this))
  have : Nontrivial (Subrepresentation S.toRepresentation) :=
    ⟨⊥, ⊤, fun h' => hb (congrArg Subrepresentation.toSubmodule h')⟩
  refine ⟨S, IsSimpleOrder.mk fun T => or_iff_not_imp_left.mpr fun hT => ?_⟩
  let T' : Subrepresentation ρ :=
    { toSubmodule := T.toSubmodule.map S.toSubmodule.subtype
      apply_mem_toSubmodule := by
        rintro g _ ⟨v, hv, rfl⟩
        exact ⟨S.toRepresentation g v, T.apply_mem_toSubmodule g hv, rfl⟩ }
  have hd : finrank k T'.toSubmodule = finrank k T.toSubmodule :=
    Submodule.finrank_map_subtype_eq _ _
  have hT' : T' ≠ ⊥ := fun h' => hT (by
    refine Subrepresentation.toSubmodule_injective (Submodule.finrank_eq_zero.mp ?_)
    rw [← hd, h']
    exact finrank_bot k V)
  have hle := Nat.find_min' h ⟨T', hT', rfl⟩
  rw [← hn, hd] at hle
  exact Subrepresentation.toSubmodule_injective
    (Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hle))

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {G : Type} [Group G] {P Q : Subgroup G}

/-- **Example 5.5, the irreducible representations** (pp. 114–115). Every irreducible complex
representation of `G` on which `P` acts nontrivially is induced by a faithful one-dimensional
representation of `P`. -/
theorem example_5_5_irreducible (h : IsPrimeSemidirect p q P Q) {V : Type} [AddCommGroup V]
    [Module ℂ V] (ρ : Representation ℂ G V) [ρ.IsIrreducible] (hP : ∃ g ∈ P, ρ g ≠ 1) :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Module ℂ A) (τ : Representation ℂ P A),
      finrank ℂ A = 1 ∧ Function.Injective τ ∧
      Nonempty (ρ.Equiv (Representation.ind P.subtype τ)) := by
  have hp := (Fact.out : p.Prime)
  have := h.finite hp.pos (Fact.out : q.Prime).pos
  have : FiniteDimensional ℂ V := inferInstanceAs (FiniteDimensional ℂ ρ.asModule)
  have hf := h.eq_zero_of_isIrreducible ρ hP
  have : Nontrivial V := by
    obtain ⟨g, -, hg⟩ := hP
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    exact hg (LinearMap.ext fun v => Subsingleton.elim _ _)
  let σ : Representation ℂ P V := ρ.comp P.subtype
  obtain ⟨S, hS⟩ := exists_isIrreducible_subrepresentation σ
  have : IsCyclic P := isCyclic_of_prime_card h.card_left
  have : IsMulCommutative P := inferInstance
  have hA : finrank ℂ S.toSubmodule = 1 :=
    Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative S.toRepresentation
  have : Nontrivial S.toSubmodule := nontrivial_of_finrank_pos (R := ℂ) (by omega)
  obtain ⟨s, hs⟩ := exists_ne (0 : S.toSubmodule)
  have hτ : Function.Injective S.toRepresentation := by
    refine (injective_iff_map_eq_one _).mpr fun g hg => ?_
    by_contra h1
    refine hs (Subtype.ext (hf g g.2 (fun h' => h1 (Subtype.ext h')) s ?_))
    exact congrArg Subtype.val (LinearMap.congr_fun hg s)
  refine ⟨S.toSubmodule, inferInstance, inferInstance, S.toRepresentation, hA, hτ, ?_⟩
  obtain ⟨-, hi, -⟩ := h.induced_properties S.toRepresentation hA hτ
    (Representation.ind P.subtype S.toRepresentation) (.refl _)
  let i : Rep.of S.toRepresentation ⟶ Rep.res P.subtype (Rep.of ρ) :=
    Rep.ofHom ⟨S.toSubmodule.subtype, fun g => rfl⟩
  let F := (Rep.indResHomEquiv P.subtype (Rep.of S.toRepresentation) (Rep.of ρ)).symm i
  have hF : F.hom ≠ 0 := fun h0 => by
    have h1 : F = 0 := Rep.hom_ext h0
    have h2 : i = 0 := by
      rw [← LinearEquiv.apply_symm_apply (Rep.indResHomEquiv P.subtype _ _) i]
      exact (congrArg _ h1).trans (map_zero _)
    exact hs (Subtype.ext (LinearMap.congr_fun (congrArg (fun f => f.hom.toLinearMap) h2) s))
  have hb := (Representation.IsIrreducible.bijective_or_eq_zero F.hom).resolve_right hF
  exact ⟨(Representation.IntertwiningMap.ofBijective F.hom hb).symm⟩

end KushkuleyBalanov
