module

public import TopComb.Nerve.Stable

/-!
# A complex covered by two contractible subcomplexes

**Lemma 3.4 of arXiv:1410.4336** (a simple version of Björner, *Topological methods*, Handbook of
Combinatorics (1995), Lemma 10.4(ii); the same statement is Lemma 3.3 of arXiv:1007.0418): if a
simplicial complex `K` is the union of two contractible subcomplexes `K₁` and `K₂`, then
`K ≃ Σ(K₁ ∩ K₂)`. Here `Σ` is the simplicial suspension `· * S⁰`
(`TopComb.Nerve.suspension`), so the suspension of the void complex is `S⁰`.

The proof works inside `K * S⁰`, with cone points `a = inr false` and `b = inr true` and
`A = K₁ ⊓ K₂`, by four applications of the gluing lemma:
`|K| ≃ |K ∪ aK₁| ≃ |K ∪ aK₁ ∪ bK₂| = |aK₁ ∪ bK₂| ≃ |aA ∪ bK₂| ≃ |aA ∪ bA| = |ΣA|`.
No finiteness is needed. The stable form (`TopComb.Nerve.stablyEquiv_suspension_inf`) applies this
to `K * L = (K₁ * L) ∪ (K₂ * L)`.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex ContinuousMap

namespace TopComb.Nerve

variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
theorem mem_sup_iff {P Q : PreAbstractSimplicialComplex ι} {s : Finset ι} :
    s ∈ P ⊔ Q ↔ s ∈ P ∨ s ∈ Q :=
  Iff.rfl

omit [DecidableEq ι] in
theorem not_mem_bot {s : Finset ι} : s ∉ (⊥ : PreAbstractSimplicialComplex ι) :=
  fun h => h

section BoolSide

variable {r : Finset Bool}

theorem eq_empty_or_mem_bot_iff : (r = ∅ ∨ r ∈ (⊥ : PreAbstractSimplicialComplex Bool)) ↔ r = ∅ :=
  ⟨fun h => h.resolve_right not_mem_bot, Or.inl⟩

theorem eq_empty_or_mem_simplex_iff (b : Bool) : (r = ∅ ∨ r ∈ simplex {b}) ↔ r ⊆ {b} := by
  rw [mem_simplex]
  constructor
  · rintro (rfl | ⟨-, h⟩)
    · exact Finset.empty_subset _
    · exact h
  · intro h
    rcases r.eq_empty_or_nonempty with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', h⟩

theorem eq_empty_or_mem_sphereZero_iff :
    (r = ∅ ∨ r ∈ sphereZero) ↔ r ⊆ {false} ∨ r ⊆ {true} := by
  rw [mem_sphereZero, Finset.subset_singleton_iff, Finset.subset_singleton_iff]
  tauto

theorem eq_empty_of_subset_false_true (h₁ : r ⊆ {false}) (h₂ : r ⊆ {true}) : r = ∅ := by
  ext b
  simp only [Finset.notMem_empty, iff_false]
  intro hb
  have := h₁ hb
  have := h₂ hb
  simp_all

end BoolSide

/-- The join with a one-vertex simplex is a cone. -/
theorem isCone_join_simplex (X : PreAbstractSimplicialComplex ι) (b : Bool) :
    IsCone (X.join (simplex {b})) (Sum.inr b) where
  apex_mem := by
    rw [PreAbstractSimplicialComplex.mem_join_iff]
    refine ⟨Finset.singleton_nonempty _, Or.inl (by ext; simp), Or.inr ?_⟩
    rw [mem_simplex]
    exact ⟨⟨b, by simp⟩, by intro c; simp⟩
  insert_mem s hs := by
    rw [PreAbstractSimplicialComplex.mem_join_iff] at hs ⊢
    obtain ⟨-, hl, hr⟩ := hs
    refine ⟨Finset.insert_nonempty _ _, by rwa [Finset.toLeft_insert_inr], Or.inr ?_⟩
    rw [Finset.toRight_insert_inr, mem_simplex]
    rw [eq_empty_or_mem_simplex_iff] at hr
    exact ⟨Finset.insert_nonempty _ _, Finset.insert_subset (Finset.mem_singleton_self b) hr⟩

theorem contractibleSpace_join_simplex (X : PreAbstractSimplicialComplex ι) (b : Bool) :
    ContractibleSpace (Poly (X.join (simplex {b}))) :=
  contractibleSpace_poly_top_of_isCone (isCone_join_simplex X b)

/-- **Lemma 3.4 of arXiv:1410.4336** (Björner, *Topological methods*, Lemma 10.4(ii); Lemma 3.3 of
arXiv:1007.0418), with the simplicial suspension: if `P = K₁ ⊔ K₂` with `|K₁|` and `|K₂|`
contractible, then `|P| ≃ |Σ(K₁ ⊓ K₂)|`. `K₁ ⊓ K₂` may be void; then `Σ` of it is `S⁰`. -/
theorem nonempty_homotopyEquiv_suspension_inf {P K₁ K₂ : PreAbstractSimplicialComplex ι}
    (hcov : K₁ ⊔ K₂ = P) [ContractibleSpace (Poly K₁)] [ContractibleSpace (Poly K₂)] :
    Nonempty (Poly P ≃ₕ Poly (suspension (K₁ ⊓ K₂))) := by
  classical
  subst hcov
  set A := K₁ ⊓ K₂
  let a : PreAbstractSimplicialComplex Bool := simplex {false}
  let b : PreAbstractSimplicialComplex Bool := simplex {true}
  let P' := (K₁ ⊔ K₂).join (⊥ : PreAbstractSimplicialComplex Bool)
  let A₁ := K₁.join a
  let B₂ := K₂.join b
  let C := A.join a
  let D := A.join b
  have hF := fun (r : Finset Bool) => @eq_empty_of_subset_false_true r
  have hE := fun (r : Finset Bool) (c : Bool) (h : r = ∅) => (h ▸ Finset.empty_subset {c} :
    r ⊆ {c})
  -- the lattice identities, checked face by face
  have e₁ : P' ⊓ A₁ = K₁.join ⊥ := by
    refine SetLike.ext fun τ => ?_
    simp only [mem_inf, PreAbstractSimplicialComplex.mem_join_iff, mem_sup_iff,
      eq_empty_or_mem_bot_iff, eq_empty_or_mem_simplex_iff, P', A₁, a]
    have := hE τ.toRight false
    tauto
  have e₂ : (P' ⊔ A₁) ⊓ B₂ = K₂.join ⊥ := by
    refine SetLike.ext fun τ => ?_
    simp only [mem_inf, PreAbstractSimplicialComplex.mem_join_iff, mem_sup_iff,
      eq_empty_or_mem_bot_iff, eq_empty_or_mem_simplex_iff, P', A₁, B₂, a, b]
    have := hE τ.toRight false
    have := hE τ.toRight true
    have := hF τ.toRight
    tauto
  have e₃ : (C ⊔ B₂) ⊓ A₁ = C := by
    refine SetLike.ext fun τ => ?_
    simp only [mem_inf, PreAbstractSimplicialComplex.mem_join_iff, mem_sup_iff,
      eq_empty_or_mem_simplex_iff, A₁, B₂, C, a, b, A]
    have := hE τ.toRight false
    have := hE τ.toRight true
    have := hF τ.toRight
    tauto
  have e₄ : (C ⊔ B₂) ⊔ A₁ = (P' ⊔ A₁) ⊔ B₂ := by
    refine SetLike.ext fun τ => ?_
    simp only [PreAbstractSimplicialComplex.mem_join_iff, mem_sup_iff, mem_inf,
      eq_empty_or_mem_bot_iff, eq_empty_or_mem_simplex_iff, A₁, B₂, C, a, b, P', A]
    have := hE τ.toRight false
    have := hE τ.toRight true
    tauto
  have e₅ : (C ⊔ D) ⊓ B₂ = D := by
    refine SetLike.ext fun τ => ?_
    simp only [mem_inf, PreAbstractSimplicialComplex.mem_join_iff, mem_sup_iff,
      eq_empty_or_mem_simplex_iff, B₂, C, D, a, b, A]
    have := hE τ.toRight false
    have := hE τ.toRight true
    have := hF τ.toRight
    tauto
  have e₆ : (C ⊔ D) ⊔ B₂ = C ⊔ B₂ := by
    refine SetLike.ext fun τ => ?_
    simp only [PreAbstractSimplicialComplex.mem_join_iff, mem_sup_iff, mem_inf,
      eq_empty_or_mem_simplex_iff, B₂, C, D, a, b, A]
    tauto
  have e₇ : C ⊔ D = suspension A := by
    rw [suspension, sphereZero_eq, join_sup_right]
  -- contractibility of the pieces
  have : ContractibleSpace (Poly A₁) := contractibleSpace_join_simplex K₁ false
  have : ContractibleSpace (Poly B₂) := contractibleSpace_join_simplex K₂ true
  have : ContractibleSpace (Poly C) := contractibleSpace_join_simplex A false
  have : ContractibleSpace (Poly D) := contractibleSpace_join_simplex A true
  have : ContractibleSpace (Poly (P' ⊓ A₁)) :=
    (congrHomeomorph e₁).trans (joinBotHomeomorph K₁).symm |>.contractibleSpace
  have : ContractibleSpace (Poly ((P' ⊔ A₁) ⊓ B₂)) :=
    (congrHomeomorph e₂).trans (joinBotHomeomorph K₂).symm |>.contractibleSpace
  have : ContractibleSpace (Poly ((C ⊔ B₂) ⊓ A₁)) := (congrHomeomorph e₃).contractibleSpace
  have : ContractibleSpace (Poly ((C ⊔ D) ⊓ B₂)) := (congrHomeomorph e₅).contractibleSpace
  obtain ⟨g₁, -⟩ := exists_homotopyEquiv_inclusion_sup P' A₁
  obtain ⟨g₂, -⟩ := exists_homotopyEquiv_inclusion_sup (P' ⊔ A₁) B₂
  obtain ⟨g₃, -⟩ := exists_homotopyEquiv_inclusion_sup (C ⊔ B₂) A₁
  obtain ⟨g₄, -⟩ := exists_homotopyEquiv_inclusion_sup (C ⊔ D) B₂
  exact ⟨(joinBotHomeomorph (K₁ ⊔ K₂)).toHomotopyEquiv |>.trans g₁ |>.trans g₂ |>.trans
    (congrHomeomorph e₄.symm).toHomotopyEquiv |>.trans g₃.symm |>.trans
    (congrHomeomorph e₆.symm).toHomotopyEquiv |>.trans g₄.symm |>.trans
    (congrHomeomorph e₇).toHomotopyEquiv⟩

/-- The suspension of a join is the join with the suspension, up to relabeling. -/
theorem stablyEquiv_suspension_join {α γ : Type} [DecidableEq α] [DecidableEq γ]
    (A : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex γ) :
    StablyEquiv (suspension (A.join L)) ((suspension A).join L) := by
  refine (StablyEquiv.join_assoc A L sphereZero).trans ?_
  refine (StablyEquiv.of_map_eq (Function.Embedding.sumMap (Function.Embedding.refl α)
    (Equiv.sumComm γ Bool).toEmbedding) ?_).trans (StablyEquiv.join_assoc A sphereZero L).symm
  have := map_join (K := A) (L := L.join sphereZero) id (Equiv.sumComm γ Bool)
  rw [map_id, map_join_comm] at this
  rw [← this]
  rfl

/-- **Lemma 3.4 of arXiv:1410.4336**, stable form: if `P = K₁ ⊔ K₂` with `|K₁|` and `|K₂|`
contractible, then `P` is stably equivalent to `Σ(K₁ ⊓ K₂)`. -/
theorem stablyEquiv_suspension_inf {α : Type} [DecidableEq α]
    {P K₁ K₂ : PreAbstractSimplicialComplex α} (hcov : K₁ ⊔ K₂ = P)
    [ContractibleSpace (Poly K₁)] [ContractibleSpace (Poly K₂)] :
    StablyEquiv P (suspension (K₁ ⊓ K₂)) := by
  classical
  intro γ L hL
  have : ContractibleSpace (Poly (K₁.join L)) := contractibleSpace_poly_join K₁ L hL
  have : ContractibleSpace (Poly (K₂.join L)) := contractibleSpace_poly_join K₂ L hL
  have hcov' : K₁.join L ⊔ K₂.join L = P.join L := by rw [← join_sup, hcov]
  obtain ⟨e⟩ := nonempty_homotopyEquiv_suspension_inf hcov'
  obtain ⟨f⟩ := (stablyEquiv_suspension_join (K₁ ⊓ K₂) L).nonempty_homotopyEquiv
  exact ⟨e.trans ((congrHomeomorph (by rw [join_inf])).toHomotopyEquiv.trans f)⟩

end TopComb.Nerve
