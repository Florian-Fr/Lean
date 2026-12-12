module

public import TopComb.Nerve.Gluing
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Basic

/-!
# Joins, simplicial suspension and stable equivalence

* `TopComb.Nerve.sphereZero`: the zero-sphere, the boundary of the simplex on `Bool`, and
  `TopComb.Nerve.suspension P := P * S⁰`, the simplicial suspension. Its realization is the
  unreduced suspension of `|P|`; the suspension of the void precomplex is `S⁰`.
* `TopComb.Nerve.StablyEquiv P Q`: for every finite precomplex `L` (on a vertex type in `Type`),
  the joins `P * L` and `Q * L` have homotopy equivalent polyhedra. Taking `L` void gives a
  homotopy equivalence of `|P|` and `|Q|` (`TopComb.Nerve.StablyEquiv.nonempty_homotopyEquiv`).
  Stable equivalence is an equivalence relation, invariant under relabeling, and compatible with
  joins with finite precomplexes (`TopComb.Nerve.StablyEquiv.join`), in particular with
  suspension.
* `TopComb.Nerve.stablyEquiv_sup`: the gluing lemma in stable form.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex ContinuousMap

namespace TopComb.Nerve

section JoinAlgebra

variable {α β γ : Type*}

/-- Membership in a join, allowing the empty set. -/
theorem eq_empty_or_mem_join_iff {P : PreAbstractSimplicialComplex α}
    {Q : PreAbstractSimplicialComplex β} {τ : Finset (α ⊕ β)} :
    (τ = ∅ ∨ τ ∈ P.join Q) ↔
      (τ.toLeft = ∅ ∨ τ.toLeft ∈ P) ∧ (τ.toRight = ∅ ∨ τ.toRight ∈ Q) := by
  constructor
  · rintro (rfl | h)
    · exact ⟨Or.inl (by ext; simp), Or.inl (by ext; simp)⟩
    · obtain ⟨-, h₁, h₂⟩ := PreAbstractSimplicialComplex.mem_join_iff.1 h
      exact ⟨h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩
    rcases τ.eq_empty_or_nonempty with h | h
    · exact Or.inl h
    · exact Or.inr (PreAbstractSimplicialComplex.mem_join_iff.2 ⟨h, h₁, h₂⟩)

theorem join_sup (P P' : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β) :
    (P ⊔ P').join L = P.join L ⊔ P'.join L := by
  refine SetLike.ext fun τ => ?_
  change τ ∈ (P ⊔ P').join L ↔ τ ∈ P.join L ∨ τ ∈ P'.join L
  simp only [PreAbstractSimplicialComplex.mem_join_iff]
  change _ ∧ (_ ∨ (_ ∨ _)) ∧ _ ↔ _
  tauto

theorem join_inf (P P' : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β) :
    (P ⊓ P').join L = P.join L ⊓ P'.join L := by
  refine SetLike.ext fun τ => ?_
  rw [mem_inf]
  simp only [PreAbstractSimplicialComplex.mem_join_iff, mem_inf]
  tauto

theorem join_sup_right (P : PreAbstractSimplicialComplex α)
    (L L' : PreAbstractSimplicialComplex β) :
    P.join (L ⊔ L') = P.join L ⊔ P.join L' := by
  refine SetLike.ext fun τ => ?_
  change τ ∈ P.join (L ⊔ L') ↔ τ ∈ P.join L ∨ τ ∈ P.join L'
  simp only [PreAbstractSimplicialComplex.mem_join_iff]
  change _ ∧ _ ∧ (_ ∨ (_ ∨ _)) ↔ _
  tauto

theorem join_inf_right (P : PreAbstractSimplicialComplex α)
    (L L' : PreAbstractSimplicialComplex β) :
    P.join (L ⊓ L') = P.join L ⊓ P.join L' := by
  refine SetLike.ext fun τ => ?_
  rw [mem_inf]
  simp only [PreAbstractSimplicialComplex.mem_join_iff, mem_inf]
  tauto

/-- The faces of a relabeling along an equivalence. -/
theorem mem_map_equiv [DecidableEq α] [DecidableEq β] (P : PreAbstractSimplicialComplex α)
    (e : α ≃ β) {τ : Finset β} : τ ∈ P.map e ↔ τ.image e.symm ∈ P := by
  rw [mem_map_iff]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rwa [Finset.image_image, e.symm_comp_self, Finset.image_id]
  · intro h
    exact ⟨_, h, by rw [Finset.image_image, e.self_comp_symm, Finset.image_id]⟩

/-- Associativity of joins, up to the reassociation of the vertex type. -/
theorem map_join_assoc [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (P : PreAbstractSimplicialComplex α) (Q : PreAbstractSimplicialComplex β)
    (L : PreAbstractSimplicialComplex γ) :
    ((P.join Q).join L).map (Equiv.sumAssoc α β γ) = P.join (Q.join L) := by
  refine SetLike.ext fun τ => ?_
  rw [mem_map_equiv]
  set ρ := τ.image (Equiv.sumAssoc α β γ).symm
  have h₁ : ρ.toLeft.toLeft = τ.toLeft := by ext; simp [ρ]
  have h₂ : ρ.toLeft.toRight = τ.toRight.toLeft := by ext; simp [ρ]
  have h₃ : ρ.toRight = τ.toRight.toRight := by ext; simp [ρ]
  have hne : ρ.Nonempty ↔ τ.Nonempty := Finset.image_nonempty
  have e₁ := eq_empty_or_mem_join_iff (P := P) (Q := Q) (τ := ρ.toLeft)
  have e₂ := eq_empty_or_mem_join_iff (P := Q) (Q := L) (τ := τ.toRight)
  rw [PreAbstractSimplicialComplex.mem_join_iff (K := P.join Q) (L := L),
    PreAbstractSimplicialComplex.mem_join_iff (K := P) (L := Q.join L)]
  rw [h₁, h₂] at e₁
  rw [hne, h₃, e₁, e₂, and_assoc]

/-- Commutativity of joins, up to swapping the vertex type. -/
theorem map_join_comm [DecidableEq α] [DecidableEq β] (P : PreAbstractSimplicialComplex α)
    (Q : PreAbstractSimplicialComplex β) : (P.join Q).map (Equiv.sumComm α β) = Q.join P :=
  map_join_swap

/-- A join of finite precomplexes is finite. -/
theorem finite_join {P : PreAbstractSimplicialComplex α} {Q : PreAbstractSimplicialComplex β}
    (hP : P.faces.Finite) (hQ : Q.faces.Finite) : (P.join Q).faces.Finite := by
  refine (((hP.insert ∅).prod (hQ.insert ∅)).image fun p => p.1.disjSum p.2).subset ?_
  intro τ hτ
  obtain ⟨-, h₁, h₂⟩ := PreAbstractSimplicialComplex.mem_join_iff.1 hτ
  exact ⟨(τ.toLeft, τ.toRight), ⟨h₁, h₂⟩, Finset.toLeft_disjSum_toRight⟩

end JoinAlgebra

/-! ### The simplicial suspension -/

/-- The zero-sphere: the boundary of the simplex on `Bool`, two points. -/
def sphereZero : PreAbstractSimplicialComplex Bool :=
  simplexBoundary Finset.univ

theorem mem_sphereZero {s : Finset Bool} : s ∈ sphereZero ↔ s = {false} ∨ s = {true} := by
  rw [sphereZero, mem_simplexBoundary]
  revert s
  decide

theorem sphereZero_eq : sphereZero = simplex {false} ⊔ simplex {true} := by
  refine SetLike.ext fun s => ?_
  change s ∈ sphereZero ↔ s ∈ simplex {false} ∨ s ∈ simplex {true}
  rw [mem_sphereZero, mem_simplex, mem_simplex, Finset.subset_singleton_iff,
    Finset.subset_singleton_iff]
  constructor
  · rintro (rfl | rfl) <;> simp
  · rintro (⟨hne, rfl | rfl⟩ | ⟨hne, rfl | rfl⟩) <;> simp_all

theorem finite_sphereZero : sphereZero.faces.Finite := Set.toFinite _

/-- The simplicial suspension `P * S⁰`. -/
def suspension {ι : Type*} (P : PreAbstractSimplicialComplex ι) :
    PreAbstractSimplicialComplex (ι ⊕ Bool) :=
  P.join sphereZero

/-! ### Stable equivalence -/

/-- `P` and `Q` are *stably equivalent* when their joins with every finite precomplex have
homotopy equivalent polyhedra. -/
def StablyEquiv {α β : Type} (P : PreAbstractSimplicialComplex α)
    (Q : PreAbstractSimplicialComplex β) : Prop :=
  ∀ (γ : Type) (L : PreAbstractSimplicialComplex γ), L.faces.Finite →
    Nonempty (Poly (P.join L) ≃ₕ Poly (Q.join L))

namespace StablyEquiv

variable {α β γ δ : Type} {P : PreAbstractSimplicialComplex α}
  {Q : PreAbstractSimplicialComplex β} {R : PreAbstractSimplicialComplex γ}

/-- Stable equivalence gives a homotopy equivalence (join with the void complex). -/
theorem nonempty_homotopyEquiv (h : StablyEquiv P Q) : Nonempty (Poly P ≃ₕ Poly Q) := by
  classical
  obtain ⟨e⟩ := h Empty ⊥ Set.finite_empty
  exact ⟨((joinBotHomeomorph (β := Empty) P).toHomotopyEquiv.trans e).trans
    (joinBotHomeomorph (β := Empty) Q).symm.toHomotopyEquiv⟩

@[refl]
theorem refl (P : PreAbstractSimplicialComplex α) : StablyEquiv P P :=
  fun _ _ _ => ⟨ContinuousMap.HomotopyEquiv.refl _⟩

@[symm]
theorem symm (h : StablyEquiv P Q) : StablyEquiv Q P :=
  fun γ L hL => (h γ L hL).map ContinuousMap.HomotopyEquiv.symm

@[trans]
theorem trans (h : StablyEquiv P Q) (h' : StablyEquiv Q R) : StablyEquiv P R :=
  fun γ L hL => ⟨(h γ L hL).some.trans (h' γ L hL).some⟩

/-- Homotopy equivalent joins for every finite precomplex. -/
theorem of_forall (h : ∀ (γ : Type) (L : PreAbstractSimplicialComplex γ), L.faces.Finite →
    Nonempty (Poly (P.join L) ≃ₕ Poly (Q.join L))) : StablyEquiv P Q :=
  h

theorem of_eq {P P' : PreAbstractSimplicialComplex α} (h : P = P') : StablyEquiv P P' :=
  h ▸ refl P

/-- **Relabeling invariance.** -/
theorem of_map_eq [DecidableEq β] (f : α ↪ β) (h : P.map f = Q) : StablyEquiv P Q := by
  classical
  intro γ L _
  have hmap : (P.join L).map (Function.Embedding.sumMap f (Function.Embedding.refl γ)) =
      Q.join L := by
    have := map_join (K := P) (L := L) f id
    rw [map_id] at this
    rw [← h, ← this]
    rfl
  exact ⟨((relabelHomeomorph (P.join L) _).trans (congrHomeomorph hmap)).toHomotopyEquiv⟩

/-- Relabeling along an equivalence. -/
theorem map_equiv [DecidableEq β] (e : α ≃ β) : StablyEquiv P (P.map e) :=
  of_map_eq e.toEmbedding rfl

/-- Reassociation of a triple join. -/
theorem join_assoc [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (P : PreAbstractSimplicialComplex α) (Q : PreAbstractSimplicialComplex β)
    (R : PreAbstractSimplicialComplex γ) : StablyEquiv ((P.join Q).join R) (P.join (Q.join R)) :=
  of_map_eq (Equiv.sumAssoc α β γ).toEmbedding (map_join_assoc P Q R)

/-- Commutativity of joins. -/
theorem join_comm [DecidableEq α] [DecidableEq β] (P : PreAbstractSimplicialComplex α)
    (Q : PreAbstractSimplicialComplex β) : StablyEquiv (P.join Q) (Q.join P) :=
  of_map_eq (Equiv.sumComm α β).toEmbedding (map_join_comm P Q)

/-- Homotopy equivalence of joins transported along stable equivalences of the factors. -/
theorem join_right (h : StablyEquiv P Q) (R : PreAbstractSimplicialComplex γ)
    (hR : R.faces.Finite) : StablyEquiv (P.join R) (Q.join R) := by
  classical
  intro δ L hL
  obtain ⟨e⟩ := h (γ ⊕ δ) (R.join L) (finite_join hR hL)
  obtain ⟨a⟩ := join_assoc P R L |>.nonempty_homotopyEquiv
  obtain ⟨b⟩ := join_assoc Q R L |>.nonempty_homotopyEquiv
  exact ⟨(a.trans e).trans b.symm⟩

theorem join_left (h : StablyEquiv P Q) (R : PreAbstractSimplicialComplex γ)
    (hR : R.faces.Finite) : StablyEquiv (R.join P) (R.join Q) := by
  classical
  exact (join_comm R P).trans ((h.join_right R hR).trans (join_comm Q R))

/-- **Joins of stable equivalences.** -/
theorem join {P' : PreAbstractSimplicialComplex γ} {Q' : PreAbstractSimplicialComplex δ}
    (h : StablyEquiv P Q) (h' : StablyEquiv P' Q') (hQ : Q.faces.Finite)
    (hP' : P'.faces.Finite) : StablyEquiv (P.join P') (Q.join Q') :=
  (h.join_right P' hP').trans (h'.join_left Q hQ)

theorem suspension (h : StablyEquiv P Q) : StablyEquiv (Nerve.suspension P)
    (Nerve.suspension Q) :=
  h.join_right _ finite_sphereZero

end StablyEquiv

/-- **Gluing lemma, stable form.** If `|N|` and `|M ⊓ N|` are contractible, `M` and `M ⊔ N` are
stably equivalent. -/
theorem stablyEquiv_sup {α : Type} (M N : PreAbstractSimplicialComplex α)
    [ContractibleSpace (Poly N)] [ContractibleSpace (Poly (M ⊓ N))] :
    StablyEquiv M (M ⊔ N) := by
  classical
  intro γ L hL
  have : ContractibleSpace (Poly (N.join L)) := contractibleSpace_poly_join N L hL
  have : ContractibleSpace (Poly ((M ⊓ N).join L)) := contractibleSpace_poly_join _ L hL
  have : ContractibleSpace (Poly (M.join L ⊓ N.join L)) :=
    (congrHomeomorph (join_inf M N L).symm).contractibleSpace
  obtain ⟨e, -⟩ := exists_homotopyEquiv_inclusion_sup (M.join L) (N.join L)
  exact ⟨e.trans (congrHomeomorph (join_sup M N L).symm).toHomotopyEquiv⟩

/-- Contractible precomplexes are stably equivalent. -/
theorem stablyEquiv_of_contractibleSpace {α β : Type} (P : PreAbstractSimplicialComplex α)
    (Q : PreAbstractSimplicialComplex β) [ContractibleSpace (Poly P)]
    [ContractibleSpace (Poly Q)] : StablyEquiv P Q := by
  classical
  intro γ L hL
  have : ContractibleSpace (Poly (P.join L)) := contractibleSpace_poly_join P L hL
  have : ContractibleSpace (Poly (Q.join L)) := contractibleSpace_poly_join Q L hL
  exact ContractibleSpace.hequiv _ _

end TopComb.Nerve
